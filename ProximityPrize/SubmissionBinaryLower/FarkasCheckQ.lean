import ProximityPrize.SubmissionBinaryLower.FarkasCheck
set_option linter.all false
/-! Reflexive Farkas certificates for linear arithmetic over `ℚ` (speed only).

A `linarith only [h₁, …, hₙ]` leaf over `ℚ` is replaced by a plain term `FQQ.fN k i ⟨h₁, …, hₙ, trivial⟩`.
Rows are linear trees over atoms with integer coefficients and division by positive integer literals
(`EQ`, `RQ`), denoted in `ℚ`. Each row is scaled by the product of its denominators, which makes it an
integer linear form; the kernel evaluates the weighted sum of the scaled rows at the integer point
`xⱼ = B^(j+1)` (`checkQ`). A value that is negative, or zero with positive weight on a strict row, and
small enough that every atom coefficient must vanish, refutes the rows over `ℚ` (`refuteQ`). The
integer linear-form lemmas (`dot`, `addL`, `scaleL`, `bnd`, the Horner argument) are those of
`FarkasCheck`. -/
namespace ProximityPrize.SubmissionBinaryLower.FQQ
open ProximityPrize.SubmissionBinaryLower.FQC

inductive EQ where
  | v : Nat → EQ
  | k : Int → EQ
  | add : EQ → EQ → EQ
  | sub : EQ → EQ → EQ
  | mul : Int → EQ → EQ
  | mulr : EQ → Int → EQ
  | neg : EQ → EQ
  | dv : EQ → Int → EQ

inductive RQ where
  | le : EQ → EQ → RQ
  | lt : EQ → EQ → RQ
  | ge : EQ → EQ → RQ
  | gt : EQ → EQ → RQ
  | eq : EQ → EQ → RQ

noncomputable def getQ (l : List ℚ) : Nat → ℚ :=
  @List.rec ℚ (fun _ => Nat → ℚ) (fun _ => 0)
    (fun x _ ih i => @Nat.casesOn (fun _ => ℚ) i x (fun j => ih j)) l

noncomputable def denQ (env : List ℚ) (e : EQ) : ℚ :=
  @EQ.rec (fun _ => ℚ) (fun i => getQ env i) (fun c => (c : ℚ)) (fun _ _ x y => x + y)
    (fun _ _ x y => x - y) (fun c _ x => (c : ℚ) * x) (fun _ c x => x * (c : ℚ)) (fun _ x => -x)
    (fun _ c x => x / (c : ℚ)) e

noncomputable def rdenQ (env : List ℚ) (r : RQ) : Prop :=
  @RQ.casesOn (fun _ => Prop) r (fun a b => denQ env a ≤ denQ env b) (fun a b => denQ env a < denQ env b)
    (fun a b => denQ env a ≥ denQ env b) (fun a b => denQ env a > denQ env b)
    (fun a b => denQ env a = denQ env b)

@[reducible] noncomputable def AllQ (env : List ℚ) (rs : List RQ) : Prop :=
  @List.rec RQ (fun _ => Prop) True (fun r _ ih => rdenQ env r ∧ ih) rs

/-- product of the denominators -/
noncomputable def dD (e : EQ) : Int :=
  @EQ.rec (fun _ => Int) (fun _ => 1) (fun _ => 1) (fun _ _ x y => Int.mul x y) (fun _ _ x y => Int.mul x y)
    (fun _ _ x => x) (fun _ _ x => x) (fun _ x => x) (fun _ c x => Int.mul x c) e

/-- every denominator is positive -/
noncomputable def pD (e : EQ) : Bool :=
  @EQ.rec (fun _ => Bool) (fun _ => true) (fun _ => true) (fun _ _ x y => x && y) (fun _ _ x y => x && y)
    (fun _ _ x => x) (fun _ _ x => x) (fun _ x => x) (fun _ c x => x && decide (0 < c)) e

/-- coefficient bound of the scaled form -/
noncomputable def nD (e : EQ) : Nat :=
  @EQ.rec (fun _ => Nat) (fun _ => 1) (fun c => c.natAbs)
    (fun a b x y => Nat.add (Nat.mul x (dD b).natAbs) (Nat.mul y (dD a).natAbs))
    (fun a b x y => Nat.add (Nat.mul x (dD b).natAbs) (Nat.mul y (dD a).natAbs))
    (fun c _ x => Nat.mul c.natAbs x) (fun _ c x => Nat.mul c.natAbs x) (fun _ x => x) (fun _ _ x => x) e

/-- the scaled value `e · dD e` at an integer point, with the bare `Int` operations -/
noncomputable def eN (env : List Int) (e : EQ) : Int :=
  @EQ.rec (fun _ => Int) (fun i => get env i) (fun c => c)
    (fun a b x y => Int.add (Int.mul x (dD b)) (Int.mul y (dD a)))
    (fun a b x y => Int.sub (Int.mul x (dD b)) (Int.mul y (dD a)))
    (fun c _ x => Int.mul c x) (fun _ c x => Int.mul x c) (fun _ x => Int.neg x) (fun _ _ x => x) e

/-- the scaled value that the relation makes nonnegative, at an integer point -/
noncomputable def valR (env : List Int) (r : RQ) : Int :=
  @RQ.casesOn (fun _ => Int) r
    (fun a b => Int.sub (Int.mul (eN env b) (dD a)) (Int.mul (eN env a) (dD b)))
    (fun a b => Int.sub (Int.mul (eN env b) (dD a)) (Int.mul (eN env a) (dD b)))
    (fun a b => Int.sub (Int.mul (eN env a) (dD b)) (Int.mul (eN env b) (dD a)))
    (fun a b => Int.sub (Int.mul (eN env a) (dD b)) (Int.mul (eN env b) (dD a)))
    (fun a b => Int.sub (Int.mul (eN env b) (dD a)) (Int.mul (eN env a) (dD b)))

noncomputable def rnQ (r : RQ) : Nat :=
  @RQ.casesOn (fun _ => Nat) r
    (fun a b => Nat.add (Nat.mul (nD b) (dD a).natAbs) (Nat.mul (nD a) (dD b).natAbs))
    (fun a b => Nat.add (Nat.mul (nD b) (dD a).natAbs) (Nat.mul (nD a) (dD b).natAbs))
    (fun a b => Nat.add (Nat.mul (nD a) (dD b).natAbs) (Nat.mul (nD b) (dD a).natAbs))
    (fun a b => Nat.add (Nat.mul (nD a) (dD b).natAbs) (Nat.mul (nD b) (dD a).natAbs))
    (fun a b => Nat.add (Nat.mul (nD b) (dD a).natAbs) (Nat.mul (nD a) (dD b).natAbs))

noncomputable def pR (r : RQ) : Bool :=
  @RQ.casesOn (fun _ => Bool) r (fun a b => pD a && pD b) (fun a b => pD a && pD b)
    (fun a b => pD a && pD b) (fun a b => pD a && pD b) (fun a b => pD a && pD b)

noncomputable def isEqQ (r : RQ) : Bool :=
  @RQ.casesOn (fun _ => Bool) r (fun _ _ => false) (fun _ _ => false) (fun _ _ => false)
    (fun _ _ => false) (fun _ _ => true)

noncomputable def isStrict (r : RQ) : Bool :=
  @RQ.casesOn (fun _ => Bool) r (fun _ _ => false) (fun _ _ => true) (fun _ _ => false)
    (fun _ _ => true) (fun _ _ => false)

/-- `(Σ wᵢ·valᵢ, Σ |wᵢ|·rnᵢ, every row is well formed and every inequality weight is nonnegative,
some strict weight is positive)` -/
noncomputable def runQ (env : List Int) (rs : List RQ) : List Int → Int × Nat × Bool × Bool :=
  @List.rec RQ (fun _ => List Int → Int × Nat × Bool × Bool) (fun _ => (0, 0, true, false))
    (fun r _ ih ws => @List.casesOn Int (fun _ => Int × Nat × Bool × Bool) ws (0, 0, true, false)
      (fun w ws' => @Prod.casesOn Int (Nat × Bool × Bool) (fun _ => Int × Nat × Bool × Bool) (ih ws')
        (fun v mo => @Prod.casesOn Nat (Bool × Bool) (fun _ => Int × Nat × Bool × Bool) mo
          (fun m oks => @Prod.casesOn Bool Bool (fun _ => Int × Nat × Bool × Bool) oks
            (fun ok s => (Int.add v (Int.mul w (valR env r)), Nat.add m (Nat.mul w.natAbs (rnQ r)),
              (pR r && (isEqQ r || decide (0 ≤ w))) && ok, (isStrict r && decide (0 < w)) || s)))))) rs

noncomputable def finQ (B : Int) (t : Int × Nat × Bool × Bool) : Bool :=
  @Prod.casesOn Int (Nat × Bool × Bool) (fun _ => Bool) t (fun v mo =>
    @Prod.casesOn Nat (Bool × Bool) (fun _ => Bool) mo (fun m oks =>
      @Prod.casesOn Bool Bool (fun _ => Bool) oks (fun ok s =>
        ok && decide (v ≤ 0) && (decide (v < 0) || s) && decide (Int.neg v ≤ (m : Int)) &&
          decide (2 * (m : Int) < B))))

noncomputable def checkQ (envB : List Int) (B : Int) (rs : List RQ) (ws : List Int) : Bool :=
  isGeo B B envB && finQ B (runQ envB rs ws)

/-! ## Soundness of `checkQ` -/

theorem getQ_nil (i : Nat) : getQ [] i = 0 := rfl
theorem getQ_cons_zero (x : ℚ) (l : List ℚ) : getQ (x :: l) 0 = x := rfl
theorem getQ_cons_succ (x : ℚ) (l : List ℚ) (i : Nat) : getQ (x :: l) (i + 1) = getQ l i := rfl

/-- linear forms `c :: a₀ :: a₁ :: …` with integer coefficients, evaluated in `ℚ` -/
def dotQ : List Int → List ℚ → ℚ
  | x :: xs, e :: es => (x : ℚ) * e + dotQ xs es
  | _, _ => 0

theorem dotQ_nil_left (es : List ℚ) : dotQ [] es = 0 := by cases es <;> rfl
theorem dotQ_nil_right (xs : List Int) : dotQ xs [] = 0 := by cases xs <;> rfl
theorem dotQ_cons (x : Int) (xs : List Int) (e : ℚ) (es : List ℚ) :
    dotQ (x :: xs) (e :: es) = (x : ℚ) * e + dotQ xs es := rfl

theorem dotQ_addL : ∀ (xs ys : List Int) (es : List ℚ), dotQ (addL xs ys) es = dotQ xs es + dotQ ys es
  | [], ys, es => by rw [addL, dotQ_nil_left, zero_add]
  | x :: xs, [], es => by rw [addL, dotQ_nil_left, add_zero]
  | x :: xs, y :: ys, [] => by rw [addL, dotQ_nil_right, dotQ_nil_right, dotQ_nil_right, add_zero]
  | x :: xs, y :: ys, e :: es => by
    rw [addL, dotQ_cons, dotQ_cons, dotQ_cons, dotQ_addL xs ys es]; push_cast; ring

theorem dotQ_scaleL (c : Int) : ∀ (xs : List Int) (es : List ℚ), dotQ (scaleL c xs) es = (c : ℚ) * dotQ xs es
  | [], es => by rw [scaleL, dotQ_nil_left, mul_zero]
  | x :: xs, [] => by rw [scaleL, dotQ_nil_right, dotQ_nil_right, mul_zero]
  | x :: xs, e :: es => by rw [scaleL, dotQ_cons, dotQ_cons, dotQ_scaleL c xs es]; push_cast; ring

theorem getQ_eq_dotQ_unitL : ∀ (i : Nat) (es : List ℚ), dotQ (unitL i) es = getQ es i
  | 0, [] => by rw [unitL, dotQ_nil_right, getQ_nil]
  | 0, e :: es => by rw [unitL, dotQ_cons, dotQ_nil_left, getQ_cons_zero]; push_cast; ring
  | n + 1, [] => by rw [unitL, dotQ_nil_right, getQ_nil]
  | n + 1, e :: es => by
    rw [unitL, dotQ_cons, getQ_cons_succ, getQ_eq_dotQ_unitL n es]; push_cast; ring

/-- the integer linear form of `e · dD e` -/
noncomputable def linN : EQ → List Int
  | .v i => unitL (i + 1)
  | .k c => [c]
  | .add a b => addL (scaleL (dD b) (linN a)) (scaleL (dD a) (linN b))
  | .sub a b => addL (scaleL (dD b) (linN a)) (scaleL (-(dD a)) (linN b))
  | .mul c a => scaleL c (linN a)
  | .mulr a c => scaleL c (linN a)
  | .neg a => scaleL (-1) (linN a)
  | .dv a _ => linN a

section Lin
variable (env : List ℚ)

theorem dD_pos : ∀ e : EQ, pD e = true → 0 < dD e
  | .v _, _ => by show (0 : Int) < 1; omega
  | .k _, _ => by show (0 : Int) < 1; omega
  | .add a b, h => by
    have h' : (pD a && pD b) = true := h
    rw [Bool.and_eq_true] at h'
    show 0 < Int.mul (dD a) (dD b)
    exact Int.mul_pos (dD_pos a h'.1) (dD_pos b h'.2)
  | .sub a b, h => by
    have h' : (pD a && pD b) = true := h
    rw [Bool.and_eq_true] at h'
    show 0 < Int.mul (dD a) (dD b)
    exact Int.mul_pos (dD_pos a h'.1) (dD_pos b h'.2)
  | .mul _ a, h => dD_pos a h
  | .mulr a _, h => dD_pos a h
  | .neg a, h => dD_pos a h
  | .dv a c, h => by
    have h' : (pD a && decide (0 < c)) = true := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    show 0 < Int.mul (dD a) c
    exact Int.mul_pos (dD_pos a h'.1) h'.2

theorem denQ_scaled : ∀ e : EQ, pD e = true → denQ env e * (dD e : ℚ) = dotQ (linN e) (1 :: env)
  | .v i, _ => by
    show getQ env i * ((1 : Int) : ℚ) = _
    rw [linN, getQ_eq_dotQ_unitL]; push_cast; rw [mul_one]; rfl
  | .k c, _ => by
    show (c : ℚ) * ((1 : Int) : ℚ) = _
    rw [linN, dotQ_cons, dotQ_nil_left]; push_cast; ring
  | .add a b, h => by
    have h' : (pD a && pD b) = true := h
    rw [Bool.and_eq_true] at h'
    show (denQ env a + denQ env b) * ((Int.mul (dD a) (dD b) : Int) : ℚ) = _
    rw [linN, dotQ_addL, dotQ_scaleL, dotQ_scaleL, ← denQ_scaled a h'.1, ← denQ_scaled b h'.2]
    show (denQ env a + denQ env b) * (((dD a) * (dD b) : Int) : ℚ) = _
    push_cast; ring
  | .sub a b, h => by
    have h' : (pD a && pD b) = true := h
    rw [Bool.and_eq_true] at h'
    show (denQ env a - denQ env b) * ((Int.mul (dD a) (dD b) : Int) : ℚ) = _
    rw [linN, dotQ_addL, dotQ_scaleL, dotQ_scaleL, ← denQ_scaled a h'.1, ← denQ_scaled b h'.2]
    show (denQ env a - denQ env b) * (((dD a) * (dD b) : Int) : ℚ) = _
    push_cast; ring
  | .mul c a, h => by
    show ((c : ℚ) * denQ env a) * (dD a : ℚ) = _
    rw [linN, dotQ_scaleL, ← denQ_scaled a h]; ring
  | .mulr a c, h => by
    show (denQ env a * (c : ℚ)) * (dD a : ℚ) = _
    rw [linN, dotQ_scaleL, ← denQ_scaled a h]; ring
  | .neg a, h => by
    show (-denQ env a) * (dD a : ℚ) = _
    rw [linN, dotQ_scaleL, ← denQ_scaled a h]; push_cast; ring
  | .dv a c, h => by
    have h' : (pD a && decide (0 < c)) = true := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    have hc : (c : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt h'.2)
    show (denQ env a / (c : ℚ)) * ((Int.mul (dD a) c : Int) : ℚ) = _
    rw [linN, ← denQ_scaled a h'.1]
    show (denQ env a / (c : ℚ)) * (((dD a) * c : Int) : ℚ) = _
    push_cast
    calc denQ env a / (c : ℚ) * ((dD a : ℚ) * (c : ℚ)) = denQ env a * (dD a : ℚ) * ((c : ℚ) / (c : ℚ)) := by ring
      _ = denQ env a * (dD a : ℚ) := by rw [div_self hc, mul_one]

end Lin

theorem isub' (a b : Int) : Int.sub a b = a - b := rfl
theorem iadd' (a b : Int) : Int.add a b = a + b := rfl
theorem imul' (a b : Int) : Int.mul a b = a * b := rfl
theorem ineg' (a : Int) : Int.neg a = -a := rfl

theorem eN_eq (envB : List Int) : ∀ e : EQ, eN envB e = dot (linN e) (1 :: envB)
  | .v i => by
    show get envB i = _
    rw [linN, get_eq_dot_unitL]; rfl
  | .k c => by show c = _; rw [linN]; simp [dot]
  | .add a b => by
    show Int.add (Int.mul (eN envB a) (dD b)) (Int.mul (eN envB b) (dD a)) = _
    rw [iadd', imul', imul', linN, dot_addL, dot_scaleL, dot_scaleL, eN_eq envB a, eN_eq envB b]; ring
  | .sub a b => by
    show Int.sub (Int.mul (eN envB a) (dD b)) (Int.mul (eN envB b) (dD a)) = _
    rw [isub', imul', imul', linN, dot_addL, dot_scaleL, dot_scaleL, eN_eq envB a, eN_eq envB b]; ring
  | .mul c a => by
    show Int.mul c (eN envB a) = _
    rw [imul', linN, dot_scaleL, eN_eq envB a]
  | .mulr a c => by
    show Int.mul (eN envB a) c = _
    rw [imul', linN, dot_scaleL, eN_eq envB a]; ring
  | .neg a => by
    show Int.neg (eN envB a) = _
    rw [ineg', linN, dot_scaleL, eN_eq envB a]; ring
  | .dv a c => by
    show eN envB a = _
    rw [linN, eN_eq envB a]

theorem bnd_linN : ∀ e : EQ, bnd (nD e) (linN e)
  | .v i => by rw [linN]; exact bnd_unitL _
  | .k c => by rw [linN, bnd_cons]; exact ⟨le_refl _, bnd_nil _⟩
  | .add a b => by
    rw [linN]
    have := bnd_addL (bnd_scaleL (dD b) (bnd_linN a)) (bnd_scaleL (dD a) (bnd_linN b))
    exact bnd_mono (by show _ ≤ Nat.add (Nat.mul (nD a) (dD b).natAbs) (Nat.mul (nD b) (dD a).natAbs)
                       simp only [Nat.add_eq, Nat.mul_eq, Nat.mul_comm]; exact le_refl _) this
  | .sub a b => by
    rw [linN]
    have := bnd_addL (bnd_scaleL (dD b) (bnd_linN a)) (bnd_scaleL (-(dD a)) (bnd_linN b))
    exact bnd_mono (by show _ ≤ Nat.add (Nat.mul (nD a) (dD b).natAbs) (Nat.mul (nD b) (dD a).natAbs)
                       simp only [Nat.add_eq, Nat.mul_eq, Nat.mul_comm, Int.natAbs_neg]; exact le_refl _) this
  | .mul c a => by rw [linN]; exact bnd_scaleL c (bnd_linN a)
  | .mulr a c => by rw [linN]; exact bnd_scaleL c (bnd_linN a)
  | .neg a => by
    show bnd (nD a) (linN (.neg a))
    rw [linN]
    have := bnd_scaleL (-1) (bnd_linN a)
    exact bnd_mono (by show (-1 : Int).natAbs * nD a ≤ nD a; simp) this
  | .dv a c => by
    show bnd (nD a) (linN (.dv a c))
    rw [linN]; exact bnd_linN a

/-- scaled rows -/
noncomputable def nfQ : RQ → List Int
  | .le a b => addL (scaleL (dD a) (linN b)) (scaleL (-(dD b)) (linN a))
  | .lt a b => addL (scaleL (dD a) (linN b)) (scaleL (-(dD b)) (linN a))
  | .ge a b => addL (scaleL (dD b) (linN a)) (scaleL (-(dD a)) (linN b))
  | .gt a b => addL (scaleL (dD b) (linN a)) (scaleL (-(dD a)) (linN b))
  | .eq a b => addL (scaleL (dD a) (linN b)) (scaleL (-(dD b)) (linN a))

theorem valR_eq (envB : List Int) (r : RQ) : valR envB r = dot (nfQ r) (1 :: envB) := by
  cases r with
  | le a b =>
    show Int.sub (Int.mul (eN envB b) (dD a)) (Int.mul (eN envB a) (dD b)) = _
    rw [isub', imul', imul', nfQ, dot_addL, dot_scaleL, dot_scaleL, eN_eq, eN_eq]; ring
  | lt a b =>
    show Int.sub (Int.mul (eN envB b) (dD a)) (Int.mul (eN envB a) (dD b)) = _
    rw [isub', imul', imul', nfQ, dot_addL, dot_scaleL, dot_scaleL, eN_eq, eN_eq]; ring
  | ge a b =>
    show Int.sub (Int.mul (eN envB a) (dD b)) (Int.mul (eN envB b) (dD a)) = _
    rw [isub', imul', imul', nfQ, dot_addL, dot_scaleL, dot_scaleL, eN_eq, eN_eq]; ring
  | gt a b =>
    show Int.sub (Int.mul (eN envB a) (dD b)) (Int.mul (eN envB b) (dD a)) = _
    rw [isub', imul', imul', nfQ, dot_addL, dot_scaleL, dot_scaleL, eN_eq, eN_eq]; ring
  | eq a b =>
    show Int.sub (Int.mul (eN envB b) (dD a)) (Int.mul (eN envB a) (dD b)) = _
    rw [isub', imul', imul', nfQ, dot_addL, dot_scaleL, dot_scaleL, eN_eq, eN_eq]; ring

theorem bnd_nfQ (r : RQ) : bnd (rnQ r) (nfQ r) := by
  cases r with
  | le a b =>
    have := bnd_addL (bnd_scaleL (dD a) (bnd_linN b)) (bnd_scaleL (-(dD b)) (bnd_linN a))
    exact bnd_mono (by show _ ≤ Nat.add (Nat.mul (nD b) (dD a).natAbs) (Nat.mul (nD a) (dD b).natAbs)
                       simp only [Nat.add_eq, Nat.mul_eq, Nat.mul_comm, Int.natAbs_neg]; exact le_refl _) this
  | lt a b =>
    have := bnd_addL (bnd_scaleL (dD a) (bnd_linN b)) (bnd_scaleL (-(dD b)) (bnd_linN a))
    exact bnd_mono (by show _ ≤ Nat.add (Nat.mul (nD b) (dD a).natAbs) (Nat.mul (nD a) (dD b).natAbs)
                       simp only [Nat.add_eq, Nat.mul_eq, Nat.mul_comm, Int.natAbs_neg]; exact le_refl _) this
  | ge a b =>
    have := bnd_addL (bnd_scaleL (dD b) (bnd_linN a)) (bnd_scaleL (-(dD a)) (bnd_linN b))
    exact bnd_mono (by show _ ≤ Nat.add (Nat.mul (nD a) (dD b).natAbs) (Nat.mul (nD b) (dD a).natAbs)
                       simp only [Nat.add_eq, Nat.mul_eq, Nat.mul_comm, Int.natAbs_neg]; exact le_refl _) this
  | gt a b =>
    have := bnd_addL (bnd_scaleL (dD b) (bnd_linN a)) (bnd_scaleL (-(dD a)) (bnd_linN b))
    exact bnd_mono (by show _ ≤ Nat.add (Nat.mul (nD a) (dD b).natAbs) (Nat.mul (nD b) (dD a).natAbs)
                       simp only [Nat.add_eq, Nat.mul_eq, Nat.mul_comm, Int.natAbs_neg]; exact le_refl _) this
  | eq a b =>
    have := bnd_addL (bnd_scaleL (dD a) (bnd_linN b)) (bnd_scaleL (-(dD b)) (bnd_linN a))
    exact bnd_mono (by show _ ≤ Nat.add (Nat.mul (nD b) (dD a).natAbs) (Nat.mul (nD a) (dD b).natAbs)
                       simp only [Nat.add_eq, Nat.mul_eq, Nat.mul_comm, Int.natAbs_neg]; exact le_refl _) this

section Rows
variable (env : List ℚ)

noncomputable def rowQ (r : RQ) : ℚ :=
  @RQ.casesOn (fun _ => ℚ) r
    (fun a b => (denQ env b - denQ env a) * ((dD a : ℚ) * (dD b : ℚ)))
    (fun a b => (denQ env b - denQ env a) * ((dD a : ℚ) * (dD b : ℚ)))
    (fun a b => (denQ env a - denQ env b) * ((dD a : ℚ) * (dD b : ℚ)))
    (fun a b => (denQ env a - denQ env b) * ((dD a : ℚ) * (dD b : ℚ)))
    (fun a b => (denQ env b - denQ env a) * ((dD a : ℚ) * (dD b : ℚ)))

theorem rowQ_eq (r : RQ) (hp : pR r = true) : rowQ env r = dotQ (nfQ r) (1 :: env) := by
  cases r with
  | le a b =>
    have h' : (pD a && pD b) = true := hp
    rw [Bool.and_eq_true] at h'
    show (denQ env b - denQ env a) * ((dD a : ℚ) * (dD b : ℚ)) = _
    rw [nfQ, dotQ_addL, dotQ_scaleL, dotQ_scaleL, ← denQ_scaled env a h'.1, ← denQ_scaled env b h'.2]
    push_cast; ring
  | lt a b =>
    have h' : (pD a && pD b) = true := hp
    rw [Bool.and_eq_true] at h'
    show (denQ env b - denQ env a) * ((dD a : ℚ) * (dD b : ℚ)) = _
    rw [nfQ, dotQ_addL, dotQ_scaleL, dotQ_scaleL, ← denQ_scaled env a h'.1, ← denQ_scaled env b h'.2]
    push_cast; ring
  | ge a b =>
    have h' : (pD a && pD b) = true := hp
    rw [Bool.and_eq_true] at h'
    show (denQ env a - denQ env b) * ((dD a : ℚ) * (dD b : ℚ)) = _
    rw [nfQ, dotQ_addL, dotQ_scaleL, dotQ_scaleL, ← denQ_scaled env a h'.1, ← denQ_scaled env b h'.2]
    push_cast; ring
  | gt a b =>
    have h' : (pD a && pD b) = true := hp
    rw [Bool.and_eq_true] at h'
    show (denQ env a - denQ env b) * ((dD a : ℚ) * (dD b : ℚ)) = _
    rw [nfQ, dotQ_addL, dotQ_scaleL, dotQ_scaleL, ← denQ_scaled env a h'.1, ← denQ_scaled env b h'.2]
    push_cast; ring
  | eq a b =>
    have h' : (pD a && pD b) = true := hp
    rw [Bool.and_eq_true] at h'
    show (denQ env b - denQ env a) * ((dD a : ℚ) * (dD b : ℚ)) = _
    rw [nfQ, dotQ_addL, dotQ_scaleL, dotQ_scaleL, ← denQ_scaled env a h'.1, ← denQ_scaled env b h'.2]
    push_cast; ring

theorem rowQ_nonneg (r : RQ) (hp : pR r = true) (h : rdenQ env r) :
    0 ≤ rowQ env r ∧ (isEqQ r = true → rowQ env r = 0) ∧ (isStrict r = true → 0 < rowQ env r) := by
  cases r with
  | le a b =>
    have h' : (pD a && pD b) = true := hp
    rw [Bool.and_eq_true] at h'
    have hd : (0 : ℚ) < (dD a : ℚ) * (dD b : ℚ) :=
      mul_pos (by exact_mod_cast dD_pos a h'.1) (by exact_mod_cast dD_pos b h'.2)
    have hr : denQ env a ≤ denQ env b := h
    refine ⟨?_, fun he => absurd (show false = true from he) Bool.false_ne_true,
      fun he => absurd (show false = true from he) Bool.false_ne_true⟩
    exact mul_nonneg (by linarith) hd.le
  | lt a b =>
    have h' : (pD a && pD b) = true := hp
    rw [Bool.and_eq_true] at h'
    have hd : (0 : ℚ) < (dD a : ℚ) * (dD b : ℚ) :=
      mul_pos (by exact_mod_cast dD_pos a h'.1) (by exact_mod_cast dD_pos b h'.2)
    have hr : denQ env a < denQ env b := h
    refine ⟨?_, fun he => absurd (show false = true from he) Bool.false_ne_true, fun _ => ?_⟩
    · exact mul_nonneg (by linarith) hd.le
    · exact mul_pos (by linarith) hd
  | ge a b =>
    have h' : (pD a && pD b) = true := hp
    rw [Bool.and_eq_true] at h'
    have hd : (0 : ℚ) < (dD a : ℚ) * (dD b : ℚ) :=
      mul_pos (by exact_mod_cast dD_pos a h'.1) (by exact_mod_cast dD_pos b h'.2)
    have hr : denQ env a ≥ denQ env b := h
    refine ⟨?_, fun he => absurd (show false = true from he) Bool.false_ne_true,
      fun he => absurd (show false = true from he) Bool.false_ne_true⟩
    exact mul_nonneg (by linarith) hd.le
  | gt a b =>
    have h' : (pD a && pD b) = true := hp
    rw [Bool.and_eq_true] at h'
    have hd : (0 : ℚ) < (dD a : ℚ) * (dD b : ℚ) :=
      mul_pos (by exact_mod_cast dD_pos a h'.1) (by exact_mod_cast dD_pos b h'.2)
    have hr : denQ env a > denQ env b := h
    refine ⟨?_, fun he => absurd (show false = true from he) Bool.false_ne_true, fun _ => ?_⟩
    · exact mul_nonneg (by linarith) hd.le
    · exact mul_pos (by linarith) hd
  | eq a b =>
    have hr : denQ env a = denQ env b := h
    have hv : rowQ env (.eq a b) = 0 := by
      show (denQ env b - denQ env a) * ((dD a : ℚ) * (dD b : ℚ)) = 0
      rw [hr]; ring
    exact ⟨by rw [hv], fun _ => hv, fun he => absurd (show false = true from he) Bool.false_ne_true⟩

end Rows

noncomputable def combQ : List RQ → List Int → List Int
  | r :: rs, w :: ws => addL (combQ rs ws) (scaleL w (nfQ r))
  | _, _ => []

theorem combQ_nil_left (ws : List Int) : combQ [] ws = [] := by cases ws <;> rfl
theorem combQ_cons_nil (r : RQ) (rs : List RQ) : combQ (r :: rs) [] = [] := rfl

section Run
variable (envB : List Int)

theorem runQ_nil (ws : List Int) : runQ envB [] ws = (0, 0, true, false) := rfl
theorem runQ_cons_nil (r : RQ) (rs : List RQ) : runQ envB (r :: rs) [] = (0, 0, true, false) := rfl
theorem runQ_cons_cons (r : RQ) (rs : List RQ) (w : Int) (ws : List Int) :
    runQ envB (r :: rs) (w :: ws) =
      (Int.add (runQ envB rs ws).1 (Int.mul w (valR envB r)),
        Nat.add (runQ envB rs ws).2.1 (Nat.mul w.natAbs (rnQ r)),
        (pR r && (isEqQ r || decide (0 ≤ w))) && (runQ envB rs ws).2.2.1,
        (isStrict r && decide (0 < w)) || (runQ envB rs ws).2.2.2) := rfl

theorem runQ_fst : ∀ (rs : List RQ) (ws : List Int), (runQ envB rs ws).1 = dot (combQ rs ws) (1 :: envB)
  | [], ws => by rw [runQ_nil, combQ_nil_left]; simp [dot]
  | r :: rs, [] => by rw [runQ_cons_nil, combQ_cons_nil]; simp [dot]
  | r :: rs, w :: ws => by
    rw [runQ_cons_cons, combQ, dot_addL, dot_scaleL, ← runQ_fst rs ws, ← valR_eq]; rfl

theorem runQ_bnd : ∀ (rs : List RQ) (ws : List Int), bnd (runQ envB rs ws).2.1 (combQ rs ws)
  | [], ws => by rw [combQ_nil_left]; simp [bnd]
  | r :: rs, [] => by rw [combQ_cons_nil]; simp [bnd]
  | r :: rs, w :: ws => by
    rw [runQ_cons_cons, combQ]
    exact bnd_addL (runQ_bnd rs ws) (bnd_scaleL w (bnd_nfQ r))

end Run

theorem AllQ_cons (env : List ℚ) (r : RQ) (rs : List RQ) : AllQ env (r :: rs) = (rdenQ env r ∧ AllQ env rs) := rfl

theorem runQ_nonneg (env : List ℚ) (envB : List Int) : ∀ (rs : List RQ) (ws : List Int), AllQ env rs →
    (runQ envB rs ws).2.2.1 = true →
      0 ≤ dotQ (combQ rs ws) (1 :: env) ∧ ((runQ envB rs ws).2.2.2 = true → 0 < dotQ (combQ rs ws) (1 :: env))
  | [], ws, _, _ => by
    rw [combQ_nil_left, dotQ_nil_left, runQ_nil]
    exact ⟨le_refl _, fun h => absurd h Bool.false_ne_true⟩
  | r :: rs, [], _, _ => by
    rw [runQ_cons_nil, combQ_cons_nil, dotQ_nil_left]
    exact ⟨le_refl _, fun h => absurd h Bool.false_ne_true⟩
  | r :: rs, w :: ws, h, hok => by
    rw [AllQ_cons] at h
    rw [runQ_cons_cons] at hok ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok ⊢
    have ih := runQ_nonneg env envB rs ws h.2 hok.2
    have hp := hok.1.1
    have hv := rowQ_nonneg env r hp h.1
    rw [combQ, dotQ_addL, dotQ_scaleL, ← rowQ_eq env r hp]
    have hw : 0 ≤ (w : ℚ) * rowQ env r := by
      rcases hok.1.2 with he | hw
      · rw [hv.2.1 he, mul_zero]
      · exact mul_nonneg (by exact_mod_cast hw) hv.1
    refine ⟨by linarith [ih.1], fun hs => ?_⟩
    rcases hs with ⟨hst, hpos⟩ | hs'
    · have := mul_pos (show (0 : ℚ) < (w : ℚ) by exact_mod_cast hpos) (hv.2.2 hst)
      linarith [ih.1]
    · linarith [ih.2 hs']

theorem dotQ_zero_of_horner (B : Int) (M : Nat) (hB : 2 * (M : Int) < B) :
    ∀ (n : Nat) (g : List Int), bnd M g → dot g (geoL B n 1) = 0 →
      ∀ e : List ℚ, e.length = n → dotQ g e = 0
  | 0, g, _, _, e, he => by
    rw [List.length_eq_zero_iff] at he; subst he; exact dotQ_nil_right g
  | n + 1, [], _, _, e, _ => dotQ_nil_left e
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
      rw [dotQ_cons, ha, dotQ_zero_of_horner B M hB n g hb.2 hz e he]; simp

theorem finQ_eq (B V : Int) (m : Nat) (ok s : Bool) :
    finQ B (V, m, ok, s) = (ok && decide (V ≤ 0) && (decide (V < 0) || s) && decide (Int.neg V ≤ (m : Int)) &&
      decide (2 * (m : Int) < B)) := rfl

theorem checkQ_eq (envB : List Int) (B : Int) (rs : List RQ) (ws : List Int) :
    checkQ envB B rs ws = (isGeo B B envB && finQ B (runQ envB rs ws)) := rfl

theorem refuteQ (env : List ℚ) (envB : List Int) (B : Int) (rs : List RQ) (ws : List Int) (h : AllQ env rs)
    (hlen : env.length = envB.length) (hc : checkQ envB B rs ws = true) : False := by
  rw [checkQ_eq] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hgeo, hfin⟩ := hc
  have hV := runQ_fst envB rs ws
  have hM := runQ_bnd envB rs ws
  have hok := runQ_nonneg env envB rs ws h
  generalize hr : runQ envB rs ws = t at hfin hV hM hok
  obtain ⟨V, m, ok, s⟩ := t
  rw [finQ_eq] at hfin
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hfin
  obtain ⟨⟨⟨⟨hok', hle⟩, hstrict⟩, hVm⟩, hB⟩ := hfin
  have h0 := hok hok'
  simp only at hV hM h0
  have hVm' : -V ≤ (m : Int) := hVm
  have hgeo' := isGeo_eq B envB B hgeo
  generalize hf : combQ rs ws = f at hV hM h0
  cases f with
  | nil =>
    simp only [dot] at hV
    rw [dotQ_nil_left] at h0
    rcases hstrict with hlt | hs
    · omega
    · exact absurd (h0.2 hs) (lt_irrefl 0)
  | cons c g =>
    rw [bnd_cons] at hM
    have hV' : V = c + dot g envB := by rw [hV, dot, mul_one]
    have hmul := dot_geoL_mul B envB.length g B 1
    rw [mul_one] at hmul
    have hgB : dot g envB = B * dot g (geoL B envB.length 1) := by
      rw [← hmul]; exact congrArg (dot g) hgeo'
    rw [hgB] at hV'
    have hz := zero_of_small B (dot g (geoL B envB.length 1)) c m hB hM.1 (by rw [← hV']; omega)
    have hzero := dotQ_zero_of_horner B m hB envB.length g hM.2 hz env hlen
    rw [dotQ_cons, hzero, add_zero, mul_one] at h0
    rw [hz, mul_zero, add_zero] at hV'
    subst hV'
    rcases hstrict with hlt | hs
    · have : ((V : Int) : ℚ) < 0 := by exact_mod_cast hlt
      linarith [h0.1]
    · have h2 := h0.2 hs
      have : ((V : Int) : ℚ) ≤ 0 := by exact_mod_cast hle
      linarith

/-! ## Certificate chunks -/

/-- one leaf certificate: the rows and their weights -/
structure CQ where
  rs : List RQ
  ws : List Int

/-- the certificate refuting `1 ≤ 0`, returned past the end of a chunk -/
def dfltQ : CQ := ⟨[.le (.k 1) (.k 0)], [1]⟩

@[reducible] noncomputable def getCQ (cs : List CQ) (i : Nat) : CQ :=
  @List.rec CQ (fun _ => Nat → CQ) (fun _ => dfltQ)
    (fun c _ ih i => @Nat.casesOn (fun _ => CQ) i c (fun j => ih j)) cs i

/-- every certificate of the chunk passes `checkQ` at the point `[B, B², …, Bⁿ]`; the base `B` is chosen per
chunk, large enough for its coefficient bounds -/
noncomputable def okQ (n : Nat) (B : Int) (c : CQ) : Bool :=
  @CQ.casesOn (fun _ => Bool) c (fun rs ws => checkQ (geoList B n B) B rs ws)

noncomputable def allOkL (n : Nat) (B : Int) (cs : List CQ) : Bool :=
  @List.rec CQ (fun _ => Bool) true (fun c _ ih => okQ n B c && ih) cs

noncomputable def allOkQ (n : Nat) (B : Int) (cs : List CQ) : Bool :=
  decide (2 < B) && allOkL n B cs

theorem okQ_dflt (n : Nat) (B : Int) (hB : 2 < B) : okQ n B dfltQ = true := by
  show checkQ (geoList B n B) B [.le (.k 1) (.k 0)] [1] = true
  rw [checkQ_eq]
  have hg : ∀ (m : Nat) (p : Int), isGeo B p (geoList B m p) = true := by
    intro m
    induction m with
    | zero => intro p; rfl
    | succ m ih =>
      intro p
      show (decide (p = p) && isGeo B (Int.mul p B) (geoList B m (Int.mul p B))) = true
      rw [ih]; simp
  rw [hg]
  have hr : runQ (geoList B n B) [.le (.k 1) (.k 0)] [1] = (-1, 1, true, false) := by
    generalize geoList B n B = l
    rfl
  rw [hr, finQ_eq]
  have h4 : decide (2 * ((1 : Nat) : Int) < B) = true := decide_eq_true (by push_cast; omega)
  rw [h4]
  rfl

theorem okQ_getC (n : Nat) (B : Int) (hB : 2 < B) :
    ∀ (cs : List CQ) (i : Nat), allOkL n B cs = true → okQ n B (getCQ cs i) = true
  | [], _, _ => okQ_dflt n B hB
  | c :: cs, i, h => by
    have h' : (okQ n B c && allOkL n B cs) = true := h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero => exact h'.1
    | succ j => exact okQ_getC n B hB cs j h'.2

theorem refuteCQ (env : List ℚ) (n : Nat) (B : Int) (cs : List CQ) (h : allOkQ n B cs = true) (i : Nat)
    (hs : AllQ env (getCQ cs i).rs) (hlen : env.length = n) : False := by
  have h' : (decide (2 < B) && allOkL n B cs) = true := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  have hc := okQ_getC n B h'.1 cs i h'.2
  revert hs hc
  cases getCQ cs i with
  | mk rs ws =>
    intro hs hc
    exact refuteQ env (geoList B n B) B rs ws hs (by rw [geoList_length]; exact hlen) hc


theorem f1 {x0 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 1 B cs = true) (i : Nat)
    (hs : AllQ [x0] (getCQ cs i).rs) : False :=
  refuteCQ [x0] 1 B cs h i hs rfl

theorem f2 {x0 x1 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 2 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1] 2 B cs h i hs rfl

theorem f3 {x0 x1 x2 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 3 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2] 3 B cs h i hs rfl

theorem f4 {x0 x1 x2 x3 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 4 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3] 4 B cs h i hs rfl

theorem f5 {x0 x1 x2 x3 x4 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 5 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4] 5 B cs h i hs rfl

theorem f6 {x0 x1 x2 x3 x4 x5 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 6 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5] 6 B cs h i hs rfl

theorem f7 {x0 x1 x2 x3 x4 x5 x6 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 7 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6] 7 B cs h i hs rfl

theorem f8 {x0 x1 x2 x3 x4 x5 x6 x7 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 8 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7] 8 B cs h i hs rfl

theorem f9 {x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 9 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8] 9 B cs h i hs rfl

theorem f10 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 10 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] 10 B cs h i hs rfl

theorem f11 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 11 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10] 11 B cs h i hs rfl

theorem f12 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 12 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] 12 B cs h i hs rfl

theorem f13 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 13 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12] 13 B cs h i hs rfl

theorem f14 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 14 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13] 14 B cs h i hs rfl

theorem f15 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 15 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] 15 B cs h i hs rfl

theorem f16 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 16 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 16 B cs h i hs rfl

theorem f17 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 17 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16] 17 B cs h i hs rfl

theorem f18 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 18 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] 18 B cs h i hs rfl

theorem f19 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 19 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18] 19 B cs h i hs rfl

theorem f20 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 20 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19] 20 B cs h i hs rfl

theorem f21 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 21 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20] 21 B cs h i hs rfl

theorem f22 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 22 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21] 22 B cs h i hs rfl

theorem f23 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 23 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22] 23 B cs h i hs rfl

theorem f24 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 24 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23] 24 B cs h i hs rfl

theorem f25 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 25 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24] 25 B cs h i hs rfl

theorem f26 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 26 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25] 26 B cs h i hs rfl

theorem f27 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 27 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26] 27 B cs h i hs rfl

theorem f28 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 28 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27] 28 B cs h i hs rfl

theorem f29 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 29 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28] 29 B cs h i hs rfl

theorem f30 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 30 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29] 30 B cs h i hs rfl

theorem f31 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 31 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30] 31 B cs h i hs rfl

theorem f32 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 32 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31] 32 B cs h i hs rfl

theorem f33 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 33 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32] 33 B cs h i hs rfl

theorem f34 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 34 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33] 34 B cs h i hs rfl

theorem f35 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 35 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34] 35 B cs h i hs rfl

theorem f36 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 36 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35] 36 B cs h i hs rfl

theorem f37 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 37 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36] 37 B cs h i hs rfl

theorem f38 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 38 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37] 38 B cs h i hs rfl

theorem f39 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 39 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38] 39 B cs h i hs rfl

theorem f40 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 40 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39] 40 B cs h i hs rfl

theorem f41 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 41 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40] 41 B cs h i hs rfl

theorem f42 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 42 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41] 42 B cs h i hs rfl

theorem f43 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 43 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42] 43 B cs h i hs rfl

theorem f44 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 44 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43] 44 B cs h i hs rfl

theorem f45 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 45 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44] 45 B cs h i hs rfl

theorem f46 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 46 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45] 46 B cs h i hs rfl

theorem f47 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 47 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46] 47 B cs h i hs rfl

theorem f48 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 48 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47] 48 B cs h i hs rfl

theorem f49 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 49 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48] 49 B cs h i hs rfl

theorem f50 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 50 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49] 50 B cs h i hs rfl

theorem f51 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 51 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50] 51 B cs h i hs rfl

theorem f52 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 52 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51] 52 B cs h i hs rfl

theorem f53 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 53 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52] 53 B cs h i hs rfl

theorem f54 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 54 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53] 54 B cs h i hs rfl

theorem f55 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 55 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54] 55 B cs h i hs rfl

theorem f56 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 56 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55] 56 B cs h i hs rfl

theorem f57 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 57 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56] 57 B cs h i hs rfl

theorem f58 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 58 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57] 58 B cs h i hs rfl

theorem f59 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 59 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58] 59 B cs h i hs rfl

theorem f60 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 60 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59] 60 B cs h i hs rfl

theorem f61 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 61 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60] 61 B cs h i hs rfl

theorem f62 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 62 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61] 62 B cs h i hs rfl

theorem f63 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 63 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62] 63 B cs h i hs rfl

theorem f64 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 64 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63] 64 B cs h i hs rfl

theorem f65 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 65 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64] 65 B cs h i hs rfl

theorem f66 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 66 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65] 66 B cs h i hs rfl

theorem f67 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 67 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66] 67 B cs h i hs rfl

theorem f68 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 68 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67] 68 B cs h i hs rfl

theorem f69 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 69 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68] 69 B cs h i hs rfl

theorem f70 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 70 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69] 70 B cs h i hs rfl

theorem f71 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 71 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70] 71 B cs h i hs rfl

theorem f72 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 72 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71] 72 B cs h i hs rfl

theorem f73 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 73 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72] 73 B cs h i hs rfl

theorem f74 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 74 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73] 74 B cs h i hs rfl

theorem f75 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 75 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74] 75 B cs h i hs rfl

theorem f76 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 76 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75] 76 B cs h i hs rfl

theorem f77 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 77 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76] 77 B cs h i hs rfl

theorem f78 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 78 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77] 78 B cs h i hs rfl

theorem f79 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 79 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78] 79 B cs h i hs rfl

theorem f80 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 80 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79] 80 B cs h i hs rfl

theorem f81 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 81 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80] 81 B cs h i hs rfl

theorem f82 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 82 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81] 82 B cs h i hs rfl

theorem f83 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 83 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82] 83 B cs h i hs rfl

theorem f84 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 84 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83] 84 B cs h i hs rfl

theorem f85 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 85 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84] 85 B cs h i hs rfl

theorem f86 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 86 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85] 86 B cs h i hs rfl

theorem f87 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 87 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86] 87 B cs h i hs rfl

theorem f88 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 88 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87] 88 B cs h i hs rfl

theorem f89 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 89 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88] 89 B cs h i hs rfl

theorem f90 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 90 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89] 90 B cs h i hs rfl

theorem f91 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 91 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90] 91 B cs h i hs rfl

theorem f92 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 92 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91] 92 B cs h i hs rfl

theorem f93 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 93 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92] 93 B cs h i hs rfl

theorem f94 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 94 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93] 94 B cs h i hs rfl

theorem f95 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 95 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94] 95 B cs h i hs rfl

theorem f96 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 : ℚ} {B : Int} {cs : List CQ} (h : allOkQ 96 B cs = true) (i : Nat)
    (hs : AllQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95] (getCQ cs i).rs) : False :=
  refuteCQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95] 96 B cs h i hs rfl

end ProximityPrize.SubmissionBinaryLower.FQQ
