import ProximityPrize.SubmissionBinaryLower.EarlyMove69
import Mathlib.Data.Rat.Cast.Order
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube BetaKernel.Table

structure BareCore69 (x:ℕ→ℚ) (z:ℚ):Prop where
 row:DegreeRows x
 hz:z≤x 8
 short39:1000*x 1+1300*(2*x 4+x 5)≤319566000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤323375000+1145*x 6
 op1:uhL x z<293964
 op2:leadingObjective x z<302237
 op3:directObjective x z<299640

structure FitsBare69 (x:ℕ→ℚ) (z:ℚ):Prop where
 low:x 4+x 5≤20272
 high:x 6≤23813
 den:193329≤z
 area:x 4+x 5+x 6≤24100
 size:4*x 1+5*(x 4+x 5)≤1048577+z
 gap:x 1+(x 4+x 5)≤108829+z
 width:2*x 1+4*(x 4+x 5)<3*z+32500
 range:x 1+3*(x 4+x 5)≤348200
 spread:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4380000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤174500
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<6*x 6+max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))
 close67:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4194303+8*x 6 ∨
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)≤3145727+6*x 6

structure MoveBare69 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ):Prop where
 core:BareCore69 x z
 tail:Move48.tail51 x z ee
 roof:RoofRows48 x ix
 dn:0≤ db
 tn:0≤ dt
 un:0≤ du
 sn:0≤ sl
 si:sl ≤ ix
 ht:z+4*dt≤x 8
 ha:x 8+4*ix+sl≤ x 1
 hb:x 9+2*ix+sl+2≤ x 1
 hm:x 10+4*ix+sl+5≤2*x 1
 bn:0≤ back
 floor71:du+9*dt≤back
 geo79 : (x 10=x 11 ∧ 2*x 8+4*x 14≤x 10 ∨ x 10=2*x 8+4*x 14 ∧ x 11≤x 10 ∨ x 11=2*x 8+4*x 14 ∧ x 10≤x 11) ∧
   (x 8+x 9-2*x 15+4*((x 18-x 19)/2)=x 15-2*x 19+4*x 16 ∧ 2*(x 17-x 19)≤x 8+x 9-2*x 15+4*((x 18-x 19)/2) ∨ x 8+x 9-2*x 15+4*((x 18-x 19)/2)=2*(x 17-x 19) ∧ x 15-2*x 19+4*x 16≤x 8+x 9-2*x 15+4*((x 18-x 19)/2) ∨ x 15-2*x 19+4*x 16=2*(x 17-x 19) ∧ x 8+x 9-2*x 15+4*((x 18-x 19)/2)≤x 15-2*x 19+4*x 16)

theorem Fits60.uBPO {x:ℕ→ℚ} {z:ℚ} (h:Fits60 x z) (_h6:0≤x 6) : FitsBare69 x z :=
 ⟨h.low,h.high,h.den,h.area,h.size,h.gap,h.width,h.range,h.spread,
  h.volume.trans (by norm_num),h.variation,h.close67⟩

end ProximityPrize.SubmissionBinaryLower.ucl



/-! Pure-`Nat`, zero-`brecOn` reflective Farkas certificate engine over `ℚ`.
Clears small per-row denominators `D : ℕ` during encoding (`D * (a / q) = (D / q) * a`),
then evaluates all linear forms over `ℚ` in pure `Nat` (`NCode`) at `x_i = 2^(sh * (i + 1))`.
Supports batch-checking multiple goals against a shared pre-encoded 128-slot `RArr NCode` pool
in a single `rfl` / `decide +kernel` check. -/
namespace ProximityPrize.SubmissionBinaryLower.QCert

inductive RArr (α : Type) where
  | leaf (v : α)
  | node (l r : RArr α)

structure NCode where
  p : Nat
  n : Nat
  r : Nat

/-- Linear rational expression over `env : List ℚ`. -/
inductive QE where
  | v (i : Nat)
  | k (c : Int)
  | a (x y : QE)
  | s (x y : QE)
  | m (c : Int) (x : QE)
  | mr (x : QE) (c : Int)
  | d (x : QE) (q : Nat)
  | n (x : QE)

/-- Linear rational relation over `env : List ℚ`. -/
inductive QR where
  | le (x y : QE)
  | lt (x y : QE)
  | eq (x y : QE)

/-- 4-ary unboxed weighted-row list for Farkas leaves (nonnegative integer weights). -/
inductive LRow where
  | z
  | a (i w : Nat) (tl : LRow)
  | b (i0 w0 i1 w1 i2 w2 i3 w3 : Nat) (tl : LRow)

/-- A goal to prove from the shared pool:
    - `le x y D wGoal row` proves `qden env x ≤ qden env y` using weight `wGoal > 0` on `D * (x - y) > 0` + `row`
    - `lt x y D wGoal row` proves `qden env x < qden env y` using weight `wGoal > 0` on `D * (x - y) ≥ 0` + `row` (strictly negative constant!)
    - `fls row` proves `False` from `row` alone (strictly negative constant!). -/
inductive QGoal where
  | le (x y : QE) (D wGoal : Nat) (row : LRow)
  | lt (x y : QE) (D wGoal : Nat) (row : LRow)
  | fls (row : LRow)

/-! ## Semantics (proof-side denotation over `ℚ`) -/

noncomputable def getQ (l : List ℚ) : Nat → ℚ :=
  @List.rec ℚ (fun _ => Nat → ℚ) (fun _ => 0)
    (fun x _ ih i => @Nat.casesOn (fun _ => ℚ) i x (fun j => ih j)) l

noncomputable def qden (env : List ℚ) (e : QE) : ℚ :=
  @QE.rec (fun _ => ℚ)
    (fun i => getQ env i)
    (fun c => (c : ℚ))
    (fun _ _ x y => x + y)
    (fun _ _ x y => x - y)
    (fun c _ x => (c : ℚ) * x)
    (fun _ c x => x * (c : ℚ))
    (fun _ q x => x / (q : ℚ))
    (fun _ x => -x) e

noncomputable def qrProp (env : List ℚ) (r : QR) : Prop :=
  @QR.casesOn (fun _ => Prop) r
    (fun x y => qden env x ≤ qden env y)
    (fun x y => qden env x < qden env y)
    (fun x y => qden env x = qden env y)

/-- Note: an `eq x y` row in `base` registers TWO slots: `y - x ≥ 0` and `x - y ≥ 0`!
    We keep the base list as `List (QR × Nat)` where each entry `(r, D)` has a positive denominator `D`. -/
@[reducible] noncomputable def AllQR (env : List ℚ) (rs : List (QR × Nat)) : Prop :=
  @List.rec (QR × Nat) (fun _ => Prop) True (fun p _ ih => qrProp env p.1 ∧ ih) rs

noncomputable def goalProp (env : List ℚ) (g : QGoal) : Prop :=
  @QGoal.casesOn (fun _ => Prop) g
    (fun x y _ _ _ => qden env x ≤ qden env y)
    (fun x y _ _ _ => qden env x < qden env y)
    (fun _ => False)

@[reducible] noncomputable def AllGoals (env : List ℚ) (gs : List QGoal) : Prop :=
  @List.rec QGoal (fun _ => Prop) True (fun g _ ih => goalProp env g ∧ ih) gs

/-! ## Zero-`brecOn` Pure-`Nat` Kernel Evaluator -/

def zNC : NCode := ⟨0, 0, 0⟩

@[inline] def addNC (a b : NCode) : NCode :=
  @NCode.casesOn (fun _ => NCode) a fun p1 n1 r1 =>
  @NCode.casesOn (fun _ => NCode) b fun p2 n2 r2 =>
    ⟨Nat.add p1 p2, Nat.add n1 n2, Nat.add r1 r2⟩

@[inline] def subNC (a b : NCode) : NCode :=
  @NCode.casesOn (fun _ => NCode) a fun p1 n1 r1 =>
  @NCode.casesOn (fun _ => NCode) b fun p2 n2 r2 =>
    ⟨Nat.add p1 n2, Nat.add n1 p2, Nat.add r1 r2⟩

@[inline] def negNC (a : NCode) : NCode :=
  @NCode.casesOn (fun _ => NCode) a fun p1 n1 r1 => ⟨n1, p1, r1⟩

@[inline] def scaleIntNC (c : Int) (a : NCode) : NCode :=
  @NCode.casesOn (fun _ => NCode) a fun p1 n1 r1 =>
  @Int.casesOn (fun _ => NCode) c
    (fun m => ⟨Nat.mul m p1, Nat.mul m n1, Nat.mul m r1⟩)
    (fun m => let k := Nat.add m 1; ⟨Nat.mul k n1, Nat.mul k p1, Nat.mul k r1⟩)

@[inline] def scaleNatNC (w : Nat) (a : NCode) : NCode :=
  @NCode.casesOn (fun _ => NCode) a fun p1 n1 r1 =>
    ⟨Nat.mul w p1, Nat.mul w n1, Nat.mul w r1⟩

/-- Evaluates `D * e` in pure `Nat` (`NCode`) plus a `Bool` certifying that every `.d _ q` had `q > 0` and `q ∣ D`. -/
noncomputable def encQE (sh n : Nat) (e : QE) : Nat → NCode × Bool :=
  @QE.rec (fun _ => Nat → NCode × Bool)
    (fun i D => @Bool.casesOn (fun _ => NCode × Bool) (Nat.blt i n) (zNC, true)
      (⟨Nat.mul D (Nat.shiftLeft 1 (Nat.mul sh (Nat.add i 1))), 0, D⟩, true))
    (fun c D =>
      @Int.casesOn (fun _ => NCode × Bool) c
        (fun m => let v := Nat.mul m D; (⟨v, 0, v⟩, true))
        (fun m => let v := Nat.mul (Nat.add m 1) D; (⟨0, v, v⟩, true)))
    (fun _ _ ihx ihy D =>
      @Prod.casesOn NCode Bool (fun _ => NCode × Bool) (ihx D) fun cx ox =>
      @Prod.casesOn NCode Bool (fun _ => NCode × Bool) (ihy D) fun cy oy =>
        (addNC cx cy, ox && oy))
    (fun _ _ ihx ihy D =>
      @Prod.casesOn NCode Bool (fun _ => NCode × Bool) (ihx D) fun cx ox =>
      @Prod.casesOn NCode Bool (fun _ => NCode × Bool) (ihy D) fun cy oy =>
        (subNC cx cy, ox && oy))
    (fun c _ ihx D =>
      @Prod.casesOn NCode Bool (fun _ => NCode × Bool) (ihx D) fun cx ox =>
        (scaleIntNC c cx, ox))
    (fun _ c ihx D =>
      @Prod.casesOn NCode Bool (fun _ => NCode × Bool) (ihx D) fun cx ox =>
        (scaleIntNC c cx, ox))
    (fun _ q ihx D =>
      @Bool.casesOn (fun _ => NCode × Bool) (Nat.blt 0 q && Nat.beq (Nat.mod D q) 0)
        (zNC, false)
        (ihx (Nat.div D q)))
    (fun _ ihx D =>
      @Prod.casesOn NCode Bool (fun _ => NCode × Bool) (ihx D) fun cx ox =>
        (negNC cx, ox))
    e

noncomputable def rGet {α : Type} (t : RArr α) (i : Nat) : α :=
  @RArr.rec α (fun _ => Nat → α)
    (fun v _ => v)
    (fun _ _ ihl ihr idx =>
      @Bool.casesOn (fun _ => α) (Nat.beq (Nat.land idx 1) 0)
        (ihr (Nat.shiftRight idx 1))
        (ihl (Nat.shiftRight idx 1))) t i

noncomputable def rSet {α : Type} (t : RArr α) (i : Nat) (val : α) : RArr α :=
  @RArr.rec α (fun _ => Nat → RArr α)
    (fun _ _ => .leaf val)
    (fun l r ihl ihr idx =>
      @Bool.casesOn (fun _ => RArr α) (Nat.beq (Nat.land idx 1) 0)
        (.node l (ihr (Nat.shiftRight idx 1)))
        (.node (ihl (Nat.shiftRight idx 1)) r)) t i

noncomputable def mkR {α : Type} (d : Nat) (v : α) : RArr α :=
  @Nat.rec (fun _ => RArr α) (.leaf v) (fun _ ih => .node ih ih) d

/-- Builds the 128-slot `RArr NCode` from `base : List (QR × Nat)`.
    Each `le`/`lt` takes 1 slot (`y - x ≥ 0`); each `eq` takes 2 slots (`y - x ≥ 0`, `x - y ≥ 0`).
    Returns `(arr, allDivsOk)`. -/
noncomputable def buildPool (sh n : Nat) (rs : List (QR × Nat)) :
    RArr NCode → Nat → Bool → RArr NCode × Bool :=
  @List.rec (QR × Nat) (fun _ => RArr NCode → Nat → Bool → RArr NCode × Bool)
    (fun arr _ ok => (arr, ok))
    (fun p _ ih arr idx ok =>
      @Prod.casesOn QR Nat (fun _ => RArr NCode × Bool) p fun r D =>
      let dOk := Nat.blt 0 D
      @QR.casesOn (fun _ => RArr NCode × Bool) r
        (fun x y =>
          @Prod.casesOn NCode Bool (fun _ => RArr NCode × Bool) (encQE sh n x D) fun cx ox =>
          @Prod.casesOn NCode Bool (fun _ => RArr NCode × Bool) (encQE sh n y D) fun cy oy =>
            ih (rSet arr idx (subNC cy cx)) (Nat.add idx 1) (ok && dOk && ox && oy))
        (fun x y =>
          @Prod.casesOn NCode Bool (fun _ => RArr NCode × Bool) (encQE sh n x D) fun cx ox =>
          @Prod.casesOn NCode Bool (fun _ => RArr NCode × Bool) (encQE sh n y D) fun cy oy =>
            ih (rSet arr idx (subNC cy cx)) (Nat.add idx 1) (ok && dOk && ox && oy))
        (fun x y =>
          @Prod.casesOn NCode Bool (fun _ => RArr NCode × Bool) (encQE sh n x D) fun cx ox =>
          @Prod.casesOn NCode Bool (fun _ => RArr NCode × Bool) (encQE sh n y D) fun cy oy =>
            let arr1 := rSet arr idx (subNC cy cx)
            let arr2 := rSet arr1 (Nat.add idx 1) (subNC cx cy)
            ih arr2 (Nat.add idx 2) (ok && dOk && ox && oy)))
    rs

noncomputable def evalLRow (arr : RArr NCode) (row : LRow) : NCode :=
  @LRow.rec (fun _ => NCode)
    zNC
    (fun i w _ ih => addNC (scaleNatNC w (rGet arr i)) ih)
    (fun i0 w0 i1 w1 i2 w2 i3 w3 _ ih =>
      addNC (addNC (addNC (scaleNatNC w0 (rGet arr i0)) (scaleNatNC w1 (rGet arr i1)))
                   (addNC (scaleNatNC w2 (rGet arr i2)) (scaleNatNC w3 (rGet arr i3)))) ih)
    row

/-- Checks `c ≤ 0` (non-strict constant, used when we have a strict `>` term from `¬(x ≤ y)`) and no-carry. -/
@[inline] def okNC_le0 (B : Nat) (c : NCode) : Bool :=
  @NCode.casesOn (fun _ => Bool) c fun p n r =>
    Nat.ble p n && Nat.ble (Nat.sub n p) r && Nat.blt (Nat.mul 2 r) B

/-- Checks `c < 0` (strictly negative constant, used when all terms are `≥ 0`) and no-carry. -/
@[inline] def okNC_lt0 (B : Nat) (c : NCode) : Bool :=
  @NCode.casesOn (fun _ => Bool) c fun p n r =>
    Nat.blt p n && Nat.ble (Nat.sub n p) r && Nat.blt (Nat.mul 2 r) B

noncomputable def checkGoal (sh n B : Nat) (arr : RArr NCode) (g : QGoal) : Bool :=
  @QGoal.casesOn (fun _ => Bool) g
    (fun x y D wGoal row =>
      Nat.blt 0 D && Nat.blt 0 wGoal &&
      @Prod.casesOn NCode Bool (fun _ => Bool) (encQE sh n x D) fun cx ox =>
      @Prod.casesOn NCode Bool (fun _ => Bool) (encQE sh n y D) fun cy oy =>
        ox && oy && okNC_le0 B (addNC (scaleNatNC wGoal (subNC cx cy)) (evalLRow arr row)))
    (fun x y D wGoal row =>
      Nat.blt 0 D && Nat.blt 0 wGoal &&
      @Prod.casesOn NCode Bool (fun _ => Bool) (encQE sh n x D) fun cx ox =>
      @Prod.casesOn NCode Bool (fun _ => Bool) (encQE sh n y D) fun cy oy =>
        ox && oy && okNC_lt0 B (addNC (scaleNatNC wGoal (subNC cx cy)) (evalLRow arr row)))
    (fun row => okNC_lt0 B (evalLRow arr row))

noncomputable def checkBatch (sh n : Nat) (base : List (QR × Nat)) (goals : List QGoal) : Bool :=
  let B := Nat.shiftLeft 1 sh
  @Prod.casesOn (RArr NCode) Bool (fun _ => Bool) (buildPool sh n base (mkR 7 zNC) 0 true)
    fun arr ok =>
      ok && @List.rec QGoal (fun _ => Bool) true (fun g _ ih => checkGoal sh n B arr g && ih) goals

/-! ## Soundness Proofs -/
section Sound

private theorem nadd (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nmul (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nsub (a b : Nat) : Nat.sub a b = a - b := rfl

private theorem shiftLeft_one_eq (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := by
  change 1 <<< k = 2 ^ k; rw [Nat.shiftLeft_eq, one_mul]

private def dotZ : List Int → List Int → Int
  | x :: xs, e :: es => x * e + dotZ xs es
  | _, _ => 0

private def dotQ : List Int → List ℚ → ℚ
  | x :: xs, e :: es => (x : ℚ) * e + dotQ xs es
  | _, _ => 0

private def addL : List Int → List Int → List Int
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: addL xs ys

private def scaleL (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => c * x :: scaleL c xs

private def unitL : Nat → List Int
  | 0 => [1]
  | k + 1 => 0 :: unitL k

private def geoL (B : Int) : Nat → Int → List Int
  | 0, _ => []
  | k + 1, p => p :: geoL B k (p * B)

private def bndL (M : Nat) (xs : List Int) : Prop := ∀ x ∈ xs, x.natAbs ≤ M

private theorem dotZ_addL : ∀ (xs ys env : List Int), dotZ (addL xs ys) env = dotZ xs env + dotZ ys env
  | [], ys, env => by simp [addL, dotZ]
  | x :: xs, [], env => by cases env <;> simp [addL, dotZ]
  | x :: xs, y :: ys, [] => by simp [addL, dotZ]
  | x :: xs, y :: ys, e :: es => by simp only [addL, dotZ, dotZ_addL xs ys es]; ring

private theorem dotZ_scaleL (c : Int) : ∀ (xs env : List Int), dotZ (scaleL c xs) env = c * dotZ xs env
  | [], env => by simp [scaleL, dotZ]
  | x :: xs, [] => by simp [scaleL, dotZ]
  | x :: xs, e :: es => by simp only [scaleL, dotZ, dotZ_scaleL c xs es]; ring

private theorem dotQ_addL : ∀ (xs ys : List Int) (env : List ℚ), dotQ (addL xs ys) env = dotQ xs env + dotQ ys env
  | [], ys, env => by simp [addL, dotQ]
  | x :: xs, [], env => by cases env <;> simp [addL, dotQ]
  | x :: xs, y :: ys, [] => by simp [addL, dotQ]
  | x :: xs, y :: ys, e :: es => by simp only [addL, dotQ, dotQ_addL xs ys es]; push_cast; ring

private theorem dotQ_scaleL (c : Int) : ∀ (xs : List Int) (env : List ℚ), dotQ (scaleL c xs) env = (c : ℚ) * dotQ xs env
  | [], env => by simp [scaleL, dotQ]
  | x :: xs, [] => by simp [scaleL, dotQ]
  | x :: xs, e :: es => by simp only [scaleL, dotQ, dotQ_scaleL c xs es]; push_cast; ring

private theorem getQ_eq_dotQ_unitL : ∀ (i : Nat) (env : List ℚ), dotQ (unitL i) env = getQ env i
  | 0, [] => rfl
  | 0, e :: es => by simp [unitL, dotQ, getQ]
  | k + 1, [] => by simp [unitL, dotQ, getQ]
  | k + 1, e :: es => by
    change ((0 : Int) : ℚ) * e + dotQ (unitL k) es = getQ es k
    simp [getQ_eq_dotQ_unitL k es]

private theorem getQ_ge_len : ∀ (env : List ℚ) (i : Nat), env.length ≤ i → getQ env i = 0
  | [], _, _ => rfl
  | _ :: es, 0, h => by simp at h
  | _ :: es, i + 1, h => by
    change getQ es i = 0
    exact getQ_ge_len es i (by simp at h; omega)

private theorem bndL_nil (M : Nat) : bndL M [] := by simp [bndL]
private theorem bndL_cons {M : Nat} {x : Int} {xs : List Int} :
    bndL M (x :: xs) ↔ x.natAbs ≤ M ∧ bndL M xs := by simp [bndL]
private theorem bndL_mono {M N : Nat} {xs : List Int} (h : M ≤ N) (hx : bndL M xs) : bndL N xs :=
  fun x hx' => le_trans (hx x hx') h

private theorem bndL_addL {M N : Nat} : ∀ {xs ys : List Int}, bndL M xs → bndL N ys → bndL (M + N) (addL xs ys)
  | [], ys, _, hy => bndL_mono (by omega) hy
  | x :: xs, [], hx, _ => bndL_mono (by omega) hx
  | x :: xs, y :: ys, hx, hy => by
    rw [bndL_cons] at hx hy
    rw [addL, bndL_cons]
    exact ⟨le_trans (Int.natAbs_add_le x y) (Nat.add_le_add hx.1 hy.1), bndL_addL hx.2 hy.2⟩

private theorem bndL_scaleL {M : Nat} (c : Int) : ∀ {xs : List Int}, bndL M xs → bndL (c.natAbs * M) (scaleL c xs)
  | [], _ => bndL_nil _
  | x :: xs, hx => by
    rw [bndL_cons] at hx
    rw [scaleL, bndL_cons, Int.natAbs_mul]
    exact ⟨Nat.mul_le_mul_left _ hx.1, bndL_scaleL c hx.2⟩

private theorem bndL_unitL : ∀ i : Nat, bndL 1 (unitL i)
  | 0 => by simp [bndL, unitL]
  | k + 1 => by rw [unitL, bndL_cons]; exact ⟨by simp, bndL_unitL k⟩

private theorem dotZ_geoL_mul (B : Int) : ∀ (k : Nat) (g : List Int) (p q : Int),
    dotZ g (geoL B k (p * q)) = p * dotZ g (geoL B k q)
  | 0, g, p, q => by cases g <;> simp [geoL, dotZ]
  | k + 1, [], p, q => by simp [geoL, dotZ]
  | k + 1, x :: g, p, q => by
    rw [geoL, geoL, dotZ, dotZ, mul_assoc, dotZ_geoL_mul B k g p (q * B)]; ring

private theorem zero_of_small (B h a : Int) (M : Nat) (hB : 2 * (M : Int) < B) (ha : a.natAbs ≤ M)
    (hs : (a + B * h).natAbs ≤ M) : h = 0 := by
  rcases lt_trichotomy h 0 with hl | he | hg
  · have : B * h ≤ -B := by nlinarith
    omega
  · exact he
  · have : B ≤ B * h := by nlinarith
    omega

private theorem dotQ_zero_of_horner (B : Int) (M : Nat) (hB : 2 * (M : Int) < B) :
    ∀ (k : Nat) (g : List Int), bndL M g → dotZ g (geoL B k 1) = 0 →
      ∀ e : List ℚ, e.length = k → dotQ g e = 0
  | 0, g, _, _, e, he => by rw [List.length_eq_zero_iff] at he; subst he; cases g <;> rfl
  | k + 1, [], _, _, e, _ => by cases e <;> rfl
  | k + 1, a :: g, hb, h0, e, he => by
    rw [bndL_cons] at hb
    rw [geoL, dotZ, mul_one, show (1 : Int) * B = B * 1 by ring, dotZ_geoL_mul] at h0
    have hz := zero_of_small B (dotZ g (geoL B k 1)) a M hB hb.1 (by rw [h0]; simp)
    rw [hz] at h0
    have ha : a = 0 := by simpa using h0
    cases e with
    | nil => simp at he
    | cons x e =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at he
      rw [dotQ, ha, dotQ_zero_of_horner B M hB k g hb.2 hz e he]; simp

private theorem dotZ_unitL_geoL (B : Int) :
    ∀ (n i : Nat) (p : Int), dotZ (unitL i) (geoL B n p) = if i < n then p * B ^ i else 0
  | 0, i, p => by cases i <;> simp [geoL, unitL, dotZ]
  | n + 1, 0, p => by simp [geoL, unitL, dotZ]
  | n + 1, i + 1, p => by
    rw [geoL, unitL, dotZ, zero_mul, zero_add, dotZ_unitL_geoL B n i (p * B)]
    by_cases h : i < n
    · have h' : i + 1 < n + 1 := by omega
      rw [if_pos h, if_pos h', pow_succ']; ring
    · have h' : ¬(i + 1 < n + 1) := by omega
      rw [if_neg h, if_neg h']

/-- Represents a rational value `v : ℚ` encoded as an integer linear form `f` at `(1 :: env)` matching `c : NCode`. -/
private def ReprNC (sh n : Nat) (env : List ℚ) (c : NCode) (val : ℚ) : Prop :=
  ∃ f : List Int, bndL c.r f ∧
    dotZ f (1 :: geoL ((2 ^ sh : Nat) : Int) n ((2 ^ sh : Nat) : Int)) = (c.p : Int) - (c.n : Int) ∧
    dotQ f (1 :: env) = val

private def NonnegNC (sh n : Nat) (env : List ℚ) (c : NCode) : Prop :=
  ∃ v : ℚ, 0 ≤ v ∧ ReprNC sh n env c v

private theorem reprNC_add {sh n : Nat} {env : List ℚ} {a b : NCode} {va vb : ℚ}
    (ha : ReprNC sh n env a va) (hb : ReprNC sh n env b vb) : ReprNC sh n env (addNC a b) (va + vb) := by
  obtain ⟨fa, hra, hga, hqa⟩ := ha
  obtain ⟨fb, hrb, hgb, hqb⟩ := hb
  cases a; cases b
  refine ⟨addL fa fb, bndL_addL hra hrb, ?_, ?_⟩
  · simp only [addNC, nadd]; rw [dotZ_addL, hga, hgb]; push_cast; ring
  · rw [dotQ_addL, hqa, hqb]

private theorem reprNC_sub {sh n : Nat} {env : List ℚ} {a b : NCode} {va vb : ℚ}
    (ha : ReprNC sh n env a va) (hb : ReprNC sh n env b vb) : ReprNC sh n env (subNC a b) (va - vb) := by
  obtain ⟨fa, hra, hga, hqa⟩ := ha
  obtain ⟨fb, hrb, hgb, hqb⟩ := hb
  cases a; cases b
  refine ⟨addL fa (scaleL (-1) fb), by simpa [subNC, nadd] using bndL_addL hra (bndL_scaleL (-1) hrb), ?_, ?_⟩
  · simp only [subNC, nadd]; rw [dotZ_addL, dotZ_scaleL, hga, hgb]; push_cast; ring
  · rw [dotQ_addL, dotQ_scaleL, hqa, hqb]; push_cast; ring

private theorem reprNC_neg {sh n : Nat} {env : List ℚ} {a : NCode} {va : ℚ}
    (ha : ReprNC sh n env a va) : ReprNC sh n env (negNC a) (-va) := by
  obtain ⟨fa, hra, hga, hqa⟩ := ha
  cases a
  refine ⟨scaleL (-1) fa, by simpa [negNC] using bndL_scaleL (-1) hra, ?_, ?_⟩
  · simp only [negNC]; rw [dotZ_scaleL, hga]; ring
  · rw [dotQ_scaleL, hqa]; push_cast; ring

private theorem reprNC_scaleInt {sh n : Nat} {env : List ℚ} (c : Int) {a : NCode} {va : ℚ}
    (ha : ReprNC sh n env a va) : ReprNC sh n env (scaleIntNC c a) ((c : ℚ) * va) := by
  obtain ⟨fa, hra, hga, hqa⟩ := ha
  cases a with | mk p1 n1 r1 =>
  cases c with
  | ofNat k =>
    refine ⟨scaleL (k : Int) fa, by simpa [scaleIntNC, nmul] using bndL_scaleL (k : Int) hra, ?_, ?_⟩
    · simp only [scaleIntNC, nmul, Int.ofNat_eq_natCast]; rw [dotZ_scaleL, hga]; push_cast; ring
    · rw [dotQ_scaleL, hqa]; rfl
  | negSucc k =>
    refine ⟨scaleL (Int.negSucc k) fa, by simpa [scaleIntNC, nmul, nadd] using bndL_scaleL (Int.negSucc k) hra, ?_, ?_⟩
    · simp only [scaleIntNC, nmul, nadd, Int.negSucc_eq]; rw [dotZ_scaleL, hga]; push_cast; ring
    · rw [dotQ_scaleL, hqa]

private theorem reprNC_scaleNat {sh n : Nat} {env : List ℚ} (w : Nat) {a : NCode} {va : ℚ}
    (ha : ReprNC sh n env a va) : ReprNC sh n env (scaleNatNC w a) ((w : ℚ) * va) := by
  obtain ⟨fa, hra, hga, hqa⟩ := ha
  cases a
  refine ⟨scaleL (w : Int) fa, by simpa [scaleNatNC, nmul] using bndL_scaleL (w : Int) hra, ?_, ?_⟩
  · simp only [scaleNatNC, nmul]; rw [dotZ_scaleL, hga]; push_cast; ring
  · rw [dotQ_scaleL, hqa]; push_cast; rfl

private theorem nonnegNC_zNC (sh n : Nat) (env : List ℚ) : NonnegNC sh n env zNC :=
  ⟨0, le_refl 0, [], bndL_nil 0, by simp [dotZ, zNC], by simp [dotQ]⟩

private theorem nonnegNC_add {sh n : Nat} {env : List ℚ} {a b : NCode}
    (ha : NonnegNC sh n env a) (hb : NonnegNC sh n env b) : NonnegNC sh n env (addNC a b) := by
  obtain ⟨va, hva, hra⟩ := ha; obtain ⟨vb, hvb, hrb⟩ := hb
  exact ⟨va + vb, add_nonneg hva hvb, reprNC_add hra hrb⟩

private theorem nonnegNC_scaleNat {sh n : Nat} {env : List ℚ} (w : Nat) {a : NCode}
    (ha : NonnegNC sh n env a) : NonnegNC sh n env (scaleNatNC w a) := by
  obtain ⟨va, hva, hra⟩ := ha
  exact ⟨(w : ℚ) * va, mul_nonneg (Nat.cast_nonneg w) hva, reprNC_scaleNat w hra⟩

private theorem encQE_v (sh n i D : Nat) :
    encQE sh n (.v i) D = @Bool.casesOn (fun _ => NCode × Bool) (Nat.blt i n) (zNC, true)
      (⟨Nat.mul D (Nat.shiftLeft 1 (Nat.mul sh (Nat.add i 1))), 0, D⟩, true) := rfl
private theorem encQE_k (sh n : Nat) (c : Int) (D : Nat) :
    encQE sh n (.k c) D = @Int.casesOn (fun _ => NCode × Bool) c
      (fun m => let v := Nat.mul m D; (⟨v, 0, v⟩, true))
      (fun m => let v := Nat.mul (Nat.add m 1) D; (⟨0, v, v⟩, true)) := rfl
private theorem encQE_a (sh n : Nat) (x y : QE) (D : Nat) :
    encQE sh n (.a x y) D =
      @Prod.casesOn NCode Bool (fun _ => NCode × Bool) (encQE sh n x D) (fun cx ox =>
      @Prod.casesOn NCode Bool (fun _ => NCode × Bool) (encQE sh n y D) (fun cy oy =>
        (addNC cx cy, ox && oy))) := rfl
private theorem encQE_s (sh n : Nat) (x y : QE) (D : Nat) :
    encQE sh n (.s x y) D =
      @Prod.casesOn NCode Bool (fun _ => NCode × Bool) (encQE sh n x D) (fun cx ox =>
      @Prod.casesOn NCode Bool (fun _ => NCode × Bool) (encQE sh n y D) (fun cy oy =>
        (subNC cx cy, ox && oy))) := rfl
private theorem encQE_m (sh n : Nat) (c : Int) (x : QE) (D : Nat) :
    encQE sh n (.m c x) D =
      @Prod.casesOn NCode Bool (fun _ => NCode × Bool) (encQE sh n x D) (fun cx ox =>
        (scaleIntNC c cx, ox)) := rfl
private theorem encQE_mr (sh n : Nat) (x : QE) (c : Int) (D : Nat) :
    encQE sh n (.mr x c) D =
      @Prod.casesOn NCode Bool (fun _ => NCode × Bool) (encQE sh n x D) (fun cx ox =>
        (scaleIntNC c cx, ox)) := rfl
private theorem encQE_d (sh n : Nat) (x : QE) (q D : Nat) :
    encQE sh n (.d x q) D =
      @Bool.casesOn (fun _ => NCode × Bool) (Nat.blt 0 q && Nat.beq (Nat.mod D q) 0)
        (zNC, false) (encQE sh n x (Nat.div D q)) := rfl
private theorem encQE_n (sh n : Nat) (x : QE) (D : Nat) :
    encQE sh n (.n x) D =
      @Prod.casesOn NCode Bool (fun _ => NCode × Bool) (encQE sh n x D) (fun cx ox =>
        (negNC cx, ox)) := rfl

private theorem encQE_sound {sh n : Nat} {env : List ℚ} (hlen : env.length = n) :
    ∀ (e : QE) (D : Nat), (encQE sh n e D).2 = true →
      ReprNC sh n env (encQE sh n e D).1 ((D : ℚ) * qden env e) := by
  intro e
  induction e with
  | v i =>
    intro D _
    rw [encQE_v]
    by_cases h : i < n
    · have hb : Nat.blt i n = true := Nat.blt_eq.mpr h
      rw [hb]
      refine ⟨scaleL (D : Int) (unitL (i + 1)), by simpa using bndL_scaleL (D : Int) (bndL_unitL (i + 1)), ?_, ?_⟩
      · rw [dotZ_scaleL]
        change (D : Int) * (0 * 1 + dotZ (unitL i) (geoL ((2 ^ sh : Nat) : Int) n ((2 ^ sh : Nat) : Int))) = _
        rw [zero_mul, zero_add, dotZ_unitL_geoL, if_pos h]
        simp only [nmul, shiftLeft_one_eq, nadd, Nat.cast_zero, sub_zero, Nat.mul_succ, Nat.pow_add, Nat.pow_mul]
        push_cast; ring
      · rw [dotQ_scaleL]
        change ((D : Int) : ℚ) * (((0 : Int) : ℚ) * 1 + dotQ (unitL i) env) = (D : ℚ) * getQ env i
        simp [getQ_eq_dotQ_unitL]
    · have hb : Nat.blt i n = false := Bool.eq_false_iff.mpr (fun ht => h (Nat.blt_eq.mp ht))
      rw [hb]
      refine ⟨[], bndL_nil 0, by simp [dotZ, zNC], ?_⟩
      change 0 = (D : ℚ) * getQ env i
      rw [getQ_ge_len env i (by omega), mul_zero]
  | k c =>
    intro D _
    rw [encQE_k]
    cases c with
    | ofNat m =>
      refine ⟨[((m * D : Nat) : Int)], by rw [bndL_cons]; exact ⟨by rw [Int.natAbs_natCast]; exact le_refl _, bndL_nil _⟩, ?_, ?_⟩
      · simp [dotZ, nmul]
      · simp only [dotQ, qden, Int.ofNat_eq_natCast]; push_cast; ring
    | negSucc m =>
      refine ⟨[-(((m + 1) * D : Nat) : Int)], by rw [bndL_cons]; exact ⟨by rw [Int.natAbs_neg, Int.natAbs_natCast]; exact le_refl _, bndL_nil _⟩, ?_, ?_⟩
      · simp only [dotZ, nmul, nadd]; push_cast; ring
      · simp only [dotQ, qden, Int.negSucc_eq]; push_cast; ring
  | a x y ihx ihy =>
    intro D hok
    rw [encQE_a] at hok ⊢
    generalize hx : encQE sh n x D = px at hok ⊢
    generalize hy : encQE sh n y D = py at hok ⊢
    cases px with | mk cx ox =>
    cases py with | mk cy oy =>
    simp only [Bool.and_eq_true] at hok
    have hrx := ihx D (by rw [hx]; exact hok.1); rw [hx] at hrx
    have hry := ihy D (by rw [hy]; exact hok.2); rw [hy] at hry
    have h := reprNC_add hrx hry
    change ReprNC sh n env (addNC cx cy) ((D : ℚ) * (qden env x + qden env y))
    rwa [mul_add]
  | s x y ihx ihy =>
    intro D hok
    rw [encQE_s] at hok ⊢
    generalize hx : encQE sh n x D = px at hok ⊢
    generalize hy : encQE sh n y D = py at hok ⊢
    cases px with | mk cx ox =>
    cases py with | mk cy oy =>
    simp only [Bool.and_eq_true] at hok
    have hrx := ihx D (by rw [hx]; exact hok.1); rw [hx] at hrx
    have hry := ihy D (by rw [hy]; exact hok.2); rw [hy] at hry
    have h := reprNC_sub hrx hry
    change ReprNC sh n env (subNC cx cy) ((D : ℚ) * (qden env x - qden env y))
    rwa [mul_sub]
  | m c x ihx =>
    intro D hok
    rw [encQE_m] at hok ⊢
    generalize hx : encQE sh n x D = px at hok ⊢
    cases px with | mk cx ox =>
    have hrx := ihx D (by rw [hx]; exact hok); rw [hx] at hrx
    have h := reprNC_scaleInt c hrx
    change ReprNC sh n env (scaleIntNC c cx) ((D : ℚ) * ((c : ℚ) * qden env x))
    rwa [show (D : ℚ) * ((c : ℚ) * qden env x) = (c : ℚ) * ((D : ℚ) * qden env x) by ring]
  | mr x c ihx =>
    intro D hok
    rw [encQE_mr] at hok ⊢
    generalize hx : encQE sh n x D = px at hok ⊢
    cases px with | mk cx ox =>
    have hrx := ihx D (by rw [hx]; exact hok); rw [hx] at hrx
    have h := reprNC_scaleInt c hrx
    change ReprNC sh n env (scaleIntNC c cx) ((D : ℚ) * (qden env x * (c : ℚ)))
    rwa [show (D : ℚ) * (qden env x * (c : ℚ)) = (c : ℚ) * ((D : ℚ) * qden env x) by ring]
  | d x q ihx =>
    intro D hok
    rw [encQE_d] at hok ⊢
    generalize hb : (Nat.blt 0 q && Nat.beq (Nat.mod D q) 0) = b at hok ⊢
    cases b with
    | false => exact absurd hok Bool.false_ne_true
    | true =>
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hb
      obtain ⟨hq0, hmod⟩ := hb
      have hdiv : Nat.div D q * q = D := by
        change (D / q) * q = D
        have hmod' : D % q = 0 := hmod
        rw [Nat.mul_comm, ← Nat.add_zero (q * (D / q)), ← hmod', Nat.div_add_mod]
      have hqne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h := ihx (Nat.div D q) hok
      change ReprNC sh n env _ ((D : ℚ) * (qden env x / (q : ℚ)))
      have heq : (D : ℚ) * (qden env x / (q : ℚ)) = ((Nat.div D q : Nat) : ℚ) * qden env x := by
        have hDq : ((Nat.div D q : Nat) : ℚ) * (q : ℚ) = (D : ℚ) := by exact_mod_cast hdiv
        rw [← hDq, mul_div_assoc', mul_assoc, mul_comm (q : ℚ), ← mul_assoc, mul_div_cancel_right₀ _ hqne]
      rwa [heq]
  | n x ihx =>
    intro D hok
    rw [encQE_n] at hok ⊢
    generalize hx : encQE sh n x D = px at hok ⊢
    cases px with | mk cx ox =>
    have hrx := ihx D (by rw [hx]; exact hok); rw [hx] at hrx
    have h := reprNC_neg hrx
    change ReprNC sh n env (negNC cx) ((D : ℚ) * (-qden env x))
    rwa [mul_neg]

private theorem okNC_le0_contra {sh n : Nat} {env : List ℚ} (hlen : env.length = n) {c : NCode} {v : ℚ}
    (hr : ReprNC sh n env c v) (hv : 0 < v) (hok : okNC_le0 (Nat.shiftLeft 1 sh) c = true) : False := by
  obtain ⟨f, hbnd, hgeo, hq⟩ := hr
  cases c with | mk p n0 r =>
  change (Nat.ble p n0 && Nat.ble (Nat.sub n0 p) r && Nat.blt (Nat.mul 2 r) (Nat.shiftLeft 1 sh)) = true at hok
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, nsub, nmul, shiftLeft_one_eq] at hok
  obtain ⟨⟨hle, hsub⟩, h2r⟩ := hok
  have hB : 2 * (r : Int) < ((2 ^ sh : Nat) : Int) := by exact_mod_cast h2r
  cases f with
  | nil => simp only [dotQ] at hq; linarith
  | cons c0 g =>
    rw [bndL_cons] at hbnd
    have hV : (p : Int) - (n0 : Int) = c0 + dotZ g (geoL ((2 ^ sh : Nat) : Int) n ((2 ^ sh : Nat) : Int)) := by
      rw [← hgeo, dotZ, mul_one]
    have hmul := dotZ_geoL_mul ((2 ^ sh : Nat) : Int) n g ((2 ^ sh : Nat) : Int) 1
    rw [mul_one] at hmul; rw [hmul] at hV
    have hz := zero_of_small ((2 ^ sh : Nat) : Int) (dotZ g (geoL ((2 ^ sh : Nat) : Int) n 1))
      c0 r hB hbnd.1 (by rw [← hV]; omega)
    have hzero := dotQ_zero_of_horner ((2 ^ sh : Nat) : Int) r hB n g hbnd.2 hz env hlen
    rw [dotQ, mul_one, hzero, add_zero] at hq
    rw [hz, mul_zero, add_zero] at hV
    have hc0 : c0 ≤ 0 := by omega
    have hc0q : (c0 : ℚ) ≤ 0 := by exact_mod_cast hc0
    linarith

private theorem okNC_lt0_contra {sh n : Nat} {env : List ℚ} (hlen : env.length = n) {c : NCode} {v : ℚ}
    (hr : ReprNC sh n env c v) (hv : 0 ≤ v) (hok : okNC_lt0 (Nat.shiftLeft 1 sh) c = true) : False := by
  obtain ⟨f, hbnd, hgeo, hq⟩ := hr
  cases c with | mk p n0 r =>
  change (Nat.blt p n0 && Nat.ble (Nat.sub n0 p) r && Nat.blt (Nat.mul 2 r) (Nat.shiftLeft 1 sh)) = true at hok
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, nsub, nmul, shiftLeft_one_eq] at hok
  obtain ⟨⟨hlt, hsub⟩, h2r⟩ := hok
  have hB : 2 * (r : Int) < ((2 ^ sh : Nat) : Int) := by exact_mod_cast h2r
  cases f with
  | nil => simp only [dotZ] at hgeo; omega
  | cons c0 g =>
    rw [bndL_cons] at hbnd
    have hV : (p : Int) - (n0 : Int) = c0 + dotZ g (geoL ((2 ^ sh : Nat) : Int) n ((2 ^ sh : Nat) : Int)) := by
      rw [← hgeo, dotZ, mul_one]
    have hmul := dotZ_geoL_mul ((2 ^ sh : Nat) : Int) n g ((2 ^ sh : Nat) : Int) 1
    rw [mul_one] at hmul; rw [hmul] at hV
    have hz := zero_of_small ((2 ^ sh : Nat) : Int) (dotZ g (geoL ((2 ^ sh : Nat) : Int) n 1))
      c0 r hB hbnd.1 (by rw [← hV]; omega)
    have hzero := dotQ_zero_of_horner ((2 ^ sh : Nat) : Int) r hB n g hbnd.2 hz env hlen
    rw [dotQ, mul_one, hzero, add_zero] at hq
    rw [hz, mul_zero, add_zero] at hV
    have hc0 : c0 < 0 := by omega
    have hc0q : (c0 : ℚ) < 0 := by exact_mod_cast hc0
    linarith

private theorem rGet_mkR {α : Type} (P : α → Prop) (v : α) (hv : P v) :
    ∀ (d i : Nat), P (rGet (mkR d v) i)
  | 0, _ => hv
  | d + 1, i => by
    change P (@Bool.casesOn (fun _ => α) (Nat.beq (Nat.land i 1) 0)
      (rGet (mkR d v) (Nat.shiftRight i 1)) (rGet (mkR d v) (Nat.shiftRight i 1)))
    cases Nat.beq (Nat.land i 1) 0 <;> exact rGet_mkR P v hv d _

private theorem rGet_rSet_pred {α : Type} (P : α → Prop) :
    ∀ (t : RArr α) (j : Nat) (val : α), (∀ i, P (rGet t i)) → P val → ∀ i, P (rGet (rSet t j val) i)
  | .leaf _, _, val, _, hval, _ => hval
  | .node l r, j, val, ht, hval, i => by
    have hl : ∀ k, P (rGet l k) := fun k => by
      have := ht (2 * k)
      have hb : Nat.beq (Nat.land (2 * k) 1) 0 = true := by
        change ((2 * k &&& 1) == 0) = true; rw [Nat.and_one_is_mod]; simp [Nat.mul_mod_right]
      have hs : Nat.shiftRight (2 * k) 1 = k := by
        change (2 * k) >>> 1 = k; rw [Nat.shiftRight_eq_div_pow]; omega
      change P (@Bool.casesOn (fun _ => α) (Nat.beq (Nat.land (2 * k) 1) 0)
        (rGet r (Nat.shiftRight (2 * k) 1)) (rGet l (Nat.shiftRight (2 * k) 1))) at this
      rw [hb, hs] at this; exact this
    have hr : ∀ k, P (rGet r k) := fun k => by
      have := ht (2 * k + 1)
      have hb : Nat.beq (Nat.land (2 * k + 1) 1) 0 = false := by
        change ((2 * k + 1 &&& 1) == 0) = false; rw [Nat.and_one_is_mod]; simp [show (2 * k + 1) % 2 = 1 by omega]
      have hs : Nat.shiftRight (2 * k + 1) 1 = k := by
        change (2 * k + 1) >>> 1 = k; rw [Nat.shiftRight_eq_div_pow]; omega
      change P (@Bool.casesOn (fun _ => α) (Nat.beq (Nat.land (2 * k + 1) 1) 0)
        (rGet r (Nat.shiftRight (2 * k + 1) 1)) (rGet l (Nat.shiftRight (2 * k + 1) 1))) at this
      rw [hb, hs] at this; exact this
    change P (rGet (@Bool.casesOn (fun _ => RArr α) (Nat.beq (Nat.land j 1) 0)
      (.node l (rSet r (Nat.shiftRight j 1) val))
      (.node (rSet l (Nat.shiftRight j 1) val) r)) i)
    cases Nat.beq (Nat.land j 1) 0
    · change P (@Bool.casesOn (fun _ => α) (Nat.beq (Nat.land i 1) 0) (rGet (rSet r _ val) _) (rGet l _))
      cases Nat.beq (Nat.land i 1) 0
      · exact rGet_rSet_pred P r _ val hr hval _
      · exact hl _
    · change P (@Bool.casesOn (fun _ => α) (Nat.beq (Nat.land i 1) 0) (rGet r _) (rGet (rSet l _ val) _))
      cases Nat.beq (Nat.land i 1) 0
      · exact hr _
      · exact rGet_rSet_pred P l _ val hl hval _

private theorem buildPool_le (sh n : Nat) (x y : QE) (D : Nat) (rs : List (QR × Nat))
    (arr : RArr NCode) (idx : Nat) (ok : Bool) :
    buildPool sh n ((.le x y, D) :: rs) arr idx ok =
      @Prod.casesOn NCode Bool (fun _ => RArr NCode × Bool) (encQE sh n x D) (fun cx ox =>
      @Prod.casesOn NCode Bool (fun _ => RArr NCode × Bool) (encQE sh n y D) (fun cy oy =>
        buildPool sh n rs (rSet arr idx (subNC cy cx)) (Nat.add idx 1) (ok && Nat.blt 0 D && ox && oy))) := rfl

private theorem buildPool_lt (sh n : Nat) (x y : QE) (D : Nat) (rs : List (QR × Nat))
    (arr : RArr NCode) (idx : Nat) (ok : Bool) :
    buildPool sh n ((.lt x y, D) :: rs) arr idx ok =
      @Prod.casesOn NCode Bool (fun _ => RArr NCode × Bool) (encQE sh n x D) (fun cx ox =>
      @Prod.casesOn NCode Bool (fun _ => RArr NCode × Bool) (encQE sh n y D) (fun cy oy =>
        buildPool sh n rs (rSet arr idx (subNC cy cx)) (Nat.add idx 1) (ok && Nat.blt 0 D && ox && oy))) := rfl

private theorem buildPool_eq (sh n : Nat) (x y : QE) (D : Nat) (rs : List (QR × Nat))
    (arr : RArr NCode) (idx : Nat) (ok : Bool) :
    buildPool sh n ((.eq x y, D) :: rs) arr idx ok =
      @Prod.casesOn NCode Bool (fun _ => RArr NCode × Bool) (encQE sh n x D) (fun cx ox =>
      @Prod.casesOn NCode Bool (fun _ => RArr NCode × Bool) (encQE sh n y D) (fun cy oy =>
        buildPool sh n rs (rSet (rSet arr idx (subNC cy cx)) (Nat.add idx 1) (subNC cx cy))
          (Nat.add idx 2) (ok && Nat.blt 0 D && ox && oy))) := rfl

private theorem buildPool_ok_false {sh n : Nat} :
    ∀ (rs : List (QR × Nat)) (arr : RArr NCode) (idx : Nat), (buildPool sh n rs arr idx false).2 = false
  | [], _, _ => rfl
  | (r, D) :: rs, arr, idx => by
    cases r with
    | le x y =>
      rw [buildPool_le]; generalize encQE sh n x D = px; generalize encQE sh n y D = py
      cases px; cases py; simpa using buildPool_ok_false rs _ _
    | lt x y =>
      rw [buildPool_lt]; generalize encQE sh n x D = px; generalize encQE sh n y D = py
      cases px; cases py; simpa using buildPool_ok_false rs _ _
    | eq x y =>
      rw [buildPool_eq]; generalize encQE sh n x D = px; generalize encQE sh n y D = py
      cases px; cases py; simpa using buildPool_ok_false rs _ _

private theorem buildPool_sound {sh n : Nat} {env : List ℚ} (hlen : env.length = n) :
    ∀ (rs : List (QR × Nat)) (arr : RArr NCode) (idx : Nat) (ok : Bool),
      AllQR env rs →
      (∀ i, NonnegNC sh n env (rGet arr i)) →
      (buildPool sh n rs arr idx ok).2 = true →
      ∀ i, NonnegNC sh n env (rGet (buildPool sh n rs arr idx ok).1 i)
  | [], arr, _, _, _, harr, _, i => harr i
  | (r, D) :: rs, arr, idx, ok, ⟨hr, hrs⟩, harr, hok, i => by
    cases r with
    | le x y =>
      rw [buildPool_le] at hok ⊢
      generalize hx : encQE sh n x D = px at hok ⊢
      generalize hy : encQE sh n y D = py at hok ⊢
      cases px with | mk cx ox =>
      cases py with | mk cy oy =>
      have hflag : (ok && Nat.blt 0 D && ox && oy) = true := by
        dsimp only at hok
        cases hf : (ok && Nat.blt 0 D && ox && oy)
        · rw [hf, buildPool_ok_false] at hok; exact absurd hok Bool.false_ne_true
        · rfl
      simp only [Bool.and_eq_true, Nat.blt_eq] at hflag
      obtain ⟨⟨⟨_, hD⟩, hox⟩, hoy⟩ := hflag
      have hrx := encQE_sound hlen x D (by rw [hx]; exact hox); rw [hx] at hrx
      have hry := encQE_sound hlen y D (by rw [hy]; exact hoy); rw [hy] at hry
      have hnn : NonnegNC sh n env (subNC cy cx) :=
        ⟨(D : ℚ) * qden env y - (D : ℚ) * qden env x,
          by have hle : qden env x ≤ qden env y := hr
             have hDq : (0 : ℚ) ≤ D := Nat.cast_nonneg D
             rw [← mul_sub]; exact mul_nonneg hDq (sub_nonneg.mpr hle),
          reprNC_sub hry hrx⟩
      exact buildPool_sound hlen rs (rSet arr idx (subNC cy cx)) (Nat.add idx 1) _ hrs
        (rGet_rSet_pred _ arr idx _ harr hnn) hok i
    | lt x y =>
      rw [buildPool_lt] at hok ⊢
      generalize hx : encQE sh n x D = px at hok ⊢
      generalize hy : encQE sh n y D = py at hok ⊢
      cases px with | mk cx ox =>
      cases py with | mk cy oy =>
      have hflag : (ok && Nat.blt 0 D && ox && oy) = true := by
        dsimp only at hok
        cases hf : (ok && Nat.blt 0 D && ox && oy)
        · rw [hf, buildPool_ok_false] at hok; exact absurd hok Bool.false_ne_true
        · rfl
      simp only [Bool.and_eq_true, Nat.blt_eq] at hflag
      obtain ⟨⟨⟨_, hD⟩, hox⟩, hoy⟩ := hflag
      have hrx := encQE_sound hlen x D (by rw [hx]; exact hox); rw [hx] at hrx
      have hry := encQE_sound hlen y D (by rw [hy]; exact hoy); rw [hy] at hry
      have hnn : NonnegNC sh n env (subNC cy cx) :=
        ⟨(D : ℚ) * qden env y - (D : ℚ) * qden env x,
          by have hlt : qden env x < qden env y := hr
             have hDq : (0 : ℚ) ≤ D := Nat.cast_nonneg D
             rw [← mul_sub]; exact mul_nonneg hDq (sub_nonneg.mpr hlt.le),
          reprNC_sub hry hrx⟩
      exact buildPool_sound hlen rs (rSet arr idx (subNC cy cx)) (Nat.add idx 1) _ hrs
        (rGet_rSet_pred _ arr idx _ harr hnn) hok i
    | eq x y =>
      rw [buildPool_eq] at hok ⊢
      generalize hx : encQE sh n x D = px at hok ⊢
      generalize hy : encQE sh n y D = py at hok ⊢
      cases px with | mk cx ox =>
      cases py with | mk cy oy =>
      have hflag : (ok && Nat.blt 0 D && ox && oy) = true := by
        dsimp only at hok
        cases hf : (ok && Nat.blt 0 D && ox && oy)
        · rw [hf, buildPool_ok_false] at hok; exact absurd hok Bool.false_ne_true
        · rfl
      simp only [Bool.and_eq_true, Nat.blt_eq] at hflag
      obtain ⟨⟨⟨_, hD⟩, hox⟩, hoy⟩ := hflag
      have hrx := encQE_sound hlen x D (by rw [hx]; exact hox); rw [hx] at hrx
      have hry := encQE_sound hlen y D (by rw [hy]; exact hoy); rw [hy] at hry
      have heq : qden env x = qden env y := hr
      have hnn1 : NonnegNC sh n env (subNC cy cx) :=
        ⟨(D : ℚ) * qden env y - (D : ℚ) * qden env x, by rw [heq]; linarith, reprNC_sub hry hrx⟩
      have hnn2 : NonnegNC sh n env (subNC cx cy) :=
        ⟨(D : ℚ) * qden env x - (D : ℚ) * qden env y, by rw [heq]; linarith, reprNC_sub hrx hry⟩
      exact buildPool_sound hlen rs (rSet (rSet arr idx (subNC cy cx)) (Nat.add idx 1) (subNC cx cy))
        (Nat.add idx 2) _ hrs
        (rGet_rSet_pred _ _ _ _ (rGet_rSet_pred _ arr idx _ harr hnn1) hnn2) hok i

private theorem evalLRow_nonneg {sh n : Nat} {env : List ℚ} (arr : RArr NCode)
    (harr : ∀ i, NonnegNC sh n env (rGet arr i)) : ∀ row : LRow, NonnegNC sh n env (evalLRow arr row)
  | .z => nonnegNC_zNC sh n env
  | .a i w tl => nonnegNC_add (nonnegNC_scaleNat w (harr i)) (evalLRow_nonneg arr harr tl)
  | .b i0 w0 i1 w1 i2 w2 i3 w3 tl =>
    nonnegNC_add
      (nonnegNC_add
        (nonnegNC_add (nonnegNC_scaleNat w0 (harr i0)) (nonnegNC_scaleNat w1 (harr i1)))
        (nonnegNC_add (nonnegNC_scaleNat w2 (harr i2)) (nonnegNC_scaleNat w3 (harr i3))))
      (evalLRow_nonneg arr harr tl)

private theorem checkGoal_sound {sh n : Nat} {env : List ℚ} (hlen : env.length = n)
    (arr : RArr NCode) (harr : ∀ i, NonnegNC sh n env (rGet arr i))
    (g : QGoal) (hchk : checkGoal sh n (Nat.shiftLeft 1 sh) arr g = true) : goalProp env g := by
  cases g with
  | le x y D wGoal row =>
    change (Nat.blt 0 D && Nat.blt 0 wGoal && _) = true at hchk
    generalize hx : encQE sh n x D = px at hchk
    generalize hy : encQE sh n y D = py at hchk
    cases px with | mk cx ox =>
    cases py with | mk cy oy =>
    simp only [Bool.and_eq_true, Nat.blt_eq] at hchk
    obtain ⟨⟨hD, hw⟩, ⟨hox, hoy⟩, hok⟩ := hchk
    have hrx := encQE_sound hlen x D (by rw [hx]; exact hox); rw [hx] at hrx
    have hry := encQE_sound hlen y D (by rw [hy]; exact hoy); rw [hy] at hry
    obtain ⟨vr, hvr_nn, hrr⟩ := evalLRow_nonneg arr harr row
    by_contra hnot
    have hlt : qden env y < qden env x := lt_of_not_ge hnot
    have hpos : 0 < (wGoal : ℚ) * ((D : ℚ) * qden env x - (D : ℚ) * qden env y) + vr := by
      have hDq : (0 : ℚ) < D := Nat.cast_pos.mpr hD
      have hwq : (0 : ℚ) < wGoal := Nat.cast_pos.mpr hw
      have h1 : 0 < (D : ℚ) * qden env x - (D : ℚ) * qden env y := by
        rw [← mul_sub]; exact mul_pos hDq (sub_pos.mpr hlt)
      have h2 : 0 < (wGoal : ℚ) * ((D : ℚ) * qden env x - (D : ℚ) * qden env y) := mul_pos hwq h1
      linarith
    exact okNC_le0_contra hlen (reprNC_add (reprNC_scaleNat wGoal (reprNC_sub hrx hry)) hrr) hpos hok
  | lt x y D wGoal row =>
    change (Nat.blt 0 D && Nat.blt 0 wGoal && _) = true at hchk
    generalize hx : encQE sh n x D = px at hchk
    generalize hy : encQE sh n y D = py at hchk
    cases px with | mk cx ox =>
    cases py with | mk cy oy =>
    simp only [Bool.and_eq_true, Nat.blt_eq] at hchk
    obtain ⟨⟨hD, hw⟩, ⟨hox, hoy⟩, hok⟩ := hchk
    have hrx := encQE_sound hlen x D (by rw [hx]; exact hox); rw [hx] at hrx
    have hry := encQE_sound hlen y D (by rw [hy]; exact hoy); rw [hy] at hry
    obtain ⟨vr, hvr_nn, hrr⟩ := evalLRow_nonneg arr harr row
    by_contra hnot
    have hle : qden env y ≤ qden env x := le_of_not_gt hnot
    have hnn : 0 ≤ (wGoal : ℚ) * ((D : ℚ) * qden env x - (D : ℚ) * qden env y) + vr := by
      have hDq : (0 : ℚ) ≤ D := Nat.cast_nonneg D
      have hwq : (0 : ℚ) ≤ wGoal := Nat.cast_nonneg wGoal
      have h1 : 0 ≤ (D : ℚ) * qden env x - (D : ℚ) * qden env y := by
        rw [← mul_sub]; exact mul_nonneg hDq (sub_nonneg.mpr hle)
      have h2 : 0 ≤ (wGoal : ℚ) * ((D : ℚ) * qden env x - (D : ℚ) * qden env y) := mul_nonneg hwq h1
      linarith
    exact okNC_lt0_contra hlen (reprNC_add (reprNC_scaleNat wGoal (reprNC_sub hrx hry)) hrr) hnn hok
  | fls row =>
    obtain ⟨vr, hvr_nn, hrr⟩ := evalLRow_nonneg arr harr row
    exact okNC_lt0_contra hlen hrr hvr_nn hchk

end Sound

/-- Proves an entire batch of `ℚ` linear goals against a shared hypothesis pool in one pure-`Nat` check. -/
theorem proveBatch (env : List ℚ) (sh n : Nat) (base : List (QR × Nat)) (goals : List QGoal)
    (hlen : env.length = n) (hb : AllQR env base) (hc : checkBatch sh n base goals = true) :
    AllGoals env goals := by
  unfold checkBatch at hc
  dsimp only at hc
  generalize hp : buildPool sh n base (mkR 7 zNC) 0 true = p at hc
  cases p with | mk arr ok =>
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hok, hgs⟩ := hc
  have harr : ∀ i, NonnegNC sh n env (rGet arr i) := by
    have h1 := buildPool_sound hlen base (mkR 7 zNC) 0 true hb
      (rGet_mkR (NonnegNC sh n env) zNC (nonnegNC_zNC sh n env) 7) (by rw [hp]; exact hok)
    rw [hp] at h1; exact h1
  clear hp hok hb
  induction goals with
  | nil => exact trivial
  | cons g gs ih =>
    change (checkGoal sh n (Nat.shiftLeft 1 sh) arr g && _) = true at hgs
    rw [Bool.and_eq_true] at hgs
    exact ⟨checkGoal_sound hlen arr harr g hgs.1, ih hgs.2⟩



/-! ## Chunked Single-Goal `QItem` API (`checkChunk` / `proveChunk`) -/
structure QItem where
  base : List (QR × Nat)
  goal : QGoal

noncomputable def checkItem (sh n : Nat) (it : QItem) : Bool :=
  @QItem.casesOn (fun _ => Bool) it fun base g => checkBatch sh n base [g]

noncomputable def checkChunk (sh n : Nat) (cs : List QItem) : Bool :=
  @List.rec QItem (fun _ => Bool) true (fun it _ ih => checkItem sh n it && ih) cs

private def dfltItem : QItem := ⟨[], .le (.k 0) (.k 0) 1 1 .z⟩

@[reducible] noncomputable def getItem (cs : List QItem) (i : Nat) : QItem :=
  @List.rec QItem (fun _ => Nat → QItem) (fun _ => dfltItem)
    (fun it _ ih i => @Nat.casesOn (fun _ => QItem) i it (fun j => ih j)) cs i

private theorem checkItem_getItem (sh n : Nat) :
    ∀ (cs : List QItem) (i : Nat), checkChunk sh n cs = true →
      i < cs.length → checkItem sh n (getItem cs i) = true
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | it :: rest, i, h, hi => by
    have h' : (checkItem sh n it && checkChunk sh n rest) = true := h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero => exact h'.1
    | succ j => exact checkItem_getItem sh n rest j h'.2 (Nat.lt_of_succ_lt_succ hi)

theorem proveChunk (env : List ℚ) (sh n : Nat) (cs : List QItem)
    (h : checkChunk sh n cs = true) (i : Nat) (hi : i < cs.length)
    (hlen : env.length = n) (hb : AllQR env (getItem cs i).base) :
    goalProp env (getItem cs i).goal := by
  have hc := checkItem_getItem sh n cs i h hi
  revert hb hc
  cases getItem cs i with
  | mk base g =>
    intro hb hc
    exact (proveBatch env sh n base [g] hlen hb hc).1

end ProximityPrize.SubmissionBinaryLower.QCert
