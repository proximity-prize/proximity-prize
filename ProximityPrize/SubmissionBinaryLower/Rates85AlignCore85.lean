import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
section ProofsAlignPay73
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf.uba
set_option autoImplicit false
set_option maxHeartbeats 70000000
variable {k r e w a H c b v i p T u z L xT:ℤ}


theorem ufO (h:uba k r e w a H 0 c b v i p T u z L xT)
 (ht:T≤0) (hk:a-2*w+1≤k):
 (0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*(1-e)+v-2*i) ∧ (a≤1 ∨ 0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*(1-e)+v-2*i))) ∨
 ((0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(a+3*(1-e)+e-4*w) ∧
  0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(2*(1-e)+r+1-2*w)) ∧ (a≤1 ∨ (0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(a+3*(1-e)+e-4*w) ∧
  0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(2*(1-e)+r+1-2*w)))) ∨
 (0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*r-2*a+2*(1-e)-e+1) ∧ (a≤1 ∨ 0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*r-2*a+2*(1-e)-e+1))) ∨
 (0≤6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8) ∧ (a≤1 ∨ 0≤6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8))) ∨
 (0≤12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16) ∧ (a≤1 ∨ 0≤12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16))):=by
 by_cases ab:a≤1
 ·rcases h.zero67 with h0|h0|h0|h0|h0|h0|h0
  ·omega
  ·omega
  ·exact .inl ⟨h0,.inl ab⟩
  ·exact .inr (.inl ⟨h0,.inl ab⟩)
  ·exact .inr (.inr (.inl ⟨h0,.inl ab⟩))
  ·exact .inr (.inr (.inr (.inl ⟨h0,.inl ab⟩)))
  ·exact .inr (.inr (.inr (.inr (⟨h0,.inl ab⟩))))
 rcases h.ucM with h0|h0|h0|h0|h0|h0|h0|h0
 ·omega
 ·omega
 ·contradiction
 ·exact .inl ⟨by omega,.inr h0⟩
 ·exact .inr (.inl ⟨by omega,.inr h0⟩)
 ·exact .inr (.inr (.inl ⟨by omega,.inr h0⟩))
 ·exact .inr (.inr (.inr (.inl ⟨by omega,.inr h0⟩)))
 ·exact .inr (.inr (.inr (.inr (⟨by omega,.inr h0⟩))))
end ProximityPrize.SubmissionBinaryLower.ube.ubf.uba
end ProofsAlignPay73

namespace ProximityPrize.SubmissionBinaryLower.ZWMix
open ProximityPrize.SubmissionBinaryLower.ube.ubf

abbrev Row := List (Nat × Int)
abbrev NR := List (Nat × Nat) × List (Nat × Nat)
abbrev PNM := Nat × Nat × Nat
abbrev BS := Nat × Nat × List Nat

def getI : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getI xs n

def evalR (env : List Int) : Row → Int
  | [] => 0
  | (v, c) :: xs => c * getI env v + evalR env xs

def evalPos (env : List Int) : List (Nat × Nat) → Int
  | [] => 0
  | (v, k) :: xs => (k : Int) * getI env v + evalPos env xs

def evalNR (env : List Int) (r : NR) : Int :=
  evalPos env r.1 - evalPos env r.2

def AllValid (env : List Int) : List Row → Prop
  | [] => True
  | r :: rs => 0 ≤ evalR env r ∧ AllValid env rs

def AllValidNR (env : List Int) : List NR → Prop
  | [] => True
  | r :: rs => 0 ≤ evalNR env r ∧ AllValidNR env rs

def natAbsI : Int → Nat
  | .ofNat n => n
  | .negSucc n => Nat.add n 1

def l1R : Row → Nat
  | [] => 0
  | (_, c) :: xs => Nat.add (natAbsI c) (l1R xs)

def evalB (B : Int) : Row → Int
  | [] => 0
  | (v, c) :: xs => c * B ^ v + evalB B xs

def packPos (sh : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | (v, k) :: xs =>
    let t := packPos sh xs
    (Nat.add (Nat.shiftLeft k (Nat.mul v sh)) t.1, Nat.add k t.2)

def packNR (sh : Nat) (r : NR) : PNM :=
  let p := packPos sh r.1
  let n := packPos sh r.2
  (p.1, n.1, Nat.add p.2 n.2)

def packNRs (sh : Nat) : List NR → List PNM
  | [] => []
  | r :: rs => packNR sh r :: packNRs sh rs

def packRow (sh : Nat) : Row → PNM
  | [] => (0, 0, 0)
  | (v, .ofNat k) :: xs =>
    let t := packRow sh xs
    (Nat.add (Nat.shiftLeft k (Nat.mul v sh)) t.1, t.2.1, Nat.add k t.2.2)
  | (v, .negSucc k) :: xs =>
    let m := Nat.add k 1
    let t := packRow sh xs
    (t.1, Nat.add (Nat.shiftLeft m (Nat.mul v sh)) t.2.1, Nat.add m t.2.2)

def packRows (sh : Nat) : List Row → List PNM
  | [] => []
  | r :: rs => packRow sh r :: packRows sh rs

-- Branchless pure-Nat pivot elimination: |p - n| = (p - n) + (n - p), ZERO `if`/`ite`!
def elimPNM (sh mask : Nat) (r1 r2 : PNM) (v : Nat) : PNM :=
  let off := Nat.mul v sh
  let p1 := Nat.land (Nat.shiftRight r1.1 off) mask
  let n1 := Nat.land (Nat.shiftRight r1.2.1 off) mask
  let c1 := Nat.add (Nat.sub p1 n1) (Nat.sub n1 p1)
  let p2 := Nat.land (Nat.shiftRight r2.1 off) mask
  let n2 := Nat.land (Nat.shiftRight r2.2.1 off) mask
  let c2 := Nat.add (Nat.sub p2 n2) (Nat.sub n2 p2)
  (Nat.add (Nat.mul c2 r1.1) (Nat.mul c1 r2.1),
   Nat.add (Nat.mul c2 r1.2.1) (Nat.mul c1 r2.2.1),
   Nat.add (Nat.mul c2 r1.2.2) (Nat.mul c1 r2.2.2))

def isContraPNM (B : Nat) (t : PNM) : Bool :=
  Nat.blt t.1 t.2.1 && Nat.ble (Nat.sub t.2.1 t.1) t.2.2 && Nat.blt (Nat.add t.2.2 t.2.2) B

def getP : List PNM → Nat → PNM
  | [], _ => (0, 0, 0)
  | r :: _, 0 => r
  | _ :: rs, n + 1 => getP rs n

def getDNR : List (List (List NR)) → Nat → List (List NR)
  | [], _ => [[]]
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getDNR xs n

def refill (s : BS) : BS :=
  if Nat.ble 24 s.2.1 then s
  else match s.2.2 with
    | [] => s
    | w' :: ws' => (Nat.lor s.1 (Nat.shiftLeft w' s.2.1), Nat.add s.2.1 500, ws')

def shiftBS (s : BS) (k : Nat) : BS :=
  (Nat.shiftRight s.1 k, Nat.sub s.2.1 k, s.2.2)

def decZig (u : Nat) : Int :=
  if Nat.beq (Nat.land u 1) 0 then Int.ofNat (Nat.shiftRight u 1)
  else Int.negSucc (Nat.shiftRight u 1)

def decIntBS (s0 : BS) : Int × BS :=
  let s := refill s0
  if Nat.beq (Nat.land s.1 1) 0 then
    (decZig (Nat.land (Nat.shiftRight s.1 1) 255), shiftBS s 9)
  else
    (decZig (Nat.land (Nat.shiftRight s.1 1) 262143), shiftBS s 19)

def runSteps (sh mask B : Nat) (pool : List PNM) (acc : PNM) : Nat → BS → Option BS
  | 0, s => if isContraPNM B acc then some s else none
  | n + 1, s0 =>
    let s := refill s0
    if Nat.beq (Nat.land s.1 1) 0 then
      let b := Nat.land (Nat.shiftRight s.1 1) 127
      let v := Nat.land (Nat.shiftRight s.1 8) 31
      runSteps sh mask B pool (elimPNM sh mask acc (getP pool b) v) n (shiftBS s 13)
    else
      let a := Nat.land (Nat.shiftRight s.1 1) 127
      let b := Nat.land (Nat.shiftRight s.1 8) 127
      let v := Nat.land (Nat.shiftRight s.1 15) 31
      let r' := elimPNM sh mask (getP pool a) (getP pool b) v
      runSteps sh mask B (r' :: pool) r' n (shiftBS s 20)

def runBranchesNR (sh : Nat) (f : List PNM → BS → Option BS) (pool : List PNM) :
    List (List NR) → BS → Option BS
  | [], s => some s
  | br :: brs, s =>
    match f (packNRs sh br ++ pool) s with
    | none => none
    | some s' => runBranchesNR sh f pool brs s'

def runBranchesR (sh : Nat) (f : List PNM → BS → Option BS) (pool : List PNM) :
    List (List Row) → BS → Option BS
  | [], s => some s
  | br :: brs, s =>
    match f (packRows sh br ++ pool) s with
    | none => none
    | some s' => runBranchesR sh f pool brs s'

-- Lazy disjunction packing: ONLY packs the single disjunction `did` actually visited!
def runTree (sh mask B : Nat) (disjR : List (List (List NR))) (divRow : Nat → Int → List (List Row)) :
    Nat → List PNM → BS → Option BS
  | 0, _, _ => none
  | d + 1, pool, s0 =>
    let s := refill s0
    let op := Nat.land s.1 7
    if Nat.beq op 0 then
      let nsteps := Nat.land (Nat.shiftRight s.1 3) 63
      let a0 := Nat.land (Nat.shiftRight s.1 9) 127
      runSteps sh mask B pool (getP pool a0) nsteps (shiftBS s 16)
    else if Nat.beq op 1 then
      let did := Nat.land (Nat.shiftRight s.1 3) 31
      runBranchesNR sh (runTree sh mask B disjR divRow d) pool (getDNR disjR did) (shiftBS s 8)
    else if Nat.beq op 2 then
      let v := Nat.land (Nat.shiftRight s.1 3) 31
      let p := decIntBS (shiftBS s 8)
      let r1 := packRow sh [(0, p.1), (v, -1)]
      let r2 := packRow sh [(0, Int.sub (Int.neg p.1) 1), (v, 1)]
      match runTree sh mask B disjR divRow d (r1 :: pool) p.2 with
      | none => none
      | some s2 => runTree sh mask B disjR divRow d (r2 :: pool) s2
    else if Nat.beq op 3 then
      let k := Nat.land (Nat.shiftRight s.1 3) 15
      let p := decIntBS (shiftBS s 7)
      runBranchesR sh (runTree sh mask B disjR divRow d) pool (divRow k p.1) p.2
    else none

section Sound

def ValidPNM (sh : Nat) (env : List Int) (t : PNM) : Prop :=
  ∃ r : Row, 0 ≤ evalR env r ∧ ((t.1 : Int) - (t.2.1 : Int)) = evalB (Nat.shiftLeft 1 sh : Int) r ∧ l1R r ≤ t.2.2

def AllValidP (sh : Nat) (env : List Int) : List PNM → Prop
  | [] => True
  | t :: ts => ValidPNM sh env t ∧ AllValidP sh env ts

private theorem natAdd_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem natSub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem natMul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem natShl_eq (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl

private theorem natAbsI_eq (c : Int) : (natAbsI c : Int) = |c| := by
  cases c with
  | ofNat n => simp [natAbsI]
  | negSucc n =>
    simp only [natAbsI, natAdd_eq]
    rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity)]
    push_cast; rfl

private theorem shiftLeft_eq_mul_pow (k m : Nat) : (Nat.shiftLeft k m : Int) = (k : Int) * (2 : Int) ^ m := by
  rw [natShl_eq, Nat.shiftLeft_eq]; push_cast; ring

private theorem shiftLeft_one_pow (sh v : Nat) :
    ((Nat.shiftLeft 1 sh : Nat) : Int) ^ v = (2 : Int) ^ (v * sh) := by
  rw [natShl_eq, Nat.shiftLeft_eq, one_mul]; push_cast; rw [← pow_mul, mul_comm]

private def posToRow : List (Nat × Nat) → Row
  | [] => []
  | (v, k) :: xs => (v, (k : Int)) :: posToRow xs

private def negToRow : List (Nat × Nat) → Row
  | [] => []
  | (v, k) :: xs => (v, -((k : Int))) :: negToRow xs

private theorem evalR_posToRow (env : List Int) : ∀ l, evalR env (posToRow l) = evalPos env l
  | [] => rfl
  | (v, k) :: xs => by simp only [posToRow, evalR, evalPos, evalR_posToRow env xs]

private theorem evalR_negToRow (env : List Int) : ∀ l, evalR env (negToRow l) = -evalPos env l
  | [] => by simp [negToRow, evalR, evalPos]
  | (v, k) :: xs => by simp only [negToRow, evalR, evalPos, evalR_negToRow env xs]; ring

private theorem packPos_evalB (sh : Nat) : ∀ l : List (Nat × Nat),
    ((packPos sh l).1 : Int) = evalB (Nat.shiftLeft 1 sh : Int) (posToRow l)
  | [] => by simp [packPos, posToRow, evalB]
  | (v, k) :: xs => by
    have ih := packPos_evalB sh xs
    simp only [packPos, posToRow, evalB, natAdd_eq, natMul_eq]
    rw [Nat.cast_add, shiftLeft_eq_mul_pow, ← shiftLeft_one_pow, ih]

private theorem packPos_neg_evalB (sh : Nat) : ∀ l : List (Nat × Nat),
    -((packPos sh l).1 : Int) = evalB (Nat.shiftLeft 1 sh : Int) (negToRow l)
  | [] => by simp [packPos, negToRow, evalB]
  | (v, k) :: xs => by
    have ih := packPos_neg_evalB sh xs
    simp only [packPos, negToRow, evalB, natAdd_eq, natMul_eq]
    rw [Nat.cast_add, shiftLeft_eq_mul_pow, ← shiftLeft_one_pow]; linarith only [ih]

private theorem packPos_l1 (sh : Nat) : ∀ l : List (Nat × Nat), l1R (posToRow l) = (packPos sh l).2
  | [] => rfl
  | (_, k) :: xs => by simp only [packPos, posToRow, l1R, natAbsI, natAdd_eq, packPos_l1 sh xs]

private theorem packPos_neg_l1 (sh : Nat) : ∀ l : List (Nat × Nat), l1R (negToRow l) = (packPos sh l).2
  | [] => rfl
  | (_, k) :: xs => by
    have ih := packPos_neg_l1 sh xs
    have hk : natAbsI (-(k : Int)) = k := by
      cases k with
      | zero => rfl
      | succ m => rfl
    simp only [packPos, negToRow, l1R, natAdd_eq, hk, ih]

private theorem evalR_append (env : List Int) : ∀ r1 r2, evalR env (r1 ++ r2) = evalR env r1 + evalR env r2
  | [], _ => by simp [evalR]
  | (v, c) :: xs, r2 => by simp only [List.cons_append, evalR, evalR_append env xs r2]; ring

private theorem evalB_append (B : Int) : ∀ r1 r2, evalB B (r1 ++ r2) = evalB B r1 + evalB B r2
  | [], _ => by simp [evalB]
  | (v, c) :: xs, r2 => by simp only [List.cons_append, evalB, evalB_append B xs r2]; ring

private theorem l1R_append : ∀ r1 r2, l1R (r1 ++ r2) = l1R r1 + l1R r2
  | [], _ => by simp [l1R]
  | (v, c) :: xs, r2 => by simp only [List.cons_append, l1R, natAdd_eq, l1R_append xs r2]; omega

theorem packNR_valid (sh : Nat) (env : List Int) (r : NR) (hr : 0 ≤ evalNR env r) :
    ValidPNM sh env (packNR sh r) := by
  refine ⟨posToRow r.1 ++ negToRow r.2, ?_, ?_, ?_⟩
  · rw [evalR_append, evalR_posToRow, evalR_negToRow]; unfold evalNR at hr; linarith only [hr]
  · simp only [packNR]; rw [evalB_append, ← packPos_evalB, ← packPos_neg_evalB]; ring
  · simp only [packNR, natAdd_eq]; rw [l1R_append, packPos_l1, packPos_neg_l1]

theorem packNRs_valid (sh : Nat) (env : List Int) : ∀ rs, AllValidNR env rs → AllValidP sh env (packNRs sh rs)
  | [], _ => trivial
  | r :: rs, ⟨hr, hrs⟩ => ⟨packNR_valid sh env r hr, packNRs_valid sh env rs hrs⟩

private theorem packRow_evalB (sh : Nat) : ∀ r : Row,
    ((packRow sh r).1 : Int) - ((packRow sh r).2.1 : Int) = evalB (Nat.shiftLeft 1 sh : Int) r
  | [] => by simp [packRow, evalB]
  | (v, .ofNat k) :: xs => by
    have ih := packRow_evalB sh xs
    simp only [packRow, evalB, natAdd_eq, natMul_eq]
    rw [Nat.cast_add, shiftLeft_eq_mul_pow, ← shiftLeft_one_pow, Int.ofNat_eq_natCast]
    linarith only [ih]
  | (v, .negSucc k) :: xs => by
    have ih := packRow_evalB sh xs
    simp only [packRow, evalB, natAdd_eq, natMul_eq]
    rw [Nat.cast_add, shiftLeft_eq_mul_pow, ← shiftLeft_one_pow]
    have hk : (Int.negSucc k : Int) = -((k + 1 : Nat) : Int) := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [hk]; linarith only [ih]

private theorem packRow_l1 (sh : Nat) : ∀ r : Row, l1R r = (packRow sh r).2.2
  | [] => rfl
  | (_, .ofNat k) :: xs => by simp only [packRow, l1R, natAbsI, natAdd_eq, packRow_l1 sh xs]
  | (_, .negSucc k) :: xs => by simp only [packRow, l1R, natAbsI, natAdd_eq, packRow_l1 sh xs]

theorem packRow_valid (sh : Nat) (env : List Int) (r : Row) (hr : 0 ≤ evalR env r) :
    ValidPNM sh env (packRow sh r) :=
  ⟨r, hr, packRow_evalB sh r, le_of_eq (packRow_l1 sh r)⟩

theorem packRows_valid (sh : Nat) (env : List Int) : ∀ rs, AllValid env rs → AllValidP sh env (packRows sh rs)
  | [], _ => trivial
  | r :: rs, ⟨hr, hrs⟩ => ⟨packRow_valid sh env r hr, packRows_valid sh env rs hrs⟩

private def scaleList (a : Nat) : Row → Row
  | [] => []
  | (v, c) :: xs => (v, (a : Int) * c) :: scaleList a xs

private theorem evalR_scaleList (env : List Int) (a : Nat) : ∀ r, evalR env (scaleList a r) = (a : Int) * evalR env r
  | [] => by simp [scaleList, evalR]
  | (v, c) :: xs => by simp only [scaleList, evalR, evalR_scaleList env a xs]; ring

private theorem evalB_scaleList (B : Int) (a : Nat) : ∀ r, evalB B (scaleList a r) = (a : Int) * evalB B r
  | [] => by simp [scaleList, evalB]
  | (v, c) :: xs => by simp only [scaleList, evalB, evalB_scaleList B a xs]; ring

private theorem l1R_scaleList (a : Nat) : ∀ r, l1R (scaleList a r) = a * l1R r
  | [] => by simp [scaleList, l1R]
  | (v, c) :: xs => by
    simp only [scaleList, l1R, natAdd_eq, l1R_scaleList a xs]
    have h1 : natAbsI ((a : Int) * c) = a * natAbsI c := by
      zify; rw [natAbsI_eq, natAbsI_eq, abs_mul, abs_of_nonneg (Int.natCast_nonneg a)]
    rw [h1]; ring

private theorem elimPNM_step_valid (sh : Nat) (env : List Int) (t1 t2 : PNM) (c1 c2 : Nat)
    (h1 : ValidPNM sh env t1) (h2 : ValidPNM sh env t2) :
    ValidPNM sh env (Nat.add (Nat.mul c2 t1.1) (Nat.mul c1 t2.1),
      Nat.add (Nat.mul c2 t1.2.1) (Nat.mul c1 t2.2.1),
      Nat.add (Nat.mul c2 t1.2.2) (Nat.mul c1 t2.2.2)) := by
  rcases h1 with ⟨r1, he1, hb1, hm1⟩
  rcases h2 with ⟨r2, he2, hb2, hm2⟩
  refine ⟨scaleList c2 r1 ++ scaleList c1 r2, ?_, ?_, ?_⟩
  · rw [evalR_append, evalR_scaleList, evalR_scaleList]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) he1) (mul_nonneg (Int.natCast_nonneg _) he2)
  · rw [evalB_append, evalB_scaleList, evalB_scaleList, ← hb1, ← hb2]
    simp only [natAdd_eq, natMul_eq]; push_cast; ring
  · rw [l1R_append, l1R_scaleList, l1R_scaleList]
    simp only [natAdd_eq, natMul_eq]
    exact Nat.add_le_add (Nat.mul_le_mul_left c2 hm1) (Nat.mul_le_mul_left c1 hm2)

theorem elimPNM_valid (sh mask : Nat) (env : List Int) (t1 t2 : PNM) (v : Nat)
    (h1 : ValidPNM sh env t1) (h2 : ValidPNM sh env t2) :
    ValidPNM sh env (elimPNM sh mask t1 t2 v) :=
  elimPNM_step_valid sh env t1 t2 _ _ h1 h2

private def constR : Row → Int
  | [] => 0
  | (0, c) :: xs => c + constR xs
  | (_ + 1, _) :: xs => constR xs

private def tailR : Row → Row
  | [] => []
  | (0, _) :: xs => tailR xs
  | (v + 1, c) :: xs => (v, c) :: tailR xs

private def maxVar : Row → Nat
  | [] => 0
  | (v, _) :: xs => max v (maxVar xs)

private theorem evalB_decomp (B : Int) : ∀ r, evalB B r = constR r + B * evalB B (tailR r)
  | [] => by simp [evalB, constR, tailR]
  | (0, c) :: xs => by simp only [evalB, constR, tailR, pow_zero, mul_one, evalB_decomp B xs]; ring
  | (v + 1, c) :: xs => by simp only [evalB, constR, tailR, pow_succ', evalB_decomp B xs]; ring

private theorem evalR_decomp (env : List Int) : ∀ r, evalR env r = constR r * getI env 0 + evalR env.tail (tailR r)
  | [] => by simp [evalR, constR, tailR]
  | (0, c) :: xs => by simp only [evalR, constR, tailR, evalR_decomp env xs]; ring
  | (v + 1, c) :: xs => by
    have ht : getI env (v + 1) = getI env.tail v := by cases env <;> rfl
    simp only [evalR, constR, tailR, ht, evalR_decomp env xs]; ring

private theorem const_l1_le : ∀ r, |constR r| + (l1R (tailR r) : Int) ≤ (l1R r : Int)
  | [] => by simp [constR, tailR, l1R]
  | (0, c) :: xs => by
    simp only [constR, tailR, l1R, natAdd_eq]
    have h1 := const_l1_le xs
    have h2 : |c + constR xs| ≤ |c| + |constR xs| := abs_add_le c (constR xs)
    rw [Nat.cast_add, natAbsI_eq]; linarith only [h1, h2]
  | (v + 1, c) :: xs => by
    simp only [constR, tailR, l1R, natAdd_eq]
    have h1 := const_l1_le xs
    rw [Nat.cast_add, Nat.cast_add]; linarith only [h1]

private theorem maxVar_tailR_lt : ∀ r k, maxVar r ≤ k + 1 → maxVar (tailR r) ≤ k
  | [], _, _ => Nat.zero_le _
  | (0, _) :: xs, k, h => maxVar_tailR_lt xs k (le_trans (le_max_right _ _) h)
  | (v + 1, _) :: xs, k, h => by
    simp only [tailR, maxVar] at h ⊢
    exact max_le (Nat.le_of_succ_le_succ (le_trans (le_max_left _ _) h))
      (maxVar_tailR_lt xs k (le_trans (le_max_right _ _) h))

private theorem tailR_nil_of_zero : ∀ r, maxVar r = 0 → tailR r = []
  | [], _ => rfl
  | (0, _) :: xs, h => tailR_nil_of_zero xs (by simp [maxVar] at h; exact h)
  | (v + 1, _) :: _, h => by simp [maxVar] at h

private theorem evalR_zero_of_evalB_zero (B : Int) (hB : 0 < B) :
    ∀ (k : Nat) (r : Row) (env : List Int), maxVar r ≤ k → (l1R r : Int) < B → evalB B r = 0 → evalR env r = 0
  | 0, r, env, hmv, _, hzb => by
    have ht : tailR r = [] := tailR_nil_of_zero r (Nat.eq_zero_of_le_zero hmv)
    rw [evalB_decomp B r, ht, evalB, mul_zero, add_zero] at hzb
    rw [evalR_decomp env r, ht, evalR, hzb, zero_mul, add_zero]
  | k + 1, r, env, hmv, hl1, hzb => by
    rw [evalB_decomp B r] at hzb
    have hcle := const_l1_le r
    have hc_lt : |constR r| < B := by linarith only [hcle, hl1, Int.natCast_nonneg (l1R (tailR r))]
    have hc_zero : constR r = 0 := by
      have hdiv : B ∣ constR r := ⟨-evalB B (tailR r), by linarith only [hzb]⟩
      rcases hdiv with ⟨q, hq⟩
      by_cases hq0 : q = 0
      · rw [hq0, mul_zero] at hq; exact hq
      · have hq1 : 1 ≤ |q| := Int.one_le_abs hq0
        have hba : |constR r| = B * |q| := by rw [hq, abs_mul, abs_of_pos hB]
        nlinarith only [hc_lt, hq1, hba, hB]
    rw [hc_zero, zero_add] at hzb
    have hzt : evalB B (tailR r) = 0 := (mul_eq_zero.mp hzb).resolve_left (ne_of_gt hB)
    have ht_l1 : (l1R (tailR r) : Int) < B := by linarith only [hcle, hl1, abs_nonneg (constR r)]
    have ih := evalR_zero_of_evalB_zero B hB k (tailR r) env.tail (maxVar_tailR_lt r k hmv) ht_l1 hzt
    rw [evalR_decomp env r, hc_zero, zero_mul, zero_add, ih]

theorem isContraPNM_sound (sh : Nat) (env : List Int) (h0 : getI env 0 = 1) (t : PNM)
    (ht : ValidPNM sh env t) (hc : isContraPNM (Nat.shiftLeft 1 sh) t = true) : False := by
  unfold isContraPNM at hc
  simp only [Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq, natSub_eq, natAdd_eq] at hc
  obtain ⟨⟨hPN, hleM⟩, h2MB⟩ := hc
  rcases ht with ⟨r, he, hb, hm⟩
  set B := Nat.shiftLeft 1 sh
  have hBpos : (0 : Int) < (B : Int) := by
    have : 0 < B := by dsimp only [B]; rw [natShl_eq, Nat.shiftLeft_eq, one_mul]; positivity
    exact_mod_cast this
  set C := t.2.1 - t.1
  have hCpos : 0 < C := Nat.sub_pos_of_lt hPN
  have hCeq : (C : Int) = (t.2.1 : Int) - (t.1 : Int) := by dsimp only [C]; omega
  set r' : Row := (0, (C : Int)) :: r
  have hz' : evalB (B : Int) r' = 0 := by
    simp only [r', evalB, pow_zero, mul_one, ← hb, hCeq]; ring
  have hl1' : (l1R r' : Int) < (B : Int) := by
    simp only [r', l1R, natAbsI, natAdd_eq, Nat.cast_add]
    have h1 : C ≤ t.2.2 := Nat.le_of_ble_eq_true hleM
    omega
  have her' := evalR_zero_of_evalB_zero (B : Int) hBpos (maxVar r') r' env (le_refl _) hl1' hz'
  simp only [r', evalR, h0, mul_one] at her'
  omega

theorem getP_valid (sh : Nat) (env : List Int) : ∀ (pool : List PNM) (i : Nat), AllValidP sh env pool → ValidPNM sh env (getP pool i)
  | [], _, _ => ⟨[], by simp [evalR], by simp [getP, evalB], Nat.zero_le _⟩
  | r :: _, 0, ⟨hr, _⟩ => hr
  | _ :: rs, i + 1, ⟨_, hrs⟩ => getP_valid sh env rs i hrs

theorem allValidP_append (sh : Nat) (env : List Int) : ∀ (a b : List PNM), AllValidP sh env a → AllValidP sh env b → AllValidP sh env (a ++ b)
  | [], _, _, hb => hb
  | _ :: as, b, ⟨ha, has⟩, hb => ⟨ha, allValidP_append sh env as b has hb⟩

theorem runSteps_sound (sh mask : Nat) (env : List Int) (h0 : getI env 0 = 1) :
    ∀ (n : Nat) (pool : List PNM) (acc : PNM) (s : BS),
      AllValidP sh env pool → ValidPNM sh env acc → (runSteps sh mask (Nat.shiftLeft 1 sh) pool acc n s).isSome = true → False
  | 0, _, acc, _, _, hacc, hok => by
    simp only [runSteps] at hok
    split at hok
    · exact isContraPNM_sound sh env h0 acc hacc ‹_›
    · simp at hok
  | n + 1, pool, acc, s0, hpool, hacc, hok => by
    simp only [runSteps] at hok
    split at hok
    · exact runSteps_sound sh mask env h0 n pool _ _ hpool
        (elimPNM_valid sh mask env acc _ _ hacc (getP_valid sh env pool _ hpool)) hok
    · set s := refill s0
      set a := Nat.land (Nat.shiftRight s.1 1) 127
      set b := Nat.land (Nat.shiftRight s.1 8) 127
      set v := Nat.land (Nat.shiftRight s.1 15) 31
      have hr' := elimPNM_valid sh mask env (getP pool a) (getP pool b) v
        (getP_valid sh env pool a hpool) (getP_valid sh env pool b hpool)
      exact runSteps_sound sh mask env h0 n (elimPNM sh mask (getP pool a) (getP pool b) v :: pool)
        (elimPNM sh mask (getP pool a) (getP pool b) v) (shiftBS s 20) ⟨hr', hpool⟩ hr' hok

theorem runBranchesNR_sound (sh : Nat) (env : List Int)
    (f : List PNM → BS → Option BS)
    (hf : ∀ pool s, AllValidP sh env pool → (f pool s).isSome = true → False)
    (pool : List PNM) (hpool : AllValidP sh env pool) :
    ∀ (brs : List (List NR)) (s : BS),
      (∃ br ∈ brs, AllValidNR env br) → (runBranchesNR sh f pool brs s).isSome = true → False
  | [], _, ⟨_, hmem, _⟩, _ => nomatch hmem
  | br :: brs', s, ⟨br0, hmem, hbr0⟩, hok => by
    simp only [runBranchesNR] at hok
    cases hm : f (packNRs sh br ++ pool) s with
    | none => rw [hm] at hok; simp at hok
    | some s' =>
      rw [hm] at hok
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact hf (packNRs sh br0 ++ pool) s (allValidP_append sh env _ pool (packNRs_valid sh env br0 hbr0) hpool) (by rw [hm]; rfl)
      · exact runBranchesNR_sound sh env f hf pool hpool brs' s' ⟨br0, htail, hbr0⟩ hok

theorem runBranchesR_sound (sh : Nat) (env : List Int)
    (f : List PNM → BS → Option BS)
    (hf : ∀ pool s, AllValidP sh env pool → (f pool s).isSome = true → False)
    (pool : List PNM) (hpool : AllValidP sh env pool) :
    ∀ (brs : List (List Row)) (s : BS),
      (∃ br ∈ brs, AllValid env br) → (runBranchesR sh f pool brs s).isSome = true → False
  | [], _, ⟨_, hmem, _⟩, _ => nomatch hmem
  | br :: brs', s, ⟨br0, hmem, hbr0⟩, hok => by
    simp only [runBranchesR] at hok
    cases hm : f (packRows sh br ++ pool) s with
    | none => rw [hm] at hok; simp at hok
    | some s' =>
      rw [hm] at hok
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact hf (packRows sh br0 ++ pool) s (allValidP_append sh env _ pool (packRows_valid sh env br0 hbr0) hpool) (by rw [hm]; rfl)
      · exact runBranchesR_sound sh env f hf pool hpool brs' s' ⟨br0, htail, hbr0⟩ hok

theorem runTree_sound (sh mask : Nat) (env : List Int) (h0 : getI env 0 = 1)
    (disjR : List (List (List NR)))
    (hDisj : ∀ did, ∃ br ∈ getDNR disjR did, AllValidNR env br)
    (divRow : Nat → Int → List (List Row))
    (hDiv : ∀ k val, ∃ br ∈ divRow k val, AllValid env br) :
    ∀ (d : Nat) (pool : List PNM) (s : BS),
      AllValidP sh env pool → (runTree sh mask (Nat.shiftLeft 1 sh) disjR divRow d pool s).isSome = true → False
  | 0, _, _, _, hok => by simp [runTree] at hok
  | d + 1, pool, s0, hpool, hok => by
    simp only [runTree] at hok
    split_ifs at hok with h_op0 h_op1 h_op2 h_op3
    · exact runSteps_sound sh mask env h0 _ pool _ _ hpool (getP_valid sh env pool _ hpool) hok
    · exact runBranchesNR_sound sh env (runTree sh mask (Nat.shiftLeft 1 sh) disjR divRow d)
        (fun p s hp ho => runTree_sound sh mask env h0 disjR hDisj divRow hDiv d p s hp ho)
        pool hpool (getDNR disjR _) _ (hDisj _) hok
    · set s := refill s0
      set v := Nat.land (Nat.shiftRight s.1 3) 31
      set p := decIntBS (shiftBS s 8)
      cases hm : runTree sh mask (Nat.shiftLeft 1 sh) disjR divRow d (packRow sh [(0, p.1), (v, -1)] :: pool) p.2 with
      | none => rw [hm] at hok; simp at hok
      | some s2 =>
        rw [hm] at hok
        rcases le_or_gt (getI env v) p.1 with hle | hgt
        · apply runTree_sound sh mask env h0 disjR hDisj divRow hDiv d (packRow sh [(0, p.1), (v, -1)] :: pool) p.2
          · refine ⟨packRow_valid sh env _ ?_, hpool⟩; dsimp only [evalR]; rw [h0]; omega
          · rw [hm]; rfl
        · apply runTree_sound sh mask env h0 disjR hDisj divRow hDiv d (packRow sh [(0, Int.sub (Int.neg p.1) 1), (v, 1)] :: pool) s2
          · refine ⟨packRow_valid sh env _ ?_, hpool⟩
            dsimp only [evalR]; rw [h0]
            have : Int.sub (Int.neg p.1) 1 = -p.1 - 1 := rfl
            rw [this]; omega
          · exact hok
    · exact runBranchesR_sound sh env (runTree sh mask (Nat.shiftLeft 1 sh) disjR divRow d)
        (fun p s hp ho => runTree_sound sh mask env h0 disjR hDisj divRow hDiv d p s hp ho)
        pool hpool (divRow _ _) _ (hDiv _ _) hok
    · simp at hok

end Sound

/-! ## Pure-Nat Row Tables for MixRules62 -/

def goalRowMix (d : Line53) (C : Int) (isZero : Bool) : Row := [
  (0, -1), (1, -d.k), (2, -d.r), (3, -(d.e + if isZero then 0 else d.j)), (4, -d.w),
  (7, -d.g), (8, -d.c), (9, -(d.b - d.n)), (10, -d.v), (11, -d.n), (12, -d.p),
  (13, -(d.t + 2 * d.a)), (14, d.r + d.w + 2 * d.a), (15, -d.z), (16, -d.l),
  (17, -d.x), (18, -d.s), (19, -d.a), (21, -C)
]

theorem goalRowMix_eval (d : Line53) (C : Int) (isZero : Bool)
    (k r e w a H G c b v i p T u z L xT yT M yW R : Int) :
    evalR [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] (goalRowMix d C isZero) =
    -(d.price k r e w a G c b v i p T u z L xT yT (if isZero then 0 else e) + C * yW) - 1 := by
  unfold goalRowMix
  cases isZero <;> dsimp [evalR, getI, Line53.price, Line53.val] <;> ring

def levRowsNR (pLo : Nat) (isEq : Bool) : List NR :=
  if isEq then [([(6,1)],[(0,pLo)]), ([(0,pLo)],[(6,1)])] else [([(6,1)],[(0,pLo)])]

def baseUbaNR : List NR := [([(2,1)],[(3,1)]),([(14,1)],[]),([(0,1)],[(14,1)]),([(13,1)],[(14,2)]),([(0,1)],[(10,1),(14,1)]),([(5,1)],[(10,1),(14,3)]),([(1,1),(11,1)],[(14,1)]),([(2,1),(11,1)],[(14,2)]),([(2,1),(11,1)],[(3,1),(14,1)]),([(19,1)],[]),([(5,1)],[(19,1)]),([(0,1),(19,1)],[(5,1)]),([(6,1),(8,1)],[(7,1)]),([(0,170),(2,40),(4,20),(11,155),(12,3),(13,24),(14,12)],[(1,40)]),([(8,1)],[]),([(15,1)],[]),([(6,1),(16,1)],[]),([(11,1)],[(9,1)]),([(10,1)],[]),([(11,1)],[]),([(1,2),(11,3)],[(4,1),(9,1),(10,4)]),([(0,1)],[(3,1)]),([(6,2),(17,1)],[]),([(3,1)],[]),([(0,1)],[(10,1),(11,1)]),([(13,1)],[]),([(9,1)],[]),([(12,1)],[]),([(2,1)],[]),([(0,1),(2,2),(11,1)],[(5,1)]),([(5,1)],[]),([(0,34),(4,4),(11,31),(12,1)],[(1,8),(3,1),(5,1)]),([(1,4),(2,1),(11,6)],[(4,2)]),([(1,1),(11,1)],[]),([(2,2),(11,2)],[(19,1)]),([(6,1)],[(0,16)])]
def noGNR : List NR := [([(7,1)],[]),([],[(7,1)]),([(0,1)],[(3,1),(10,1),(11,1)]),([(2,1)],[(3,1),(10,2),(14,2)]),([(2,1),(11,1)],[(3,1),(4,1),(10,2)]),([(1,1),(11,1)],[(10,2)]),([(1,1),(4,1),(11,1)],[]),([(5,1),(11,2)],[(4,2)])]
def outsideNR : List NR := [([(7,1)],[(6,1)]),([(3,1)],[(10,1),(11,1)]),([(2,1)],[(4,1)]),([(1,2),(2,1),(11,4)],[(3,1),(4,2),(9,1),(10,4)]),([(2,1)],[(7,1)]),([(2,1)],[(3,1),(6,1)]),([(0,104),(2,40),(4,20),(11,155),(12,3),(13,24),(14,12)],[(1,40)])]
def mixNearBaseNR : List NR := [([(7,1)],[(6,1)]),([(3,1)],[(10,1),(11,1)]),([(1,1),(4,1)],[(2,1)]),([(2,1)],[(1,1),(4,1)]),([(2,2),(11,3)],[(4,3),(10,4)]),([(2,1)],[(10,2)]),([(16,1)],[]),([(6,1),(17,1)],[]),([(6,1),(16,1)],[(20,1)]),([(6,2),(17,1)],[(20,1)]),([(6,1),(16,1)],[(22,1)]),([(6,2),(17,1)],[(22,1)])]
def peakBaseNR : List NR := [([(7,1)],[(6,1)]),([(3,1)],[(10,1),(11,1)]),([(4,1)],[(0,1),(2,1)]),([(2,1),(4,1)],[(5,1),(7,2)]),([(5,1),(7,2)],[(2,1),(4,1)]),([(2,2),(11,1)],[(4,1),(10,4)]),([(0,2),(2,4),(7,4),(11,5)],[(3,2),(4,5)]),([(2,6),(11,3)],[(3,1),(5,3),(7,4)]),([(1,2),(5,1),(11,4)],[(3,1),(4,1),(9,2),(10,4)]),([(0,104),(2,40),(4,20),(11,155),(12,3),(13,24),(14,12)],[(1,40)])]
def d_vCases : List (List NR) := [
  [([],[(10,1)])],
  [([(10,1)],[(0,1)]),([(0,1)],[(10,1)]),([(5,1)],[(0,1)]),([(0,1)],[(5,1)]),([(2,1)],[(0,1)]),([(1,2)],[(0,4),(4,1)]),([],[(13,1)]),([],[(14,1)])]
]
def d_vCasesZero : List (List NR) := [
  [([],[(10,1)])],
  [([(10,1)],[(0,1)]),([(0,1)],[(10,1)]),([(5,1)],[(0,1)]),([(0,1)],[(5,1)]),([(2,1)],[(0,2)]),([(1,2)],[(0,4),(4,1)]),([],[(13,1)]),([],[(14,1)]),([(3,1)],[]),([],[(3,1)]),([],[(4,1)])]
]
def d_vCasesNear : List (List NR) := [
  [([],[(10,1)])],
  [([(10,1)],[(0,1)]),([(0,1)],[(10,1)]),([(5,1)],[(0,1)]),([(0,1)],[(5,1)]),([(2,1)],[(0,2)]),([(1,2)],[(0,4),(4,1)]),([],[(13,1)]),([],[(14,1)])]
]
def d_uCases : List (List NR) := [
  [([],[(14,1)])],
  [([(14,1)],[(0,1)]),([(13,1)],[(0,2)]),([(5,1)],[(0,3)]),([(2,1),(11,1)],[(0,2)]),([(1,1),(11,1)],[(0,1)])]
]
def d_fix : List (List NR) := [
  [([],[(13,1)])],
  [([(13,1)],[(0,2)]),([],[(10,1)]),([(4,20),(12,1),(13,18)],[(1,40),(3,5),(5,5),(14,10)])]
]
def d_cash67 : List (List NR) := [
  [([],[(13,1)])],
  [([(13,1)],[(0,2)]),([(0,28),(4,20),(12,1),(13,4)],[(1,40),(3,5),(5,5),(11,48),(14,10)])]
]
def d_ucJ : List (List NR) := [
  [([(13,1)],[(0,2)]),([(4,20),(12,1),(13,18)],[(1,40),(3,5),(5,5),(14,10)])],
  [([],[(13,1)]),([(5,1)],[(1,1),(4,2)])],
  [([],[(13,1)]),([(1,1),(4,2)],[(0,1),(5,1)]),([(5,2)],[(2,1),(4,2)]),([(0,76),(4,20),(5,10),(10,20),(11,2),(12,2)],[(1,40),(3,5)])],
  [([],[(13,1)]),([(1,1),(4,2)],[(0,1),(5,1)]),([(5,2)],[(2,1),(4,2)]),([(0,76),(5,30),(11,42),(12,2)],[(1,40),(3,5),(4,60)])],
  [([],[(13,1)]),([(1,1),(4,2)],[(0,1),(5,1)]),([(5,2)],[(2,1),(4,2)]),([(0,76),(2,60),(4,20),(11,42),(12,2)],[(1,40),(3,5),(5,30)])],
  [([],[(13,1)]),([(1,1),(4,2)],[(0,1),(5,1)]),([(5,2)],[(2,1),(4,2)]),([(0,46),(5,80),(11,42),(12,2)],[(1,40),(2,40),(3,5),(4,100)])],
  [([],[(13,1)]),([(1,1),(4,2)],[(0,1),(5,1)]),([(5,2)],[(2,1),(4,2)]),([(0,36),(5,70),(11,42),(12,2)],[(1,40),(2,40),(3,5),(4,80)])]
]
def d_neg : List (List NR) := [
  [([(4,1)],[])],
  [([],[(0,1),(4,1)]),([(1,1),(4,1)],[(10,1)])]
]
def d_noGPay : List (List NR) := [
  [([(0,33),(4,4),(11,31)],[(1,8),(3,1),(5,1)])],
  [([(13,1)],[(0,2)]),([(4,20),(12,1),(13,18)],[(1,40),(3,5),(5,5),(14,10)])],
  [([(0,104),(2,40),(4,20),(11,93),(12,3)],[(1,40),(3,5),(5,15)])]
]
def d_bucket : List (List NR) := [
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)])],
  [([(6,2)],[(7,1)]),([(7,1)],[(6,2)]),([(7,1)],[(8,1)]),([(8,1)],[(7,1)])],
  [([(6,3)],[(7,1)]),([(7,1)],[(6,3)]),([(8,3)],[(7,2)])],
  [([(7,1)],[(6,4)]),([(8,1)],[(6,4)])]
]
def d_ubv : List (List NR) := [
  [([(13,1)],[(0,2)]),([(4,20),(12,1),(13,18)],[(1,40),(3,5),(5,5),(14,10)])],
  [([],[(13,1)]),([(2,2),(3,1)],[(4,1),(5,1)]),([(0,1),(2,2),(11,2)],[(3,2),(4,1),(5,1),(10,1)]),([(0,51),(2,40),(11,42),(12,2)],[(1,40),(5,10)])],
  [([],[(13,1)]),([(3,3),(10,1)],[(0,2),(11,2)]),([(3,2),(4,1),(5,1),(10,1)],[(0,1),(2,2),(11,2)]),([(0,31),(3,40),(4,20),(5,10),(10,20),(11,2),(12,2)],[(1,40)])],
  [([],[(13,1)]),([(4,1),(5,1)],[(0,1),(2,2),(3,1)]),([(0,1),(11,2)],[(3,3),(10,1)]),([(0,25),(4,20),(11,21),(12,1)],[(1,40),(3,40),(5,5)]),([(0,51),(2,40),(11,42),(12,2)],[(1,40),(5,10)])],
  [([],[(13,1)]),([(4,1),(5,1)],[(0,1),(2,2),(3,1)]),([(0,1),(11,2)],[(3,3),(10,1)]),([(0,25),(4,20),(11,21),(12,1)],[(1,40),(3,40),(5,5)]),([(0,31),(3,40),(4,20),(5,10),(10,20),(11,2),(12,2)],[(1,40)])]
]
def d_ueM : List (List NR) := [
  [([(13,1)],[(0,2)]),([(4,20),(12,1),(13,18)],[(1,40),(3,5),(5,5),(14,10)])],
  [([(0,1)],[(5,1)])],
  [([],[(13,1)]),([(5,1)],[(0,2)]),([(0,1),(2,2),(11,2)],[(3,2),(4,1),(5,1),(10,1)]),([(0,41),(2,40),(11,42),(12,2)],[(1,40),(5,10)])],
  [([],[(13,1)]),([(5,1)],[(0,2)]),([(3,2),(4,1),(5,1),(10,1)],[(0,1),(2,2),(11,2)]),([(0,21),(3,40),(4,20),(5,10),(10,20),(11,2),(12,2)],[(1,40)])]
]
def d_uBVI : List (List NR) := [
  [([(13,1)],[(0,2)])],
  [([(11,1)],[(0,1)])],
  [([(0,1)],[(5,1)])],
  [([(3,1)],[]),([],[(3,1)])],
  [([(2,2)],[(4,1),(5,1)])],
  [([(0,152),(2,90),(12,4)],[(1,80),(4,5),(5,40)])]
]
def d_zero66 : List (List NR) := [
  [([(13,1)],[(0,2)])],
  [([(5,1)],[(1,1),(4,2)])],
  [([],[(3,1)])],
  [([(2,2)],[(5,1)])]
]
def d_zero67 : List (List NR) := [
  [([(13,1)],[(0,2)])],
  [([(5,1)],[(1,1),(4,2)])],
  [([(0,76),(4,20),(5,10),(10,20),(11,2),(12,2)],[(1,40),(3,50)])],
  [([(0,76),(5,30),(11,42),(12,2)],[(1,40),(3,30),(4,60)]),([(0,76),(2,20),(5,10),(11,42),(12,2)],[(1,40),(3,30),(4,20)])],
  [([(0,76),(2,60),(4,20),(11,42),(12,2)],[(1,40),(3,50),(5,30)])],
  [([(0,456),(2,160),(5,40),(11,272),(12,12)],[(1,240),(3,200),(4,120)])],
  [([(0,892),(2,320),(5,40),(11,504),(12,24)],[(1,480),(3,400),(4,160)])]
]
def d_ucM : List (List NR) := [
  [([(13,1)],[(0,2)])],
  [([(5,1)],[(1,1),(4,2)])],
  [([(0,1)],[(5,1)])],
  [([(0,66),(4,20),(5,10),(10,20),(11,2),(12,2)],[(1,40),(3,50)])],
  [([(0,66),(5,30),(11,42),(12,2)],[(1,40),(3,30),(4,60)]),([(0,66),(2,20),(5,10),(11,42),(12,2)],[(1,40),(3,30),(4,20)])],
  [([(0,66),(2,60),(4,20),(11,42),(12,2)],[(1,40),(3,50),(5,30)])],
  [([(0,396),(2,160),(5,40),(11,272),(12,12)],[(1,240),(3,200),(4,120)])],
  [([(0,772),(2,320),(5,40),(11,504),(12,24)],[(1,480),(3,400),(4,160)])]
]
def d_farHf : List (List NR) := [
  [([(2,1),(11,1)],[(7,2)])],
  [([(2,1),(4,1)],[(5,1),(7,2)])]
]
def d_farHp : List (List NR) := [
  [([(2,4),(6,1)],[(1,4),(4,4)])],
  [([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(16,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,3)])]
]
def d_farNeg : List (List NR) := [
  [([(1,1),(4,1)],[(2,1)])],
  [([(1,1),(4,2)],[(5,1),(7,2)])],
  [([(1,2),(4,2),(11,1)],[(2,1),(7,2)])]
]
def d_far1 : List (List NR) := [
  [([(2,4),(6,1)],[(0,1),(1,4),(4,4)])],
  [([(1,4),(4,4)],[(0,1),(2,4),(6,1)])],
  [([(17,1)],[])],
  [([(7,1)],[(6,2)])]
]
def d_nearNu : List (List NR) := [
  [([(2,4),(4,4),(20,1)],[(5,4),(7,8)])],
  [([(2,2),(11,2),(20,1)],[(7,4)])]
]
def d_nearUca : List (List NR) := [
  [([(7,4)],[(6,1),(20,1)])],
  [([(16,1)],[(7,4)]),([(20,1)],[(7,4)])]
]
def d_nearNu2 : List (List NR) := [
  [([(2,4),(4,4),(22,1)],[(5,4),(7,8)])],
  [([(2,2),(11,2),(22,1)],[(7,4)])]
]
def d_nearUca2 : List (List NR) := [
  [([(7,4)],[(6,1),(22,1)])],
  [([(16,1)],[(7,4)]),([(22,1)],[(7,4)])]
]
def d_hb2 : List (List NR) := [
  [([(6,2)],[(0,1),(7,1)])],
  [([(7,1)],[(0,1),(6,2)])],
  [([(2,4),(6,9)],[(1,4),(4,4)])],
  [([(1,4),(4,4)],[(2,4),(6,10)]),([(2,4),(6,10)],[(1,4),(4,4)]),([(16,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,11)])]
]
def d_hb3 : List (List NR) := [
  [([(6,3)],[(0,1),(7,1)])],
  [([(7,1)],[(0,1),(6,3)])],
  [([(2,4),(6,15)],[(1,4),(4,4)])],
  [([(1,4),(4,4)],[(2,4),(6,16)]),([(2,4),(6,16)],[(1,4),(4,4)]),([(16,1)],[]),([(6,1),(17,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,17)])]
]
def d_mixZeroPsi : List (List NR) := [
  [([(1,1),(4,1)],[(2,1)]),([(2,1)],[(1,1),(4,1)]),([(16,1)],[]),([(17,1)],[]),([(18,1)],[]),([(21,1)],[])],
  [([(1,1),(4,1)],[(2,1)]),([(2,1)],[(1,1),(4,1)]),([(16,1)],[]),([(17,1)],[]),([(18,1)],[]),([(15,1)],[(6,1)]),([(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(6,3),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(15,1)],[(6,1)]),([(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(6,8),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,3)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4),(6,1)],[(2,4)]),([(2,4)],[(1,4),(4,4),(6,1)]),([(6,1),(17,1)],[]),([(2,12),(18,1)],[(1,12),(4,12)]),([(6,2),(21,1)],[])],
  [([(1,4),(4,4),(6,1)],[(2,4)]),([(2,4)],[(1,4),(4,4),(6,1)]),([(15,1)],[(6,1)]),([(2,12),(18,1)],[(1,12),(4,12)]),([(21,1)],[])],
  [([(2,4)],[(1,4),(4,4),(6,2)]),([(2,12),(18,1)],[(1,12),(4,12)]),([(2,4),(6,6),(21,1)],[(1,4),(4,4)])]
]
def d_mixFarPsi : List (List NR) := [
  [([(2,4)],[(1,4),(4,4)]),([(2,12),(6,12),(18,1)],[(1,12),(4,12)]),([(2,4),(6,6),(21,1)],[(1,4),(4,4)])],
  [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(16,1)],[]),([(2,12),(6,15),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,3)]),([(2,4),(6,4)],[(1,4),(4,4)]),([(2,12),(6,15),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,5)]),([(2,4),(6,6)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,7)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])]
]
def d_mixNearPsi : List (List NR) := [
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,1)],[(20,1)]),([(6,5),(18,1)],[]),([(6,4),(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,2)],[(20,1)]),([(16,1)],[(6,2)]),([(17,1)],[]),([(18,1)],[(6,2)]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,3)],[(20,1)]),([(16,1)],[(6,2)]),([(17,1)],[(6,1)]),([(18,1)],[(6,9)]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(16,1)],[(6,4)]),([(17,1)],[(6,3)]),([(18,1)],[(6,9)]),([(21,1)],[(6,6)])],
  [([(7,1)],[(6,2)]),([(6,3),(18,1)],[(20,3)]),([(6,2),(21,1)],[(22,2)])]
]
def d_mixMainPsi : List (List NR) := [
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4)]),([(2,4)],[(1,4),(4,4)]),([(16,1)],[]),([(6,1),(17,1)],[]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(17,1)],[]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(16,1)],[]),([(6,9),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,3)]),([(2,4),(6,3)],[(1,4),(4,4)]),([(6,6),(18,1)],[]),([(6,4),(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,4)]),([(2,4),(6,4)],[(1,4),(4,4)]),([(16,1)],[]),([(6,1),(17,1)],[]),([(6,3),(18,1)],[]),([(6,2),(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,5)]),([(2,4),(6,5)],[(1,4),(4,4)]),([(17,1)],[]),([(18,1)],[]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,6)]),([(2,4),(6,6)],[(1,4),(4,4)]),([(16,1)],[]),([(6,4),(18,1)],[]),([(6,3),(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,7)]),([(2,4),(6,7)],[(1,4),(4,4)]),([(6,12),(18,1)],[]),([(6,8),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,8)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(6,2)],[(7,1)]),([(7,1)],[(6,2)]),([(7,1)],[(8,1)]),([(8,1)],[(7,1)]),([(6,3),(18,1)],[]),([(6,2),(21,1)],[])],
  [([(6,3)],[(7,1)]),([(7,1)],[(6,3)]),([(8,3)],[(7,2)]),([(6,3),(18,1)],[]),([(6,2),(21,1)],[])],
  [([(7,1)],[(6,4)]),([(8,1)],[(6,4)]),([(6,3),(18,1)],[]),([(6,2),(21,1)],[])]
]
def d_mixZeroAux : List (List NR) := [
  [([(1,1),(4,1)],[(2,1)]),([(2,1)],[(1,1),(4,1)]),([(16,1)],[]),([(17,1)],[]),([(18,1)],[]),([(21,1)],[])],
  [([(1,1),(4,1)],[(2,1)]),([(2,1)],[(1,1),(4,1)]),([(16,1)],[]),([(17,1)],[]),([(18,1)],[]),([(15,1)],[(6,1)]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(6,4),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(15,1)],[(6,1)]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(6,8),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,3)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4),(6,1)],[(2,4)]),([(2,4)],[(1,4),(4,4),(6,1)]),([(6,1),(17,1)],[]),([(2,12),(18,1)],[(1,12),(4,12)]),([(6,4),(21,1)],[])],
  [([(1,4),(4,4),(6,1)],[(2,4)]),([(2,4)],[(1,4),(4,4),(6,1)]),([(15,1)],[(6,1)]),([(2,12),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])],
  [([(2,4)],[(1,4),(4,4),(6,2)]),([(2,12),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])]
]
def d_mixFarAux : List (List NR) := [
  [([(2,4)],[(1,4),(4,4)]),([(2,12),(6,12),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(16,1)],[]),([(2,12),(6,15),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,3)]),([(2,4),(6,4)],[(1,4),(4,4)]),([(2,12),(6,15),(18,1)],[(1,12),(4,12)]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,5)]),([(2,4),(6,6)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,7)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])]
]
def d_mixNearAux : List (List NR) := [
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,1)],[(20,1)]),([(6,5),(18,1)],[]),([(6,2),(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,2)],[(20,1)]),([(16,1)],[(6,2)]),([(17,1)],[]),([(18,1)],[(6,2)]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,3)],[(20,1)]),([(16,1)],[(6,2)]),([(17,1)],[(6,1)]),([(18,1)],[(6,9)]),([(21,1)],[(6,3)])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(16,1)],[(6,4)]),([(17,1)],[(6,3)]),([(18,1)],[(6,9)]),([(21,1)],[(6,15)])],
  [([(7,1)],[(6,2)]),([(6,3),(18,1)],[(20,3)]),([(6,4),(21,1)],[(22,2)])]
]
def d_mixMainAux : List (List NR) := [
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4)]),([(2,4)],[(1,4),(4,4)]),([(16,1)],[]),([(6,1),(17,1)],[]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(17,1)],[]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(16,1)],[]),([(6,9),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,3)]),([(2,4),(6,3)],[(1,4),(4,4)]),([(6,6),(18,1)],[]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,4)]),([(2,4),(6,4)],[(1,4),(4,4)]),([(16,1)],[]),([(6,1),(17,1)],[]),([(6,3),(18,1)],[]),([(21,1)],[(6,3)])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,5)]),([(2,4),(6,5)],[(1,4),(4,4)]),([(17,1)],[]),([(18,1)],[]),([(6,2),(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,6)]),([(2,4),(6,6)],[(1,4),(4,4)]),([(16,1)],[]),([(6,4),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,7)]),([(2,4),(6,7)],[(1,4),(4,4)]),([(6,12),(18,1)],[]),([(6,8),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,8)]),([(6,12),(18,1)],[]),([(6,6),(21,1)],[])],
  [([(6,2)],[(7,1)]),([(7,1)],[(6,2)]),([(7,1)],[(8,1)]),([(8,1)],[(7,1)]),([(6,3),(18,1)],[]),([(6,4),(21,1)],[])],
  [([(6,3)],[(7,1)]),([(7,1)],[(6,3)]),([(8,3)],[(7,2)]),([(6,3),(18,1)],[]),([(6,4),(21,1)],[])],
  [([(7,1)],[(6,4)]),([(8,1)],[(6,4)]),([(6,3),(18,1)],[]),([(6,4),(21,1)],[])]
]
def d_mixZeroSkip : List (List NR) := [
  [([(1,1),(4,1)],[(2,1)]),([(2,1)],[(1,1),(4,1)]),([(16,1)],[]),([(17,1)],[]),([(18,1)],[]),([(21,1)],[])],
  [([(1,1),(4,1)],[(2,1)]),([(2,1)],[(1,1),(4,1)]),([(16,1)],[]),([(17,1)],[]),([(18,1)],[]),([(15,1)],[(6,1)]),([(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(15,1)],[(6,1)]),([(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(6,8),(18,1)],[]),([(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,3)]),([(6,12),(18,1)],[]),([(21,1)],[])],
  [([(1,4),(4,4),(6,1)],[(2,4)]),([(2,4)],[(1,4),(4,4),(6,1)]),([(6,1),(17,1)],[]),([(2,12),(18,1)],[(1,12),(4,12)]),([(21,1)],[])],
  [([(1,4),(4,4),(6,1)],[(2,4)]),([(2,4)],[(1,4),(4,4),(6,1)]),([(15,1)],[(6,1)]),([(2,12),(18,1)],[(1,12),(4,12)]),([(21,1)],[])],
  [([(2,4)],[(1,4),(4,4),(6,2)]),([(2,12),(18,1)],[(1,12),(4,12)]),([(21,1)],[])]
]
def d_mixFarSkip : List (List NR) := [
  [([(2,4)],[(1,4),(4,4)]),([(2,12),(6,12),(18,1)],[(1,12),(4,12)]),([(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(6,12),(18,1)],[]),([(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(16,1)],[]),([(2,12),(6,15),(18,1)],[(1,12),(4,12)]),([(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,3)]),([(2,4),(6,4)],[(1,4),(4,4)]),([(2,12),(6,15),(18,1)],[(1,12),(4,12)]),([(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,5)]),([(2,4),(6,6)],[(1,4),(4,4)]),([(6,4),(18,1)],[]),([(21,1)],[])],
  [([(1,4),(4,4)],[(2,4),(6,7)]),([(6,12),(18,1)],[]),([(21,1)],[])]
]
def d_mixNearSkip : List (List NR) := [
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,1)],[(20,1)]),([(6,5),(18,1)],[]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,2)],[(20,1)]),([(16,1)],[(6,2)]),([(17,1)],[]),([(18,1)],[(6,2)]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(6,3)],[(20,1)]),([(16,1)],[(6,2)]),([(17,1)],[(6,1)]),([(18,1)],[(6,9)]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(16,1)],[(6,4)]),([(17,1)],[(6,3)]),([(18,1)],[(6,9)]),([(21,1)],[])],
  [([(7,1)],[(6,2)]),([(6,3),(18,1)],[(20,3)]),([(21,1)],[])]
]
def d_mixMainSkip : List (List NR) := [
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4)]),([(2,4)],[(1,4),(4,4)]),([(16,1)],[]),([(6,1),(17,1)],[]),([(6,12),(18,1)],[]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,1)]),([(2,4),(6,1)],[(1,4),(4,4)]),([(17,1)],[]),([(6,12),(18,1)],[]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,2)]),([(2,4),(6,2)],[(1,4),(4,4)]),([(16,1)],[]),([(6,9),(18,1)],[]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,3)]),([(2,4),(6,3)],[(1,4),(4,4)]),([(6,6),(18,1)],[]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,4)]),([(2,4),(6,4)],[(1,4),(4,4)]),([(16,1)],[]),([(6,1),(17,1)],[]),([(6,3),(18,1)],[]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,5)]),([(2,4),(6,5)],[(1,4),(4,4)]),([(17,1)],[]),([(18,1)],[]),([(21,1)],[])],
  [([],[(0,1)])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,7)]),([(2,4),(6,7)],[(1,4),(4,4)]),([(6,12),(18,1)],[]),([(6,8),(18,1)],[]),([(21,1)],[])],
  [([(6,1)],[(7,1)]),([(7,1)],[(6,1)]),([(1,4),(4,4)],[(2,4),(6,8)]),([(6,12),(18,1)],[]),([(21,1)],[])],
  [([(6,2)],[(7,1)]),([(7,1)],[(6,2)]),([(7,1)],[(8,1)]),([(8,1)],[(7,1)]),([(6,3),(18,1)],[]),([(21,1)],[])],
  [([(6,3)],[(7,1)]),([(7,1)],[(6,3)]),([(8,3)],[(7,2)]),([(6,3),(18,1)],[]),([(21,1)],[])],
  [([(7,1)],[(6,4)]),([(8,1)],[(6,4)]),([(6,3),(18,1)],[]),([(21,1)],[])]
]

def d_mixZero (sel : FifthJet.Trial) : List (List NR) :=
  match sel with | .psi => d_mixZeroPsi | .aux => d_mixZeroAux | .skip => d_mixZeroSkip
def d_mixFar (sel : FifthJet.Trial) : List (List NR) :=
  match sel with | .psi => d_mixFarPsi | .aux => d_mixFarAux | .skip => d_mixFarSkip
def d_mixNear (sel : FifthJet.Trial) : List (List NR) :=
  match sel with | .psi => d_mixNearPsi | .aux => d_mixNearAux | .skip => d_mixNearSkip
def d_mixMain (sel : FifthJet.Trial) : List (List NR) :=
  match sel with | .psi => d_mixMainPsi | .aux => d_mixMainAux | .skip => d_mixMainSkip

def disjMixZeroL (sel : FifthJet.Trial) : List (List (List NR)) :=
  [d_vCasesZero, d_uCases, d_fix, d_cash67, d_ucJ, d_neg, d_noGPay, d_zero66, d_zero67, d_ucM, d_mixZero sel]
def disjMixFarL (sel : FifthJet.Trial) : List (List (List NR)) :=
  [d_vCases, d_uCases, d_fix, d_cash67, d_bucket, d_farHf, d_farHp, d_mixFar sel, d_farNeg, d_far1]
def disjMixNearL (sel : FifthJet.Trial) : List (List (List NR)) :=
  [d_vCasesNear, d_uCases, d_fix, d_cash67, d_bucket, d_nearNu, d_nearUca, d_mixNear sel, d_nearNu2, d_nearUca2]
def disjMixMainL (sel : FifthJet.Trial) : List (List (List NR)) :=
  [d_vCases, d_uCases, d_fix, d_cash67, d_bucket, d_ubv, d_ueM, d_uBVI, d_mixMain sel, d_hb2, d_hb3]

def divRowMix (hasHb0 hasHigh : Bool) (k : Nat) (val : Int) : List (List Row) :=
  match k with
  | 0 => [[[(0, 2*val), (2, -1), (3, 1)]], [[(0, -2*(val+1)), (2, 1), (3, -1)]]]
  | 1 => [[[(0, 4*val), (13, -1), (14, 2)]], [[(0, -4*(val+1)), (13, 1), (14, -2)]]]
  | 2 => [[[(0, 16*val), (6, -1)]], [[(0, -16*(val+1)), (6, 1)]]]
  | 3 => [[[(0, 2*val), (19, -1)]], [[(0, -2*(val+1)), (19, 1)]]]
  | 4 => if hasHb0 then [[[(1, -4), (2, 4), (4, -4), (6, val)]], [[(1, 4), (2, -4), (4, 4), (6, -(val+1))]]] else [[]]
  | 5 => [[[(0, 4*val), (1, -1), (2, 1), (4, -1)]], [[(0, -4*(val+1)), (1, 1), (2, -1), (4, 1)]]]
  | 6 => [[[(0, 2*val), (1, -1), (3, 1), (4, -1)]], [[(0, -2*(val+1)), (1, 1), (3, -1), (4, 1)]]]
  | 7 => if hasHigh then [[[(0, 4*val), (2, 1), (3, -2), (4, -1), (5, 1)]], [[(0, -4*(val+1)), (2, -1), (3, 2), (4, 1), (5, -1)]]] else [[]]
  | 8 => [[[(0, 2*val), (2, -3), (3, 1), (7, 2)]], [[(0, -2*(val+1)), (2, 3), (3, -1), (7, -2)]]]
  | 9 => if hasHigh then [[[(0, 4*val), (1, -1), (3, -2), (5, -1)]], [[(0, -4*(val+1)), (1, 1), (3, 2), (5, 1)]]] else [[]]
  | 10 => if hasHigh then [[[(0, 2*val), (2, 2), (3, -3), (4, -1), (5, 1)]], [[(0, -2*(val+1)), (2, -2), (3, 3), (4, 1), (5, -1)]]] else [[]]
  | 11 => [[[(0, 2*val), (2, -1), (3, 1), (7, 1)]], [[(0, -2*(val+1)), (2, 1), (3, -1), (7, -1)]]]
  | 12 => [[[(0, 16*val), (7, -1)]], [[(0, -16*(val+1)), (7, 1)]]]
  | _ => [[]]

def checkSec (sh : Nat) (disjR : List (List (List NR))) (divRow : Nat → Int → List (List Row))
    (g : Row) (secNR : List NR) (pLo : Nat) (isEq : Bool) (ws : List Nat) : Bool :=
  let B := Nat.shiftLeft 1 sh
  let mask := Nat.sub B 1
  let pool := packRow sh g :: (packNRs sh secNR ++ packNRs sh (levRowsNR pLo isEq ++ baseUbaNR))
  (runTree sh mask B disjR divRow 48 pool (0, 0, ws)).isSome

def checkMixRules62 (sel : FifthJet.Trial) (shZ shF shN shM : Nat) (pLo : Nat) (isEq : Bool) (d : Line53) (C : Int)
    (cz cf cn cm : List Nat) : Bool :=
  checkSec shZ (disjMixZeroL sel) (divRowMix true false) (goalRowMix d C true) noGNR pLo isEq cz &&
  checkSec shF (disjMixFarL sel) (divRowMix true false) (goalRowMix d C false) outsideNR pLo isEq cf &&
  checkSec shN (disjMixNearL sel) (divRowMix false false) (goalRowMix d C false) mixNearBaseNR pLo isEq cn &&
  checkSec shM (disjMixMainL sel) (divRowMix true true) (goalRowMix d C false) peakBaseNR pLo isEq cm

section Bridge

private theorem m0 {α : Type} {a : α} {l : List α} : a ∈ a :: l := .head _
private theorem mt {α : Type} {a b : α} {l : List α} (h : a ∈ l) : a ∈ b :: l := .tail _ h

private theorem allValidNR_append (env : List Int) : ∀ (a b : List NR), AllValidNR env a → AllValidNR env b → AllValidNR env (a ++ b)
  | [], _, _, hb => hb
  | _ :: as, b, ⟨ha, has⟩, hb => ⟨ha, allValidNR_append env as b has hb⟩

private theorem baseUbaNR_ok {k r e w a H G c b v i p T u z L xT yT M yW R : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) :
    AllValidNR [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] baseUbaNR := by
  obtain ⟨⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33⟩ := h.udq
  have h34 := h.oddLimit; have h35 := h.q.hH
  dsimp only [baseUbaNR, AllValidNR, evalNR, evalPos, getI]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
         by omega,by omega,by omega,by omega,trivial⟩

private theorem levNR_ok {k r e w a H G c b v i p T u z L xT yT M yW R P : Int} {pLo : Nat} {isEq : Bool}
    (hlev : ubJ P H) (hp : if isEq then P = (pLo : Int) ∧ P ≠ 2048 else (pLo : Int) ≤ P) :
    AllValidNR [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] (levRowsNR pLo isEq) := by
  unfold levRowsNR ubJ at *
  cases isEq
  · simp only [Bool.false_eq_true, ↓reduceIte] at *; dsimp only [AllValidNR, evalNR, evalPos, getI]
    split at hlev <;> exact ⟨by omega, trivial⟩
  · simp only [↓reduceIte] at *; dsimp only [AllValidNR, evalNR, evalPos, getI]
    rw [if_neg hp.2] at hlev
    exact ⟨by omega, by omega, trivial⟩

private theorem divMix_ok {k r e w a H G c b v i p T u z L xT yT M yW R : Int} {hasHb0 hasHigh : Bool}
    (h : uba k r e w a H G c b v i p T u z L xT)
    (hhb0 : hasHb0 = true → H ∣ 4 * (k - r + w))
    (hh4 : 4 ∣ k - r + w)
    (hhi : hasHigh = true → w = 2 * G + a - r)
    (dk : Nat) (val : Int) :
    ∃ br ∈ divRowMix hasHb0 hasHigh dk val,
      AllValid [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  have hH : 0 < H := by have := h.q.hH; omega
  have hhp : 2 ∣ r - e := by have := h.q.hp; omega
  have hg16 : 16 ∣ G := dvd_trans h.hd h.hg
  match dk with
  | 0 =>
    rcases h.byR74 val with hL | hR
    · exact ⟨_, m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
    · exact ⟨_, mt m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
  | 1 =>
    rcases h.byT74 val with hL | hR
    · exact ⟨_, m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
    · exact ⟨_, mt m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
  | 2 =>
    rcases h.byH74 val with hL | hR
    · exact ⟨_, m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
    · exact ⟨_, mt m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
  | 3 =>
    rcases byA74 a val with hL | hR
    · exact ⟨_, m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
    · exact ⟨_, mt m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
  | 4 =>
    cases hasHb0
    · exact ⟨[], m0, trivial⟩
    · rcases ubV (hhb0 rfl) hH val with hL | hR
      · exact ⟨_, m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by linarith only [hL], trivial⟩⟩
      · exact ⟨_, mt m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by linarith only [hR], trivial⟩⟩
  | 5 =>
    rcases ubV hh4 (by decide : (0 : Int) < 4) val with hL | hR
    · exact ⟨_, m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
    · exact ⟨_, mt m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
  | 6 =>
    have hd : 2 ∣ k + w - e := by omega
    rcases ubV hd (by decide : (0 : Int) < 2) val with hL | hR
    · exact ⟨_, m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
    · exact ⟨_, mt m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
  | 7 =>
    cases hasHigh
    · exact ⟨[], m0, trivial⟩
    · have heq := hhi rfl
      have hd : 4 ∣ w - r - a + 2 * e := by omega
      rcases ubV hd (by decide : (0 : Int) < 4) val with hL | hR
      · exact ⟨_, m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
      · exact ⟨_, mt m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
  | 8 =>
    have hd : 2 ∣ 3 * r - 2 * G - e := by omega
    rcases ubV hd (by decide : (0 : Int) < 2) val with hL | hR
    · exact ⟨_, m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
    · exact ⟨_, mt m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
  | 9 =>
    cases hasHigh
    · exact ⟨[], m0, trivial⟩
    · have heq := hhi rfl
      have hd : 4 ∣ k + a + 2 * e := by omega
      rcases ubV hd (by decide : (0 : Int) < 4) val with hL | hR
      · exact ⟨_, m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
      · exact ⟨_, mt m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
  | 10 =>
    cases hasHigh
    · exact ⟨[], m0, trivial⟩
    · have heq := hhi rfl
      have hd : 2 ∣ w - 2 * r - a + 3 * e := by omega
      rcases ubV hd (by decide : (0 : Int) < 2) val with hL | hR
      · exact ⟨_, m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
      · exact ⟨_, mt m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
  | 11 =>
    have hd : 2 ∣ r - G - e := by omega
    rcases ubV hd (by decide : (0 : Int) < 2) val with hL | hR
    · exact ⟨_, m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
    · exact ⟨_, mt m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
  | 12 =>
    rcases ubV hg16 (by decide : (0 : Int) < 16) val with hL | hR
    · exact ⟨_, m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
    · exact ⟨_, mt m0, by dsimp only [AllValid, evalR, getI]; exact ⟨by omega, trivial⟩⟩
  | _ + 13 => exact ⟨[], m0, trivial⟩

private theorem d_vCases_ok {k r e w a H G c b v i p T u z L xT yT M yW R : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) :
    ∃ br ∈ d_vCases, AllValidNR [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  rcases h.vCases with hv | ⟨h1,h2,h3,h4,h5,h6⟩
  · exact ⟨_, m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
  · exact ⟨_, mt m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩

private theorem d_vCasesZero_ok {k r e w a H c b v i p T u z L xT yT M yW R : Int}
    (h : uba k r e w a H 0 c b v i p T u z L xT) (hz : Zero53 k r e w v i) :
    ∃ br ∈ d_vCasesZero, AllValidNR [1, k, r, e, w, a, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  rcases h.vCases with hv | ⟨h1,h2,h3,h4,h5,h6⟩
  · exact ⟨_, m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
  · obtain ⟨ve, vr, vw, _⟩ := hz.hv h1
    exact ⟨_, mt m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩

private theorem d_vCasesNear_ok {k r e w a H G c b v i p T u z L xT yT M yW R : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (hv2 : v = 1 → 2 ≤ r) :
    ∃ br ∈ d_vCasesNear, AllValidNR [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  rcases h.vCases with hv | ⟨h1,h2,h3,h4,h5,h6⟩
  · exact ⟨_, m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
  · have := hv2 h1
    exact ⟨_, mt m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩

private theorem d_uCases_ok {k r e w a H G c b v i p T u z L xT yT M yW R : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) :
    ∃ br ∈ d_uCases, AllValidNR [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  rcases h.uCases with hu | ⟨h1,h2,h3,h4,h5⟩
  · exact ⟨_, m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
  · exact ⟨_, mt m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩

private theorem d_fix_ok {k r e w a H G c b v i p T u z L xT yT M yW R : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) :
    ∃ br ∈ d_fix, AllValidNR [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  rcases h.fix with h1 | ⟨h1,h2,h3⟩
  · exact ⟨_, m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
  · exact ⟨_, mt m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,trivial⟩⟩

private theorem d_cash67_ok {k r e w a H G c b v i p T u z L xT yT M yW R : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) :
    ∃ br ∈ d_cash67, AllValidNR [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  rcases h.cash67 with h1 | ⟨h1,h2⟩
  · exact ⟨_, m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
  · exact ⟨_, mt m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,trivial⟩⟩

private theorem d_ucJ_ok {k r e w a H c b v i p T u z L xT yT M yW R : Int}
    (h : uba k r e w a H 0 c b v i p T u z L xT) :
    ∃ br ∈ d_ucJ, AllValidNR [1, k, r, e, w, a, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  rcases h.ucJ with ⟨a1,a2⟩ | ⟨a1,a2⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩
  · exact ⟨_, m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt (mt m0), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt m0)), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt (mt m0))), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt (mt (mt m0)))), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt (mt (mt (mt m0))))), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩

private theorem d_neg_ok {k r e w a H c b v i p T u z L xT yT M yW R : Int}
    (h : uba k r e w a H 0 c b v i p T u z L xT) (hz : Zero53 k r e w v i) :
    ∃ br ∈ d_neg, AllValidNR [1, k, r, e, w, a, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  rcases h.neg hz with h1 | ⟨h1,h2⟩
  · exact ⟨_, m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
  · exact ⟨_, mt m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,trivial⟩⟩

private theorem d_noGPay_ok {k r e w a H c b v i p T u z L xT yT M yW R : Int}
    (h : uba k r e w a H 0 c b v i p T u z L xT) :
    ∃ br ∈ d_noGPay, AllValidNR [1, k, r, e, w, a, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  rcases h.noGPay with h1 | ⟨h1,h2⟩ | h1
  · exact ⟨_, m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
  · exact ⟨_, mt m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt (mt m0), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩

private theorem d_bucket_ok {k r e w a H G c b v i p T u z L xT yT M yW R : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (hg : H ≤ G) :
    ∃ br ∈ d_bucket, AllValidNR [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  rcases h.bucket hg with h1 | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨_, m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt (mt m0), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt m0)), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,trivial⟩⟩

private theorem d_ubv_ok {k r e w a H G c b v i p T u z L xT yT M yW R : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (high : High53 k r e w a H G b v i) :
    ∃ br ∈ d_ubv, AllValidNR [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  rcases h.ubv high with ⟨a1,a2⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4,a5⟩ | ⟨a1,a2,a3,a4,a5⟩
  · exact ⟨_, m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt (mt m0), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt m0)), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt (mt m0))), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩

private theorem d_ueM_ok {k r e w a H G c b v i p T u z L xT yT M yW R : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (high : High53 k r e w a H G b v i) :
    ∃ br ∈ d_ueM, AllValidNR [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  rcases h.ueM high with ⟨a1,a2⟩ | a1 | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3,a4⟩
  · exact ⟨_, m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt (mt m0), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt m0)), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩

private theorem d_uBVI_ok {k r e w a H G c b v i p T u z L xT yT M yW R : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (high : High53 k r e w a H G b v i) :
    ∃ br ∈ d_uBVI, AllValidNR [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  rcases h.uBVI high with a1 | a1 | a1 | a1 | a1 | a1
  · exact ⟨_, m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt (mt m0), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt m0)), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt (mt m0))), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt (mt (mt m0)))), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩

private theorem d_zero66_ok {k r e w a H c b v i p T u z L xT yT M yW R : Int}
    (h : uba k r e w a H 0 c b v i p T u z L xT) :
    ∃ br ∈ d_zero66, AllValidNR [1, k, r, e, w, a, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  rcases h.zero66 with a1 | a1 | a1 | a1
  · exact ⟨_, m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt (mt m0), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt m0)), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩

private theorem d_zero67_ok {k r e w a H c b v i p T u z L xT yT M yW R : Int}
    (h : uba k r e w a H 0 c b v i p T u z L xT) :
    ∃ br ∈ d_zero67, AllValidNR [1, k, r, e, w, a, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  rcases h.zero67 with a1 | a1 | a1 | ⟨a1,a2⟩ | a1 | a1 | a1
  · exact ⟨_, m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt (mt m0), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt m0)), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt (mt m0))), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt (mt (mt m0)))), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt (mt (mt (mt m0))))), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩

private theorem d_ucM_ok {k r e w a H c b v i p T u z L xT yT M yW R : Int}
    (h : uba k r e w a H 0 c b v i p T u z L xT) :
    ∃ br ∈ d_ucM, AllValidNR [1, k, r, e, w, a, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  rcases h.ucM with a1 | a1 | a1 | a1 | ⟨a1,a2⟩ | a1 | a1 | a1
  · exact ⟨_, m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt m0, by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt (mt m0), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt m0)), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt (mt m0))), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt (mt (mt m0)))), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt (mt (mt (mt m0))))), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩
  · exact ⟨_, mt (mt (mt (mt (mt (mt (mt m0)))))), by dsimp only [AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,trivial⟩⟩

private theorem d_mixZero_ok {sel : FifthJet.Trial} {k r e w a H c b v i p T u z L xT yT M yW R : Int}
    (hH : 16 ≤ H) (cost : Mode53.g.zero H (k - r + w) z L xT yT) (mixZ : Zero (ubq sel) H (k - r + w) z L xT yW) :
    ∃ br ∈ d_mixZero sel, AllValidNR [1, k, r, e, w, a, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  change Zero45 H (k - r + w) L xT yT at cost
  cases sel <;> simp only [ube.ubf.Zero, ubq, psiSpec, auxSpec, skipSpec] at mixZ <;>
  · rcases cost with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rcases mixZ with ⟨_,_,_,w4⟩ | ⟨_,_,_,w4,w5⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
      · exact ⟨_, m0, by dsimp only [d_mixZero, d_mixZeroPsi, d_mixZeroAux, d_mixZeroSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      · exact ⟨_, mt m0, by dsimp only [d_mixZero, d_mixZeroPsi, d_mixZeroAux, d_mixZeroSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      all_goals omega
    · rcases mixZ with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨_,w2⟩ | ⟨_,w2,w3⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
      · omega
      · omega
      · exact ⟨_, mt (mt m0), by dsimp only [d_mixZero, d_mixZeroPsi, d_mixZeroAux, d_mixZeroSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
      · exact ⟨_, mt (mt (mt m0)), by dsimp only [d_mixZero, d_mixZeroPsi, d_mixZeroAux, d_mixZeroSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      all_goals omega
    · rcases mixZ with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨_,w2⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
      · omega
      · omega
      · omega
      · omega
      · exact ⟨_, mt (mt (mt (mt m0))), by dsimp only [d_mixZero, d_mixZeroPsi, d_mixZeroAux, d_mixZeroSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
      all_goals omega
    · rcases mixZ with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨_,w2⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
      · omega
      · omega
      · omega
      · omega
      · exact ⟨_, mt (mt (mt (mt (mt m0)))), by dsimp only [d_mixZero, d_mixZeroPsi, d_mixZeroAux, d_mixZeroSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,trivial⟩⟩
      all_goals omega
    · rcases mixZ with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,w2,w3⟩ | ⟨w1,w2,w3⟩ | ⟨w1,w2⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact ⟨_, mt (mt (mt (mt (mt (mt m0))))), by dsimp only [d_mixZero, d_mixZeroPsi, d_mixZeroAux, d_mixZeroSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      · exact ⟨_, mt (mt (mt (mt (mt (mt (mt m0)))))), by dsimp only [d_mixZero, d_mixZeroPsi, d_mixZeroAux, d_mixZeroSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      · exact ⟨_, mt (mt (mt (mt (mt (mt (mt (mt m0))))))), by dsimp only [d_mixZero, d_mixZeroPsi, d_mixZeroAux, d_mixZeroSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,trivial⟩⟩

private theorem d_mixFar_ok {sel : FifthJet.Trial} {k r e w a H G c b v i p T u z L xT yT M yW R : Int}
    (hH : 16 ≤ H) (hpc : 4 * (k - r + w) ≤ H ∨ (4 * (k - r + w) = 2 * H ∧ 0 ≤ L) ∨ 3 * H ≤ 4 * (k - r + w))
    (cost : Mode53.g.far H (k - r + w) G a k r w i xT yT)
    (mix : (ubq sel).low * H + (ubq sel).penalty * min 0 (4 * (k - r + w)) ≤ yW) :
    ∃ br ∈ d_mixFar sel, AllValidNR [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  obtain ⟨cf, _⟩ := cost
  cases sel <;> simp only [ubq, psiSpec, auxSpec, skipSpec] at mix <;>
  · rcases cf with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2⟩
    · exact ⟨_, m0, by dsimp only [d_mixFar, d_mixFarPsi, d_mixFarAux, d_mixFarSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,trivial⟩⟩
    · exact ⟨_, mt m0, by dsimp only [d_mixFar, d_mixFarPsi, d_mixFarAux, d_mixFarSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    · rcases hpc with hp1 | ⟨hp1,hp2⟩ | hp1
      · omega
      · exact ⟨_, mt (mt m0), by dsimp only [d_mixFar, d_mixFarPsi, d_mixFarAux, d_mixFarSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
      · exact ⟨_, mt (mt (mt m0)), by dsimp only [d_mixFar, d_mixFarPsi, d_mixFarAux, d_mixFarSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    · exact ⟨_, mt (mt (mt (mt m0))), by dsimp only [d_mixFar, d_mixFarPsi, d_mixFarAux, d_mixFarSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
    · exact ⟨_, mt (mt (mt (mt (mt m0)))), by dsimp only [d_mixFar, d_mixFarPsi, d_mixFarAux, d_mixFarSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,trivial⟩⟩

private theorem d_mixMain_ok {sel : FifthJet.Trial} {k r e w a H G c b v i p T u z L xT yT M yW R : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (hg : H ≤ G)
    (cost : Mode53.g.main H (k - r + w) G L xT yT)
    (restY : 2 * H ≤ G → (ubq sel).rest * H ≤ yW)
    (mainY : G = H → Main (ubq sel) H (k - r + w) L xT yW) :
    ∃ br ∈ d_mixMain sel, AllValidNR [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R] br := by
  have hH := h.q.hH
  obtain ⟨hrest, _, _, hone, hse⟩ := cost
  rcases h.bucket hg with hG | ⟨hG, hc⟩ | ⟨hG, hc⟩ | ⟨hG, hc⟩
  · have h1 := hone hG; have hm := mainY hG
    simp only [Main, Mode53.spec, ubL] at h1
    cases sel <;> simp only [Main, ubq, psiSpec, auxSpec, skipSpec] at hm <;>
    · rcases h1 with ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2⟩ | ⟨a1,a2,a3,a4⟩ | ⟨a1,a2,a3⟩ | ⟨a1,a2,a3,_⟩ | ⟨a1,a2⟩
      · rcases hm with ⟨_,_,_,w4⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
        · exact ⟨_, m0, by dsimp only [d_mixMain, d_mixMainPsi, d_mixMainAux, d_mixMainSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        all_goals omega
      · rcases hm with ⟨w1,_⟩ | ⟨_,_,w3⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
        · omega
        · exact ⟨_, mt m0, by dsimp only [d_mixMain, d_mixMainPsi, d_mixMainAux, d_mixMainSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        all_goals omega
      · rcases hm with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨_,_,w3⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
        · omega
        · omega
        · exact ⟨_, mt (mt m0), by dsimp only [d_mixMain, d_mixMainPsi, d_mixMainAux, d_mixMainSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        all_goals omega
      · rcases hm with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨_,w2⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
        · omega
        · omega
        · omega
        · exact ⟨_, mt (mt (mt m0)), by dsimp only [d_mixMain, d_mixMainPsi, d_mixMainAux, d_mixMainSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        all_goals omega
      · rcases hm with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨_,_,_,w4⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
        · omega
        · omega
        · omega
        · omega
        · exact ⟨_, mt (mt (mt (mt m0))), by dsimp only [d_mixMain, d_mixMainPsi, d_mixMainAux, d_mixMainSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        all_goals omega
      · rcases hm with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨_,_,w3⟩ | ⟨w1,_⟩ | ⟨w1,_⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · exact ⟨_, mt (mt (mt (mt (mt m0)))), by dsimp only [d_mixMain, d_mixMainPsi, d_mixMainAux, d_mixMainSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        all_goals omega
      · rcases hm with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨_,_,w3,w4⟩ | ⟨w1,_⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · first
          | exact absurd w4 (by decide)
          | exact ⟨_, mt (mt (mt (mt (mt (mt m0))))), by dsimp only [d_mixMain, d_mixMainPsi, d_mixMainAux, d_mixMainSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
        · omega
      · rcases hm with ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨w1,_⟩ | ⟨_,w2⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · rcases hse hG a1 with ⟨eq7, y7⟩ | ge8
          · simp only at y7
            exact ⟨_, mt (mt (mt (mt (mt (mt (mt m0)))))), by dsimp only [d_mixMain, d_mixMainPsi, d_mixMainAux, d_mixMainSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
          · exact ⟨_, mt (mt (mt (mt (mt (mt (mt (mt m0))))))), by dsimp only [d_mixMain, d_mixMainPsi, d_mixMainAux, d_mixMainSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  · have yr := hrest (by omega); have yw := restY (by omega)
    simp only [Mode53.spec, ubL] at yr
    cases sel <;> simp only [ubq, psiSpec, auxSpec, skipSpec] at yw <;>
      exact ⟨_, mt (mt (mt (mt (mt (mt (mt (mt (mt m0)))))))), by dsimp only [d_mixMain, d_mixMainPsi, d_mixMainAux, d_mixMainSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  · have yr := hrest (by omega); have yw := restY (by omega)
    simp only [Mode53.spec, ubL] at yr
    cases sel <;> simp only [ubq, psiSpec, auxSpec, skipSpec] at yw <;>
      exact ⟨_, mt (mt (mt (mt (mt (mt (mt (mt (mt (mt m0))))))))), by dsimp only [d_mixMain, d_mixMainPsi, d_mixMainAux, d_mixMainSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,trivial⟩⟩
  · have yr := hrest (by omega); have yw := restY (by omega)
    simp only [Mode53.spec, ubL] at yr
    cases sel <;> simp only [ubq, psiSpec, auxSpec, skipSpec] at yw <;>
      exact ⟨_, mt (mt (mt (mt (mt (mt (mt (mt (mt (mt (mt m0)))))))))), by dsimp only [d_mixMain, d_mixMainPsi, d_mixMainAux, d_mixMainSkip, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩

private theorem disjMixZero_ok {sel : FifthJet.Trial} {k r e w a H c b v i p T u z L xT yT yW : Int}
    (h : uba k r e w a H 0 c b v i p T u z L xT) (hz : Zero53 k r e w v i)
    (cost : Mode53.g.zero H (k - r + w) z L xT yT) (mixZ : Zero (ubq sel) H (k - r + w) z L xT yW) (did : Nat) :
    ∃ br ∈ getDNR (disjMixZeroL sel) did,
      AllValidNR [1, k, r, e, w, a, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, 0, yW, 0] br := by
  match did with
  | 0 => exact d_vCasesZero_ok h hz
  | 1 => exact d_uCases_ok h
  | 2 => exact d_fix_ok h
  | 3 => exact d_cash67_ok h
  | 4 => exact d_ucJ_ok h
  | 5 => exact d_neg_ok h hz
  | 6 => exact d_noGPay_ok h
  | 7 => exact d_zero66_ok h
  | 8 => exact d_zero67_ok h
  | 9 => exact d_ucM_ok h
  | 10 => exact d_mixZero_ok h.q.hH cost mixZ
  | _ + 11 => exact ⟨[], m0, trivial⟩

private theorem disjMixFar_ok {sel : FifthJet.Trial} {k r e w a H G c b v i p T u z L xT yT yW : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (hg : H ≤ G)
    (hf : 2 * G - i ≤ r ∨ 2 * G + a ≤ w + r)
    (hpc : 4 * (k - r + w) ≤ H ∨ (4 * (k - r + w) = 2 * H ∧ 0 ≤ L) ∨ 3 * H ≤ 4 * (k - r + w))
    (cost : Mode53.g.far H (k - r + w) G a k r w i xT yT)
    (mix : (ubq sel).low * H + (ubq sel).penalty * min 0 (4 * (k - r + w)) ≤ yW) (did : Nat) :
    ∃ br ∈ getDNR (disjMixFarL sel) did,
      AllValidNR [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, 0, yW, 0] br := by
  match did with
  | 0 => exact d_vCases_ok h
  | 1 => exact d_uCases_ok h
  | 2 => exact d_fix_ok h
  | 3 => exact d_cash67_ok h
  | 4 => exact d_bucket_ok h hg
  | 5 =>
    rcases hf with h1 | h2
    · exact ⟨_, m0, by dsimp only [disjMixFarL, getDNR, d_farHf, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
    · exact ⟨_, mt m0, by dsimp only [disjMixFarL, getDNR, d_farHf, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
  | 6 =>
    rcases hpc with h1 | ⟨h1,h2⟩ | h3
    · exact ⟨_, m0, by dsimp only [disjMixFarL, getDNR, d_farHp, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
    · exact ⟨_, mt m0, by dsimp only [disjMixFarL, getDNR, d_farHp, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,trivial⟩⟩
    · exact ⟨_, mt (mt m0), by dsimp only [disjMixFarL, getDNR, d_farHp, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
  | 7 => exact d_mixFar_ok h.q.hH hpc cost mix
  | 8 =>
    by_cases ht : k - r + w < 0
    · rcases cost.2.2 ht with h1 | h2
      · exact ⟨_, mt m0, by dsimp only [disjMixFarL, getDNR, d_farNeg, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
      · exact ⟨_, mt (mt m0), by dsimp only [disjMixFarL, getDNR, d_farNeg, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
    · exact ⟨_, m0, by dsimp only [disjMixFarL, getDNR, d_farNeg, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
  | 9 =>
    by_cases h1 : 4 * (k - r + w) = H
    · rcases h.far1 hg cost.2 h1 with hx | h2G
      · exact ⟨_, mt (mt m0), by dsimp only [disjMixFarL, getDNR, d_far1, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
      · exact ⟨_, mt (mt (mt m0)), by dsimp only [disjMixFarL, getDNR, d_far1, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
    · rcases lt_or_gt_of_ne h1 with hlt | hgt
      · exact ⟨_, m0, by dsimp only [disjMixFarL, getDNR, d_far1, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
      · exact ⟨_, mt m0, by dsimp only [disjMixFarL, getDNR, d_far1, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
  | _ + 10 => exact ⟨[], m0, trivial⟩

private theorem disjMixMain_ok {sel : FifthJet.Trial} {k r e w a H G c b v i p T u z L xT yT yW : Int}
    (h : uba k r e w a H G c b v i p T u z L xT) (high : High53 k r e w a H G b v i)
    (cost : Mode53.g.main H (k - r + w) G L xT yT)
    (restY : 2 * H ≤ G → (ubq sel).rest * H ≤ yW)
    (mainY : G = H → Main (ubq sel) H (k - r + w) L xT yW) (did : Nat) :
    ∃ br ∈ getDNR (disjMixMainL sel) did,
      AllValidNR [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, 0, yW, 0] br := by
  have hb2 := cost.2.1
  have hb3 := cost.2.2.1
  match did with
  | 0 => exact d_vCases_ok h
  | 1 => exact d_uCases_ok h
  | 2 => exact d_fix_ok h
  | 3 => exact d_cash67_ok h
  | 4 => exact d_bucket_ok h high.hi
  | 5 => exact d_ubv_ok h high
  | 6 => exact d_ueM_ok h high
  | 7 => exact d_uBVI_ok h high
  | 8 => exact d_mixMain_ok h high.hi cost restY mainY
  | 9 =>
    by_cases hG : G = 2 * H
    · rcases hb2 hG with h1 | ⟨h2a,h2b⟩ | h3
      · exact ⟨_, mt (mt m0), by dsimp only [disjMixMainL, getDNR, d_hb2, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
      · exact ⟨_, mt (mt (mt m0)), by dsimp only [disjMixMainL, getDNR, d_hb2, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,trivial⟩⟩
      · exact ⟨_, mt (mt (mt (mt m0))), by dsimp only [disjMixMainL, getDNR, d_hb2, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
    · rcases lt_or_gt_of_ne hG with hlt | hgt
      · exact ⟨_, m0, by dsimp only [disjMixMainL, getDNR, d_hb2, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
      · exact ⟨_, mt m0, by dsimp only [disjMixMainL, getDNR, d_hb2, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
  | 10 =>
    by_cases hG : G = 3 * H
    · rcases hb3 hG with h1 | ⟨h2a,h2b,h2c⟩ | h3
      · exact ⟨_, mt (mt m0), by dsimp only [disjMixMainL, getDNR, d_hb3, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
      · exact ⟨_, mt (mt (mt m0)), by dsimp only [disjMixMainL, getDNR, d_hb3, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,trivial⟩⟩
      · exact ⟨_, mt (mt (mt (mt m0))), by dsimp only [disjMixMainL, getDNR, d_hb3, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
    · rcases lt_or_gt_of_ne hG with hlt | hgt
      · exact ⟨_, m0, by dsimp only [disjMixMainL, getDNR, d_hb3, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
      · exact ⟨_, mt m0, by dsimp only [disjMixMainL, getDNR, d_hb3, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
  | _ + 11 => exact ⟨[], m0, trivial⟩

theorem mixRules62_ofZW (sel : FifthJet.Trial) (shZ shF shN shM : Nat) (P : Int) (pLo : Nat) (isEq : Bool)
    (d : Line53) (C : Int) (cz cf cn cm : List Nat)
    (hp : if isEq then P = (pLo : Int) ∧ P ≠ 2048 else (pLo : Int) ≤ P)
    (hok : checkMixRules62 sel shZ shF shN shM pLo isEq d C cz cf cn cm = true) : MixRules62 sel P d C := by
  unfold checkMixRules62 checkSec at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hZ, hF⟩, hN⟩, hM⟩ := hok
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mixZ
    apply Int.not_lt.mp; intro hlt
    let env : List Int := [1, k, r, e, w, a, H, 0, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, 0, yW, 0]
    have hgR : 0 ≤ evalR env (goalRowMix d C true) := by rw [goalRowMix_eval]; simp; omega
    obtain ⟨ez,ezr,erz,kz,kwz,az,_⟩ := h.noG hz
    have hnoG : AllValidNR env noGNR := by
      dsimp only [env, noGNR, AllValidNR, evalNR, evalPos, getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    have hh4 : 4 ∣ k - r + w := by have := dvd_trans h.hd hb0; omega
    have hbaseP := packNRs_valid shZ env _ (allValidNR_append env _ _ (levNR_ok lev hp) (baseUbaNR_ok h))
    exact runTree_sound shZ (Nat.sub (Nat.shiftLeft 1 shZ) 1) env rfl (disjMixZeroL sel) (disjMixZero_ok h hz cost mixZ)
      (divRowMix true false) (divMix_ok h (fun _ => hb0) hh4 (fun h => by simp at h)) 48
      (packRow shZ (goalRowMix d C true) :: (packNRs shZ noGNR ++ packNRs shZ (levRowsNR pLo isEq ++ baseUbaNR))) (0, 0, cz)
      ⟨packRow_valid shZ env _ hgR, allValidP_append shZ env _ _ (packNRs_valid shZ env _ hnoG) hbaseP⟩ hZ
  · intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hpc cost mix
    apply Int.not_lt.mp; intro hlt
    let env : List Int := [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, 0, yW, 0]
    have hgR : 0 ≤ evalR env (goalRowMix d C false) := by rw [goalRowMix_eval]; simp; omega
    obtain ⟨ef,gr,her,lf⟩ := h.outside hg hw hf
    have hout : AllValidNR env outsideNR := by
      dsimp only [env, outsideNR, AllValidNR, evalNR, evalPos, getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    have hh4 : 4 ∣ k - r + w := by have := dvd_trans h.hd hb0; omega
    have hbaseP := packNRs_valid shF env _ (allValidNR_append env _ _ (levNR_ok lev hp) (baseUbaNR_ok h))
    exact runTree_sound shF (Nat.sub (Nat.shiftLeft 1 shF) 1) env rfl (disjMixFarL sel) (disjMixFar_ok h hg hf hpc cost mix)
      (divRowMix true false) (divMix_ok h (fun _ => hb0) hh4 (fun h => by simp at h)) 48
      (packRow shF (goalRowMix d C false) :: (packNRs shF outsideNR ++ packNRs shF (levRowsNR pLo isEq ++ baseUbaNR))) (0, 0, cf)
      ⟨packRow_valid shF env _ hgR, allValidP_append shF env _ _ (packNRs_valid shF env _ hout) hbaseP⟩ hF
  · intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
    apply Int.not_lt.mp; intro hlt
    obtain ⟨M0, nu0, lmu0, xmu0, nuq0, rest0, eqn0⟩ := cost
    obtain ⟨R0, nu1, lmu1, xmu1, nuq1, rest1, eqn1⟩ := mix
    have rv := h.twoV73 hv
    have hH := h.q.hH
    have hh4 : 4 ∣ k - r + w := by rw [hk]; simp
    -- Unify (M, R) = (min M0 R0, min M0 R0) when G = H, else (M0, R0)!
    let M : Int := if G = H then min M0 R0 else M0
    let R : Int := if G = H then min M0 R0 else R0
    let env : List Int := [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, M, yW, R]
    have hgR : 0 ≤ evalR env (goalRowMix d C false) := by rw [goalRowMix_eval]; simp; omega
    have hM_nu : 4 * (a + 2 * G - w - r) ≤ M ∨ 4 * G - 2 * (r + i) ≤ M := by
      dsimp only [M]; split
      · rcases le_total M0 R0 with hle | hle
        · rw [min_eq_left hle]; exact nu0
        · rw [min_eq_right hle]; exact nu1
      · exact nu0
    have hR_nu : 4 * (a + 2 * G - w - r) ≤ R ∨ 4 * G - 2 * (r + i) ≤ R := by
      dsimp only [R]; split
      · rcases le_total M0 R0 with hle | hle
        · rw [min_eq_left hle]; exact nu0
        · rw [min_eq_right hle]; exact nu1
      · exact nu1
    have hM_lmu : M - H ≤ L := by dsimp only [M]; split <;> omega
    have hM_xmu : M - 2 * H ≤ xT := by dsimp only [M]; split <;> omega
    have hR_lmu : R - H ≤ L := by dsimp only [R]; split <;> omega
    have hR_xmu : R - 2 * H ≤ xT := by dsimp only [R]; split <;> omega
    have hM_nuq : 4 * G - H < M → 4 * G ≤ L ∧ 4 * G ≤ M := by
      dsimp only [M]; split
      · intro hgt; rcases le_total M0 R0 with hle | hle
        · rw [min_eq_left hle] at hgt ⊢; exact nuq0 hgt
        · rw [min_eq_right hle] at hgt ⊢; exact nuq1 hgt
      · exact nuq0
    have hR_nuq : 4 * G - H < R → 4 * G ≤ L ∧ 4 * G ≤ R := by
      dsimp only [R]; split
      · intro hgt; rcases le_total M0 R0 with hle | hle
        · rw [min_eq_left hle] at hgt ⊢; exact nuq0 hgt
        · rw [min_eq_right hle] at hgt ⊢; exact nuq1 hgt
      · exact nuq1
    have hnb : AllValidNR env mixNearBaseNR := by
      dsimp only [env, mixNearBaseNR, AllValidNR, evalNR, evalPos, getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    have hdm : ∀ did, ∃ br ∈ getDNR (disjMixNearL sel) did, AllValidNR env br := by
      intro did; match did with
      | 0 => exact d_vCasesNear_ok h hv
      | 1 => exact d_uCases_ok h
      | 2 => exact d_fix_ok h
      | 3 => exact d_cash67_ok h
      | 4 => exact d_bucket_ok h hg
      | 5 =>
        rcases hM_nu with h1 | h2
        · exact ⟨_, m0, by dsimp only [disjMixNearL, getDNR, d_nearNu, env, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
        · exact ⟨_, mt m0, by dsimp only [disjMixNearL, getDNR, d_nearNu, env, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
      | 6 =>
        rcases le_or_gt M (4 * G - H) with hle | hgt
        · exact ⟨_, m0, by dsimp only [disjMixNearL, getDNR, d_nearUca, env, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
        · obtain ⟨h1,h2⟩ := hM_nuq hgt
          exact ⟨_, mt m0, by dsimp only [disjMixNearL, getDNR, d_nearUca, env, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,trivial⟩⟩
      | 7 =>
        rcases h.step hg with hG | h2G
        · have e0 := eqn0 hG; have e1 := eqn1 hG
          simp only [Mode53.spec, ubL] at e0
          have hM_le0 : M ≤ M0 := by dsimp only [M]; rw [if_pos hG]; exact min_le_left _ _
          have hM_le1 : M ≤ R0 := by dsimp only [M]; rw [if_pos hG]; exact min_le_right _ _
          cases sel <;> simp only [ubq, psiSpec, auxSpec, skipSpec] at e1 <;>
          · rcases le_or_gt M H with h1 | h1
            · have hy0 : -5 * H ≤ yT := by rcases e0 with ⟨_,a⟩ | ⟨_,_,_,a⟩ | ⟨_,_,_,a⟩ | ⟨_,_,a⟩ <;> omega
              exact ⟨_, m0, by dsimp only [disjMixNearL, getDNR, d_mixNear, d_mixNearPsi, d_mixNearAux, d_mixNearSkip, env, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by rcases e1 with ⟨_,a⟩ | ⟨_,_,_,a⟩ | ⟨_,_,_,a⟩ | ⟨_,_,a⟩ <;> omega,trivial⟩⟩
            · rcases le_or_gt M (2 * H) with h2 | h2
              · have hlx0 : 2 * H ≤ L ∧ 0 ≤ xT ∧ 2 * H ≤ yT := by rcases e0 with ⟨a,_⟩ | ⟨_,a,b,c⟩ | ⟨_,a,b,c⟩ | ⟨a,b,c⟩ <;> omega
                exact ⟨_, mt m0, by dsimp only [disjMixNearL, getDNR, d_mixNear, d_mixNearPsi, d_mixNearAux, d_mixNearSkip, env, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by rcases e1 with ⟨a,_⟩ | ⟨_,_,_,a⟩ | ⟨_,_,_,a⟩ | ⟨_,_,a⟩ <;> omega,trivial⟩⟩
              · rcases le_or_gt M (3 * H) with h3 | h3
                · have hlx0 : 2 * H ≤ L ∧ H ≤ xT ∧ 9 * H ≤ yT := by rcases e0 with ⟨a,_⟩ | ⟨a,_⟩ | ⟨_,a,b,c⟩ | ⟨a,b,c⟩ <;> omega
                  exact ⟨_, mt (mt m0), by dsimp only [disjMixNearL, getDNR, d_mixNear, d_mixNearPsi, d_mixNearAux, d_mixNearSkip, env, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by rcases e1 with ⟨a,_⟩ | ⟨a,_⟩ | ⟨_,_,_,a⟩ | ⟨_,_,a⟩ <;> omega,trivial⟩⟩
                · have hlx0 : 4 * H ≤ L ∧ 3 * H ≤ xT ∧ 9 * H ≤ yT := by rcases e0 with ⟨a,_⟩ | ⟨a,_⟩ | ⟨a,_⟩ | ⟨a,b,c⟩ <;> omega
                  exact ⟨_, mt (mt (mt m0)), by dsimp only [disjMixNearL, getDNR, d_mixNear, d_mixNearPsi, d_mixNearAux, d_mixNearSkip, env, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,by omega,by omega,by rcases e1 with ⟨a,_⟩ | ⟨a,_⟩ | ⟨a,_⟩ | ⟨_,_,a⟩ <;> omega,trivial⟩⟩
        · have hne : G ≠ H := by omega
          have hMeq : M = M0 := by dsimp only [M]; rw [if_neg hne]
          have hReq : R = R0 := by dsimp only [R]; rw [if_neg hne]
          have yr0 := rest0 hne; have yr1 := rest1 hne
          simp only [Mode53.spec, ubL] at yr0
          cases sel <;> simp only [ubq, psiSpec, auxSpec, skipSpec] at yr1 <;>
            exact ⟨_, mt (mt (mt (mt m0))), by dsimp only [disjMixNearL, getDNR, d_mixNear, d_mixNearPsi, d_mixNearAux, d_mixNearSkip, env, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,by omega,trivial⟩⟩
      | 8 =>
        rcases hR_nu with h1 | h2
        · exact ⟨_, m0, by dsimp only [disjMixNearL, getDNR, d_nearNu2, env, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
        · exact ⟨_, mt m0, by dsimp only [disjMixNearL, getDNR, d_nearNu2, env, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
      | 9 =>
        rcases le_or_gt R (4 * G - H) with hle | hgt
        · exact ⟨_, m0, by dsimp only [disjMixNearL, getDNR, d_nearUca2, env, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega, trivial⟩⟩
        · obtain ⟨h1,h2⟩ := hR_nuq hgt
          exact ⟨_, mt m0, by dsimp only [disjMixNearL, getDNR, d_nearUca2, env, AllValidNR, evalNR, evalPos, getI]; exact ⟨by omega,by omega,trivial⟩⟩
      | _ + 10 => exact ⟨[], m0, trivial⟩
    have hbaseP := packNRs_valid shN env _ (allValidNR_append env _ _ (levNR_ok lev hp) (baseUbaNR_ok h))
    exact runTree_sound shN (Nat.sub (Nat.shiftLeft 1 shN) 1) env rfl (disjMixNearL sel) hdm
      (divRowMix false false) (divMix_ok h (fun h => by simp at h) hh4 (fun h => by simp at h)) 48
      (packRow shN (goalRowMix d C false) :: (packNRs shN mixNearBaseNR ++ packNRs shN (levRowsNR pLo isEq ++ baseUbaNR))) (0, 0, cn)
      ⟨packRow_valid shN env _ hgR, allValidP_append shN env _ _ (packNRs_valid shN env _ hnb) hbaseP⟩ hN
  · intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
    apply Int.not_lt.mp; intro hlt
    let env : List Int := [1, k, r, e, w, a, H, G, c, b, v, i, p, T, u, z, L, xT, yT, a - a % 2, 0, yW, 0]
    have hgR : 0 ≤ evalR env (goalRowMix d C false) := by rw [goalRowMix_eval]; simp; omega
    obtain ⟨lm, la, lb⟩ := h.peak high
    have hhi := high.hi; have hsrc := high.src; have hhw := high.hw; have heq := high.eq; have hw2 := high.w2; have hw5 := high.w5
    have hpb : AllValidNR env peakBaseNR := by
      dsimp only [env, peakBaseNR, AllValidNR, evalNR, evalPos, getI]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
    have hh4 : 4 ∣ k - r + w := by have := dvd_trans h.hd hb0; omega
    have hbaseP := packNRs_valid shM env _ (allValidNR_append env _ _ (levNR_ok lev hp) (baseUbaNR_ok h))
    exact runTree_sound shM (Nat.sub (Nat.shiftLeft 1 shM) 1) env rfl (disjMixMainL sel) (disjMixMain_ok h high cost restY mainY)
      (divRowMix true true) (divMix_ok h (fun _ => hb0) hh4 (fun _ => high.eq)) 48
      (packRow shM (goalRowMix d C false) :: (packNRs shM peakBaseNR ++ packNRs shM (levRowsNR pLo isEq ++ baseUbaNR))) (0, 0, cm)
      ⟨packRow_valid shM env _ hgR, allValidP_append shM env _ _ (packNRs_valid shM env _ hpb) hbaseP⟩ hM

end Bridge

end ProximityPrize.SubmissionBinaryLower.ZWMix
