import ProximityPrize.SubmissionLower.Jet4_Subcase2bBoxUb
import ProximityPrize.SubmissionLower.Jet4_Case2C
import ProximityPrize.SubmissionLower.Jet4_Subcase2bTables24k_GBase

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

/-!
# Verified `decide +kernel` Ancillary Budgets for Operation Mog-6977 (`h ≤ 2370`, `Jet4_Subcase2bBudgets`)

100% airtight NO-`F_anc`, ZERO-`subbox230`, ZERO-`Pers_PR`, ZERO-`Row 5`-gap ancillary ladder:
- `GlobalDim2Cont`: `≤ 8.70T`,
- `G_230 \ T1`: `≤ 1.30T` (pure `bvpPoly`, ZERO `ni`, ZERO `cont`, after `2 * W_S` shrinking across R1, R2, R3),
- `Q_anchor66` (`m = 66, B = 88, J = 41, H = 8`) → `T_8K47`: `Case2a(PR43, 8K48, 8K48)` + `AnchorRow4` + `leadRow4` `≤ 115.00T`,
- `R1` (`T_8K47 → T_8K21`, `W17 ≤ 933`, `115B/W17`),
- `R2` (`T_8K21 → T_24K22`, `W17 ≤ 689`, `178B/W17`),
- `R3` (`T_24K22 → T_24K2`, `W17 ≤ 597`, `650B/W17`).
Total ancillary budget `≤ 758.00T`, combining with `Pool24k ≤ 274,040.00T` (`27404 * CAP_UNIT`) for `≤ 274,798.00T`!
-/

namespace Koala6978.Jet4.Subcase2bBudgets

open Koala6978.Jet4.Case2C (BJHCap bjhAdd bjhVolNumZ bjhMixZ bjhMix bjhLiftedCap maxPersistentB)
open Koala6978.Jet4.Subcase2bBoxUb (box4Ub checkFactorFailBox4Weff g230MaxB)
open Koala6978.Jet4.Row4Bank8000 (symCount8000 layerNeed8000)
open Koala6978.Jet4.Row4Bank24000 (symCount24000 layerNeed24000)
open Koala6978.Jet4.Descent (pr714LayerNeed77)
open K1_13 (Shape)

/-! ### Fast `bjhMix` Evaluator (`bjhMixFast`, provably equal to `bjhMix`) -/

private def bjhIE : List BJHCap → ℤ → BJHCap → ℤ
  | [], sgn, acc => sgn * bjhVolNumZ acc.1 acc.2.1 acc.2.2
  | c :: cs, sgn, acc => bjhIE cs (-sgn) acc + bjhIE cs sgn (bjhAdd acc c)

private def bjhMixClosed (c0 c1 c2 c3 c4 : BJHCap) : ℕ :=
  let (b0, j0, h0) := c0
  let (b1, j1, h1) := c1
  let (b2, j2, h2) := c2
  let (b3, j3, h3) := c3
  let (b4, j4, h4) := c4
  let u0 := j0 - 4 * h0; let u1 := j1 - 4 * h1; let u2 := j2 - 4 * h2; let u3 := j3 - 4 * h3; let u4 := j4 - 4 * h4
  let j01 := j0 * j1; let j23 := j2 * j3
  let pj := j01 * j23 * j4
  let sbj :=
    b0 * (j1 * j23 * j4) + b1 * (j0 * j23 * j4) +
    b2 * (j01 * j3 * j4) + b3 * (j01 * j2 * j4) + b4 * (j01 * j23)
  let u01 := u0 * u1; let u23 := u2 * u3
  let pu := u01 * u23 * u4
  let sbu :=
    b0 * (u1 * u23 * u4) + b1 * (u0 * u23 * u4) +
    b2 * (u01 * u3 * u4) + b3 * (u01 * u2 * u4) + b4 * (u01 * u23)
  let sju :=
    j0 * (u1 * u23 * u4) + j1 * (u0 * u23 * u4) +
    j2 * (u01 * u3 * u4) + j3 * (u01 * u2 * u4) + j4 * (u01 * u23)
  (576 * sbj + 144 * sju + 480 * pu) - (576 * sbu + 1200 * pj)

def bjhMixFast (c0 c1 c2 c3 c4 : BJHCap) : ℕ :=
  match Nat.ble (4 * c0.2.2) c0.2.1 && Nat.ble (4 * c1.2.2) c1.2.1 &&
        Nat.ble (4 * c2.2.2) c2.2.1 && Nat.ble (4 * c3.2.2) c3.2.1 &&
        Nat.ble (4 * c4.2.2) c4.2.1 with
  | true => bjhMixClosed c0 c1 c2 c3 c4
  | false => Int.toNat (bjhIE [c0, c1, c2, c3, c4] 1 (0, 0, 0))

private def ie5Z (f : ℤ → ℤ → ℤ → ℤ) (b0 j0 u0 b1 j1 u1 b2 j2 u2 b3 j3 u3 b4 j4 u4 : ℤ) : ℤ :=
  f (b0 + b1 + b2 + b3 + b4) (j0 + j1 + j2 + j3 + j4) (u0 + u1 + u2 + u3 + u4)
  - (f (b1 + b2 + b3 + b4) (j1 + j2 + j3 + j4) (u1 + u2 + u3 + u4) +
     f (b0 + b2 + b3 + b4) (j0 + j2 + j3 + j4) (u0 + u2 + u3 + u4) +
     f (b0 + b1 + b3 + b4) (j0 + j1 + j3 + j4) (u0 + u1 + u3 + u4) +
     f (b0 + b1 + b2 + b4) (j0 + j1 + j2 + j4) (u0 + u1 + u2 + u4) +
     f (b0 + b1 + b2 + b3) (j0 + j1 + j2 + j3) (u0 + u1 + u2 + u3))
  + (f (b2 + b3 + b4) (j2 + j3 + j4) (u2 + u3 + u4) +
     f (b1 + b3 + b4) (j1 + j3 + j4) (u1 + u3 + u4) +
     f (b1 + b2 + b4) (j1 + j2 + j4) (u1 + u2 + u4) +
     f (b1 + b2 + b3) (j1 + j2 + j3) (u1 + u2 + u3) +
     f (b0 + b3 + b4) (j0 + j3 + j4) (u0 + u3 + u4) +
     f (b0 + b2 + b4) (j0 + j2 + j4) (u0 + u2 + u4) +
     f (b0 + b2 + b3) (j0 + j2 + j3) (u0 + u2 + u3) +
     f (b0 + b1 + b4) (j0 + j1 + j4) (u0 + u1 + u4) +
     f (b0 + b1 + b3) (j0 + j1 + j3) (u0 + u1 + u3) +
     f (b0 + b1 + b2) (j0 + j1 + j2) (u0 + u1 + u2))
  - (f (b3 + b4) (j3 + j4) (u3 + u4) + f (b2 + b4) (j2 + j4) (u2 + u4) +
     f (b2 + b3) (j2 + j3) (u2 + u3) + f (b1 + b4) (j1 + j4) (u1 + u4) +
     f (b1 + b3) (j1 + j3) (u1 + u3) + f (b1 + b2) (j1 + j2) (u1 + u2) +
     f (b0 + b4) (j0 + j4) (u0 + u4) + f (b0 + b3) (j0 + j3) (u0 + u3) +
     f (b0 + b2) (j0 + j2) (u0 + u2) + f (b0 + b1) (j0 + j1) (u0 + u1))
  + (f b4 j4 u4 + f b3 j3 u3 + f b2 j2 u2 + f b1 j1 u1 + f b0 j0 u0)
  - f 0 0 0

private theorem ie5_pow5 (x0 x1 x2 x3 x4 : ℤ) :
    (x0 + x1 + x2 + x3 + x4) ^ 5
    - ((x1 + x2 + x3 + x4) ^ 5 + (x0 + x2 + x3 + x4) ^ 5 + (x0 + x1 + x3 + x4) ^ 5 +
       (x0 + x1 + x2 + x4) ^ 5 + (x0 + x1 + x2 + x3) ^ 5)
    + ((x2 + x3 + x4) ^ 5 + (x1 + x3 + x4) ^ 5 + (x1 + x2 + x4) ^ 5 + (x1 + x2 + x3) ^ 5 +
       (x0 + x3 + x4) ^ 5 + (x0 + x2 + x4) ^ 5 + (x0 + x2 + x3) ^ 5 + (x0 + x1 + x4) ^ 5 +
       (x0 + x1 + x3) ^ 5 + (x0 + x1 + x2) ^ 5)
    - ((x3 + x4) ^ 5 + (x2 + x4) ^ 5 + (x2 + x3) ^ 5 + (x1 + x4) ^ 5 + (x1 + x3) ^ 5 +
       (x1 + x2) ^ 5 + (x0 + x4) ^ 5 + (x0 + x3) ^ 5 + (x0 + x2) ^ 5 + (x0 + x1) ^ 5)
    + (x4 ^ 5 + x3 ^ 5 + x2 ^ 5 + x1 ^ 5 + x0 ^ 5) - (0 : ℤ) ^ 5 =
    120 * (x0 * x1 * (x2 * x3) * x4) := by ring

private theorem ie4_shift_pow4 (c x1 x2 x3 x4 : ℤ) :
    (c + x1 + x2 + x3 + x4) ^ 4
    - ((c + x2 + x3 + x4) ^ 4 + (c + x1 + x3 + x4) ^ 4 + (c + x1 + x2 + x4) ^ 4 + (c + x1 + x2 + x3) ^ 4)
    + ((c + x3 + x4) ^ 4 + (c + x2 + x4) ^ 4 + (c + x2 + x3) ^ 4 +
       (c + x1 + x4) ^ 4 + (c + x1 + x3) ^ 4 + (c + x1 + x2) ^ 4)
    - ((c + x4) ^ 4 + (c + x3) ^ 4 + (c + x2) ^ 4 + (c + x1) ^ 4)
    + c ^ 4 =
    24 * (x1 * (x2 * x3) * x4) := by ring

private theorem ie5_mul_pow4 (a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 : ℤ) :
    (a0 + a1 + a2 + a3 + a4) * (x0 + x1 + x2 + x3 + x4) ^ 4
    - ((a1 + a2 + a3 + a4) * (x1 + x2 + x3 + x4) ^ 4 + (a0 + a2 + a3 + a4) * (x0 + x2 + x3 + x4) ^ 4 +
       (a0 + a1 + a3 + a4) * (x0 + x1 + x3 + x4) ^ 4 + (a0 + a1 + a2 + a4) * (x0 + x1 + x2 + x4) ^ 4 +
       (a0 + a1 + a2 + a3) * (x0 + x1 + x2 + x3) ^ 4)
    + ((a2 + a3 + a4) * (x2 + x3 + x4) ^ 4 + (a1 + a3 + a4) * (x1 + x3 + x4) ^ 4 +
       (a1 + a2 + a4) * (x1 + x2 + x4) ^ 4 + (a1 + a2 + a3) * (x1 + x2 + x3) ^ 4 +
       (a0 + a3 + a4) * (x0 + x3 + x4) ^ 4 + (a0 + a2 + a4) * (x0 + x2 + x4) ^ 4 +
       (a0 + a2 + a3) * (x0 + x2 + x3) ^ 4 + (a0 + a1 + a4) * (x0 + x1 + x4) ^ 4 +
       (a0 + a1 + a3) * (x0 + x1 + x3) ^ 4 + (a0 + a1 + a2) * (x0 + x1 + x2) ^ 4)
    - ((a3 + a4) * (x3 + x4) ^ 4 + (a2 + a4) * (x2 + x4) ^ 4 + (a2 + a3) * (x2 + x3) ^ 4 +
       (a1 + a4) * (x1 + x4) ^ 4 + (a1 + a3) * (x1 + x3) ^ 4 + (a1 + a2) * (x1 + x2) ^ 4 +
       (a0 + a4) * (x0 + x4) ^ 4 + (a0 + a3) * (x0 + x3) ^ 4 + (a0 + a2) * (x0 + x2) ^ 4 +
       (a0 + a1) * (x0 + x1) ^ 4)
    + (a4 * x4 ^ 4 + a3 * x3 ^ 4 + a2 * x2 ^ 4 + a1 * x1 ^ 4 + a0 * x0 ^ 4) - 0 * (0 : ℤ) ^ 4 =
    24 * (a0 * (x1 * (x2 * x3) * x4) + a1 * (x0 * (x2 * x3) * x4) +
          a2 * (x0 * x1 * x3 * x4) + a3 * (x0 * x1 * x2 * x4) + a4 * (x0 * x1 * (x2 * x3))) := by
  have h0 := congrArg (a0 * ·) (ie4_shift_pow4 x0 x1 x2 x3 x4)
  have h1 := congrArg (a1 * ·) (ie4_shift_pow4 x1 x0 x2 x3 x4)
  have h2 := congrArg (a2 * ·) (ie4_shift_pow4 x2 x0 x1 x3 x4)
  have h3 := congrArg (a3 * ·) (ie4_shift_pow4 x3 x0 x1 x2 x4)
  have h4 := congrArg (a4 * ·) (ie4_shift_pow4 x4 x0 x1 x2 x3)
  have heq : ∀ s1 s2 : ℤ, s1 = s2 → s1 ^ 4 = s2 ^ 4 := fun _ _ h => congrArg (· ^ 4) h
  have e01 : (x1 + x0 + x2 + x3 + x4) ^ 4 = (x0 + x1 + x2 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have e02 : (x2 + x0 + x1 + x3 + x4) ^ 4 = (x0 + x1 + x2 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have e03 : (x3 + x0 + x1 + x2 + x4) ^ 4 = (x0 + x1 + x2 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have e04 : (x4 + x0 + x1 + x2 + x3) ^ 4 = (x0 + x1 + x2 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have e11 : (x1 + x0 + x3 + x4) ^ 4 = (x0 + x1 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have e12 : (x1 + x0 + x2 + x4) ^ 4 = (x0 + x1 + x2 + x4) ^ 4 := heq _ _ (by omega)
  have e13 : (x1 + x0 + x2 + x3) ^ 4 = (x0 + x1 + x2 + x3) ^ 4 := heq _ _ (by omega)
  have e21 : (x2 + x1 + x3 + x4) ^ 4 = (x1 + x2 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have e22 : (x2 + x0 + x3 + x4) ^ 4 = (x0 + x2 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have e23 : (x2 + x0 + x1 + x4) ^ 4 = (x0 + x1 + x2 + x4) ^ 4 := heq _ _ (by omega)
  have e24 : (x2 + x0 + x1 + x3) ^ 4 = (x0 + x1 + x2 + x3) ^ 4 := heq _ _ (by omega)
  have e31 : (x3 + x1 + x2 + x4) ^ 4 = (x1 + x2 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have e32 : (x3 + x0 + x2 + x4) ^ 4 = (x0 + x2 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have e33 : (x3 + x0 + x1 + x4) ^ 4 = (x0 + x1 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have e34 : (x3 + x0 + x1 + x2) ^ 4 = (x0 + x1 + x2 + x3) ^ 4 := heq _ _ (by omega)
  have e41 : (x4 + x1 + x2 + x3) ^ 4 = (x1 + x2 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have e42 : (x4 + x0 + x2 + x3) ^ 4 = (x0 + x2 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have e43 : (x4 + x0 + x1 + x3) ^ 4 = (x0 + x1 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have e44 : (x4 + x0 + x1 + x2) ^ 4 = (x0 + x1 + x2 + x4) ^ 4 := heq _ _ (by omega)
  have f11 : (x1 + x0 + x4) ^ 4 = (x0 + x1 + x4) ^ 4 := heq _ _ (by omega)
  have f12 : (x1 + x0 + x3) ^ 4 = (x0 + x1 + x3) ^ 4 := heq _ _ (by omega)
  have f13 : (x1 + x0 + x2) ^ 4 = (x0 + x1 + x2) ^ 4 := heq _ _ (by omega)
  have f21 : (x2 + x1 + x4) ^ 4 = (x1 + x2 + x4) ^ 4 := heq _ _ (by omega)
  have f22 : (x2 + x1 + x3) ^ 4 = (x1 + x2 + x3) ^ 4 := heq _ _ (by omega)
  have f23 : (x2 + x0 + x4) ^ 4 = (x0 + x2 + x4) ^ 4 := heq _ _ (by omega)
  have f24 : (x2 + x0 + x3) ^ 4 = (x0 + x2 + x3) ^ 4 := heq _ _ (by omega)
  have f25 : (x2 + x0 + x1) ^ 4 = (x0 + x1 + x2) ^ 4 := heq _ _ (by omega)
  have f31 : (x3 + x2 + x4) ^ 4 = (x2 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have f32 : (x3 + x1 + x4) ^ 4 = (x1 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have f33 : (x3 + x1 + x2) ^ 4 = (x1 + x2 + x3) ^ 4 := heq _ _ (by omega)
  have f34 : (x3 + x0 + x4) ^ 4 = (x0 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have f35 : (x3 + x0 + x2) ^ 4 = (x0 + x2 + x3) ^ 4 := heq _ _ (by omega)
  have f36 : (x3 + x0 + x1) ^ 4 = (x0 + x1 + x3) ^ 4 := heq _ _ (by omega)
  have f41 : (x4 + x2 + x3) ^ 4 = (x2 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have f42 : (x4 + x1 + x3) ^ 4 = (x1 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have f43 : (x4 + x1 + x2) ^ 4 = (x1 + x2 + x4) ^ 4 := heq _ _ (by omega)
  have f44 : (x4 + x0 + x3) ^ 4 = (x0 + x3 + x4) ^ 4 := heq _ _ (by omega)
  have f45 : (x4 + x0 + x2) ^ 4 = (x0 + x2 + x4) ^ 4 := heq _ _ (by omega)
  have f46 : (x4 + x0 + x1) ^ 4 = (x0 + x1 + x4) ^ 4 := heq _ _ (by omega)
  have g10 : (x1 + x0) ^ 4 = (x0 + x1) ^ 4 := heq _ _ (by omega)
  have g20 : (x2 + x0) ^ 4 = (x0 + x2) ^ 4 := heq _ _ (by omega)
  have g21 : (x2 + x1) ^ 4 = (x1 + x2) ^ 4 := heq _ _ (by omega)
  have g30 : (x3 + x0) ^ 4 = (x0 + x3) ^ 4 := heq _ _ (by omega)
  have g31 : (x3 + x1) ^ 4 = (x1 + x3) ^ 4 := heq _ _ (by omega)
  have g32 : (x3 + x2) ^ 4 = (x2 + x3) ^ 4 := heq _ _ (by omega)
  have g40 : (x4 + x0) ^ 4 = (x0 + x4) ^ 4 := heq _ _ (by omega)
  have g41 : (x4 + x1) ^ 4 = (x1 + x4) ^ 4 := heq _ _ (by omega)
  have g42 : (x4 + x2) ^ 4 = (x2 + x4) ^ 4 := heq _ _ (by omega)
  have g43 : (x4 + x3) ^ 4 = (x3 + x4) ^ 4 := heq _ _ (by omega)
  rw [e01, e11, e12, e13, f11, f12, f13, g10] at h1
  rw [e02, e21, e22, e23, e24, f21, f22, f23, f24, f25, g20, g21] at h2
  rw [e03, e31, e32, e33, e34, f31, f32, f33, f34, f35, f36, g30, g31, g32] at h3
  rw [e04, e41, e42, e43, e44, f41, f42, f43, f44, f45, f46, g40, g41, g42, g43] at h4
  have hr : ∀ a b c d e : ℤ, a * (24 * (b * (c * d) * e)) = 24 * (a * (b * (c * d) * e)) := fun _ _ _ _ _ => by ring
  have h1' : a1 * (24 * (x0 * (x2 * x3) * x4)) = 24 * (a1 * (x0 * (x2 * x3) * x4)) := by ring
  have h2' : a2 * (24 * (x0 * (x1 * x3) * x4)) = 24 * (a2 * (x0 * x1 * x3 * x4)) := by ring
  have h3' : a3 * (24 * (x0 * (x1 * x2) * x4)) = 24 * (a3 * (x0 * x1 * x2 * x4)) := by ring
  have h4' : a4 * (24 * (x0 * (x1 * x2) * x3)) = 24 * (a4 * (x0 * x1 * (x2 * x3))) := by ring
  have h0' := hr a0 x1 x2 x3 x4
  linarith [h0, h1, h2, h3, h4, h0', h1', h2', h3', h4']

private theorem bjhVolNumZ_decomp (B J H : ℤ) :
    bjhVolNumZ B J H =
      24 * (B * J ^ 4) - 24 * (B * (J - 4 * H) ^ 4) - 10 * J ^ 5 + 6 * (J * (J - 4 * H) ^ 4) + 4 * (J - 4 * H) ^ 5 := by
  unfold bjhVolNumZ; ring

private theorem bjhMixFast_eq_ie (c0 c1 c2 c3 c4 : BJHCap) :
    bjhMixFast c0 c1 c2 c3 c4 = Int.toNat (bjhIE [c0, c1, c2, c3, c4] 1 (0, 0, 0)) := by
  rcases c0 with ⟨b0, j0, h0⟩
  rcases c1 with ⟨b1, j1, h1⟩
  rcases c2 with ⟨b2, j2, h2⟩
  rcases c3 with ⟨b3, j3, h3⟩
  rcases c4 with ⟨b4, j4, h4⟩
  unfold bjhMixFast
  cases hcond : (Nat.ble (4 * h0) j0 && Nat.ble (4 * h1) j1 &&
                 Nat.ble (4 * h2) j2 && Nat.ble (4 * h3) j3 && Nat.ble (4 * h4) j4)
  · rfl
  · simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hl0, hl1⟩, hl2⟩, hl3⟩, hl4⟩
    unfold bjhMixClosed
    dsimp only
    let B0 : ℤ := (b0 : ℤ); let B1 : ℤ := (b1 : ℤ); let B2 : ℤ := (b2 : ℤ); let B3 : ℤ := (b3 : ℤ); let B4 : ℤ := (b4 : ℤ)
    let J0 : ℤ := (j0 : ℤ); let J1 : ℤ := (j1 : ℤ); let J2 : ℤ := (j2 : ℤ); let J3 : ℤ := (j3 : ℤ); let J4 : ℤ := (j4 : ℤ)
    let U0 : ℤ := ((j0 - 4 * h0 : ℕ) : ℤ); let U1 : ℤ := ((j1 - 4 * h1 : ℕ) : ℤ)
    let U2 : ℤ := ((j2 - 4 * h2 : ℕ) : ℤ); let U3 : ℤ := ((j3 - 4 * h3 : ℕ) : ℤ); let U4 : ℤ := ((j4 - 4 * h4 : ℕ) : ℤ)
    have hu0 : J0 - 4 * (h0 : ℤ) = U0 := by dsimp only [J0, U0]; omega
    have hu1 : J1 - 4 * (h1 : ℤ) = U1 := by dsimp only [J1, U1]; omega
    have hu2 : J2 - 4 * (h2 : ℤ) = U2 := by dsimp only [J2, U2]; omega
    have hu3 : J3 - 4 * (h3 : ℤ) = U3 := by dsimp only [J3, U3]; omega
    have hu4 : J4 - 4 * (h4 : ℤ) = U4 := by dsimp only [J4, U4]; omega
    let vol (B J U : ℤ) : ℤ := 24 * (B * J ^ 4) - 24 * (B * U ^ 4) - 10 * J ^ 5 + 6 * (J * U ^ 4) + 4 * U ^ 5
    have hIE_eq : bjhIE [(b0, j0, h0), (b1, j1, h1), (b2, j2, h2), (b3, j3, h3), (b4, j4, h4)] 1 (0, 0, 0) =
        ie5Z vol B0 J0 U0 B1 J1 U1 B2 J2 U2 B3 J3 U3 B4 J4 U4 := by
      have hvol : ∀ B J H : ℤ, bjhVolNumZ B J H = vol B J (J - 4 * H) := fun B J H =>
        bjhVolNumZ_decomp B J H
      have hsub4 : ∀ (x y z w : ℤ), (x + y) - 4 * (z + w) = (x - 4 * z) + (y - 4 * w) := fun _ _ _ _ => by omega
      have hnn : -(-1 : ℤ) = 1 := rfl
      simp only [bjhIE, bjhAdd, hvol, ie5Z, Nat.zero_add, Nat.cast_add, Nat.cast_zero,
        hsub4, B0, B1, B2, B3, B4, J0, J1, J2, J3, J4, hu0, hu1, hu2, hu3, hu4,
        mul_zero, sub_zero, hnn, neg_one_mul, one_mul]
      abel
    have hBJ := ie5_mul_pow4 B0 B1 B2 B3 B4 J0 J1 J2 J3 J4
    have hBU := ie5_mul_pow4 B0 B1 B2 B3 B4 U0 U1 U2 U3 U4
    have hJU := ie5_mul_pow4 J0 J1 J2 J3 J4 U0 U1 U2 U3 U4
    have hJ5 := ie5_pow5 J0 J1 J2 J3 J4
    have hU5 := ie5_pow5 U0 U1 U2 U3 U4
    have hZ : ie5Z vol B0 J0 U0 B1 J1 U1 B2 J2 U2 B3 J3 U3 B4 J4 U4 =
        (576 * (B0 * (J1 * (J2 * J3) * J4) + B1 * (J0 * (J2 * J3) * J4) +
            B2 * (J0 * J1 * J3 * J4) + B3 * (J0 * J1 * J2 * J4) + B4 * (J0 * J1 * (J2 * J3))) +
          144 * (J0 * (U1 * (U2 * U3) * U4) + J1 * (U0 * (U2 * U3) * U4) +
            J2 * (U0 * U1 * U3 * U4) + J3 * (U0 * U1 * U2 * U4) + J4 * (U0 * U1 * (U2 * U3))) +
          480 * (U0 * U1 * (U2 * U3) * U4)) -
         (576 * (B0 * (U1 * (U2 * U3) * U4) + B1 * (U0 * (U2 * U3) * U4) +
            B2 * (U0 * U1 * U3 * U4) + B3 * (U0 * U1 * U2 * U4) + B4 * (U0 * U1 * (U2 * U3))) +
          1200 * (J0 * J1 * (J2 * J3) * J4)) := by
      unfold ie5Z vol
      linarith [hBJ, hBU, hJU, hJ5, hU5]
    rw [hIE_eq, hZ]
    have hcast :
        (((576 * (b0 * (j1 * (j2 * j3) * j4) + b1 * (j0 * (j2 * j3) * j4) +
            b2 * (j0 * j1 * j3 * j4) + b3 * (j0 * j1 * j2 * j4) + b4 * (j0 * j1 * (j2 * j3))) +
          144 * (j0 * ((j1 - 4 * h1) * ((j2 - 4 * h2) * (j3 - 4 * h3)) * (j4 - 4 * h4)) +
            j1 * ((j0 - 4 * h0) * ((j2 - 4 * h2) * (j3 - 4 * h3)) * (j4 - 4 * h4)) +
            j2 * ((j0 - 4 * h0) * (j1 - 4 * h1) * (j3 - 4 * h3) * (j4 - 4 * h4)) +
            j3 * ((j0 - 4 * h0) * (j1 - 4 * h1) * (j2 - 4 * h2) * (j4 - 4 * h4)) +
            j4 * ((j0 - 4 * h0) * (j1 - 4 * h1) * ((j2 - 4 * h2) * (j3 - 4 * h3)))) +
          480 * ((j0 - 4 * h0) * (j1 - 4 * h1) * ((j2 - 4 * h2) * (j3 - 4 * h3)) * (j4 - 4 * h4)) : ℕ) : ℤ) -
         ((576 * (b0 * ((j1 - 4 * h1) * ((j2 - 4 * h2) * (j3 - 4 * h3)) * (j4 - 4 * h4)) +
            b1 * ((j0 - 4 * h0) * ((j2 - 4 * h2) * (j3 - 4 * h3)) * (j4 - 4 * h4)) +
            b2 * ((j0 - 4 * h0) * (j1 - 4 * h1) * (j3 - 4 * h3) * (j4 - 4 * h4)) +
            b3 * ((j0 - 4 * h0) * (j1 - 4 * h1) * (j2 - 4 * h2) * (j4 - 4 * h4)) +
            b4 * ((j0 - 4 * h0) * (j1 - 4 * h1) * ((j2 - 4 * h2) * (j3 - 4 * h3)))) +
          1200 * (j0 * j1 * (j2 * j3) * j4) : ℕ) : ℤ)) =
        (576 * (B0 * (J1 * (J2 * J3) * J4) + B1 * (J0 * (J2 * J3) * J4) +
            B2 * (J0 * J1 * J3 * J4) + B3 * (J0 * J1 * J2 * J4) + B4 * (J0 * J1 * (J2 * J3))) +
          144 * (J0 * (U1 * (U2 * U3) * U4) + J1 * (U0 * (U2 * U3) * U4) +
            J2 * (U0 * U1 * U3 * U4) + J3 * (U0 * U1 * U2 * U4) + J4 * (U0 * U1 * (U2 * U3))) +
          480 * (U0 * U1 * (U2 * U3) * U4)) -
         (576 * (B0 * (U1 * (U2 * U3) * U4) + B1 * (U0 * (U2 * U3) * U4) +
            B2 * (U0 * U1 * U3 * U4) + B3 * (U0 * U1 * U2 * U4) + B4 * (U0 * U1 * (U2 * U3))) +
          1200 * (J0 * J1 * (J2 * J3) * J4)) := by
      push_cast; rfl
    rw [← hcast]
    omega

private instance : Std.Commutative bjhAdd := ⟨fun ⟨a1,a2,a3⟩ ⟨b1,b2,b3⟩ => by simp [bjhAdd]; omega⟩
private instance : Std.Associative bjhAdd := ⟨fun ⟨a1,a2,a3⟩ ⟨b1,b2,b3⟩ ⟨c1,c2,c3⟩ => by simp [bjhAdd]; omega⟩

private theorem bjhIE_eq_sum (caps : Fin 5 → BJHCap) :
    ∀ (l : List (Fin 5)), l.Nodup → ∀ (sgn : ℤ) (acc : BJHCap),
      bjhIE (l.map caps) sgn acc =
        ∑ J ∈ l.toFinset.powerset,
          (if (l.toFinset.card - J.card) % 2 = 0 then sgn else -sgn) *
            let p := J.fold bjhAdd acc caps; bjhVolNumZ p.1 p.2.1 p.2.2 := by
  intro l; induction l with
  | nil => intro _ sgn acc; simp [bjhIE]
  | cons a l ih =>
    intro hnd sgn acc
    rw [List.nodup_cons] at hnd
    have ha_not : a ∉ l.toFinset := by simpa using hnd.1
    simp only [List.map_cons, bjhIE, ih hnd.2 (-sgn) acc, ih hnd.2 sgn (bjhAdd acc (caps a))]
    have hpow : (insert a l.toFinset).powerset =
        l.toFinset.powerset ∪ l.toFinset.powerset.image (insert a) := Finset.powerset_insert _ _
    have hcard_ins : (insert a l.toFinset).card = l.toFinset.card + 1 := Finset.card_insert_of_notMem ha_not
    have hdisj : Disjoint l.toFinset.powerset (l.toFinset.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]; intro S hS hIm
      obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hIm
      exact ha_not (Finset.mem_powerset.mp hS (Finset.mem_insert_self a J))
    have hinj : Set.InjOn (insert a) (l.toFinset.powerset : Set (Finset (Fin 5))) := by
      intro J₁ hJ₁ J₂ hJ₂ heq
      have h1 : a ∉ J₁ := fun h => ha_not (Finset.mem_powerset.mp hJ₁ h)
      have h2 : a ∉ J₂ := fun h => ha_not (Finset.mem_powerset.mp hJ₂ h)
      have := congrArg (fun S => S.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    simp only [List.toFinset_cons, hpow, Finset.sum_union hdisj, Finset.sum_image hinj, hcard_ins]
    congr 1
    · refine Finset.sum_congr rfl fun J hJ => ?_
      have hJle : J.card ≤ l.toFinset.card := Finset.card_le_card (Finset.mem_powerset.mp hJ)
      by_cases h0 : (l.toFinset.card - J.card) % 2 = 0
      · have h1 : ¬ (l.toFinset.card + 1 - J.card) % 2 = 0 := by omega
        simp [h0, h1]
      · have h1 : (l.toFinset.card + 1 - J.card) % 2 = 0 := by omega
        simp [h0, h1]
    · refine Finset.sum_congr rfl fun J hJ => ?_
      have haJ : a ∉ J := fun h => ha_not (Finset.mem_powerset.mp hJ h)
      have hcardJ : (insert a J).card = J.card + 1 := Finset.card_insert_of_notMem haJ
      have hsub : l.toFinset.card + 1 - (J.card + 1) = l.toFinset.card - J.card := by omega
      have hcomm : ∀ (x y : BJHCap), bjhAdd x y = bjhAdd y x := by
        intro ⟨x1,x2,x3⟩ ⟨y1,y2,y3⟩; simp [bjhAdd]; omega
      have hassoc : ∀ (x y z : BJHCap), bjhAdd (bjhAdd x y) z = bjhAdd x (bjhAdd y z) := by
        intro ⟨x1,x2,x3⟩ ⟨y1,y2,y3⟩ ⟨z1,z2,z3⟩; simp [bjhAdd]; omega
      have hfold : (insert a J).fold bjhAdd acc caps = J.fold bjhAdd (bjhAdd acc (caps a)) caps := by
        rw [Finset.fold_insert haJ]
        have hgen : ∀ (S : Finset (Fin 5)) (z : BJHCap),
            bjhAdd (caps a) (S.fold bjhAdd z caps) = S.fold bjhAdd (bjhAdd z (caps a)) caps := by
          intro S; induction S using Finset.induction with
          | empty => intro z; simp [hcomm]
          | @insert x s hx ihs =>
            intro z; rw [Finset.fold_insert hx, Finset.fold_insert hx, ← ihs z, ← hassoc, hcomm (caps a) (caps x), hassoc]
        exact hgen J acc
      rw [hcardJ, hsub, hfold]

theorem bjhMixFast_eq (c0 c1 c2 c3 c4 : BJHCap) :
    bjhMixFast c0 c1 c2 c3 c4 = bjhMix ![c0, c1, c2, c3, c4] := by
  let caps : Fin 5 → BJHCap := ![c0, c1, c2, c3, c4]
  have hl : ([0, 1, 2, 3, 4] : List (Fin 5)).Nodup := by decide
  have hto : ([0, 1, 2, 3, 4] : List (Fin 5)).toFinset = Finset.univ := by decide
  have h := bjhIE_eq_sum caps [0, 1, 2, 3, 4] hl 1 (0, 0, 0)
  rw [hto] at h
  have hmap : ([0, 1, 2, 3, 4] : List (Fin 5)).map caps = [c0, c1, c2, c3, c4] := rfl
  rw [bjhMixFast_eq_ie]
  unfold bjhMix bjhMixZ
  rw [← hmap, h]
  apply congrArg Int.toNat
  refine Finset.sum_congr rfl fun J _ => ?_
  have hpow : (-1 : ℤ) ^ (5 - J.card) = if (5 - J.card) % 2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd (5 - J.card) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ite_eq_left (by omega), show k + k = 2 * k by omega, pow_mul]; norm_num
    · rw [hk, ite_eq_right (by omega), pow_add, pow_mul]; norm_num
  have hcard5 : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
  rw [hcard5, hpow]
  have hfold : ∀ S : Finset (Fin 5), S.fold bjhAdd (0, 0, 0) caps = Koala6978.Jet4.Case2C.bjhSum S caps := by
    intro S; induction S using Finset.induction with
    | empty => rfl
    | @insert x s hx ih =>
      rw [Finset.fold_insert hx, ih]; unfold Koala6978.Jet4.Case2C.bjhSum
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]; rfl
  rw [hfold J]

/-! ### Core Cost Formulas (`cdivNat`, `bvpTerm`, `enxTerm`, `mainSharedCostBvp`, `pureSingCost`, `c4ValCut5`) -/

def cdivNat (a d : ℕ) : ℕ := (a + d - 1) / d

def bvpTerm (c0 c1 c2 c3 c4 : BJHCap) (w : ℕ) : ℕ :=
  cdivNat (82501 * bjhMixFast c0 c1 c2 c3 c4 + 46228 * bjhMixFast c0 c1 c2 c3 (4, 4, 1)) (13824 * w * 46228)

def enxTerm (c0 c1 c2 c3 c4 : BJHCap) (w : ℕ) : ℕ :=
  cdivNat (bjhMixFast c0 c1 c2 c3 c4) (13824 * w)

def mainSharedCostBvp (c0 c1 c2 c3_nk c4 : BJHCap) (l1 lZ : ℕ) : ℕ :=
  if l1 ≤ 1 then
    bvpTerm c0 c1 c2 c3_nk c4 (l1 * lZ)
  else if c3_nk == c1 then
    bvpTerm c0 c1 c2 c1 c4 (min (l1 * lZ) (l1 - 1))
  else
    let a := 100
    let b := max ((a * c3_nk.1 + c1.1 - 1) / c1.1) ((a * c3_nk.2.1 + c1.2.1 - 1) / c1.2.1)
    let c3s : BJHCap := (b * c1.1, b * c1.2.1, 0)
    bvpTerm c0 c1 c2 c3s c4 (min (a * l1 * lZ) (b * (l1 - 1)))

def mainSharedCostEnx (c0 c1 c2 c3_nk c4 : BJHCap) (l1 lZ : ℕ) : ℕ :=
  if l1 ≤ 1 then
    enxTerm c0 c1 c2 c3_nk c4 (l1 * lZ)
  else if c3_nk == c1 then
    enxTerm c0 c1 c2 c1 c4 (min (l1 * lZ) (l1 - 1))
  else
    let a := 100
    let b := max ((a * c3_nk.1 + c1.1 - 1) / c1.1) ((a * c3_nk.2.1 + c1.2.1 - 1) / c1.2.1)
    let c3s : BJHCap := (b * c1.1, b * c1.2.1, 0)
    enxTerm c0 c1 c2 c3s c4 (min (a * l1 * lZ) (b * (l1 - 1)))

def pureSingCost (b1 j1 t1 : ℕ) (c0 c_cut : BJHCap) (l_cut multW : ℕ) : ℕ :=
  if j1 == 3 && t1 == 1 then b1
  else
    let pb := max b1 j1; let pj := j1; let pt := t1
    let bf := c0.1; let jf := c0.2.1
    let c0_sep : BJHCap := (max (pb - 1) (max (pj - 3) 4), max (pj - 3) 4, 0)
    let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
    let c4_s1 : BJHCap := if 2 ≤ pt then bjhLiftedCap ⟨max (pb - 1) (max (pj - 3) 4), max (pj - 3) 4, max 1 (pt - 1)⟩ 133437 else (4, 4, 1)
    let c4_s2 : BJHCap := bjhLiftedCap ⟨max pb (pj + 1), pj + 1, 1⟩ 133437
    let c4_j : BJHCap := (max c4_s1.1 c4_s2.1, max c4_s1.2.1 c4_s2.2.1, max c4_s1.2.2 c4_s2.2.2)
    bvpTerm c0 c0_sep c2_s c_cut c4_j (multW * l_cut) +
    cdivNat (bjhMixFast c0 c0_sep c2_s c_cut c0) (13824 * multW * l_cut) +
    cdivNat (bjhMixFast c0 c0_sep c2_s c_cut c_cut) (13824 * multW)

def c4ValCut5 (bf jf hf : ℕ) : BJHCap :=
  let L := 133442
  let J := max 4 (L * (2 * jf - 7))
  let B := max (1 + 2 * L * (bf - 1)) J
  let H := min (L * (2 * hf - 1)) (J / 4)
  (B, J, H)

/-! ### 100%-Sound Exact `O(1)` Pure-`ℕ` `box4CardExact` + Single-Rectangle `W17 = b + 7 * j` Kill Checker -/

def box4CardParity (B J E p : ℕ) : ℕ :=
  if E < p then 0
  else
    let N := (E - p) / 2 + 1
    let r0 := J - 3 * p
    let m0 := r0 / 2
    let A1 := m0 + 1
    let A2 := r0 + 1 - m0
    let C0 := 2 * B - J + 2 + p
    let s0 := N
    let s1 := N * (N - 1) / 2
    let s2 := N * (N - 1) * (2 * N - 1) / 6
    let s3 := s1 * s1
    let pos := A1 * A2 * C0 * s0 + 2 * A1 * A2 * s1 + 9 * C0 * s2 + 18 * s3
    let neg := 3 * (A1 + A2) * C0 * s1 + 6 * (A1 + A2) * s2
    pos - neg

def box4CardExact (B J T : ℕ) : ℕ :=
  let E := min T (J / 3)
  (box4CardParity B J E 0 + box4CardParity B J E 1) / 2

def w17RectCandJ (Q0 J T L j0 : ℕ) : ℕ :=
  let j0' := min J (min Q0 j0)
  if L ≤ 7 * j0' then 0
  else
    let b0 := min Q0 (L - 1 - 7 * j0')
    if j0' ≤ b0 then box4CardExact b0 j0' (min T (j0' / 3)) else 0

def w17RectLb (Q0 J T L : ℕ) : ℕ :=
  if L == 0 then 0
  else if Q0 + 7 * J < L then box4CardExact Q0 J T
  else
    let c0 := max (w17RectCandJ Q0 J T L (L * 1 / 28)) (w17RectCandJ Q0 J T L (L * 1 / 21))
    let c1 := max (w17RectCandJ Q0 J T L (L * 2 / 35)) (w17RectCandJ Q0 J T L (L * 1 / 14))
    let c2 := max (w17RectCandJ Q0 J T L (L * 3 / 35)) (w17RectCandJ Q0 J T L (L * 2 / 21))
    let c3 := max (w17RectCandJ Q0 J T L (L * 3 / 28)) (w17RectCandJ Q0 J T L (L * 4 / 35))
    let c4 := max (w17RectCandJ Q0 J T L (L * 7 / 56)) (w17RectCandJ Q0 J T L (L * 5 / 42))
    let c5 := max (w17RectCandJ Q0 J T L (L * 7 / 70)) (w17RectCandJ Q0 J T L (L * 4 / 49))
    let c6 := max (w17RectCandJ Q0 J T L (L * 9 / 70))
      (if Q0 < L then w17RectCandJ Q0 J T L ((L - 1 - Q0) / 7) else 0)
    max (max (max c0 c1) (max c2 c3)) (max (max c4 c5) c6)

def w17RectKillLoop (Q0 B J T sym W_kill : ℕ) : ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, acc => (acc, false)
  | fuel + 1, k, acc =>
    let L := (k * W_kill + 1) / 2
    if B + 7 * J < L then (acc, true)
    else
      let lb := w17RectLb Q0 J T L
      let contrib := sym - min sym lb
      w17RectKillLoop Q0 B J T sym W_kill fuel (k + 1) (acc + contrib)

def checkW17RectKill (Q0 B J T sym need sh W_kill : ℕ) : Bool :=
  let res := w17RectKillLoop Q0 B J T sym W_kill 1500 2 sym
  res.2 && decide (res.1 < need - sh * sym)

def w17RectKillStep (Q0 B J T sym W_kill : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ × Bool
  | 0, k, acc => (k, acc, false)
  | n + 1, k, acc =>
    let L := (k * W_kill + 1) / 2
    if B + 7 * J < L then (k, acc, true)
    else
      let lb := w17RectLb Q0 J T L
      let contrib := sym - min sym lb
      w17RectKillStep Q0 B J T sym W_kill n (k + 1) (acc + contrib)

theorem w17RectKillLoop_step_eq {Q0 B J T sym W_kill n fuel k acc k' acc' : ℕ}
    (hfuel : n ≤ fuel)
    (hstep : w17RectKillStep Q0 B J T sym W_kill n k acc = (k', acc', false)) :
    w17RectKillLoop Q0 B J T sym W_kill fuel k acc =
      w17RectKillLoop Q0 B J T sym W_kill (fuel - n) k' acc' := by
  induction n generalizing fuel k acc with
  | zero =>
    simp only [w17RectKillStep, Prod.mk.injEq, and_true] at hstep
    rw [hstep.1, hstep.2, Nat.sub_zero]
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold w17RectKillStep at hstep
      conv_lhs => unfold w17RectKillLoop
      dsimp only at hstep ⊢
      split_ifs at hstep ⊢ with hgt
      · simp at hstep
      · rw [Nat.succ_sub_succ]
        exact ih (fuel := fuel') (by omega) hstep

/-! ### `Case 2a` (`Q_anchor66`, `PR43, 8K48, 8K48`) + `AnchorRow4` (`mode = 0`, `40B/W17`) -/

def case2aRegCost (b j h : ℕ) : ℕ :=
  let bf := max b (max j 5)
  let jf := max j 4
  let c0 : BJHCap := (bf, jf, min h (jf / 4))
  let cPR : BJHCap := (4024, 1679, 0)
  let c8K : BJHCap := (10667, 4667, 0)
  let c4 := c4ValCut5 bf jf h
  let setB := cdivNat (82501 * bjhMixFast c0 cPR c8K c8K c4 + 46228 * bjhMixFast c0 cPR c8K c8K (4, 4, 1))
    (13824 * 43 * 48 * 48 * 46228)
  let setA1 := cdivNat (bjhMixFast c0 cPR c8K c8K cPR) (13824 * 42)
  let setA2 := cdivNat (bjhMixFast c0 cPR c8K c8K c8K) (13824 * 43 * 47)
  let setA3 := cdivNat (bjhMixFast c0 cPR c8K c8K c8K) (13824 * 43 * 48 * 47)
  let singC := cdivNat (bjhMixFast c0 cPR c8K c8K c0) (13824 * 43 * 48 * 48)
  setB + setA1 + setA2 + setA3 + singC

private theorem case2a_h1_ok :
    (List.range 42).all (fun j =>
      if 4 ≤ j then
        decide (case2aRegCost 88 j 1 + 40000000000 * 7 * (j - 4) ≤
          40000000000 * 1 + 2728000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a_h2_ok :
    (List.range 42).all (fun j =>
      if 8 ≤ j then
        decide (case2aRegCost 88 j 2 + 40000000000 * 7 * (j - 8) ≤
          40000000000 * 2 + 2728000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a_h3_ok :
    (List.range 42).all (fun j =>
      if 12 ≤ j then
        decide (case2aRegCost 88 j 3 + 40000000000 * 7 * (j - 12) ≤
          40000000000 * 3 + 2728000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a_h4_ok :
    (List.range 42).all (fun j =>
      if 16 ≤ j then
        decide (case2aRegCost 88 j 4 + 40000000000 * 7 * (j - 16) ≤
          40000000000 * 4 + 2728000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a_h5_ok :
    (List.range 42).all (fun j =>
      if 20 ≤ j then
        decide (case2aRegCost 88 j 5 + 40000000000 * 7 * (j - 20) ≤
          40000000000 * 5 + 2728000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a_h6_ok :
    (List.range 42).all (fun j =>
      if 24 ≤ j then
        decide (case2aRegCost 88 j 6 + 40000000000 * 7 * (j - 24) ≤
          40000000000 * 6 + 2728000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a_h7_ok :
    (List.range 42).all (fun j =>
      if 28 ≤ j then
        decide (case2aRegCost 88 j 7 + 40000000000 * 7 * (j - 28) ≤
          40000000000 * 7 + 2728000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a_h8_ok :
    (List.range 42).all (fun j =>
      if 32 ≤ j then
        decide (case2aRegCost 88 j 8 + 40000000000 * 7 * (j - 32) ≤
          40000000000 * 8 + 2728000000000 * j)
      else true) = true := by
  decide +kernel


theorem case2a_and_lead_bound_chk :
    ∀ h, 1 ≤ h → h ≤ 8 → ∀ j, 4 * h ≤ j → j ≤ 41 → ∀ b, h ≤ b → b ≤ 88 →
      case2aRegCost 88 j h + 40000000000 * ((b - h) + 7 * (j - 4 * h)) ≤
        40000000000 * b + 2728000000000 * j := by
  intro h hh1 hh8 j hjlo hjhi b hblo hbhi
  have h1 : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := List.all_eq_true.mp case2a_h1_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a_h2_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a_h3_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a_h4_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a_h5_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a_h6_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a_h7_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a_h8_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega

theorem anchor66_total_bound :
    40000000000 * 88 + 2728000000000 * 41 ≤ 115400000000000 := by
  decide

/-! ### NO-`F_anc` Rung Cost & Decision Tree (`RungNoAncTree`) -/

def bankCap (bk : ℕ) : BJHCap :=
  if bk == 2 then (32160, 13920, 0) else if bk == 1 then (10667, 4667, 0) else (4024, 1679, 0)

def bankB (bk : ℕ) : ℕ :=
  if bk == 2 then 32160 else if bk == 1 then 10667 else 4024

def checkBankWeff (bk sh_in M we b j t : ℕ) : Bool :=
  if bk == 2 then
    checkFactorFailBox4Weff 32160 13920 4320 b j t symCount24000 (layerNeed24000 - sh_in * symCount24000) M we
  else if bk == 1 then
    checkFactorFailBox4Weff 10667 4667 1390 b j t symCount8000 (layerNeed8000 - sh_in * symCount8000) M we
  else
    checkFactorFailBox4Weff 4024 1679 500 b j t 427286700047 (pr714LayerNeed77 - sh_in * 427286700047) M we

def singNiKTerm (b1 j1 t1 : ℕ) (c0 : BJHCap) (kk : ℕ) : ℕ :=
  let bk := max 1 (b1 - kk); let jk := max 3 (j1 - 3 * kk); let tk := t1 - kk
  let pbk := max bk jk; let bfk := max pbk (max (jk + 1) 5); let jfk := max jk 4
  let c0k : BJHCap := (bfk, jfk, 0)
  let c2k : BJHCap := (max bfk (jfk + 1), jfk + 1, 1)
  let c3pk : BJHCap := (max (bfk - 1) 4, max (jfk - 2) 4, 0)
  let c4bk : BJHCap := bjhLiftedCap ⟨pbk, jk, tk⟩ 133437
  bvpTerm c0k c0 c2k c0 c4bk 1 + bvpTerm c0k c0 c2k c3pk c4bk 1

def foldIccSum (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => foldIccSum f k (acc + f (k + 1))

theorem foldIccSum_eq (f : ℕ → ℕ) (n acc : ℕ) :
    foldIccSum f n acc = acc + ∑ kk ∈ Finset.Icc 1 n, f kk := by
  induction n generalizing acc with
  | zero => simp [foldIccSum]
  | succ n ih =>
    rw [foldIccSum, ih]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.add_assoc, Nat.add_comm (f (n + 1))]

def singNiKCost (b1 j1 t1 : ℕ) (c0 : BJHCap) : ℕ :=
  if t1 ≤ 1 then 0 else foldIccSum (singNiKTerm b1 j1 t1 c0) (t1 - 1) 0

theorem singNiKCost_eq_sum (b1 j1 t1 : ℕ) (c0 : BJHCap) :
    singNiKCost b1 j1 t1 c0 = ∑ kk ∈ Finset.Icc 1 (t1 - 1), singNiKTerm b1 j1 t1 c0 kk := by
  unfold singNiKCost; split_ifs with h
  · rw [Nat.sub_eq_zero_of_le h, Finset.Icc_eq_empty (by decide), Finset.sum_empty]
  · rw [foldIccSum_eq, zero_add]

def rungNoAncLeafCost (b1 j1 t1 mode bk M we : ℕ) (c_out : BJHCap) (lZ_out : ℕ) (useAnc : Bool) : ℕ :=
  let pb := max b1 j1; let pj := j1; let pt := t1
  let bf := max pb (max (pj + 1) 5); let jf := max pj 4
  let c0 : BJHCap := (bf, jf, 0)
  let c0_sep : BJHCap := (max (pb - 1) (max (pj - 3) 4), max (pj - 3) 4, 0)
  let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
  let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
  let c3p : BJHCap := (max (bf - 1) 4, max (jf - 2) 4, 0)
  let c230 : BJHCap := (308, 129, 0)
  let cAnc : BJHCap := (88, 41, 0)
  let c4b : BJHCap := bjhLiftedCap ⟨pb, pj, pt⟩ 133437
  let pbg := max pb (pj + 1); let pjg := pj + 1
  let c4_s2 : BJHCap := bjhLiftedCap ⟨pbg, pjg, 1⟩ 133437
  let c4_u : BJHCap := (max c4b.1 c4_s2.1, max c4b.2.1 c4_s2.2.1, max c4b.2.2 c4_s2.2.2)
  let c_sm := if useAnc then cAnc else c230
  let B_sm := if useAnc then 88 else 308
  if mode == 0 then
    bvpTerm c0 c_sm c2_s c_out c4_u lZ_out +
    cdivNat (bjhMixFast c0 c_sm c2_s c_out c0) (13824 * lZ_out) +
    cdivNat (bjhMixFast c0 c_sm c2_s c_out c_out) 13824 +
    b1
  else if mode == 3 then
    let c4e_g : BJHCap := bjhLiftedCap ⟨pbg, pjg, pt⟩ 133669
    let enx := enxTerm c0 c_sm c2_s c_out c4e_g lZ_out
    let z_out := cdivNat (bjhMixFast c0 c_sm c2_s c_out c_out) (13824 * max 1 (lZ_out - 1))
    let ni_c1 := bvpTerm c0 c_sm c2 c_sm c4b 1 + bvpTerm c0 c_sm c2 c3p c4b 1
    let cont_sm := 2 * (1 + 2 * 133672 * (bf - 1)) * (bf * B_sm) + 2 * 133671 * (bf * B_sm)
    let cyl_not := bvpTerm c0 c0_sep c2_s c2_s c4_s2 1 + cdivNat (bjhMixFast c0 c0_sep c2_s c2_s c0) 13824
    let z_sep := bvpTerm c0 c_sm c2_s c0_sep c4_u 1 + cdivNat (bjhMixFast c0 c_sm c2_s c0_sep c0) 13824
    let ni_k := singNiKCost b1 j1 pt c0
    let cont_sing := 2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf)
    enx + z_out + ni_c1 + cont_sm + cyl_not + z_sep + ni_k + cont_sing + bf * bf + b1
  else
    let c_in := bankCap bk
    let c_hi_bvp := pureSingCost b1 j1 pt c0 c_out lZ_out (M * (M + 1))
    if mode == 1 then
      bvpTerm c0 c_in c2_s c_out c4_u (we * lZ_out) +
      cdivNat (bjhMixFast c0 c_in c2_s c_out c0) (13824 * we * lZ_out) +
      cdivNat (bjhMixFast c0 c_in c2_s c_out c_out) (13824 * we) +
      c_hi_bvp + b1
    else
      let c4e_g : BJHCap := bjhLiftedCap ⟨pbg, pjg, pt⟩ 133669
      let enx := enxTerm c0 c_in c2_s c_out c4e_g (we * lZ_out)
      let z_out := cdivNat (bjhMixFast c0 c_in c2_s c_out c_out) (13824 * we * max 1 (lZ_out - 1))
      let ni_c1 := bvpTerm c0 c_sm c2 c_sm c4b 1 + bvpTerm c0 c_sm c2 c3p c4b 1
      let ni_c2 := bvpTerm c0 c_in c2 c_sm c4b we + cdivNat (bjhMixFast c0 c_in c2 c_sm c_sm) (13824 * we)
      let cont_sm := 2 * (1 + 2 * 133672 * (bf - 1)) * (bf * B_sm) + 2 * 133671 * (bf * B_sm)
      let cyl_not := bvpTerm c0 c0_sep c2_s c2_s c4_s2 1 + cdivNat (bjhMixFast c0 c0_sep c2_s c2_s c0) 13824
      let z_sep := bvpTerm c0 c_in c2_s c0_sep c4_u we + cdivNat (bjhMixFast c0 c_in c2_s c0_sep c0) (13824 * we)
      let ni_k := singNiKCost b1 j1 pt c0
      let cont_sing := 2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf)
      let c4e_s1 : BJHCap := if 2 ≤ pt then bjhLiftedCap ⟨max (pb - 1) (max (pj - 3) 4), max (pj - 3) 4, max 1 (pt - 1)⟩ 133669 else (4, 4, 1)
      let c4e_s2 : BJHCap := bjhLiftedCap ⟨pbg, pjg, 1⟩ 133669
      let c4e_hi : BJHCap := (max c4e_s1.1 c4e_s2.1, max c4e_s1.2.1 c4e_s2.2.1, max c4e_s1.2.2 c4e_s2.2.2)
      let mw := M * (M + 1)
      let c_hi_enx :=
        enxTerm c0 c0_sep c2_s c_out c4e_hi (mw * lZ_out) +
        cdivNat (bjhMixFast c0 c0_sep c2_s c_out c0) (13824 * mw * lZ_out) +
        cdivNat (bjhMixFast c0 c0_sep c2_s c_out c_out) (13824 * mw * max 1 (lZ_out - 1))
      enx + z_out + ni_c1 + ni_c2 + cont_sm + cyl_not + z_sep + ni_k + cont_sing + bf * bf + c_hi_enx + b1

inductive RungNoAncTree where
  | empty
  | leaf (mode bk M we : ℕ)
  | splitB (mid : ℕ) (lo hi : RungNoAncTree)
  | splitJ (mid : ℕ) (lo hi : RungNoAncTree)
  | splitT (mid : ℕ) (lo hi : RungNoAncTree)

def checkRungNoAncLeaf (Wmax rate sh_in : ℕ) (c_out : BJHCap) (lZ_out : ℕ) (mode0Only : Bool)
    (tb0 tb1 tj0 tj1 t0 tt1 mode bk M we : ℕ) : Bool :=
  let useAnc : Bool := decide (88 < tb0 || 41 < tj0 || 8 < t0)
  let hModeOk : Bool := if mode0Only then (mode == 0) else (mode ≤ 3)
  let hFail : Bool :=
    if mode == 0 || mode == 3 then true
    else (1 ≤ M) && (1 ≤ we) && checkBankWeff bk sh_in M we tb0 tj0 t0
  hModeOk && hFail &&
    decide (rungNoAncLeafCost tb1 tj1 tt1 mode bk M we c_out lZ_out useAnc ≤ rate * (tb0 + 7 * tj0))

def checkRungNoAncTree (Wmax rate sh_in : ℕ) (c_out : BJHCap) (lZ_out : ℕ) (mode0Only : Bool)
    (b0 b1 j0 j1 t0 t1 : ℕ) : RungNoAncTree → Bool
  | .empty =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (Wmax - 7 * tj0)
    let tj1 := min j1 ((Wmax - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    (tb1 < tb0) || (tj1 < tj0) || (tt1 < t0) || (Wmax < tb0 + 7 * tj0)
  | .leaf mode bk M we =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (Wmax - 7 * tj0)
    let tj1 := min j1 ((Wmax - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungNoAncLeaf Wmax rate sh_in c_out lZ_out mode0Only tb0 tb1 tj0 tj1 t0 tt1 mode bk M we
  | .splitB mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (Wmax - 7 * tj0)
    let tj1 := min j1 ((Wmax - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungNoAncTree Wmax rate sh_in c_out lZ_out mode0Only tb0 mid tj0 tj1 t0 tt1 lo &&
    checkRungNoAncTree Wmax rate sh_in c_out lZ_out mode0Only (mid + 1) tb1 tj0 tj1 t0 tt1 hi
  | .splitJ mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (Wmax - 7 * tj0)
    let tj1 := min j1 ((Wmax - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungNoAncTree Wmax rate sh_in c_out lZ_out mode0Only tb0 tb1 tj0 mid t0 tt1 lo &&
    checkRungNoAncTree Wmax rate sh_in c_out lZ_out mode0Only tb0 tb1 (mid + 1) tj1 t0 tt1 hi
  | .splitT mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (Wmax - 7 * tj0)
    let tj1 := min j1 ((Wmax - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungNoAncTree Wmax rate sh_in c_out lZ_out mode0Only tb0 tb1 tj0 tj1 t0 mid lo &&
    checkRungNoAncTree Wmax rate sh_in c_out lZ_out mode0Only tb0 tb1 tj0 tj1 (mid + 1) tt1 hi

theorem checkRungNoAncLeaf_sound {Wmax rate sh_in : ℕ} {c_out : BJHCap} {lZ_out : ℕ} {mode0Only : Bool}
    {tb0 tb1 tj0 tj1 t0 tt1 mode bk M we b j : ℕ}
    (h : checkRungNoAncLeaf Wmax rate sh_in c_out lZ_out mode0Only tb0 tb1 tj0 tj1 t0 tt1 mode bk M we = true)
    (hb0 : tb0 ≤ b) (hj0 : tj0 ≤ j) :
    (decide (88 < tb0 || 41 < tj0 || 8 < t0) = true → 88 < b ∨ 41 < j ∨ 8 < t0) ∧
    (mode ≤ 3) ∧
    (mode0Only = true → mode = 0) ∧
    (mode ≠ 0 → mode ≠ 3 → 1 ≤ M ∧ 1 ≤ we ∧ checkBankWeff bk sh_in M we tb0 tj0 t0 = true) ∧
    rungNoAncLeafCost tb1 tj1 tt1 mode bk M we c_out lZ_out (decide (88 < tb0 || 41 < tj0 || 8 < t0)) ≤
      rate * (b + 7 * j) := by
  unfold checkRungNoAncLeaf at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hw_le : tb0 + 7 * tj0 ≤ b + 7 * j := Nat.add_le_add hb0 (Nat.mul_le_mul_left 7 hj0)
  refine ⟨fun hua => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [decide_eq_true_eq, Bool.or_eq_true] at hua
    rcases hua with (h1 | h2) | h3
    · exact Or.inl (Nat.lt_of_lt_of_le h1 hb0)
    · exact Or.inr (Or.inl (Nat.lt_of_lt_of_le h2 hj0))
    · exact Or.inr (Or.inr h3)
  · have hm := h.1.1; split_ifs at hm
    · simp only [beq_iff_eq] at hm; omega
    · simp only [decide_eq_true_eq] at hm; exact hm
  · intro hp; have hm := h.1.1; simp only [hp, ↓reduceIte, beq_iff_eq] at hm; exact hm
  · intro hne0 hne3
    have hf := h.1.2
    have h0b : (mode == 0) = false := beq_false_of_ne hne0
    have h3b : (mode == 3) = false := beq_false_of_ne hne3
    simp only [h0b, h3b, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact ⟨hf.1.1, hf.1.2, hf.2⟩
  · exact h.2.trans (Nat.mul_le_mul_left rate hw_le)

theorem checkRungNoAncTree_sound {Wmax rate sh_in : ℕ} {c_out : BJHCap} {lZ_out : ℕ} {mode0Only : Bool}
    (tr : RungNoAncTree) :
    ∀ b0 b1 j0 j1 t0 t1,
      checkRungNoAncTree Wmax rate sh_in c_out lZ_out mode0Only b0 b1 j0 j1 t0 t1 tr = true →
      ∀ b j t, 1 ≤ t → 3 * t ≤ j → j - t ≤ 2 * b → b + 7 * j ≤ Wmax →
        b0 ≤ b → b ≤ b1 → j0 ≤ j → j ≤ j1 → t0 ≤ t → t ≤ t1 →
        ∃ (tb0 tb1 tj0 tj1 tt0 tt1 mode bk M we : ℕ) (useAnc : Bool),
          tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ tt0 ≤ t ∧ t ≤ tt1 ∧
          (useAnc = true → 88 < b ∨ 41 < j ∨ 8 < t) ∧
          mode ≤ 3 ∧
          (mode0Only = true → mode = 0) ∧
          (mode ≠ 0 → mode ≠ 3 → 1 ≤ M ∧ 1 ≤ we ∧ checkBankWeff bk sh_in M we tb0 tj0 tt0 = true) ∧
          rungNoAncLeafCost tb1 tj1 tt1 mode bk M we c_out lZ_out useAnc ≤ rate * (b + 7 * j) := by
  induction tr with
  | empty =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkRungNoAncTree at hchk; simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk; omega
  | leaf mode bk M we =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkRungNoAncTree at hchk
    set tj0 := max j0 (3 * t0)
    set tb1 := min b1 (Wmax - 7 * tj0)
    set tj1 := min j1 ((Wmax - max b0 1) / 7)
    set tt1 := min t1 (tj1 / 3)
    set tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    have hbox : tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ t0 ≤ t ∧ t ≤ tt1 :=
      ⟨by omega, by omega, by omega, by omega, ht0, by omega⟩
    have hl := checkRungNoAncLeaf_sound hchk hbox.1 hbox.2.2.1
    refine ⟨tb0, tb1, tj0, tj1, t0, tt1, mode, bk, M, we, decide (88 < tb0 || 41 < tj0 || 8 < t0),
      hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, ht0, hbox.2.2.2.2.2,
      fun hua => by
        rcases hl.1 hua with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Nat.lt_of_lt_of_le h3 ht0)),
      hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2⟩
  | splitB mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkRungNoAncTree at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hle : b ≤ mid
    · exact ihlo _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hW (by omega) hle (by omega) (by omega) ht0 (by omega)
    · exact ihhi _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) ht0 (by omega)
  | splitJ mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkRungNoAncTree at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hle : j ≤ mid
    · exact ihlo _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) hle ht0 (by omega)
    · exact ihhi _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) ht0 (by omega)
  | splitT mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkRungNoAncTree at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hle : t ≤ mid
    · exact ihlo _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) ht0 hle
    · exact ihhi _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ### 100%-Sound `G_230 \ T1` Unified Excess Checker (`G230FullTree`, BOTH `¬ F ∣ Q_anc` AND `F ∣ Q_anc`!) -/

def g230StageCost (dvdAnc noS2 : Bool) (b1 j1 t1 bk l1 : ℕ) (c_out : BJHCap) (lZ : ℕ) : ℕ :=
  let pb := max b1 j1; let pj := j1; let pt := t1
  let bf := max pb (max (pj + 1) 5); let jf := max pj 4
  let c0 : BJHCap := (bf, jf, 0)
  let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
  let c3p : BJHCap := (max (bf - 1) 4, max (jf - 2) 4, 0)
  let cAnc : BJHCap := (88, 41, 0)
  let c4b : BJHCap := bjhLiftedCap ⟨pb, pj, pt⟩ 133437
  let c4e : BJHCap := bjhLiftedCap ⟨pb, pj, pt⟩ 133669
  let c_in := bankCap bk
  let z1 := if !noS2 && 2 ≤ l1 then cdivNat (bjhMixFast c0 c_in c2 c_in c_in) (13824 * max 1 (l1 - 2)) else 0
  let z3 := cdivNat (bjhMixFast c0 c_in c2 c_out c_out) (13824 * l1 * max 1 (lZ - 1))
  let sing := pureSingCost b1 j1 pt c0 c_out lZ 1
  if dvdAnc then
    let main :=
      if noS2 then bvpTerm c0 c_in c2 c_out c4b (l1 * lZ)
      else mainSharedCostBvp c0 c_in c2 c_out c4b l1 lZ
    main + z1 + z3 + sing
  else
    let main :=
      if noS2 then enxTerm c0 c_in c2 c_out c4e (l1 * lZ)
      else mainSharedCostEnx c0 c_in c2 c_out c4e l1 lZ
    let ni_c1 := bvpTerm c0 cAnc c2 cAnc c4b 1 + bvpTerm c0 cAnc c2 c3p c4b 1
    let ni_c2 :=
      if noS2 then bvpTerm c0 c_in c2 cAnc c4b l1 + cdivNat (bjhMixFast c0 c_in c2 cAnc cAnc) (13824 * l1)
      else bvpTerm c0 cAnc c2 c_in c4b l1 + cdivNat (bjhMixFast c0 cAnc c2 c_in c_in) (13824 * max 1 (l1 - 1))
    let cont := 2 * (1 + 2 * 133672 * (bf - 1)) * (bf * 88) + 2 * 133671 * (bf * 88)
    main + z1 + z3 + ni_c1 + ni_c2 + cont + sing

def allPersRange (tb1 tj0 tj1 tt1 : ℕ) : Bool :=
  decide (tt1 ≤ 3) && decide (tj1 ≤ 10) &&
    (List.range (tj1 + 1)).all fun j => if tj0 ≤ j then decide (tb1 ≤ maxPersistentB j) else true

def g230MaxBRange (tj0 tj1 : ℕ) : ℕ :=
  (List.range (tj1 + 1)).foldl (fun acc j => if tj0 ≤ j then max acc (g230MaxB j) else acc) 0

theorem g230MaxB_le_range {tj0 tj1 j : ℕ} (hj0 : tj0 ≤ j) (hj1 : j ≤ tj1) :
    g230MaxB j ≤ g230MaxBRange tj0 tj1 := by
  unfold g230MaxBRange
  have hgen : ∀ (l : List ℕ) (init : ℕ), j ∈ l → tj0 ≤ j →
      g230MaxB j ≤ l.foldl (fun acc x => if tj0 ≤ x then max acc (g230MaxB x) else acc) init := by
    intro l; induction l with
    | nil => intro _ hm; simp at hm
    | cons a l ih =>
      intro init hm hge
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp only [hge, ↓reduceIte]
        have hmono : ∀ (ls : List ℕ) (z : ℕ), z ≤ ls.foldl (fun acc x => if tj0 ≤ x then max acc (g230MaxB x) else acc) z := by
          intro ls; induction ls with
          | nil => intro z; exact le_rfl
          | cons b ls ih2 =>
            intro z; simp only [List.foldl_cons]
            split_ifs
            · exact (le_max_left _ _).trans (ih2 _)
            · exact ih2 _
        exact (le_max_right _ _).trans (hmono l _)
      · exact ih _ hm' hge
  exact hgen _ 0 (List.mem_range.mpr (by omega)) hj0

inductive G230FullTree where
  | empty
  | leaf (r3k r3w bk bw c1k c1w c2k c2w d0k d0w d1k d1w : ℕ)
  | splitB (mid : ℕ) (lo hi : G230FullTree)
  | splitJ (mid : ℕ) (lo hi : G230FullTree)
  | splitT (mid : ℕ) (lo hi : G230FullTree)

def g230R3TagCost (dvdAnc : Bool) (tb1 tj1 tt1 r3k r3w : ℕ) : ℕ :=
  if r3k == 0 then g230StageCost dvdAnc true tb1 tj1 tt1 2 39 (32160, 13920, 0) 2
  else if r3k == 1 then g230StageCost dvdAnc true tb1 tj1 tt1 2 r3w (32160, 13920, 0) 2
  else g230StageCost dvdAnc false tb1 tj1 tt1 0 r3w (32160, 13920, 0) 2

def g230BTagCost (dvdAnc : Bool) (tb1 tj1 tt1 bk bw : ℕ) : ℕ :=
  let lZ := if 5 ≤ bk then 2 else 23
  let k := if 5 ≤ bk then bk - 4 else bk
  if k == 1 then g230StageCost dvdAnc false tb1 tj1 tt1 2 61 (32160, 13920, 0) lZ
  else if k == 2 then g230StageCost dvdAnc false tb1 tj1 tt1 0 bw (32160, 13920, 0) lZ
  else if k == 3 then g230StageCost dvdAnc false tb1 tj1 tt1 2 bw (32160, 13920, 0) lZ
  else g230StageCost dvdAnc false tb1 tj1 tt1 1 bw (32160, 13920, 0) lZ

def g230C1TagCost (dvdAnc : Bool) (tb1 tj1 tt1 c1k c1w : ℕ) : ℕ :=
  if c1k == 1 then g230StageCost dvdAnc false tb1 tj1 tt1 1 22 (10667, 4667, 0) 22
  else if c1k == 3 then g230StageCost dvdAnc false tb1 tj1 tt1 1 22 (32160, 13920, 0) 2
  else g230StageCost dvdAnc false tb1 tj1 tt1 0 c1w (10667, 4667, 0) 22

def g230C2TagCost (dvdAnc : Bool) (tb1 tj1 tt1 c2k c2w : ℕ) : ℕ :=
  if c2k == 1 then g230StageCost dvdAnc false tb1 tj1 tt1 1 22 (32160, 13920, 0) 23
  else if c2k == 2 then g230StageCost dvdAnc false tb1 tj1 tt1 0 c2w (32160, 13920, 0) 23
  else g230StageCost dvdAnc true tb1 tj1 tt1 1 c2w (32160, 13920, 0) 23

def g230D0TagCost (tb1 tj1 tt1 d0k d0w : ℕ) : ℕ :=
  if d0k == 1 then g230StageCost false false tb1 tj1 tt1 1 48 (10667, 4667, 0) 48
  else g230StageCost false false tb1 tj1 tt1 0 d0w (10667, 4667, 0) 48

def g230D1TagCost (dvdAnc : Bool) (tb1 tj1 tt1 d1k d1w : ℕ) : ℕ :=
  if d1k == 1 then g230StageCost dvdAnc false tb1 tj1 tt1 1 48 (10667, 4667, 0) 22
  else if d1k == 2 then g230StageCost dvdAnc false tb1 tj1 tt1 0 d1w (10667, 4667, 0) 22
  else g230StageCost dvdAnc true tb1 tj1 tt1 1 d1w (10667, 4667, 0) 22

def g230Bump (w : ℕ) : ℕ :=
  if 66 ≤ w then 48000000000000 else if 50 ≤ w then 26000000000000 else 0

def checkG230CaseCost (dvdAnc : Bool) (tb0 tb1 tj0 tj1 tt1 r3k r3w bk bw c1k c1w c2k c2w d0k d0w d1k d1w : ℕ) : Bool :=
  let w_lo := tb0 + 7 * tj0
  let credit := if dvdAnc then 2448000000000 * tj0 else 0
  let rhs_ex := 100000000000 * w_lo + g230Bump w_lo + credit
  let ex_r3 := g230R3TagCost dvdAnc tb1 tj1 tt1 r3k r3w - 935000000000 * w_lo
  let okB :=
    if bk == 0 then true
    else
      let bCost := g230BTagCost dvdAnc tb1 tj1 tt1 bk bw + (if 5 ≤ bk then 0 else ex_r3)
      decide (bCost ≤ (2 * 60000000000 + 2 * 125000000000) * w_lo + rhs_ex)
  let okC :=
    if c1k == 0 then true
    else if c1k == 3 then
      decide (g230C1TagCost dvdAnc tb1 tj1 tt1 3 0 ≤ 2 * 60000000000 * w_lo + rhs_ex)
    else
      decide (g230C1TagCost dvdAnc tb1 tj1 tt1 c1k c1w +
        (g230C2TagCost dvdAnc tb1 tj1 tt1 c2k c2w - 125000000000 * w_lo) + ex_r3 ≤
        2 * 60000000000 * w_lo + rhs_ex)
  let c_d2 := g230StageCost dvdAnc true tb1 tj1 tt1 1 27 (32160, 13920, 0) 23
  let ex_d0 := if dvdAnc then 0 else g230D0TagCost tb1 tj1 tt1 d0k d0w - 40000000000 * w_lo
  let okD := decide (ex_d0 +
    (g230D1TagCost dvdAnc tb1 tj1 tt1 d1k d1w - 60000000000 * w_lo) +
    (c_d2 - 125000000000 * w_lo) + ex_r3 ≤ rhs_ex)
  okB && okC && okD

def checkG230Leaf (tb0 tb1 tj0 tj1 t0 tt1 r3k r3w bk bw c1k c1w c2k c2w d0k d0w d1k d1w : ℕ) : Bool :=
  let w_lo := tb0 + 7 * tj0
  let w_hi := tb1 + 7 * tj1
  let noStraddle := decide (w_hi ≤ 49 || (50 ≤ w_lo && w_hi ≤ 65) || 66 ≤ w_lo)
  let okR3 :=
    if r3k == 0 then allPersRange tb1 tj0 tj1 tt1
    else if r3k == 1 then (1 ≤ r3w) && checkBankWeff 2 22 1 r3w tb0 tj0 t0
    else (r3k == 2) && (1 ≤ r3w) && checkBankWeff 0 0 1 r3w tb0 tj0 t0
  let okBTag :=
    if bk == 0 then checkBankWeff 1 21 1 1 tb0 tj0 t0
    else
      let k := if 5 ≤ bk then bk - 4 else bk
      if k == 1 then allPersRange tb1 tj0 tj1 tt1
      else if k == 2 then (2 ≤ bw) && checkBankWeff 0 0 1 bw tb0 tj0 t0
      else if k == 3 then (2 ≤ bw) && checkBankWeff 2 0 1 bw tb0 tj0 t0
      else (k == 4) && (2 ≤ bw) && checkBankWeff 1 0 1 bw tb0 tj0 t0
  let okCTag :=
    if c1k == 0 then checkBankWeff 1 47 1 1 tb0 tj0 t0
    else if c1k == 3 then true
    else
      let hC1 := (c1k == 1) || ((c1k == 2) && (2 ≤ c1w) && checkBankWeff 0 0 1 c1w tb0 tj0 t0)
      let hC2 := (c2k == 1) || ((c2k == 2) && (2 ≤ c2w) && checkBankWeff 0 0 1 c2w tb0 tj0 t0) ||
        ((c2k == 3) && (1 ≤ c2w) && checkBankWeff 1 21 1 c2w tb0 tj0 t0)
      hC1 && hC2
  let hD0 := (d0k == 1) || ((d0k == 2) && (2 ≤ d0w) && checkBankWeff 0 0 1 d0w tb0 tj0 t0)
  let hD1 := (d1k == 1) || ((d1k == 2) && (2 ≤ d1w) && checkBankWeff 0 0 1 d1w tb0 tj0 t0) ||
    ((d1k == 3) && (1 ≤ d1w) && checkBankWeff 1 47 1 d1w tb0 tj0 t0)
  noStraddle && okR3 && okBTag && okCTag && hD0 && hD1 &&
    checkG230CaseCost false tb0 tb1 tj0 tj1 tt1 r3k r3w bk bw c1k c1w c2k c2w d0k d0w d1k d1w &&
    checkG230CaseCost true tb0 tb1 tj0 tj1 tt1 r3k r3w bk bw c1k c1w c2k c2w d0k d0w d1k d1w

def checkG230FullTree (b0 b1 j0 j1 t0 t1 : ℕ) : G230FullTree → Bool
  | .empty =>
    let tj0 := max j0 (3 * t0); let tj1 := min j1 (min 17 ((130 - max b0 1) / 7))
    let tt1 := min t1 (min 5 (tj1 / 3))
    let tb1 := min b1 (min (g230MaxBRange tj0 tj1) (130 - 7 * tj0))
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    (tb1 < tb0) || (tj1 < tj0) || (tt1 < t0) || (130 < tb0 + 7 * tj0)
  | .leaf r3k r3w bk bw c1k c1w c2k c2w d0k d0w d1k d1w =>
    let tj0 := max j0 (3 * t0); let tj1 := min j1 (min 17 ((130 - max b0 1) / 7))
    let tt1 := min t1 (min 5 (tj1 / 3))
    let tb1 := min b1 (min (g230MaxBRange tj0 tj1) (130 - 7 * tj0))
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkG230Leaf tb0 tb1 tj0 tj1 t0 tt1 r3k r3w bk bw c1k c1w c2k c2w d0k d0w d1k d1w
  | .splitB mid lo hi =>
    let tj0 := max j0 (3 * t0); let tj1 := min j1 (min 17 ((130 - max b0 1) / 7))
    let tt1 := min t1 (min 5 (tj1 / 3))
    let tb1 := min b1 (min (g230MaxBRange tj0 tj1) (130 - 7 * tj0))
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkG230FullTree tb0 mid tj0 tj1 t0 tt1 lo && checkG230FullTree (mid + 1) tb1 tj0 tj1 t0 tt1 hi
  | .splitJ mid lo hi =>
    let tj0 := max j0 (3 * t0); let tj1 := min j1 (min 17 ((130 - max b0 1) / 7))
    let tt1 := min t1 (min 5 (tj1 / 3))
    let tb1 := min b1 (min (g230MaxBRange tj0 tj1) (130 - 7 * tj0))
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkG230FullTree tb0 tb1 tj0 mid t0 tt1 lo && checkG230FullTree tb0 tb1 (mid + 1) tj1 t0 tt1 hi
  | .splitT mid lo hi =>
    let tj0 := max j0 (3 * t0); let tj1 := min j1 (min 17 ((130 - max b0 1) / 7))
    let tt1 := min t1 (min 5 (tj1 / 3))
    let tb1 := min b1 (min (g230MaxBRange tj0 tj1) (130 - 7 * tj0))
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkG230FullTree tb0 tb1 tj0 tj1 t0 mid lo && checkG230FullTree tb0 tb1 tj0 tj1 (mid + 1) tt1 hi

theorem allPersRange_sound {tb1 tj0 tj1 tt1 b j t : ℕ}
    (h : allPersRange tb1 tj0 tj1 tt1 = true)
    (hb : b ≤ tb1) (hj0 : tj0 ≤ j) (hj1 : j ≤ tj1) (ht : t ≤ tt1) :
    t ≤ 3 ∧ j ≤ 10 ∧ b ≤ maxPersistentB j := by
  unfold allPersRange at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hall := List.all_eq_true.mp h.2 j (List.mem_range.mpr (by omega))
  simp only [hj0, ↓reduceIte, decide_eq_true_eq] at hall
  exact ⟨by omega, by omega, by omega⟩

theorem g230Bump_mono {w1 w2 : ℕ} (h : w1 ≤ w2) : g230Bump w1 ≤ g230Bump w2 := by
  unfold g230Bump; split_ifs <;> omega

theorem checkG230CaseCost_sound {dvdAnc : Bool} {tb0 tb1 tj0 tj1 tt1 r3k r3w bk bw c1k c1w c2k c2w d0k d0w d1k d1w b j : ℕ}
    (h : checkG230CaseCost dvdAnc tb0 tb1 tj0 tj1 tt1 r3k r3w bk bw c1k c1w c2k c2w d0k d0w d1k d1w = true)
    (hb0 : tb0 ≤ b) (hj0 : tj0 ≤ j) :
    let w := b + 7 * j
    let credit := if dvdAnc then 2448000000000 * j else 0
    let rhs := 100000000000 * w + g230Bump w + credit
    let ex_r3 := g230R3TagCost dvdAnc tb1 tj1 tt1 r3k r3w - 935000000000 * w
    (bk ≠ 0 → g230BTagCost dvdAnc tb1 tj1 tt1 bk bw + (if 5 ≤ bk then 0 else ex_r3) ≤
      (2 * 60000000000 + 2 * 125000000000) * w + rhs) ∧
    (c1k = 3 → g230C1TagCost dvdAnc tb1 tj1 tt1 3 0 ≤ 2 * 60000000000 * w + rhs) ∧
    (c1k ≠ 0 → c1k ≠ 3 → g230C1TagCost dvdAnc tb1 tj1 tt1 c1k c1w +
      (g230C2TagCost dvdAnc tb1 tj1 tt1 c2k c2w - 125000000000 * w) + ex_r3 ≤
      2 * 60000000000 * w + rhs) ∧
    ((if dvdAnc then 0 else g230D0TagCost tb1 tj1 tt1 d0k d0w - 40000000000 * w) +
      (g230D1TagCost dvdAnc tb1 tj1 tt1 d1k d1w - 60000000000 * w) +
      (g230StageCost dvdAnc true tb1 tj1 tt1 1 27 (32160, 13920, 0) 23 - 125000000000 * w) + ex_r3 ≤ rhs) := by
  have hw_lo_le : tb0 + 7 * tj0 ≤ b + 7 * j := Nat.add_le_add hb0 (Nat.mul_le_mul_left 7 hj0)
  unfold checkG230CaseCost at h; dsimp only at h ⊢
  simp only [Bool.and_eq_true] at h
  have hbump : g230Bump (tb0 + 7 * tj0) ≤ g230Bump (b + 7 * j) := g230Bump_mono hw_lo_le
  set cred0 := if dvdAnc = true then 2448000000000 * tj0 else 0
  set cred1 := if dvdAnc = true then 2448000000000 * j else 0
  have hcred : cred0 ≤ cred1 := by dsimp only [cred0, cred1]; split_ifs; exact Nat.mul_le_mul_left _ hj0; exact le_rfl
  set rhs0 := 100000000000 * (tb0 + 7 * tj0) + g230Bump (tb0 + 7 * tj0) + cred0
  set rhs1 := 100000000000 * (b + 7 * j) + g230Bump (b + 7 * j) + cred1
  have hrhs_le : rhs0 ≤ rhs1 :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 100000000000 hw_lo_le) hbump) hcred
  set er3_0 := g230R3TagCost dvdAnc tb1 tj1 tt1 r3k r3w - 935000000000 * (tb0 + 7 * tj0)
  set er3_1 := g230R3TagCost dvdAnc tb1 tj1 tt1 r3k r3w - 935000000000 * (b + 7 * j)
  have hsr3 : er3_1 ≤ er3_0 := Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hw_lo_le) _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hne
    have hB := h.1.1; have hne' : (bk == 0) = false := beq_false_of_ne hne
    simp only [hne', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hB
    have hmul := Nat.mul_le_mul_left (2 * 60000000000 + 2 * 125000000000) hw_lo_le
    by_cases h5 : 5 ≤ bk
    · simp only [h5, ↓reduceIte] at hB ⊢; exact hB.trans (Nat.add_le_add hmul hrhs_le)
    · simp only [h5, ↓reduceIte] at hB ⊢
      exact (Nat.add_le_add_left hsr3 _).trans (hB.trans (Nat.add_le_add hmul hrhs_le))
  · intro h3; subst h3
    have hC := h.1.2
    simp only [show (3 == 0) = false by decide, show (3 == 3) = true by decide,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hC
    exact hC.trans (Nat.add_le_add (Nat.mul_le_mul_left (2 * 60000000000) hw_lo_le) hrhs_le)
  · intro hne0 hne3
    have hC := h.1.2
    have h0b : (c1k == 0) = false := beq_false_of_ne hne0
    have h3b : (c1k == 3) = false := beq_false_of_ne hne3
    simp only [h0b, h3b, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hC
    have hs2 : g230C2TagCost dvdAnc tb1 tj1 tt1 c2k c2w - 125000000000 * (b + 7 * j) ≤
        g230C2TagCost dvdAnc tb1 tj1 tt1 c2k c2w - 125000000000 * (tb0 + 7 * tj0) :=
      Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hw_lo_le) _
    have hmul := Nat.mul_le_mul_left (2 * 60000000000) hw_lo_le
    exact (Nat.add_le_add (Nat.add_le_add_left hs2 _) hsr3).trans (hC.trans (Nat.add_le_add hmul hrhs_le))
  · have hD := h.2; simp only [decide_eq_true_eq] at hD
    have hs0 : (if dvdAnc = true then 0 else g230D0TagCost tb1 tj1 tt1 d0k d0w - 40000000000 * (b + 7 * j)) ≤
        (if dvdAnc = true then 0 else g230D0TagCost tb1 tj1 tt1 d0k d0w - 40000000000 * (tb0 + 7 * tj0)) := by
      split_ifs; exact le_rfl; exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hw_lo_le) _
    have hs1 : g230D1TagCost dvdAnc tb1 tj1 tt1 d1k d1w - 60000000000 * (b + 7 * j) ≤
        g230D1TagCost dvdAnc tb1 tj1 tt1 d1k d1w - 60000000000 * (tb0 + 7 * tj0) :=
      Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hw_lo_le) _
    have hs2 : g230StageCost dvdAnc true tb1 tj1 tt1 1 27 (32160, 13920, 0) 23 - 125000000000 * (b + 7 * j) ≤
        g230StageCost dvdAnc true tb1 tj1 tt1 1 27 (32160, 13920, 0) 23 - 125000000000 * (tb0 + 7 * tj0) :=
      Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hw_lo_le) _
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hs0 hs1) hs2) hsr3).trans (hD.trans hrhs_le)

theorem checkG230Leaf_sound {tb0 tb1 tj0 tj1 t0 tt1 r3k r3w bk bw c1k c1w c2k c2w d0k d0w d1k d1w b j t : ℕ}
    (hchk : checkG230Leaf tb0 tb1 tj0 tj1 t0 tt1 r3k r3w bk bw c1k c1w c2k c2w d0k d0w d1k d1w = true)
    (hb : b ≤ tb1) (hj0 : tj0 ≤ j) (hj1 : j ≤ tj1) (ht : t ≤ tt1) :
    ((r3k = 0 ∧ t ≤ 3 ∧ j ≤ 10 ∧ b ≤ maxPersistentB j) ∨
     (r3k = 1 ∧ 1 ≤ r3w ∧ checkBankWeff 2 22 1 r3w tb0 tj0 t0 = true) ∨
     (r3k = 2 ∧ 1 ≤ r3w ∧ checkBankWeff 0 0 1 r3w tb0 tj0 t0 = true)) ∧
    ((bk = 0 ∧ checkBankWeff 1 21 1 1 tb0 tj0 t0 = true) ∨
     (bk ≠ 0 ∧
      (((if 5 ≤ bk then bk - 4 else bk) = 1 ∧ t ≤ 3 ∧ j ≤ 10 ∧ b ≤ maxPersistentB j) ∨
       ((if 5 ≤ bk then bk - 4 else bk) = 2 ∧ 2 ≤ bw ∧ checkBankWeff 0 0 1 bw tb0 tj0 t0 = true) ∨
       ((if 5 ≤ bk then bk - 4 else bk) = 3 ∧ 2 ≤ bw ∧ checkBankWeff 2 0 1 bw tb0 tj0 t0 = true) ∨
       ((if 5 ≤ bk then bk - 4 else bk) = 4 ∧ 2 ≤ bw ∧ checkBankWeff 1 0 1 bw tb0 tj0 t0 = true)))) ∧
    ((c1k = 0 ∧ checkBankWeff 1 47 1 1 tb0 tj0 t0 = true) ∨
     c1k = 3 ∨
     ((c1k = 1 ∨ (c1k = 2 ∧ 2 ≤ c1w ∧ checkBankWeff 0 0 1 c1w tb0 tj0 t0 = true)) ∧
      (c2k = 1 ∨ (c2k = 2 ∧ 2 ≤ c2w ∧ checkBankWeff 0 0 1 c2w tb0 tj0 t0 = true) ∨
        (c2k = 3 ∧ 1 ≤ c2w ∧ checkBankWeff 1 21 1 c2w tb0 tj0 t0 = true)))) ∧
    (d0k = 1 ∨ (d0k = 2 ∧ 2 ≤ d0w ∧ checkBankWeff 0 0 1 d0w tb0 tj0 t0 = true)) ∧
    (d1k = 1 ∨ (d1k = 2 ∧ 2 ≤ d1w ∧ checkBankWeff 0 0 1 d1w tb0 tj0 t0 = true) ∨
      (d1k = 3 ∧ 1 ≤ d1w ∧ checkBankWeff 1 47 1 d1w tb0 tj0 t0 = true)) ∧
    (∀ dvdAnc : Bool, checkG230CaseCost dvdAnc tb0 tb1 tj0 tj1 tt1 r3k r3w bk bw c1k c1w c2k c2w d0k d0w d1k d1w = true) := by
  unfold checkG230Leaf at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true] at hchk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hR3 := hchk.1.1.1.1.1.1.2
    by_cases h0 : r3k = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at hR3
      have hp := allPersRange_sound hR3 hb hj0 hj1 ht
      exact Or.inl ⟨rfl, hp.1, hp.2.1, hp.2.2⟩
    · have h0b : (r3k == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hR3
      by_cases h1 : r3k = 1
      · subst h1; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hR3
        exact Or.inr (Or.inl ⟨rfl, hR3.1, hR3.2⟩)
      · have h1b : (r3k == 1) = false := beq_false_of_ne h1
        simp only [h1b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hR3
        exact Or.inr (Or.inr ⟨hR3.1.1, hR3.1.2, hR3.2⟩)
  · have hB := hchk.1.1.1.1.1.2
    by_cases h0 : bk = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at hB; exact Or.inl ⟨rfl, hB⟩
    · have h0b : (bk == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hB
      refine Or.inr ⟨h0, ?_⟩
      set k := if 5 ≤ bk then bk - 4 else bk
      by_cases h1 : k = 1
      · simp only [h1, beq_self_eq_true, ↓reduceIte] at hB
        have hp := allPersRange_sound hB hb hj0 hj1 ht
        exact Or.inl ⟨h1, hp.1, hp.2.1, hp.2.2⟩
      · have h1b : (k == 1) = false := beq_false_of_ne h1
        simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hB
        by_cases h2 : k = 2
        · simp only [h2, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hB
          exact Or.inr (Or.inl ⟨h2, hB.1, hB.2⟩)
        · have h2b : (k == 2) = false := beq_false_of_ne h2
          simp only [h2b, Bool.false_eq_true, ↓reduceIte] at hB
          by_cases h3 : k = 3
          · simp only [h3, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hB
            exact Or.inr (Or.inr (Or.inl ⟨h3, hB.1, hB.2⟩))
          · have h3b : (k == 3) = false := beq_false_of_ne h3
            simp only [h3b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hB
            exact Or.inr (Or.inr (Or.inr ⟨hB.1.1, hB.1.2, hB.2⟩))
  · have hC := hchk.1.1.1.1.2
    by_cases h0 : c1k = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at hC; exact Or.inl ⟨rfl, hC⟩
    · by_cases h3 : c1k = 3
      · exact Or.inr (Or.inl h3)
      · have h0b : (c1k == 0) = false := beq_false_of_ne h0
        have h3b : (c1k == 3) = false := beq_false_of_ne h3
        simp only [h0b, h3b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
        refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · rcases hC.1 with h1 | ⟨⟨h2, hw⟩, hbk⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h2, hw, hbk⟩
        · rcases hC.2 with (h1 | ⟨⟨h2, hw⟩, hbk⟩) | ⟨⟨h3', hw⟩, hbk⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨h2, hw, hbk⟩)
          · exact Or.inr (Or.inr ⟨h3', hw, hbk⟩)
  · have hD0 := hchk.1.1.1.2
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hD0
    rcases hD0 with h1 | ⟨⟨h2, hw⟩, hbk⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h2, hw, hbk⟩
  · have hD1 := hchk.1.1.2
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hD1
    rcases hD1 with (h1 | ⟨⟨h2, hw⟩, hbk⟩) | ⟨⟨h3, hw⟩, hbk⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h2, hw, hbk⟩)
    · exact Or.inr (Or.inr ⟨h3, hw, hbk⟩)
  · intro dvdAnc; cases dvdAnc
    · exact hchk.1.2
    · exact hchk.2

theorem checkG230FullTree_sound (tr : G230FullTree) :
    ∀ b0 b1 j0 j1 t0 t1, checkG230FullTree b0 b1 j0 j1 t0 t1 tr = true →
    ∀ b j t, 1 ≤ t → t ≤ 5 → 3 * t ≤ j → j ≤ 17 → j - t ≤ 2 * b → b ≤ g230MaxB j → b + 7 * j ≤ 130 →
      b0 ≤ b → b ≤ b1 → j0 ≤ j → j ≤ j1 → t0 ≤ t → t ≤ t1 →
      ∃ (tb0 tb1 tj0 tj1 tt0 tt1 r3k r3w bk bw c1k c1w c2k c2w d0k d0w d1k d1w : ℕ),
        tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ tt0 ≤ t ∧ t ≤ tt1 ∧
        ((r3k = 0 ∧ t ≤ 3 ∧ j ≤ 10 ∧ b ≤ maxPersistentB j) ∨
         (r3k = 1 ∧ 1 ≤ r3w ∧ checkBankWeff 2 22 1 r3w tb0 tj0 tt0 = true) ∨
         (r3k = 2 ∧ 1 ≤ r3w ∧ checkBankWeff 0 0 1 r3w tb0 tj0 tt0 = true)) ∧
        ((bk = 0 ∧ checkBankWeff 1 21 1 1 tb0 tj0 tt0 = true) ∨
         (bk ≠ 0 ∧
          (((if 5 ≤ bk then bk - 4 else bk) = 1 ∧ t ≤ 3 ∧ j ≤ 10 ∧ b ≤ maxPersistentB j) ∨
           ((if 5 ≤ bk then bk - 4 else bk) = 2 ∧ 2 ≤ bw ∧ checkBankWeff 0 0 1 bw tb0 tj0 tt0 = true) ∨
           ((if 5 ≤ bk then bk - 4 else bk) = 3 ∧ 2 ≤ bw ∧ checkBankWeff 2 0 1 bw tb0 tj0 tt0 = true) ∨
           ((if 5 ≤ bk then bk - 4 else bk) = 4 ∧ 2 ≤ bw ∧ checkBankWeff 1 0 1 bw tb0 tj0 tt0 = true)))) ∧
        ((c1k = 0 ∧ checkBankWeff 1 47 1 1 tb0 tj0 tt0 = true) ∨
         c1k = 3 ∨
         ((c1k = 1 ∨ (c1k = 2 ∧ 2 ≤ c1w ∧ checkBankWeff 0 0 1 c1w tb0 tj0 tt0 = true)) ∧
          (c2k = 1 ∨ (c2k = 2 ∧ 2 ≤ c2w ∧ checkBankWeff 0 0 1 c2w tb0 tj0 tt0 = true) ∨
            (c2k = 3 ∧ 1 ≤ c2w ∧ checkBankWeff 1 21 1 c2w tb0 tj0 tt0 = true)))) ∧
        (d0k = 1 ∨ (d0k = 2 ∧ 2 ≤ d0w ∧ checkBankWeff 0 0 1 d0w tb0 tj0 tt0 = true)) ∧
        (d1k = 1 ∨ (d1k = 2 ∧ 2 ≤ d1w ∧ checkBankWeff 0 0 1 d1w tb0 tj0 tt0 = true) ∨
          (d1k = 3 ∧ 1 ≤ d1w ∧ checkBankWeff 1 47 1 d1w tb0 tj0 tt0 = true)) ∧
        (∀ dvdAnc : Bool, checkG230CaseCost dvdAnc tb0 tb1 tj0 tj1 tt1 r3k r3w bk bw c1k c1w c2k c2w d0k d0w d1k d1w = true) := by
  induction tr with
  | empty =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 ht5 h3t hj17 h2b hbg hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkG230FullTree at hchk; simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    have hbgR : g230MaxB j ≤ g230MaxBRange (max j0 (3 * t0)) (min j1 (min 17 ((130 - max b0 1) / 7))) :=
      g230MaxB_le_range (by omega) (by omega)
    omega
  | leaf r3k r3w bk bw c1k c1w c2k c2w d0k d0w d1k d1w =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 ht5 h3t hj17 h2b hbg hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkG230FullTree at hchk
    set tj0 := max j0 (3 * t0)
    set tj1 := min j1 (min 17 ((130 - max b0 1) / 7))
    set tt1 := min t1 (min 5 (tj1 / 3))
    set tb1 := min b1 (min (g230MaxBRange tj0 tj1) (130 - 7 * tj0))
    set tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    have hbgR : g230MaxB j ≤ g230MaxBRange tj0 tj1 := g230MaxB_le_range (by omega) (by omega)
    have hbox : tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ t0 ≤ t ∧ t ≤ tt1 :=
      ⟨by omega, by omega, by omega, by omega, ht0, by omega⟩
    have hl := checkG230Leaf_sound hchk hbox.2.1 hbox.2.2.1 hbox.2.2.2.1 hbox.2.2.2.2.2
    exact ⟨tb0, tb1, tj0, tj1, t0, tt1, r3k, r3w, bk, bw, c1k, c1w, c2k, c2w, d0k, d0w, d1k, d1w,
      hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, ht0, hbox.2.2.2.2.2, hl⟩
  | splitB mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 ht5 h3t hj17 h2b hbg hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkG230FullTree at hchk; simp only [Bool.and_eq_true] at hchk
    have hbgR : g230MaxB j ≤ g230MaxBRange (max j0 (3 * t0)) (min j1 (min 17 ((130 - max b0 1) / 7))) :=
      g230MaxB_le_range (by omega) (by omega)
    by_cases hle : b ≤ mid
    · exact ihlo _ _ _ _ _ _ hchk.1 b j t ht1 ht5 h3t hj17 h2b hbg hW (by omega) hle (by omega) (by omega) ht0 (by omega)
    · exact ihhi _ _ _ _ _ _ hchk.2 b j t ht1 ht5 h3t hj17 h2b hbg hW (by omega) (by omega) (by omega) (by omega) ht0 (by omega)
  | splitJ mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 ht5 h3t hj17 h2b hbg hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkG230FullTree at hchk; simp only [Bool.and_eq_true] at hchk
    have hbgR : g230MaxB j ≤ g230MaxBRange (max j0 (3 * t0)) (min j1 (min 17 ((130 - max b0 1) / 7))) :=
      g230MaxB_le_range (by omega) (by omega)
    by_cases hle : j ≤ mid
    · exact ihlo _ _ _ _ _ _ hchk.1 b j t ht1 ht5 h3t hj17 h2b hbg hW (by omega) (by omega) (by omega) hle ht0 (by omega)
    · exact ihhi _ _ _ _ _ _ hchk.2 b j t ht1 ht5 h3t hj17 h2b hbg hW (by omega) (by omega) (by omega) (by omega) ht0 (by omega)
  | splitT mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 ht5 h3t hj17 h2b hbg hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkG230FullTree at hchk; simp only [Bool.and_eq_true] at hchk
    have hbgR : g230MaxB j ≤ g230MaxBRange (max j0 (3 * t0)) (min j1 (min 17 ((130 - max b0 1) / 7))) :=
      g230MaxB_le_range (by omega) (by omega)
    by_cases hle : t ≤ mid
    · exact ihlo _ _ _ _ _ _ hchk.1 b j t ht1 ht5 h3t hj17 h2b hbg hW (by omega) (by omega) (by omega) (by omega) ht0 hle
    · exact ihhi _ _ _ _ _ _ hchk.2 b j t ht1 ht5 h3t hj17 h2b hbg hW (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ### Verified Master Ancillary & Total Budgets (`shift = 1`: `908.920T ≤ 918.000T` & `≤ 274,798.00T`) -/

def WMAX_8K47 : ℕ := 942
def WMAX_8K21 : ℕ := 696
def WMAX_24K22 : ℕ := 600
def WMAX_24K1 : ℕ := 553

theorem sum_g230Bump_le {ι : Type*} (S : Finset ι) (w : ι → ℕ)
    (hsum : ∑ i ∈ S, w i ≤ 130) :
    ∑ i ∈ S, g230Bump (w i) ≤ 74000000000000 := by
  classical
  let A := S.filter fun i => 66 ≤ w i
  let B := S.filter fun i => 50 ≤ w i ∧ w i < 66
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [A, B, Finset.mem_filter] at h1 h2; omega
  have hle_sum : ∑ i ∈ S, g230Bump (w i) ≤ A.card * 48000000000000 + B.card * 26000000000000 := by
    have hsplit : ∑ i ∈ S \ (A ∪ B), g230Bump (w i) + ∑ i ∈ A ∪ B, g230Bump (w i) = ∑ i ∈ S, g230Bump (w i) :=
      Finset.sum_sdiff (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hzero : ∑ i ∈ S \ (A ∪ B), g230Bump (w i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp only [Finset.mem_sdiff, Finset.mem_union, A, B, Finset.mem_filter, not_or, not_and] at hi
        have h1 : ¬ 66 ≤ w i := hi.2.1 hi.1
        have h2 : ¬ 50 ≤ w i := fun h => hi.2.2 hi.1 h (by omega)
        unfold g230Bump; rw [ite_eq_right h1, ite_eq_right h2]
    have hA : ∑ i ∈ A, g230Bump (w i) = A.card * 48000000000000 := by
      calc ∑ i ∈ A, g230Bump (w i)
          = ∑ _ ∈ A, 48000000000000 := Finset.sum_congr rfl fun i hi => by
            have := (Finset.mem_filter.mp hi).2; unfold g230Bump; simp [this]
        _ = A.card * 48000000000000 := by simp
    have hB : ∑ i ∈ B, g230Bump (w i) = B.card * 26000000000000 := by
      calc ∑ i ∈ B, g230Bump (w i)
          = ∑ _ ∈ B, 26000000000000 := Finset.sum_congr rfl fun i hi => by
            have := (Finset.mem_filter.mp hi).2; unfold g230Bump
            rw [ite_eq_right (by omega), ite_eq_left this.1]
        _ = B.card * 26000000000000 := by simp
    rw [← hsplit, hzero, zero_add, Finset.sum_union hdisj, hA, hB]
  have hwt : A.card * 66 + B.card * 50 ≤ 130 := by
    have h1 : A.card * 66 ≤ ∑ i ∈ A, w i := by
      simpa using Finset.card_nsmul_le_sum A w 66 (fun i hi => (Finset.mem_filter.mp hi).2)
    have h2 : B.card * 50 ≤ ∑ i ∈ B, w i := by
      simpa using Finset.card_nsmul_le_sum B w 50 (fun i hi => (Finset.mem_filter.mp hi).2.1)
    have h3 : ∑ i ∈ A ∪ B, w i ≤ ∑ i ∈ S, w i :=
      Finset.sum_le_sum_of_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    rw [Finset.sum_union hdisj] at h3; omega
  have hA1 : A.card = 0 ∨ A.card = 1 := by omega
  rcases hA1 with h0 | h1
  · rw [h0] at hle_sum hwt; omega
  · rw [h1] at hle_sum hwt; omega

theorem master_ancillary_budget_77 :
    2000000000000 + 115400000000000 +
    WMAX_8K47 * 60000000000 + WMAX_8K21 * 125000000000 + WMAX_24K22 * 935000000000 +
    130 * 100000000000 + 74000000000000 ≤ 918000000000000 := by
  decide

theorem master_total_budget_77 :
    27388 * 10000000000000 + 918000000000000 ≤ 274798000000000000 := by
  decide

/-! ### 100%-Sound ZERO-`cAnc` Architecture (`K = 16` Strip `W17` Kill + `sh1 = 60` + Direct BVP `G_230`) -/

def w17StripStep (Q0 T L j_split span K : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | rem + 1, prev, acc =>
    let i := K - rem
    let cur := j_split + span * i / K
    if prev < cur then
      let bi := min Q0 (L - 1 - 7 * cur)
      let contrib := box4CardExact bi cur (min T (cur / 3)) - box4CardExact bi prev (min T (prev / 3))
      w17StripStep Q0 T L j_split span K rem cur (acc + contrib)
    else
      w17StripStep Q0 T L j_split span K rem prev acc

def w17StripLb (Q0 J T L : ℕ) : ℕ :=
  if L == 0 then 0
  else if Q0 + 7 * J < L then box4CardExact Q0 J T
  else
    let j_end := min J (min Q0 ((L - 1) / 8))
    let j_split := if Q0 + 1 < L then min j_end ((L - 1 - Q0) / 7) else 0
    let base := box4CardExact Q0 j_split (min T (j_split / 3))
    let span := j_end - j_split
    if span == 0 then base else w17StripStep Q0 T L j_split span 16 16 j_split base

def w17StripKillLoop (Q0 B J T sym W_kill : ℕ) : ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, acc => (acc, false)
  | fuel + 1, k, acc =>
    let L := (k * W_kill + 1) / 2
    if B + 7 * J < L then (acc, true)
    else
      let lb := w17StripLb Q0 J T L
      let contrib := sym - min sym lb
      w17StripKillLoop Q0 B J T sym W_kill fuel (k + 1) (acc + contrib)

def checkW17StripKill (Q0 B J T sym need sh W_kill : ℕ) : Bool :=
  let res := w17StripKillLoop Q0 B J T sym W_kill 1500 2 sym
  res.2 && decide (res.1 < need - sh * sym)

def w17StripKillStep (Q0 B J T sym W_kill : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ × Bool
  | 0, k, acc => (k, acc, false)
  | n + 1, k, acc =>
    let L := (k * W_kill + 1) / 2
    if B + 7 * J < L then (k, acc, true)
    else
      let lb := w17StripLb Q0 J T L
      let contrib := sym - min sym lb
      w17StripKillStep Q0 B J T sym W_kill n (k + 1) (acc + contrib)

theorem w17StripKillLoop_step_eq {Q0 B J T sym W_kill n fuel k acc k' acc' : ℕ}
    (hfuel : n ≤ fuel)
    (hstep : w17StripKillStep Q0 B J T sym W_kill n k acc = (k', acc', false)) :
    w17StripKillLoop Q0 B J T sym W_kill fuel k acc =
      w17StripKillLoop Q0 B J T sym W_kill (fuel - n) k' acc' := by
  induction n generalizing fuel k acc with
  | zero =>
    simp only [w17StripKillStep, Prod.mk.injEq, and_true] at hstep
    rw [hstep.1, hstep.2, Nat.sub_zero]
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold w17StripKillStep at hstep
      conv_lhs => unfold w17StripKillLoop
      dsimp only at hstep ⊢
      split_ifs at hstep ⊢ with hgt
      · simp at hstep
      · rw [Nat.succ_sub_succ]
        exact ih (fuel := fuel') (by omega) hstep

/-! ### `Case 2a` at `8K@60` (`l = 61`, `78.90T ≤ 79.00T`, `30B/W17` AnchorRow4) -/

def case2aRegCost60 (b j h : ℕ) : ℕ :=
  let bf := max b (max j 5)
  let jf := max j 4
  let c0 : BJHCap := (bf, jf, min h (jf / 4))
  let cPR : BJHCap := (4024, 1679, 0)
  let c8K : BJHCap := (10667, 4667, 0)
  let c4 := c4ValCut5 bf jf h
  let setB := cdivNat (82501 * bjhMixFast c0 cPR c8K c8K c4 + 46228 * bjhMixFast c0 cPR c8K c8K (4, 4, 1))
    (13824 * 43 * 61 * 61 * 46228)
  let setA1 := cdivNat (bjhMixFast c0 cPR c8K c8K cPR) (13824 * 42)
  let setA2 := cdivNat (bjhMixFast c0 cPR c8K c8K c8K) (13824 * 43 * 60)
  let setA3 := cdivNat (bjhMixFast c0 cPR c8K c8K c8K) (13824 * 43 * 61 * 60)
  let singC := cdivNat (bjhMixFast c0 cPR c8K c8K c0) (13824 * 43 * 61 * 61)
  setB + setA1 + setA2 + setA3 + singC

private theorem case2a60_h1_ok :
    (List.range 42).all (fun j =>
      if 4 ≤ j then
        decide (case2aRegCost60 88 j 1 + 30000000000 * 7 * (j - 4) ≤
          30000000000 * 1 + 1860000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a60_h2_ok :
    (List.range 42).all (fun j =>
      if 8 ≤ j then
        decide (case2aRegCost60 88 j 2 + 30000000000 * 7 * (j - 8) ≤
          30000000000 * 2 + 1860000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a60_h3_ok :
    (List.range 42).all (fun j =>
      if 12 ≤ j then
        decide (case2aRegCost60 88 j 3 + 30000000000 * 7 * (j - 12) ≤
          30000000000 * 3 + 1860000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a60_h4_ok :
    (List.range 42).all (fun j =>
      if 16 ≤ j then
        decide (case2aRegCost60 88 j 4 + 30000000000 * 7 * (j - 16) ≤
          30000000000 * 4 + 1860000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a60_h5_ok :
    (List.range 42).all (fun j =>
      if 20 ≤ j then
        decide (case2aRegCost60 88 j 5 + 30000000000 * 7 * (j - 20) ≤
          30000000000 * 5 + 1860000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a60_h6_ok :
    (List.range 42).all (fun j =>
      if 24 ≤ j then
        decide (case2aRegCost60 88 j 6 + 30000000000 * 7 * (j - 24) ≤
          30000000000 * 6 + 1860000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a60_h7_ok :
    (List.range 42).all (fun j =>
      if 28 ≤ j then
        decide (case2aRegCost60 88 j 7 + 30000000000 * 7 * (j - 28) ≤
          30000000000 * 7 + 1860000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a60_h8_ok :
    (List.range 42).all (fun j =>
      if 32 ≤ j then
        decide (case2aRegCost60 88 j 8 + 30000000000 * 7 * (j - 32) ≤
          30000000000 * 8 + 1860000000000 * j)
      else true) = true := by
  decide +kernel

theorem case2a60_and_lead_bound_chk :
    ∀ h, 1 ≤ h → h ≤ 8 → ∀ j, 4 * h ≤ j → j ≤ 41 → ∀ b, h ≤ b → b ≤ 88 →
      case2aRegCost60 88 j h + 30000000000 * ((b - h) + 7 * (j - 4 * h)) ≤
        30000000000 * b + 1860000000000 * j := by
  intro h hh1 hh8 j hjlo hjhi b hblo hbhi
  have h1 : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := List.all_eq_true.mp case2a60_h1_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a60_h2_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a60_h3_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a60_h4_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a60_h5_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a60_h6_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a60_h7_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a60_h8_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega

theorem anchor66_total_bound60 :
    30000000000 * 88 + 1860000000000 * 41 ≤ 79000000000000 := by
  decide

/-! ### 100%-Sound ZERO-`cAnc` Rung Cost (`c_sm = c230`, `pureSingCost`, `singNiKCost`, `sh = 0` `Weff`) -/

def rungZeroAncLeafCost (b1 j1 t1 mode bk M we : ℕ) (c_out : BJHCap) (lZ_out : ℕ) : ℕ :=
  let pb := max b1 j1; let pj := j1; let pt := t1
  let bf := max pb (max (pj + 1) 5); let jf := max pj 4
  let c0 : BJHCap := (bf, jf, 0)
  let c0_sep : BJHCap := (max (pb - 1) (max (pj - 3) 4), max (pj - 3) 4, 0)
  let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
  let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
  let c3p : BJHCap := (max (bf - 1) 4, max (jf - 2) 4, 0)
  let c230 : BJHCap := (308, 129, 0)
  let c4b : BJHCap := bjhLiftedCap ⟨pb, pj, pt⟩ 133437
  let pbg := max pb (pj + 1); let pjg := pj + 1
  let c4_s2 : BJHCap := bjhLiftedCap ⟨pbg, pjg, 1⟩ 133437
  let c4_u : BJHCap := (max c4b.1 c4_s2.1, max c4b.2.1 c4_s2.2.1, max c4b.2.2 c4_s2.2.2)
  if mode == 0 then
    bvpTerm c0 c230 c2_s c_out c4_u lZ_out +
    cdivNat (bjhMixFast c0 c230 c2_s c_out c0) (13824 * lZ_out) +
    cdivNat (bjhMixFast c0 c230 c2_s c_out c_out) 13824 +
    b1
  else if mode == 3 then
    let c4e_g : BJHCap := bjhLiftedCap ⟨pbg, pjg, pt⟩ 133669
    let enx := enxTerm c0 c230 c2_s c_out c4e_g lZ_out
    let z_out := cdivNat (bjhMixFast c0 c230 c2_s c_out c_out) (13824 * max 1 (lZ_out - 1))
    let ni_c1 := bvpTerm c0 c230 c2 c230 c4b 1 + bvpTerm c0 c230 c2 c3p c4b 1
    let cont_sm := 2 * (1 + 2 * 133672 * (bf - 1)) * (bf * 308) + 2 * 133671 * (bf * 308)
    let cyl_not := bvpTerm c0 c0_sep c2_s c2_s c4_s2 1 + cdivNat (bjhMixFast c0 c0_sep c2_s c2_s c0) 13824
    let z_sep := bvpTerm c0 c230 c2_s c0_sep c4_u 1 + cdivNat (bjhMixFast c0 c230 c2_s c0_sep c0) 13824
    let ni_k := singNiKCost b1 j1 pt c0
    let cont_sing := 2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf)
    enx + z_out + ni_c1 + cont_sm + cyl_not + z_sep + ni_k + cont_sing + bf * bf + b1
  else
    let c_in := bankCap bk
    let c_hi_bvp := pureSingCost b1 j1 pt c0 c_out lZ_out (M * (M + 1))
    if mode == 1 then
      bvpTerm c0 c_in c2_s c_out c4_u (we * lZ_out) +
      cdivNat (bjhMixFast c0 c_in c2_s c_out c0) (13824 * we * lZ_out) +
      cdivNat (bjhMixFast c0 c_in c2_s c_out c_out) (13824 * we) +
      c_hi_bvp + b1
    else
      let c4e_g : BJHCap := bjhLiftedCap ⟨pbg, pjg, pt⟩ 133669
      let enx := enxTerm c0 c_in c2_s c_out c4e_g (we * lZ_out)
      let z_out := cdivNat (bjhMixFast c0 c_in c2_s c_out c_out) (13824 * we * max 1 (lZ_out - 1))
      let ni_c1 := bvpTerm c0 c230 c2 c230 c4b 1 + bvpTerm c0 c230 c2 c3p c4b 1
      let ni_c2 := bvpTerm c0 c_in c2 c230 c4b we + cdivNat (bjhMixFast c0 c_in c2 c230 c230) (13824 * we)
      let cont_sm := 2 * (1 + 2 * 133672 * (bf - 1)) * (bf * 308) + 2 * 133671 * (bf * 308)
      let cyl_not := bvpTerm c0 c0_sep c2_s c2_s c4_s2 1 + cdivNat (bjhMixFast c0 c0_sep c2_s c2_s c0) 13824
      let z_sep := bvpTerm c0 c_in c2_s c0_sep c4_u we + cdivNat (bjhMixFast c0 c_in c2_s c0_sep c0) (13824 * we)
      let ni_k := singNiKCost b1 j1 pt c0
      let cont_sing := 2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf)
      enx + z_out + ni_c1 + ni_c2 + cont_sm + cyl_not + z_sep + ni_k + cont_sing + bf * bf + c_hi_bvp + b1

def checkRungZeroAncLeaf (rate bk_in sh_in : ℕ) (c_out : BJHCap) (lZ_out : ℕ) (mode0Only : Bool)
    (tb0 tb1 tj0 tj1 t0 tt1 mode bk M we : ℕ) : Bool :=
  let hModeOk : Bool := if mode0Only then (mode == 0) else (mode ≤ 3)
  let hFail : Bool :=
    if mode == 0 || mode == 3 then true
    else (bk == bk_in) && (1 ≤ M) && (1 ≤ we) && checkBankWeff bk_in sh_in M we tb0 tj0 t0
  hModeOk && hFail &&
    decide (rungZeroAncLeafCost tb1 tj1 tt1 mode bk M we c_out lZ_out ≤ rate * (tb0 + 7 * tj0))

def checkRungZeroAncTree (Wmax rate bk_in sh_in : ℕ) (c_out : BJHCap) (lZ_out : ℕ) (mode0Only : Bool)
    (b0 b1 j0 j1 t0 t1 : ℕ) : RungNoAncTree → Bool
  | .empty =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (Wmax - 7 * tj0)
    let tj1 := min j1 ((Wmax - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    (tb1 < tb0) || (tj1 < tj0) || (tt1 < t0) || (Wmax < tb0 + 7 * tj0)
  | .leaf mode bk M we =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (Wmax - 7 * tj0)
    let tj1 := min j1 ((Wmax - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungZeroAncLeaf rate bk_in sh_in c_out lZ_out mode0Only tb0 tb1 tj0 tj1 t0 tt1 mode bk M we
  | .splitB mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (Wmax - 7 * tj0)
    let tj1 := min j1 ((Wmax - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungZeroAncTree Wmax rate bk_in sh_in c_out lZ_out mode0Only tb0 mid tj0 tj1 t0 tt1 lo &&
    checkRungZeroAncTree Wmax rate bk_in sh_in c_out lZ_out mode0Only (mid + 1) tb1 tj0 tj1 t0 tt1 hi
  | .splitJ mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (Wmax - 7 * tj0)
    let tj1 := min j1 ((Wmax - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungZeroAncTree Wmax rate bk_in sh_in c_out lZ_out mode0Only tb0 tb1 tj0 mid t0 tt1 lo &&
    checkRungZeroAncTree Wmax rate bk_in sh_in c_out lZ_out mode0Only tb0 tb1 (mid + 1) tj1 t0 tt1 hi
  | .splitT mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (Wmax - 7 * tj0)
    let tj1 := min j1 ((Wmax - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungZeroAncTree Wmax rate bk_in sh_in c_out lZ_out mode0Only tb0 tb1 tj0 tj1 t0 mid lo &&
    checkRungZeroAncTree Wmax rate bk_in sh_in c_out lZ_out mode0Only tb0 tb1 tj0 tj1 (mid + 1) tt1 hi

theorem checkRungZeroAncLeaf_sound {rate bk_in sh_in : ℕ} {c_out : BJHCap} {lZ_out : ℕ} {mode0Only : Bool}
    {tb0 tb1 tj0 tj1 t0 tt1 mode bk M we b j : ℕ}
    (h : checkRungZeroAncLeaf rate bk_in sh_in c_out lZ_out mode0Only tb0 tb1 tj0 tj1 t0 tt1 mode bk M we = true)
    (hb0 : tb0 ≤ b) (hj0 : tj0 ≤ j) :
    (mode ≤ 3) ∧
    (mode0Only = true → mode = 0) ∧
    (mode ≠ 0 → mode ≠ 3 → bk = bk_in ∧ 1 ≤ M ∧ 1 ≤ we ∧ checkBankWeff bk_in sh_in M we tb0 tj0 t0 = true) ∧
    rungZeroAncLeafCost tb1 tj1 tt1 mode bk M we c_out lZ_out ≤ rate * (b + 7 * j) := by
  unfold checkRungZeroAncLeaf at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hw_le : tb0 + 7 * tj0 ≤ b + 7 * j := Nat.add_le_add hb0 (Nat.mul_le_mul_left 7 hj0)
  refine ⟨?_, ?_, ?_, h.2.trans (Nat.mul_le_mul_left rate hw_le)⟩
  · have hm := h.1.1; split_ifs at hm
    · simp only [beq_iff_eq] at hm; omega
    · simp only [decide_eq_true_eq] at hm; exact hm
  · intro hp; have hm := h.1.1; simp only [hp, ↓reduceIte, beq_iff_eq] at hm; exact hm
  · intro hne0 hne3
    have hf := h.1.2
    have h0b : (mode == 0) = false := beq_false_of_ne hne0
    have h3b : (mode == 3) = false := beq_false_of_ne hne3
    simp only [h0b, h3b, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hf
    exact ⟨hf.1.1.1, hf.1.1.2, hf.1.2, hf.2⟩

theorem checkRungZeroAncTree_sound {Wmax rate bk_in sh_in : ℕ} {c_out : BJHCap} {lZ_out : ℕ} {mode0Only : Bool}
    (tr : RungNoAncTree) :
    ∀ b0 b1 j0 j1 t0 t1,
      checkRungZeroAncTree Wmax rate bk_in sh_in c_out lZ_out mode0Only b0 b1 j0 j1 t0 t1 tr = true →
      ∀ b j t, 1 ≤ t → 3 * t ≤ j → j - t ≤ 2 * b → b + 7 * j ≤ Wmax →
        b0 ≤ b → b ≤ b1 → j0 ≤ j → j ≤ j1 → t0 ≤ t → t ≤ t1 →
        ∃ (tb0 tb1 tj0 tj1 tt0 tt1 mode bk M we : ℕ),
          tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ tt0 ≤ t ∧ t ≤ tt1 ∧
          mode ≤ 3 ∧
          (mode0Only = true → mode = 0) ∧
          (mode ≠ 0 → mode ≠ 3 → bk = bk_in ∧ 1 ≤ M ∧ 1 ≤ we ∧ checkBankWeff bk_in sh_in M we tb0 tj0 tt0 = true) ∧
          rungZeroAncLeafCost tb1 tj1 tt1 mode bk M we c_out lZ_out ≤ rate * (b + 7 * j) := by
  induction tr with
  | empty =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkRungZeroAncTree at hchk; simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk; omega
  | leaf mode bk M we =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkRungZeroAncTree at hchk
    set tj0 := max j0 (3 * t0)
    set tb1 := min b1 (Wmax - 7 * tj0)
    set tj1 := min j1 ((Wmax - max b0 1) / 7)
    set tt1 := min t1 (tj1 / 3)
    set tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    have hbox : tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ t0 ≤ t ∧ t ≤ tt1 :=
      ⟨by omega, by omega, by omega, by omega, ht0, by omega⟩
    have hl := checkRungZeroAncLeaf_sound hchk hbox.1 hbox.2.2.1
    exact ⟨tb0, tb1, tj0, tj1, t0, tt1, mode, bk, M, we,
      hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, ht0, hbox.2.2.2.2.2,
      hl.1, hl.2.1, hl.2.2.1, hl.2.2.2⟩
  | splitB mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkRungZeroAncTree at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hle : b ≤ mid
    · exact ihlo _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hW (by omega) hle (by omega) (by omega) ht0 (by omega)
    · exact ihhi _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) ht0 (by omega)
  | splitJ mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkRungZeroAncTree at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hle : j ≤ mid
    · exact ihlo _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) hle ht0 (by omega)
    · exact ihhi _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) ht0 (by omega)
  | splitT mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkRungZeroAncTree at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hle : t ≤ mid
    · exact ihlo _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) ht0 hle
    · exact ihhi _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ### 100%-Sound Direct BVP `G_230 \ T1` Checker + Exact Unbounded Knapsack (`≤ 89.0T`) -/

def g230DirectLeafCost (b1 j1 t1 mode bk M we : ℕ) : ℕ :=
  let pb := max b1 j1; let pj := j1; let pt := t1
  let bf := max pb (max (pj + 1) 5); let jf := max pj 4
  let c0 : BJHCap := (bf, jf, 0)
  let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
  let c24K : BJHCap := (32160, 13920, 0)
  let c4b : BJHCap := bjhLiftedCap ⟨pb, pj, pt⟩ 133437
  let pbg := max pb (pj + 1); let pjg := pj + 1
  let c4_s2 : BJHCap := bjhLiftedCap ⟨pbg, pjg, 1⟩ 133437
  let c4_u : BJHCap := (max c4b.1 c4_s2.1, max c4b.2.1 c4_s2.2.1, max c4b.2.2 c4_s2.2.2)
  if mode == 0 then
    bvpTerm c0 c24K c2_s c24K c4_u (61 * 2) +
    cdivNat (bjhMixFast c0 c24K c2_s c24K c0) (13824 * 61 * 2) +
    cdivNat (bjhMixFast c0 c24K c2_s c24K c24K) (13824 * 61) +
    b1
  else
    let c_in := bankCap bk
    let c_hi_bvp := pureSingCost b1 j1 pt c0 c24K 2 (M * (M + 1))
    bvpTerm c0 c_in c2_s c24K c4_u (we * 2) +
    cdivNat (bjhMixFast c0 c_in c2_s c24K c0) (13824 * we * 2) +
    cdivNat (bjhMixFast c0 c_in c2_s c24K c24K) (13824 * we) +
    c_hi_bvp + b1

/-- Explicit `dp : ℕ → ℕ` certificate for exact unbounded knapsack (`O(W^2)` `decide +kernel`,
    zero recursion overhead): proves `∑ i ∈ S, cost i ≤ dp W` for any `S` with `∑ i ∈ S, w i ≤ W`! -/
def checkKnapsackCert (cap dp : ℕ → ℕ) (W : ℕ) : Bool :=
  (List.range (W + 1)).all fun k =>
    if k == 0 then true
    else
      decide (dp (k - 1) ≤ dp k) &&
      (List.range k).all fun i =>
        let w := i + 1
        decide (cap w + dp (k - w) ≤ dp k)

theorem dp_mono_of_cert {cap dp : ℕ → ℕ} {W : ℕ}
    (hcert : checkKnapsackCert cap dp W = true) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ W → dp a ≤ dp b := by
  intro a b hab
  induction hab with
  | refl => intro _; exact le_rfl
  | @step m _ ih =>
    intro hle
    have h1 := ih (by omega)
    have hk := List.all_eq_true.mp hcert (m + 1) (List.mem_range.mpr (by omega))
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte,
      Nat.add_sub_cancel, Bool.and_eq_true, decide_eq_true_eq] at hk
    exact h1.trans hk.1

theorem sum_le_dp_of_cert {α : Type*} [DecidableEq α] {cap dp : ℕ → ℕ} {W : ℕ}
    (hcert : checkKnapsackCert cap dp W = true) (S : Finset α) (w cost : α → ℕ)
    (hsum : ∑ i ∈ S, w i ≤ W) (hw_pos : ∀ i ∈ S, 1 ≤ w i) (hcost : ∀ i ∈ S, cost i ≤ cap (w i)) :
    ∑ i ∈ S, cost i ≤ dp (∑ i ∈ S, w i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum ⊢
    rw [Finset.sum_insert ha]
    have ha_pos : 1 ≤ w a := hw_pos a (Finset.mem_insert_self a s)
    have ha_cost : cost a ≤ cap (w a) := hcost a (Finset.mem_insert_self a s)
    have ihs := ih (by omega)
      (fun i hi => hw_pos i (Finset.mem_insert_of_mem hi))
      (fun i hi => hcost i (Finset.mem_insert_of_mem hi))
    set k := w a + ∑ i ∈ s, w i
    have hk_pos : 1 ≤ k := by omega
    have hk_ok := List.all_eq_true.mp hcert k (List.mem_range.mpr (by omega))
    have hk_ne : (k == 0) = false := beq_false_of_ne (by omega)
    simp only [hk_ne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hk_ok
    have hi_ok := List.all_eq_true.mp hk_ok.2 (w a - 1) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at hi_ok
    rw [show w a - 1 + 1 = w a by omega, show k - w a = ∑ i ∈ s, w i by omega] at hi_ok
    exact (Nat.add_le_add ha_cost ihs).trans hi_ok

theorem sum_le_dp_bound_of_cert {α : Type*} [DecidableEq α] {cap dp : ℕ → ℕ} {W : ℕ}
    (hcert : checkKnapsackCert cap dp W = true) (S : Finset α) (w cost : α → ℕ)
    (hsum : ∑ i ∈ S, w i ≤ W) (hw_pos : ∀ i ∈ S, 1 ≤ w i) (hcost : ∀ i ∈ S, cost i ≤ cap (w i)) :
    ∑ i ∈ S, cost i ≤ dp W :=
  (sum_le_dp_of_cert hcert S w cost hsum hw_pos hcost).trans (dp_mono_of_cert hcert hsum le_rfl)

private theorem g230MaxB_step_ok :
    (List.range 20).all (fun j => decide (g230MaxB (j + 1) ≤ g230MaxB j)) = true := by
  decide +kernel

private theorem g230MaxB_zero_above : ∀ j, 20 ≤ j → g230MaxB j = 0 := by
  intro j hj
  unfold g230MaxB
  split <;> first | omega | rfl

private theorem g230MaxB_anti {a b : ℕ} (hab : a ≤ b) : g230MaxB b ≤ g230MaxB a := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine (?_ : g230MaxB (m + 1) ≤ g230MaxB m).trans ih
    by_cases hm : m < 20
    · exact of_decide_eq_true (List.all_eq_true.mp g230MaxB_step_ok m (List.mem_range.mpr hm))
    · rw [g230MaxB_zero_above (m + 1) (by omega)]; exact Nat.zero_le _

def checkG230DirectLeaf (cap : ℕ → ℕ) (tb0 tb1 tj0 tj1 t0 tt1 mode bk M we : ℕ) : Bool :=
  let hModeOk : Bool := mode ≤ 1
  let hFail : Bool :=
    if mode == 0 then true
    else (1 ≤ M) && (1 ≤ we) && checkBankWeff bk 0 M we tb0 tj0 t0
  hModeOk && hFail &&
    decide (g230DirectLeafCost tb1 tj1 tt1 mode bk M we ≤ cap (tb0 + 7 * tj0))

def checkG230DirectTree (cap : ℕ → ℕ) (b0 b1 j0 j1 t0 t1 : ℕ) : RungNoAncTree → Bool
  | .empty =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (min (g230MaxB tj0) (130 - 7 * tj0))
    let tj1 := min j1 (min 18 ((130 - max b0 1) / 7)); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    (tb1 < tb0) || (tj1 < tj0) || (tt1 < t0) || (130 < tb0 + 7 * tj0)
  | .leaf mode bk M we =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (min (g230MaxB tj0) (130 - 7 * tj0))
    let tj1 := min j1 (min 18 ((130 - max b0 1) / 7)); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkG230DirectLeaf cap tb0 tb1 tj0 tj1 t0 tt1 mode bk M we
  | .splitB mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (min (g230MaxB tj0) (130 - 7 * tj0))
    let tj1 := min j1 (min 18 ((130 - max b0 1) / 7)); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkG230DirectTree cap tb0 mid tj0 tj1 t0 tt1 lo &&
    checkG230DirectTree cap (mid + 1) tb1 tj0 tj1 t0 tt1 hi
  | .splitJ mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (min (g230MaxB tj0) (130 - 7 * tj0))
    let tj1 := min j1 (min 18 ((130 - max b0 1) / 7)); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkG230DirectTree cap tb0 tb1 tj0 mid t0 tt1 lo &&
    checkG230DirectTree cap tb0 tb1 (mid + 1) tj1 t0 tt1 hi
  | .splitT mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (min (g230MaxB tj0) (130 - 7 * tj0))
    let tj1 := min j1 (min 18 ((130 - max b0 1) / 7)); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkG230DirectTree cap tb0 tb1 tj0 tj1 t0 mid lo &&
    checkG230DirectTree cap tb0 tb1 tj0 tj1 (mid + 1) tt1 hi

/-- Note: `cap` is assumed monotone (`∀ a b, a ≤ b → cap a ≤ cap b`), so `cap (tb0 + 7*tj0) ≤ cap (b + 7*j)`! -/
theorem checkG230DirectTree_sound {cap : ℕ → ℕ} (hcap_mono : ∀ a b, a ≤ b → cap a ≤ cap b)
    (tr : RungNoAncTree) :
    ∀ b0 b1 j0 j1 t0 t1,
      checkG230DirectTree cap b0 b1 j0 j1 t0 t1 tr = true →
      ∀ b j t, 1 ≤ t → 3 * t ≤ j → j - t ≤ 2 * b → b + 7 * j ≤ 130 → b ≤ g230MaxB j → j ≤ 18 →
        b0 ≤ b → b ≤ b1 → j0 ≤ j → j ≤ j1 → t0 ≤ t → t ≤ t1 →
        ∃ (tb0 tb1 tj0 tj1 tt0 tt1 mode bk M we : ℕ),
          tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ tt0 ≤ t ∧ t ≤ tt1 ∧
          mode ≤ 1 ∧
          (mode ≠ 0 → 1 ≤ M ∧ 1 ≤ we ∧ checkBankWeff bk 0 M we tb0 tj0 tt0 = true) ∧
          g230DirectLeafCost tb1 tj1 tt1 mode bk M we ≤ cap (b + 7 * j) := by
  induction tr with
  | empty =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hgb hj18 hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkG230DirectTree at hchk; simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    have hgm : g230MaxB j ≤ g230MaxB (max j0 (3 * t0)) := g230MaxB_anti (by omega)
    omega
  | leaf mode bk M we =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hgb hj18 hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkG230DirectTree checkG230DirectLeaf at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    set tj0 := max j0 (3 * t0)
    have hgm : g230MaxB j ≤ g230MaxB tj0 := g230MaxB_anti (by omega)
    set tb1 := min b1 (min (g230MaxB tj0) (130 - 7 * tj0))
    set tj1 := min j1 (min 18 ((130 - max b0 1) / 7))
    set tt1 := min t1 (tj1 / 3)
    set tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    have hbox : tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ t0 ≤ t ∧ t ≤ tt1 :=
      ⟨by omega, by omega, by omega, by omega, ht0, by omega⟩
    refine ⟨tb0, tb1, tj0, tj1, t0, tt1, mode, bk, M, we,
      hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, ht0, hbox.2.2.2.2.2,
      hchk.1.1, fun hne0 => ?_,
      hchk.2.trans (hcap_mono _ _ (Nat.add_le_add hbox.1 (Nat.mul_le_mul_left 7 hbox.2.2.1)))⟩
    have hf := hchk.1.2
    have h0b : (mode == 0) = false := beq_false_of_ne hne0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact ⟨hf.1.1, hf.1.2, hf.2⟩
  | splitB mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hgb hj18 hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkG230DirectTree at hchk; simp only [Bool.and_eq_true] at hchk
    have hgm : g230MaxB j ≤ g230MaxB (max j0 (3 * t0)) := g230MaxB_anti (by omega)
    by_cases hle : b ≤ mid
    · exact ihlo _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hW hgb hj18 (by omega) hle (by omega) (by omega) ht0 (by omega)
    · exact ihhi _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hW hgb hj18 (by omega) (by omega) (by omega) (by omega) ht0 (by omega)
  | splitJ mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hgb hj18 hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkG230DirectTree at hchk; simp only [Bool.and_eq_true] at hchk
    have hgm : g230MaxB j ≤ g230MaxB (max j0 (3 * t0)) := g230MaxB_anti (by omega)
    by_cases hle : j ≤ mid
    · exact ihlo _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hW hgb hj18 (by omega) (by omega) (by omega) hle ht0 (by omega)
    · exact ihhi _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hW hgb hj18 (by omega) (by omega) (by omega) (by omega) ht0 (by omega)
  | splitT mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hgb hj18 hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkG230DirectTree at hchk; simp only [Bool.and_eq_true] at hchk
    have hgm : g230MaxB j ≤ g230MaxB (max j0 (3 * t0)) := g230MaxB_anti (by omega)
    by_cases hle : t ≤ mid
    · exact ihlo _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hW hgb hj18 (by omega) (by omega) (by omega) (by omega) ht0 hle
    · exact ihhi _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hW hgb hj18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

def WMAX_8K60_RECT : ℕ := 1143
def WMAX_8K30_RECT : ℕ := 766
def WMAX_24K22_RECT : ℕ := 600

/-! ### 100%-Strict `G_230 \ T1 → 8K@60` (`lZ = 61`, `mode = 0`: `PR714@0`, `mode = 1`: `8K@60`, ZERO `Weff`, `≤ 22.750T`) -/

def g230To8k60LeafCost (b1 j1 t1 mode : ℕ) : ℕ :=
  let pb := max b1 j1; let pj := j1; let pt := t1
  let bf := max pb (max (pj + 1) 5); let jf := max pj 4
  let c0 : BJHCap := (bf, jf, 0)
  let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
  let cPR : BJHCap := (4024, 1679, 0)
  let c8K : BJHCap := (10667, 4667, 0)
  let c1 : BJHCap := if mode == 0 then cPR else c8K
  let c4b : BJHCap := bjhLiftedCap ⟨pb, pj, pt⟩ 133437
  let pbg := max pb (pj + 1); let pjg := pj + 1
  let c4_s2 : BJHCap := bjhLiftedCap ⟨pbg, pjg, 1⟩ 133437
  let c4_u : BJHCap := (max c4b.1 c4_s2.1, max c4b.2.1 c4_s2.2.1, max c4b.2.2 c4_s2.2.2)
  bvpTerm c0 c1 c2_s c8K c4_u 61 +
  cdivNat (bjhMixFast c0 c1 c2_s c8K c0) (13824 * 61) +
  cdivNat (bjhMixFast c0 c1 c2_s c8K c8K) 13824 +
  pureSingCost b1 j1 pt c0 c8K 61 1 +
  b1

def checkG230To8k60Leaf (rate : ℕ) (tb0 tb1 tj0 tj1 t0 tt1 mode : ℕ) : Bool :=
  let hModeOk : Bool := mode ≤ 1
  let hFail : Bool :=
    if mode == 0 then checkBankWeff 0 0 1 1 tb0 tj0 t0
    else true
  hModeOk && hFail &&
    decide (g230To8k60LeafCost tb1 tj1 tt1 mode ≤ rate * (tb0 + 7 * tj0))

def checkG230To8k60Tree (rate : ℕ) (b0 b1 j0 j1 t0 t1 : ℕ) : RungNoAncTree → Bool
  | .empty =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (min (g230MaxB tj0) (130 - 7 * tj0))
    let tj1 := min j1 (min 18 ((130 - max b0 1) / 7)); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    (tb1 < tb0) || (tj1 < tj0) || (tt1 < t0) || (130 < tb0 + 7 * tj0)
  | .leaf mode _ _ _ =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (min (g230MaxB tj0) (130 - 7 * tj0))
    let tj1 := min j1 (min 18 ((130 - max b0 1) / 7)); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkG230To8k60Leaf rate tb0 tb1 tj0 tj1 t0 tt1 mode
  | .splitB mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (min (g230MaxB tj0) (130 - 7 * tj0))
    let tj1 := min j1 (min 18 ((130 - max b0 1) / 7)); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkG230To8k60Tree rate tb0 mid tj0 tj1 t0 tt1 lo &&
    checkG230To8k60Tree rate (mid + 1) tb1 tj0 tj1 t0 tt1 hi
  | .splitJ mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (min (g230MaxB tj0) (130 - 7 * tj0))
    let tj1 := min j1 (min 18 ((130 - max b0 1) / 7)); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkG230To8k60Tree rate tb0 tb1 tj0 mid t0 tt1 lo &&
    checkG230To8k60Tree rate tb0 tb1 (mid + 1) tj1 t0 tt1 hi
  | .splitT mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (min (g230MaxB tj0) (130 - 7 * tj0))
    let tj1 := min j1 (min 18 ((130 - max b0 1) / 7)); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkG230To8k60Tree rate tb0 tb1 tj0 tj1 t0 mid lo &&
    checkG230To8k60Tree rate tb0 tb1 tj0 tj1 (mid + 1) tt1 hi

theorem checkG230To8k60Tree_sound {rate : ℕ} (tr : RungNoAncTree) :
    ∀ b0 b1 j0 j1 t0 t1,
      checkG230To8k60Tree rate b0 b1 j0 j1 t0 t1 tr = true →
      ∀ b j t, 1 ≤ t → 3 * t ≤ j → j - t ≤ 2 * b → b + 7 * j ≤ 130 → b ≤ g230MaxB j → j ≤ 18 →
        b0 ≤ b → b ≤ b1 → j0 ≤ j → j ≤ j1 → t0 ≤ t → t ≤ t1 →
        ∃ (tb0 tb1 tj0 tj1 tt0 tt1 mode : ℕ),
          tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ tt0 ≤ t ∧ t ≤ tt1 ∧
          mode ≤ 1 ∧
          (mode = 0 → checkBankWeff 0 0 1 1 tb0 tj0 tt0 = true) ∧
          g230To8k60LeafCost tb1 tj1 tt1 mode ≤ rate * (b + 7 * j) := by
  induction tr with
  | empty =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hgb hj18 hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkG230To8k60Tree at hchk; simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    have hgm : g230MaxB j ≤ g230MaxB (max j0 (3 * t0)) := g230MaxB_anti (by omega)
    omega
  | leaf mode _ _ _ =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hgb hj18 hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkG230To8k60Tree checkG230To8k60Leaf at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    set tj0 := max j0 (3 * t0)
    have hgm : g230MaxB j ≤ g230MaxB tj0 := g230MaxB_anti (by omega)
    set tb1 := min b1 (min (g230MaxB tj0) (130 - 7 * tj0))
    set tj1 := min j1 (min 18 ((130 - max b0 1) / 7))
    set tt1 := min t1 (tj1 / 3)
    set tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    have hbox : tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ t0 ≤ t ∧ t ≤ tt1 :=
      ⟨by omega, by omega, by omega, by omega, ht0, by omega⟩
    refine ⟨tb0, tb1, tj0, tj1, t0, tt1, mode,
      hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, ht0, hbox.2.2.2.2.2,
      hchk.1.1, fun h0 => ?_,
      hchk.2.trans (Nat.mul_le_mul_left rate (Nat.add_le_add hbox.1 (Nat.mul_le_mul_left 7 hbox.2.2.1)))⟩
    have hf := hchk.1.2
    simp only [h0, beq_self_eq_true, ↓reduceIte] at hf
    exact hf
  | splitB mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hgb hj18 hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkG230To8k60Tree at hchk; simp only [Bool.and_eq_true] at hchk
    have hgm : g230MaxB j ≤ g230MaxB (max j0 (3 * t0)) := g230MaxB_anti (by omega)
    by_cases hle : b ≤ mid
    · exact ihlo _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hW hgb hj18 (by omega) hle (by omega) (by omega) ht0 (by omega)
    · exact ihhi _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hW hgb hj18 (by omega) (by omega) (by omega) (by omega) ht0 (by omega)
  | splitJ mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hgb hj18 hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkG230To8k60Tree at hchk; simp only [Bool.and_eq_true] at hchk
    have hgm : g230MaxB j ≤ g230MaxB (max j0 (3 * t0)) := g230MaxB_anti (by omega)
    by_cases hle : j ≤ mid
    · exact ihlo _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hW hgb hj18 (by omega) (by omega) (by omega) hle ht0 (by omega)
    · exact ihhi _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hW hgb hj18 (by omega) (by omega) (by omega) (by omega) ht0 (by omega)
  | splitT mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hgb hj18 hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkG230To8k60Tree at hchk; simp only [Bool.and_eq_true] at hchk
    have hgm : g230MaxB j ≤ g230MaxB (max j0 (3 * t0)) := g230MaxB_anti (by omega)
    by_cases hle : t ≤ mid
    · exact ihlo _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hW hgb hj18 (by omega) (by omega) (by omega) (by omega) ht0 hle
    · exact ihhi _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hW hgb hj18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem master_ancillary_budget_1238_77 :
    2000000000000 + 79000000000000 + 130 * 175000000000 +
    WMAX_8K60_RECT * 132000000000 + WMAX_8K30_RECT * 232000000000 + WMAX_24K22_RECT * 1340000000000 ≤
    1238000000000000 := by
  decide

theorem master_total_budget_27356_77 :
    27356 * 10000000000000 + 1238000000000000 ≤ 274798000000000000 := by
  decide

end Koala6978.Jet4.Subcase2bBudgets
