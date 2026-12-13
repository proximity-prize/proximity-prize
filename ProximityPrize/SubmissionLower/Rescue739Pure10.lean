import ProximityPrize.SubmissionLower.Rescue739Pure00
import ProximityPrize.SubmissionLower.Rescue739Pure06

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Koala6978.Jet4.Subcase2bSound24k_Alpha
open K1_13
open Koala6978.Jet4.Subcase2bCertBase

@[inline] def nmaxA (a b : ℕ) : ℕ := bif Nat.ble a b then b else a

@[inline] def evalBAGramFast (G : BAGram) (pb pj pt qb qj qt : ℕ) : ℕ :=
  let up := Nat.sub pb pj
  let vp := Nat.sub pj (Nat.mul 3 pt)
  let uq := Nat.sub qb qj
  let vq := Nat.sub qj (Nat.mul 3 qt)
  Nat.add (Nat.add
    (Nat.mul up (Nat.add (Nat.add (Nat.mul G.g00 uq) (Nat.mul G.g01 vq)) (Nat.mul G.g02 qt)))
    (Nat.mul vp (Nat.add (Nat.add (Nat.mul G.g01 uq) (Nat.mul G.g11 vq)) (Nat.mul G.g12 qt))))
    (Nat.mul pt (Nat.add (Nat.add (Nat.mul G.g02 uq) (Nat.mul G.g12 vq)) (Nat.mul G.g22 qt)))

def slopeValFast (k b j t : ℕ) : ℕ :=
  match k with
  | 0 => Nat.add (Nat.add b (Nat.mul 5 j)) (Nat.mul 9 t)
  | 1 => Nat.add (Nat.add b (Nat.mul 10 j)) (Nat.mul 18 t)
  | 2 => Nat.add (Nat.add b (Nat.mul 20 j)) (Nat.mul 35 t)
  | 3 => Nat.add (Nat.add (Nat.mul 2 b) (Nat.mul 5 j)) (Nat.mul 10 t)
  | 4 => Nat.add (Nat.add b (Nat.mul 3 j)) (Nat.mul 18 t)
  | 5 => Nat.add (Nat.add b (Nat.mul 8 j)) (Nat.mul 5 t)
  | 6 => Nat.add b (Nat.mul 5 j)
  | 7 => Nat.add b (Nat.mul 10 j)
  | 8 => Nat.add b (Nat.mul 16 j)
  | 9 => Nat.add b (Nat.mul 25 j)
  | 10 => Nat.add b (Nat.mul 40 j)
  | 11 => Nat.add b (Nat.mul 70 j)
  | 12 => Nat.add b (Nat.mul 2 j)
  | _ => b

structure SubPre24k where
  v0 : ℕ × ℕ × ℕ
  v1 : ℕ × ℕ × ℕ
  v2 : ℕ × ℕ × ℕ
  L0 : ℕ
  L1 : ℕ
  L2 : ℕ
  W0 : ℕ
  W1 : ℕ
  W2 : ℕ
  q00 : ℕ
  q11 : ℕ
  q22 : ℕ
  q01 : ℕ
  q02 : ℕ
  q12 : ℕ

@[inline] def alphaMNN (cPos cNeg cQ Si Sm Wi Wm Qim : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.mul cNeg (Nat.add (Nat.mul Si Wm) (Nat.mul Sm Wi))) (Nat.mul cQ Qim))
    (Nat.mul cPos (Nat.mul Si Sm))

def checkAlphaSub24k (scAN cPos cNeg cQ : ℕ) (MA1920 U0 scA : ℤ) (k aN aM : ℕ)
    (e : SubPre24k) : Bool :=
  let S0N := slopeValFast k e.v0.1 e.v0.2.1 e.v0.2.2
  let S1N := slopeValFast k e.v1.1 e.v1.2.1 e.v1.2.2
  let S2N := slopeValFast k e.v2.1 e.v2.2.1 e.v2.2.2
  bif Nat.ble (Nat.mul e.L0 scAN) (Nat.mul aM S0N) &&
      Nat.ble (Nat.mul e.L1 scAN) (Nat.mul aM S1N) &&
      Nat.ble (Nat.mul e.L2 scAN) (Nat.mul aM S2N) then
    true
  else
    bif alphaMNN cPos cNeg cQ S0N S0N e.W0 e.W0 e.q00 &&
        alphaMNN cPos cNeg cQ S1N S1N e.W1 e.W1 e.q11 &&
        alphaMNN cPos cNeg cQ S2N S2N e.W2 e.W2 e.q22 &&
        alphaMNN cPos cNeg cQ S0N S1N e.W0 e.W1 e.q01 &&
        alphaMNN cPos cNeg cQ S0N S2N e.W0 e.W2 e.q02 &&
        alphaMNN cPos cNeg cQ S1N S2N e.W1 e.W2 e.q12 then
      true
    else
      let aZ : ℤ := (aN : ℤ)
      let S0 : ℤ := (S0N : ℤ); let S1 : ℤ := (S1N : ℤ); let S2 : ℤ := (S2N : ℤ)
      let W0 : ℤ := (e.W0 : ℤ); let W1 : ℤ := (e.W1 : ℤ); let W2 : ℤ := (e.W2 : ℤ)
      let mkM (Si Sm Wi Wm Qim : ℤ) : ℤ :=
        MA1920 * (2 * U0 * aZ * aZ * Si * Sm - aZ * scA * (Si * Wm + Sm * Wi)) -
        2 * U0 * scA * scA * Qim
      checkCopos3
        (mkM S0 S0 W0 W0 (e.q00 : ℤ)) (mkM S1 S1 W1 W1 (e.q11 : ℤ)) (mkM S2 S2 W2 W2 (e.q22 : ℤ))
        (mkM S0 S1 W0 W1 (e.q01 : ℤ)) (mkM S0 S2 W0 W2 (e.q02 : ℤ)) (mkM S1 S2 W1 W2 (e.q12 : ℤ))

def mkSubPre24k (G : BAGram) (g0 : Shape)
    (sc : ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : SubPre24k :=
  let v0 := sc.2.1; let v1 := sc.2.2.1; let v2 := sc.2.2.2
  let c0b := nmaxA v0.1 v0.2.1; let c1b := nmaxA v1.1 v1.2.1; let c2b := nmaxA v2.1 v2.2.1
  let L0 := evalBAGramFast G g0.b g0.j g0.t c0b v0.2.1 v0.2.2
  let L1 := evalBAGramFast G g0.b g0.j g0.t c1b v1.2.1 v1.2.2
  let L2 := evalBAGramFast G g0.b g0.j g0.t c2b v2.2.1 v2.2.2
  let W0 := Nat.add (Nat.add v0.1 (Nat.mul 5 v0.2.1)) (Nat.mul 9 v0.2.2)
  let W1 := Nat.add (Nat.add v1.1 (Nat.mul 5 v1.2.1)) (Nat.mul 9 v1.2.2)
  let W2 := Nat.add (Nat.add v2.1 (Nat.mul 5 v2.2.1)) (Nat.mul 9 v2.2.2)
  let q00 := evalBAGramFast G c0b v0.2.1 v0.2.2 c0b v0.2.1 v0.2.2
  let q11 := evalBAGramFast G c1b v1.2.1 v1.2.2 c1b v1.2.1 v1.2.2
  let q22 := evalBAGramFast G c2b v2.2.1 v2.2.2 c2b v2.2.1 v2.2.2
  let q01 := evalBAGramFast G c0b v0.2.1 v0.2.2 c1b v1.2.1 v1.2.2
  let q02 := evalBAGramFast G c0b v0.2.1 v0.2.2 c2b v2.2.1 v2.2.2
  let q12 := evalBAGramFast G c1b v1.2.1 v1.2.2 c2b v2.2.1 v2.2.2
  ⟨v0, v1, v2, L0, L1, L2, W0, W1, W2, q00, q11, q22, q01, q02, q12⟩

def checkAlphaGo24k (W_lo MA_u MA1920N cQ : ℕ) (MA1920 U0 scA : ℤ)
    (subPre : List SubPre24k) : ℕ → List ℕ → List ℕ → Bool
  | _, [], [] => true
  | k, aN :: aRest, gO :: gRest =>
    bif Nat.beq aN 0 || !(Nat.ble (Nat.mul gO 1000) (Nat.mul aN MA_u)) then false
    else
      let aM := Nat.mul aN MA1920N
      let cPos := Nat.mul (Nat.mul (Nat.mul 2 W_lo) aN) aM
      let cNeg := Nat.mul aM SCALE_A
      bif subPre.all (checkAlphaSub24k SCALE_A cPos cNeg cQ MA1920 U0 scA k aN aM) then
        checkAlphaGo24k W_lo MA_u MA1920N cQ MA1920 U0 scA subPre (Nat.add k 1) aRest gRest
      else false
  | _, _, _ => false

def checkAlphaAllN24kFast (W_lo MA_u : ℕ) (g0 : Shape) (G : BAGram)
    (gOwnRow : Array ℕ) (alpha_N : Array ℕ) : Bool :=
  if alpha_N.size != 14 || gOwnRow.size != 14 then false
  else
    let MA1920N := Nat.mul (Nat.mul 1920 MA_u) CAP_UNIT
    let cQ := Nat.mul (Nat.mul 2 W_lo) (Nat.mul SCALE_A SCALE_A)
    checkAlphaGo24k W_lo MA_u MA1920N cQ (MA1920N : ℤ) (W_lo : ℤ) (SCALE_A : ℤ)
      (subcones27.toList.map (mkSubPre24k G g0)) 0 alpha_N.toList gOwnRow.toList

end Koala6978.Jet4.Subcase2bSound24k_Alpha
