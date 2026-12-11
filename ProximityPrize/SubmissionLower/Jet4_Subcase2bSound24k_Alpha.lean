import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound24k

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

namespace Koala6978.Jet4.Subcase2bSound24k_Alpha

open Finset MvPolynomial
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Subcase2bSound24k
open K1_13 (Shape InBox)
open scoped BigOperators

private theorem nadd_eq_a (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nsub_eq_a (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem nmul_eq_a (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem ndiv_eq_a (a b : ℕ) : Nat.div a b = a / b := rfl
@[inline] private def nmaxA (a b : ℕ) : ℕ := bif Nat.ble a b then b else a
private theorem nmaxA_eq (a b : ℕ) : nmaxA a b = max a b := by
  unfold nmaxA; cases hb : Nat.ble a b
  · simp only [Bool.cond_false]; have := Nat.lt_of_not_le (fun h => by rw [Nat.ble_eq.mpr h] at hb; cases hb); omega
  · simp only [Bool.cond_true]; have := Nat.le_of_ble_eq_true hb; omega

/-- Pure-`Nat.*` `evalBAGram` (avoids `Add`/`Mul`/`Sub` typeclass dispatch). -/
@[inline] def evalBAGramFast (G : BAGram) (pb pj pt qb qj qt : ℕ) : ℕ :=
  let up := Nat.sub pb pj
  let vp := Nat.sub pj (Nat.mul 3 pt)
  let uq := Nat.sub qb qj
  let vq := Nat.sub qj (Nat.mul 3 qt)
  Nat.add (Nat.add
    (Nat.mul up (Nat.add (Nat.add (Nat.mul G.g00 uq) (Nat.mul G.g01 vq)) (Nat.mul G.g02 qt)))
    (Nat.mul vp (Nat.add (Nat.add (Nat.mul G.g01 uq) (Nat.mul G.g11 vq)) (Nat.mul G.g12 qt))))
    (Nat.mul pt (Nat.add (Nat.add (Nat.mul G.g02 uq) (Nat.mul G.g12 vq)) (Nat.mul G.g22 qt)))

private theorem evalBAGramFast_eq (G : BAGram) (pb pj pt qb qj qt : ℕ) :
    evalBAGramFast G pb pj pt qb qj qt = evalBAGram G pb pj pt qb qj qt := by
  unfold evalBAGramFast evalBAGram; simp only [nadd_eq_a, nsub_eq_a, nmul_eq_a]

/-- Pure-`Nat.*` `slopeVal`. -/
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

private theorem slopeValFast_eq (k b j t : ℕ) : slopeValFast k b j t = slopeVal k b j t := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
    unfold slopeValFast slopeVal; simp only [nadd_eq_a, nmul_eq_a]
  | k + 13 =>
    unfold slopeValFast slopeVal; rfl

/-- Precomputed per-subcone data for `checkAlphaAllN24kFast` (computed once per tile, not 14×!). -/
private structure SubPre24k where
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

@[inline] private def alphaMNN (cPos cNeg cQ Si Sm Wi Wm Qim : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.mul cNeg (Nat.add (Nat.mul Si Wm) (Nat.mul Sm Wi))) (Nat.mul cQ Qim))
    (Nat.mul cPos (Nat.mul Si Sm))

/-- Single-subcone check for `checkAlphaAllN24kFast`:
    1) Pure-`ℕ` linear fast-path (`74.9%`),
    2) Pure-`ℕ` all-nonneg `M_{im} ≥ 0` fast-path (`23.1%`),
    3) Fallback `checkCopos3` (`2.0%`) reusing precomputed `W0..W2`, `q00..q12` (zero `evalBAGram`!). -/
private def checkAlphaSub24k (scAN cPos cNeg cQ : ℕ) (MA1920 U0 scA : ℤ) (k aN aM : ℕ)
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

private def mkSubPre24k (G : BAGram) (g0 : Shape)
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

private def checkAlphaGo24k (W_lo MA_u MA1920N cQ : ℕ) (MA1920 U0 scA : ℤ)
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

/-- Zero-`Array[i]!`, pure-`ℕ` linear + `mNonneg` fast-path `checkAlphaAllN` (precomputes 27 subcones once per tile!). -/
def checkAlphaAllN24kFast (W_lo MA_u : ℕ) (g0 : Shape) (G : BAGram)
    (gOwnRow : Array ℕ) (alpha_N : Array ℕ) : Bool :=
  if alpha_N.size != 14 || gOwnRow.size != 14 then false
  else
    let MA1920N := Nat.mul (Nat.mul 1920 MA_u) CAP_UNIT
    let cQ := Nat.mul (Nat.mul 2 W_lo) (Nat.mul SCALE_A SCALE_A)
    checkAlphaGo24k W_lo MA_u MA1920N cQ (MA1920N : ℤ) (W_lo : ℤ) (SCALE_A : ℤ)
      (subcones27.toList.map (mkSubPre24k G g0)) 0 alpha_N.toList gOwnRow.toList

private theorem subcones27_props_a :
    ∀ idx : Fin 27,
      let sc := subcones27[idx.val]'(idx.isLt.trans_le (by decide))
      let v0 := sc.2.1; let v1 := sc.2.2.1; let v2 := sc.2.2.2
      (3 * v0.2.2 ≤ v0.2.1 ∧ 3 * v1.2.2 ≤ v1.2.1 ∧ 3 * v2.2.2 ≤ v2.2.1) ∧
      (sc.1 = 0 → v0.2.1 ≤ v0.1 ∧ v1.2.1 ≤ v1.1 ∧ v2.2.1 ≤ v2.1) ∧
      (sc.1 ≠ 0 → v0.1 ≤ v0.2.1 ∧ v1.1 ≤ v1.2.1 ∧ v2.1 ≤ v2.2.1) := by
  decide

private theorem evalBAGram_lin_comb_3_a (G : BAGram)
    {g0b g0j g0t pb pj pt : ℕ} {x y z : ℕ}
    {c0b c0j c0t c1b c1j c1t c2b c2j c2t : ℕ}
    (hpj : pj ≤ pb) (hpt : 3 * pt ≤ pj)
    (h0j : c0j ≤ c0b) (h0t : 3 * c0t ≤ c0j)
    (h1j : c1j ≤ c1b) (h1t : 3 * c1t ≤ c1j)
    (h2j : c2j ≤ c2b) (h2t : 3 * c2t ≤ c2j)
    (hb : 6 * pb = x * c0b + y * c1b + z * c2b)
    (hj : 6 * pj = x * c0j + y * c1j + z * c2j)
    (ht : 6 * pt = x * c0t + y * c1t + z * c2t) :
    6 * evalBAGram G g0b g0j g0t pb pj pt =
      x * evalBAGram G g0b g0j g0t c0b c0j c0t +
      y * evalBAGram G g0b g0j g0t c1b c1j c1t +
      z * evalBAGram G g0b g0j g0t c2b c2j c2t := by
  unfold evalBAGram
  zify [hpj, hpt, h0j, h0t, h1j, h1t, h2j, h2t] at hb hj ht ⊢
  set ug : ℤ := ((g0b - g0j : ℕ) : ℤ)
  set vg : ℤ := ((g0j - 3 * g0t : ℕ) : ℤ)
  have hup : 6 * ((pb : ℤ) - pj) = x * ((c0b : ℤ) - c0j) + y * ((c1b : ℤ) - c1j) + z * ((c2b : ℤ) - c2j) := by linarith
  have hvp : 6 * ((pj : ℤ) - 3 * pt) = x * ((c0j : ℤ) - 3 * c0t) + y * ((c1j : ℤ) - 3 * c1t) + z * ((c2j : ℤ) - 3 * c2t) := by linarith
  linear_combination
    (ug * G.g00 + vg * G.g01 + (g0t : ℤ) * G.g02) * hup +
    (ug * G.g01 + vg * G.g11 + (g0t : ℤ) * G.g12) * hvp +
    (ug * G.g02 + vg * G.g12 + (g0t : ℤ) * G.g22) * ht

private theorem evalBAGram_quad_comb_3_a (G : BAGram)
    {pb pj pt : ℕ} {x y z : ℕ}
    {c0b c0j c0t c1b c1j c1t c2b c2j c2t : ℕ}
    (hpj : pj ≤ pb) (hpt : 3 * pt ≤ pj)
    (h0j : c0j ≤ c0b) (h0t : 3 * c0t ≤ c0j)
    (h1j : c1j ≤ c1b) (h1t : 3 * c1t ≤ c1j)
    (h2j : c2j ≤ c2b) (h2t : 3 * c2t ≤ c2j)
    (hb : 6 * pb = x * c0b + y * c1b + z * c2b)
    (hj : 6 * pj = x * c0j + y * c1j + z * c2j)
    (ht : 6 * pt = x * c0t + y * c1t + z * c2t) :
    36 * evalBAGram G pb pj pt pb pj pt =
      x * x * evalBAGram G c0b c0j c0t c0b c0j c0t +
      y * y * evalBAGram G c1b c1j c1t c1b c1j c1t +
      z * z * evalBAGram G c2b c2j c2t c2b c2j c2t +
      2 * x * y * evalBAGram G c0b c0j c0t c1b c1j c1t +
      2 * x * z * evalBAGram G c0b c0j c0t c2b c2j c2t +
      2 * y * z * evalBAGram G c1b c1j c1t c2b c2j c2t := by
  unfold evalBAGram
  zify [hpj, hpt, h0j, h0t, h1j, h1t, h2j, h2t] at hb hj ht ⊢
  set up : ℤ := (pb : ℤ) - pj; set vp : ℤ := (pj : ℤ) - 3 * pt
  set u0 : ℤ := (c0b : ℤ) - c0j; set v0 : ℤ := (c0j : ℤ) - 3 * c0t
  set u1 : ℤ := (c1b : ℤ) - c1j; set v1 : ℤ := (c1j : ℤ) - 3 * c1t
  set u2 : ℤ := (c2b : ℤ) - c2j; set v2 : ℤ := (c2j : ℤ) - 3 * c2t
  have hup : 6 * up = x * u0 + y * u1 + z * u2 := by dsimp [up, u0, u1, u2]; linarith
  have hvp : 6 * vp = x * v0 + y * v1 + z * v2 := by dsimp [vp, v0, v1, v2]; linarith
  have htp : 6 * (pt : ℤ) = x * c0t + y * c1t + z * c2t := ht
  change 36 * (up * (G.g00 * up + G.g01 * vp + G.g02 * pt) +
      vp * (G.g01 * up + G.g11 * vp + G.g12 * pt) +
      pt * (G.g02 * up + G.g12 * vp + G.g22 * pt)) =
    (x : ℤ) * x * (u0 * (G.g00 * u0 + G.g01 * v0 + G.g02 * c0t) +
      v0 * (G.g01 * u0 + G.g11 * v0 + G.g12 * c0t) +
      c0t * (G.g02 * u0 + G.g12 * v0 + G.g22 * c0t)) +
    (y : ℤ) * y * (u1 * (G.g00 * u1 + G.g01 * v1 + G.g02 * c1t) +
      v1 * (G.g01 * u1 + G.g11 * v1 + G.g12 * c1t) +
      c1t * (G.g02 * u1 + G.g12 * v1 + G.g22 * c1t)) +
    (z : ℤ) * z * (u2 * (G.g00 * u2 + G.g01 * v2 + G.g02 * c2t) +
      v2 * (G.g01 * u2 + G.g11 * v2 + G.g12 * c2t) +
      c2t * (G.g02 * u2 + G.g12 * v2 + G.g22 * c2t)) +
    2 * x * y * (u0 * (G.g00 * u1 + G.g01 * v1 + G.g02 * c1t) +
      v0 * (G.g01 * u1 + G.g11 * v1 + G.g12 * c1t) +
      c0t * (G.g02 * u1 + G.g12 * v1 + G.g22 * c1t)) +
    2 * x * z * (u0 * (G.g00 * u2 + G.g01 * v2 + G.g02 * c2t) +
      v0 * (G.g01 * u2 + G.g11 * v2 + G.g12 * c2t) +
      c0t * (G.g02 * u2 + G.g12 * v2 + G.g22 * c2t)) +
    2 * y * z * (u1 * (G.g00 * u2 + G.g01 * v2 + G.g02 * c2t) +
      v1 * (G.g01 * u2 + G.g11 * v2 + G.g12 * c2t) +
      c1t * (G.g02 * u2 + G.g12 * v2 + G.g22 * c2t))
  have hlhs : 36 * (up * (G.g00 * up + G.g01 * vp + G.g02 * pt) +
      vp * (G.g01 * up + G.g11 * vp + G.g12 * pt) +
      pt * (G.g02 * up + G.g12 * vp + G.g22 * pt)) =
      (6 * up) * (G.g00 * (6 * up) + G.g01 * (6 * vp) + G.g02 * (6 * pt)) +
      (6 * vp) * (G.g01 * (6 * up) + G.g11 * (6 * vp) + G.g12 * (6 * pt)) +
      (6 * pt) * (G.g02 * (6 * up) + G.g12 * (6 * vp) + G.g22 * (6 * pt)) := by ring
  rw [hlhs, hup, hvp, htp]
  ring

private theorem alphaMNN_sound {scAN cPos cNeg cQ MA1920N W_lo aN Si Sm Wi Wm Qim : ℕ}
    (hcPos : cPos = 2 * W_lo * aN * (aN * MA1920N))
    (hcNeg : cNeg = aN * MA1920N * scAN)
    (hcQ : cQ = 2 * W_lo * (scAN * scAN))
    (h : alphaMNN cPos cNeg cQ Si Sm Wi Wm Qim = true) :
    (0 : ℤ) ≤ (MA1920N : ℤ) * (2 * (W_lo : ℤ) * (aN : ℤ) * (aN : ℤ) * (Si : ℤ) * (Sm : ℤ) -
      (aN : ℤ) * (scAN : ℤ) * ((Si : ℤ) * (Wm : ℤ) + (Sm : ℤ) * (Wi : ℤ))) -
      2 * (W_lo : ℤ) * (scAN : ℤ) * (scAN : ℤ) * (Qim : ℤ) := by
  unfold alphaMNN at h
  simp only [nadd_eq_a, nmul_eq_a] at h
  rw [hcPos, hcNeg, hcQ] at h
  have hle : aN * MA1920N * scAN * (Si * Wm + Sm * Wi) + 2 * W_lo * (scAN * scAN) * Qim ≤
      2 * W_lo * aN * (aN * MA1920N) * (Si * Sm) := Nat.le_of_ble_eq_true h
  have hleZ : (aN : ℤ) * (MA1920N : ℤ) * (scAN : ℤ) * ((Si : ℤ) * (Wm : ℤ) + (Sm : ℤ) * (Wi : ℤ)) +
      2 * (W_lo : ℤ) * ((scAN : ℤ) * (scAN : ℤ)) * (Qim : ℤ) ≤
      2 * (W_lo : ℤ) * (aN : ℤ) * ((aN : ℤ) * (MA1920N : ℤ)) * ((Si : ℤ) * (Sm : ℤ)) := by
    exact_mod_cast hle
  have hgoal : (MA1920N : ℤ) * (2 * (W_lo : ℤ) * (aN : ℤ) * (aN : ℤ) * (Si : ℤ) * (Sm : ℤ) -
      (aN : ℤ) * (scAN : ℤ) * ((Si : ℤ) * (Wm : ℤ) + (Sm : ℤ) * (Wi : ℤ))) -
      2 * (W_lo : ℤ) * (scAN : ℤ) * (scAN : ℤ) * (Qim : ℤ) =
      2 * (W_lo : ℤ) * (aN : ℤ) * ((aN : ℤ) * (MA1920N : ℤ)) * ((Si : ℤ) * (Sm : ℤ)) -
      ((aN : ℤ) * (MA1920N : ℤ) * (scAN : ℤ) * ((Si : ℤ) * (Wm : ℤ) + (Sm : ℤ) * (Wi : ℤ)) +
       2 * (W_lo : ℤ) * ((scAN : ℤ) * (scAN : ℤ)) * (Qim : ℤ)) := by ring
  rw [hgoal]
  exact sub_nonneg.mpr hleZ

private theorem quad_of_all_nonneg {m00 m11 m22 m01 m02 m12 x y z : ℤ}
    (h00 : 0 ≤ m00) (h11 : 0 ≤ m11) (h22 : 0 ≤ m22)
    (h01 : 0 ≤ m01) (h02 : 0 ≤ m02) (h12 : 0 ≤ m12)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ m00 * x * x + m11 * y * y + m22 * z * z + 2 * m01 * x * y + 2 * m02 * x * z + 2 * m12 * y * z :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg h00 hx) hx)
    (mul_nonneg (mul_nonneg h11 hy) hy))
    (mul_nonneg (mul_nonneg h22 hz) hz))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h01) hx) hy))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h02) hx) hz))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h12) hy) hz)

private theorem and3_eq_true {b1 b2 b3 : Bool} (h : (b1 && b2 && b3) = true) :
    b1 = true ∧ b2 = true ∧ b3 = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> simp_all

private theorem and6_eq_true {b1 b2 b3 b4 b5 b6 : Bool}
    (h : (b1 && b2 && b3 && b4 && b5 && b6) = true) :
    b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> simp_all

private theorem checkAlphaSub24k_core_sound {scAN cPos cNeg cQ aM MA1920N W_lo k aN : ℕ}
    (haM : aM = aN * MA1920N)
    (hcPos : cPos = 2 * W_lo * aN * (aN * MA1920N))
    (hcNeg : cNeg = aN * MA1920N * scAN)
    (hcQ : cQ = 2 * W_lo * (scAN * scAN))
    (e : SubPre24k)
    (hmem : checkAlphaSub24k scAN cPos cNeg cQ (MA1920N : ℤ) (W_lo : ℤ) (scAN : ℤ) k aN aM e = true) :
    let S0N := slopeVal k e.v0.1 e.v0.2.1 e.v0.2.2
    let S1N := slopeVal k e.v1.1 e.v1.2.1 e.v1.2.2
    let S2N := slopeVal k e.v2.1 e.v2.2.1 e.v2.2.2
    (e.L0 * scAN ≤ aN * S0N * MA1920N ∧
     e.L1 * scAN ≤ aN * S1N * MA1920N ∧
     e.L2 * scAN ≤ aN * S2N * MA1920N) ∨
    (∀ x y z : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      let aZ : ℤ := (aN : ℤ); let MA1920 : ℤ := (MA1920N : ℤ)
      let U0 : ℤ := (W_lo : ℤ); let scA : ℤ := (scAN : ℤ)
      let S0 : ℤ := (S0N : ℤ); let S1 : ℤ := (S1N : ℤ); let S2 : ℤ := (S2N : ℤ)
      let W0 : ℤ := (e.W0 : ℤ); let W1 : ℤ := (e.W1 : ℤ); let W2 : ℤ := (e.W2 : ℤ)
      let mkM (Si Sm Wi Wm Qim : ℤ) : ℤ :=
        MA1920 * (2 * U0 * aZ * aZ * Si * Sm - aZ * scA * (Si * Wm + Sm * Wi)) -
        2 * U0 * scA * scA * Qim
      0 ≤ mkM S0 S0 W0 W0 (e.q00 : ℤ) * x * x + mkM S1 S1 W1 W1 (e.q11 : ℤ) * y * y +
        mkM S2 S2 W2 W2 (e.q22 : ℤ) * z * z +
        2 * mkM S0 S1 W0 W1 (e.q01 : ℤ) * x * y + 2 * mkM S0 S2 W0 W2 (e.q02 : ℤ) * x * z +
        2 * mkM S1 S2 W1 W2 (e.q12 : ℤ) * y * z) := by
  unfold checkAlphaSub24k at hmem; dsimp only at hmem
  simp only [slopeValFast_eq] at hmem
  set S0N := slopeVal k e.v0.1 e.v0.2.1 e.v0.2.2
  set S1N := slopeVal k e.v1.1 e.v1.2.1 e.v1.2.2
  set S2N := slopeVal k e.v2.1 e.v2.2.1 e.v2.2.2
  cases hlin : (Nat.ble (Nat.mul e.L0 scAN) (Nat.mul aM S0N) &&
      Nat.ble (Nat.mul e.L1 scAN) (Nat.mul aM S1N) &&
      Nat.ble (Nat.mul e.L2 scAN) (Nat.mul aM S2N))
  · rw [hlin] at hmem; simp only [Bool.cond_false] at hmem
    right
    cases hnn : (alphaMNN cPos cNeg cQ S0N S0N e.W0 e.W0 e.q00 &&
        alphaMNN cPos cNeg cQ S1N S1N e.W1 e.W1 e.q11 &&
        alphaMNN cPos cNeg cQ S2N S2N e.W2 e.W2 e.q22 &&
        alphaMNN cPos cNeg cQ S0N S1N e.W0 e.W1 e.q01 &&
        alphaMNN cPos cNeg cQ S0N S2N e.W0 e.W2 e.q02 &&
        alphaMNN cPos cNeg cQ S1N S2N e.W1 e.W2 e.q12)
    · rw [hnn] at hmem; simp only [Bool.cond_false] at hmem
      intro x y z hx hy hz
      exact checkCopos3_sound hx hy hz hmem
    · obtain ⟨h00, h11, h22, h01, h02, h12⟩ := and6_eq_true hnn
      intro x y z hx hy hz
      exact quad_of_all_nonneg
        (alphaMNN_sound hcPos hcNeg hcQ h00) (alphaMNN_sound hcPos hcNeg hcQ h11)
        (alphaMNN_sound hcPos hcNeg hcQ h22) (alphaMNN_sound hcPos hcNeg hcQ h01)
        (alphaMNN_sound hcPos hcNeg hcQ h02) (alphaMNN_sound hcPos hcNeg hcQ h12) hx hy hz
  · left
    obtain ⟨h0, h1, h2⟩ := and3_eq_true hlin
    simp only [nmul_eq_a] at h0 h1 h2
    rw [haM] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · simpa only [mul_assoc, mul_comm MA1920N] using Nat.le_of_ble_eq_true h0
    · simpa only [mul_assoc, mul_comm MA1920N] using Nat.le_of_ble_eq_true h1
    · simpa only [mul_assoc, mul_comm MA1920N] using Nat.le_of_ble_eq_true h2

private theorem checkAlphaSub24k_sound (G : BAGram) (g0 : Shape) (MA1920N W_lo k aN : ℕ)
    (sc : ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))
    (hmem : checkAlphaSub24k SCALE_A (Nat.mul (Nat.mul (Nat.mul 2 W_lo) aN) (Nat.mul aN MA1920N))
      (Nat.mul (Nat.mul aN MA1920N) SCALE_A) (Nat.mul (Nat.mul 2 W_lo) (Nat.mul SCALE_A SCALE_A))
      (MA1920N : ℤ) (W_lo : ℤ) (SCALE_A : ℤ) k aN (Nat.mul aN MA1920N)
      (mkSubPre24k G g0 sc) = true) :
    let v0 := sc.2.1; let v1 := sc.2.2.1; let v2 := sc.2.2.2
    let c0b := max v0.1 v0.2.1; let c1b := max v1.1 v1.2.1; let c2b := max v2.1 v2.2.1
    let S0N := slopeVal k v0.1 v0.2.1 v0.2.2
    let S1N := slopeVal k v1.1 v1.2.1 v1.2.2
    let S2N := slopeVal k v2.1 v2.2.1 v2.2.2
    (evalBAGram G g0.b g0.j g0.t c0b v0.2.1 v0.2.2 * SCALE_A ≤ aN * S0N * MA1920N ∧
     evalBAGram G g0.b g0.j g0.t c1b v1.2.1 v1.2.2 * SCALE_A ≤ aN * S1N * MA1920N ∧
     evalBAGram G g0.b g0.j g0.t c2b v2.2.1 v2.2.2 * SCALE_A ≤ aN * S2N * MA1920N) ∨
    (∀ x y z : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      let aZ : ℤ := (aN : ℤ); let MA1920 : ℤ := (MA1920N : ℤ)
      let U0 : ℤ := (W_lo : ℤ); let scA : ℤ := (SCALE_A : ℤ)
      let S0 : ℤ := (S0N : ℤ); let S1 : ℤ := (S1N : ℤ); let S2 : ℤ := (S2N : ℤ)
      let W0 : ℤ := ((v0.1 + 5 * v0.2.1 + 9 * v0.2.2 : ℕ) : ℤ)
      let W1 : ℤ := ((v1.1 + 5 * v1.2.1 + 9 * v1.2.2 : ℕ) : ℤ)
      let W2 : ℤ := ((v2.1 + 5 * v2.2.1 + 9 * v2.2.2 : ℕ) : ℤ)
      let q00 : ℤ := (evalBAGram G c0b v0.2.1 v0.2.2 c0b v0.2.1 v0.2.2 : ℤ)
      let q11 : ℤ := (evalBAGram G c1b v1.2.1 v1.2.2 c1b v1.2.1 v1.2.2 : ℤ)
      let q22 : ℤ := (evalBAGram G c2b v2.2.1 v2.2.2 c2b v2.2.1 v2.2.2 : ℤ)
      let q01 : ℤ := (evalBAGram G c0b v0.2.1 v0.2.2 c1b v1.2.1 v1.2.2 : ℤ)
      let q02 : ℤ := (evalBAGram G c0b v0.2.1 v0.2.2 c2b v2.2.1 v2.2.2 : ℤ)
      let q12 : ℤ := (evalBAGram G c1b v1.2.1 v1.2.2 c2b v2.2.1 v2.2.2 : ℤ)
      let mkM (Si Sm Wi Wm Qim : ℤ) : ℤ :=
        MA1920 * (2 * U0 * aZ * aZ * Si * Sm - aZ * scA * (Si * Wm + Sm * Wi)) -
        2 * U0 * scA * scA * Qim
      0 ≤ mkM S0 S0 W0 W0 q00 * x * x + mkM S1 S1 W1 W1 q11 * y * y + mkM S2 S2 W2 W2 q22 * z * z +
        2 * mkM S0 S1 W0 W1 q01 * x * y + 2 * mkM S0 S2 W0 W2 q02 * x * z +
        2 * mkM S1 S2 W1 W2 q12 * y * z) := by
  have h := checkAlphaSub24k_core_sound (by simp only [nmul_eq_a]) (by simp only [nmul_eq_a])
    (by simp only [nmul_eq_a]) (by simp only [nmul_eq_a]) (mkSubPre24k G g0 sc) hmem
  simpa only [mkSubPre24k, evalBAGramFast_eq, nmaxA_eq, nadd_eq_a, nmul_eq_a] using h

private theorem checkAlphaGo24k_sound (W_lo MA_u MA1920N cQ : ℕ) (MA1920 U0 scA : ℤ)
    (subPre : List SubPre24k) :
    ∀ k (la lg : List ℕ) (_hlen : la.length = lg.length),
      checkAlphaGo24k W_lo MA_u MA1920N cQ MA1920 U0 scA subPre k la lg = true →
      ∀ (i : ℕ) (hi : i < la.length),
        0 < la[i] ∧ lg[i]'(by omega) * 1000 ≤ la[i] * MA_u ∧
        ∀ e ∈ subPre, checkAlphaSub24k SCALE_A
          (Nat.mul (Nat.mul (Nat.mul 2 W_lo) la[i]) (Nat.mul la[i] MA1920N))
          (Nat.mul (Nat.mul la[i] MA1920N) SCALE_A) cQ MA1920 U0 scA
          (k + i) la[i] (Nat.mul la[i] MA1920N) e = true := by
  intro k la
  induction la generalizing k with
  | nil => intro lg _ _ i hi; simp at hi
  | cons aN aRest ih =>
    intro lg hlen hcur i hi
    cases lg with
    | nil => simp at hlen
    | cons gO gRest =>
      unfold checkAlphaGo24k at hcur; dsimp only at hcur
      cases hbad : (Nat.beq aN 0 || !(Nat.ble (Nat.mul gO 1000) (Nat.mul aN MA_u)))
      · rw [hbad] at hcur; simp only [Bool.cond_false] at hcur
        have haN_pos : 0 < aN := by
          by_contra h0
          have hbe : Nat.beq aN 0 = true := by simp [show aN = 0 by omega]
          rw [hbe] at hbad; simp at hbad
        have hgO_le : gO * 1000 ≤ aN * MA_u := by
          by_contra hlt
          have hbf : Nat.ble (Nat.mul gO 1000) (Nat.mul aN MA_u) = false := by
            cases hb : Nat.ble (Nat.mul gO 1000) (Nat.mul aN MA_u)
            · rfl
            · exfalso; simp only [nmul_eq_a] at hb; exact hlt (Nat.le_of_ble_eq_true hb)
          rw [hbf] at hbad; simp at hbad
        cases hok_sub : subPre.all (checkAlphaSub24k SCALE_A
            (Nat.mul (Nat.mul (Nat.mul 2 W_lo) aN) (Nat.mul aN MA1920N))
            (Nat.mul (Nat.mul aN MA1920N) SCALE_A) cQ MA1920 U0 scA k aN (Nat.mul aN MA1920N))
        · rw [hok_sub] at hcur; simp at hcur
        · rw [hok_sub] at hcur; simp only [Bool.cond_true] at hcur
          cases i with
          | zero =>
            refine ⟨haN_pos, hgO_le, fun e he => ?_⟩
            simpa only [Nat.add_zero, List.getElem_cons_zero] using List.all_eq_true.mp hok_sub e he
          | succ i' =>
            have hrec := ih (Nat.add k 1) gRest (by simp at hlen; exact hlen) hcur i' (by simp at hi; omega)
            simpa only [List.getElem_cons_succ, nadd_eq_a, show k + 1 + i' = k + (i' + 1) by omega] using hrec
      · rw [hbad] at hcur; simp at hcur

private theorem isRelPrime_of_irreducible_not_dvd_a {R : Type*} [CommRing R] [IsDomain R]
    {p f : R} (hp : Irreducible p) (hndiv : ¬ (p ∣ f)) : IsRelPrime p f := by
  intro d hdp hdf
  obtain ⟨c, hc⟩ := hdp
  rcases hp.isUnit_or_isUnit hc with hdu | hcu
  · exact hdu
  · exfalso
    obtain ⟨u, rfl⟩ := hcu
    have hpd : p ∣ d := ⟨(u⁻¹ : Rˣ), by rw [hc, mul_assoc, Units.mul_inv, mul_one]⟩
    exact hndiv (hpd.trans hdf)

private theorem shape4_pos_of_irreducible_a {k : Type*} [Field k] {f : MvPolynomial (Fin 4) k} (hf : Irreducible f) :
    0 < (shape4 f).b + (shape4 f).j + (shape4 f).t := by
  by_contra h0
  have hb0 : (shape4 f).b = 0 := by omega
  have htd0 : f.totalDegree = 0 := hb0
  have hfC : f = MvPolynomial.C (f.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
  have hc0 : f.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hfC; exact hf.ne_zero hfC
  have hu : IsUnit f := by rw [hfC]; exact (IsUnit.mk0 _ hc0).map MvPolynomial.C
  exact hf.not_isUnit hu

private theorem checkAlphaAllN24kFast_irred {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) {b_hi j_hi t_hi W_lo : ℕ}
    (hthi_pos : 1 ≤ t_hi) (hWlo_pos : 1 ≤ W_lo)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi)
    (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    {gOwnRow alpha_N : Array ℕ} (hgOwn : GOwnRowValid24k ctx.T ctx.w ctx.vP W_lo gOwnRow)
    (hsz_a : alpha_N.size = 14) (hsz_g : gOwnRow.size = 14)
    (hall : ∀ (i : ℕ) (hi : i < alpha_N.toList.length),
      0 < alpha_N.toList[i] ∧ gOwnRow.toList[i]'(by simp [hsz_g]; simp [hsz_a] at hi; omega) * 1000 ≤ alpha_N.toList[i] * capW8000 W_lo ∧
      ∀ e ∈ subcones27.toList.map (mkSubPre24k (mkBAGram (g0Box b_hi j_hi t_hi)) (g0Box b_hi j_hi t_hi)),
        checkAlphaSub24k SCALE_A
          (Nat.mul (Nat.mul (Nat.mul 2 W_lo) alpha_N.toList[i]) (Nat.mul alpha_N.toList[i] (1920 * capW8000 W_lo * CAP_UNIT)))
          (Nat.mul (Nat.mul alpha_N.toList[i] (1920 * capW8000 W_lo * CAP_UNIT)) SCALE_A)
          (Nat.mul (Nat.mul 2 W_lo) (Nat.mul SCALE_A SCALE_A))
          ((1920 * capW8000 W_lo * CAP_UNIT : ℕ) : ℤ) (W_lo : ℤ) (SCALE_A : ℤ)
          i alpha_N.toList[i] (Nat.mul alpha_N.toList[i] (1920 * capW8000 W_lo * CAP_UNIT)) e = true)
    {q : MvPolynomial (Fin 4) k} (hq : Irreducible q) (hndiv : ¬ (ctx.g0 ∣ q)) (hqt : (shape4 q).t ≤ 4320)
    (kIdx : ℕ) (hk : kIdx < 14) :
    SCALE_A * (∑ i ∈ ctx.T, ctx.vP i q * ctx.w i) ≤
      alpha_N[kIdx]! * slopeVal kIdx (shape4 q).b (shape4 q).j (shape4 q).t * ctx.M := by
  set MA_u := capW8000 W_lo
  set MA1920 := 1920 * MA_u * CAP_UNIT
  set g0B := g0Box b_hi j_hi t_hi
  set G := mkBAGram g0B
  set aN := alpha_N[kIdx]!
  set S := slopeVal kIdx (shape4 q).b (shape4 q).j (shape4 q).t
  set E := ∑ i ∈ ctx.T, ctx.vP i q * ctx.w i
  set W := linWeight 1 5 9 (shape4 q)
  have hMA_pos : 0 < MA_u := capW8000_pos (by omega)
  have hM_pos : 0 < ctx.M := by have : 0 < MA_u * CAP_UNIT := Nat.mul_pos hMA_pos (by decide); omega
  have hk' : kIdx < alpha_N.toList.length := by simpa [hsz_a] using hk
  obtain ⟨haN_pos', hown_le', hsub_ok⟩ := hall kIdx hk'
  have ha_eq : aN = alpha_N.toList[kIdx]'hk' := by
    dsimp [aN]; rw [getElem!_pos alpha_N kIdx (by omega : kIdx < alpha_N.size)]
  have hg_eq : gOwnRow[kIdx]! = gOwnRow.toList[kIdx]'(by simpa [hsz_g] using hk) := by
    rw [getElem!_pos gOwnRow kIdx (by omega : kIdx < gOwnRow.size)]; rfl
  have haN_pos : 0 < aN := by rw [ha_eq]; exact haN_pos'
  have hown_le : gOwnRow[kIdx]! * 1000 ≤ aN * MA_u := by rw [ha_eq, hg_eq]; exact hown_le'
  by_cases hWlt : W < W_lo
  · have hgo := hgOwn.2 q hq hWlt hqt kIdx hk
    have hmul : SCALE_A * E * MA_u ≤ aN * S * ctx.M * MA_u := by
      calc SCALE_A * E * MA_u
          = 1000 * (1000000 * E) * MA_u := by unfold SCALE_A; ring
        _ ≤ 1000 * (gOwnRow[kIdx]! * S * CAP_UNIT) * MA_u :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hgo)
        _ = (gOwnRow[kIdx]! * 1000) * S * (MA_u * CAP_UNIT) := by ring
        _ ≤ (aN * MA_u) * S * ctx.M :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hown_le) hM
        _ = aN * S * ctx.M * MA_u := by ring
    exact Nat.le_of_mul_le_mul_right hmul hMA_pos
  · have hWge : W_lo ≤ W := by omega
    by_cases hE0 : E = 0
    · rw [hE0, mul_zero]; exact Nat.zero_le _
    have hE_pos : 0 < E := Nat.pos_of_ne_zero hE0
    have hS_pos : 0 < S := by
      have hex : ∃ i ∈ ctx.T, 0 < ctx.vP i q * ctx.w i := by
        by_contra hno; push Not at hno
        exact hE0 (Finset.sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (hno i hi))
      obtain ⟨i0, hi0, hpos0⟩ := hex
      have hvpos : 0 < ctx.vP i0 q := Nat.pos_of_mul_pos_right hpos0
      have hqP : q ∈ ctx.P i0 := by
        by_contra hnm; have := ctx.vP_zero_of_not_mem i0 hi0 q hnm; omega
      have ⟨hj2, hb1⟩ := ctx.hnoncyl i0 hi0 q hqP hq.ne_zero
      dsimp only [S]; unfold slopeVal; split <;> omega
    obtain ⟨idx, x, y, z, hsc0, hsc1, h6b, h6j, h6t⟩ := cone_decomp_27
      (shape4 q).b (shape4 q).j (shape4 q).t
      (shape4_three_t_le_j q) (shape4_j_le_two_b_add_t q) (shape4_pos_of_irreducible_a hq)
    set sc := subcones27[idx.val]'(idx.isLt.trans_le (by decide))
    have hsc_mem : sc ∈ subcones27.toList := Array.getElem_mem_toList (idx.isLt.trans_le (by decide))
    have hmem := hsub_ok (mkSubPre24k G g0B sc) (List.mem_map_of_mem hsc_mem)
    rw [← ha_eq] at hmem
    have hbranch := checkAlphaSub24k_sound G g0B MA1920 W_lo kIdx aN sc hmem
    obtain ⟨⟨h0t, h1t, h2t⟩, hsc0v, hsc1v⟩ := subcones27_props_a idx
    set v0 := sc.2.1; set v1 := sc.2.2.1; set v2 := sc.2.2.2
    set c0b := max v0.1 v0.2.1; set c1b := max v1.1 v1.2.1; set c2b := max v2.1 v2.2.1
    have h6cb : 6 * (chShape (shape4 q)).b = x * c0b + y * c1b + z * c2b := by
      unfold chShape
      by_cases h0 : sc.1 = 0
      · have hjb := hsc0 h0; have ⟨hv0, hv1, hv2⟩ := hsc0v h0
        rw [max_eq_left hjb, show c0b = v0.1 from max_eq_left hv0,
            show c1b = v1.1 from max_eq_left hv1, show c2b = v2.1 from max_eq_left hv2]; exact h6b
      · have hbj := hsc1 h0; have ⟨hv0, hv1, hv2⟩ := hsc1v h0
        rw [max_eq_right hbj, show c0b = v0.2.1 from max_eq_right hv0,
            show c1b = v1.2.1 from max_eq_right hv1, show c2b = v2.2.1 from max_eq_right hv2]; exact h6j
    have h6S : 6 * S = x * slopeVal kIdx v0.1 v0.2.1 v0.2.2 +
        y * slopeVal kIdx v1.1 v1.2.1 v1.2.2 + z * slopeVal kIdx v2.1 v2.2.1 v2.2.2 := by
      calc 6 * S = slopeVal kIdx (6 * (shape4 q).b) (6 * (shape4 q).j) (6 * (shape4 q).t) :=
            (slopeVal_mul kIdx 6 _ _ _).symm
        _ = slopeVal kIdx (x * v0.1 + y * v1.1 + z * v2.1)
              (x * v0.2.1 + y * v1.2.1 + z * v2.2.1) (x * v0.2.2 + y * v1.2.2 + z * v2.2.2) := by
            rw [h6b, h6j, h6t]
        _ = _ := by rw [slopeVal_add, slopeVal_add, slopeVal_mul, slopeVal_mul, slopeVal_mul]
    have h6W : 6 * W = x * (v0.1 + 5 * v0.2.1 + 9 * v0.2.2) +
        y * (v1.1 + 5 * v1.2.1 + 9 * v1.2.2) + z * (v2.1 + 5 * v2.2.1 + 9 * v2.2.2) := by
      dsimp only [W]; unfold linWeight; linarith [h6b, h6j, h6t]
    have hg0_ch := g0Box_chamber (b_hi := b_hi) (j_hi := j_hi) (t_hi := t_hi) hthi_pos
    have hg0_in : InBox (shape4 ctx.g0) g0B := inBox_g0Box hbhi hjhi hthi
    have hq_ch : (chShape (shape4 q)).j ≤ (chShape (shape4 q)).b ∧
        3 * (chShape (shape4 q)).t ≤ (chShape (shape4 q)).j := chShape_chamber (shape4_three_t_le_j q)
    rcases hbranch with ⟨hL0', hL1', hL2'⟩ | hcop_all
    · have hlin_comb := evalBAGram_lin_comb_3_a G (g0b := g0B.b) (g0j := g0B.j) (g0t := g0B.t)
        hq_ch.1 hq_ch.2 (le_max_right _ _) h0t (le_max_right _ _) h1t (le_max_right _ _) h2t
        h6cb h6j h6t
      have hrel : IsRelPrime ctx.g0 q := isRelPrime_of_irreducible_not_dvd_a ctx.hg0_irred hndiv
      have hbent := ctx.bent_bound g0B ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hg0_in
        hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 ctx.g0 q ctx.hg0_irred.ne_zero hq.ne_zero hrel
      have hE_le : 1920 * E ≤ evalBAGram G g0B.b g0B.j g0B.t
          (chShape (shape4 q)).b (chShape (shape4 q)).j (chShape (shape4 q)).t := by
        rw [evalBAGram_eq_B_A hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 ⟨hg0_ch.1, by omega⟩ hq_ch]
        have hsum_le : E ≤ ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.vP i q * ctx.w i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h1 : 1 ≤ ctx.vP i ctx.g0 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
          calc ctx.vP i q * ctx.w i = 1 * ctx.vP i q * ctx.w i := by ring
            _ ≤ ctx.vP i ctx.g0 * ctx.vP i q * ctx.w i :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
        have hch_g0 : InBox (chShape (shape4 ctx.g0)) g0B :=
          ⟨max_le (hbhi.trans (le_max_left _ _)) (hjhi.trans ((le_max_left _ _).trans (le_max_right _ _))),
           hjhi.trans (le_max_left _ _), hthi⟩
        exact (Nat.mul_le_mul_left 1920 hsum_le).trans
          (hbent.trans (B_A_mono_left hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 hq_ch hch_g0))
      have htot : (6 * 1920) * (SCALE_A * E) ≤ (6 * 1920) * (aN * S * ctx.M) := by
        calc (6 * 1920) * (SCALE_A * E)
            = 6 * (1920 * E) * SCALE_A := by ring
          _ ≤ 6 * evalBAGram G g0B.b g0B.j g0B.t
                (chShape (shape4 q)).b (chShape (shape4 q)).j (chShape (shape4 q)).t * SCALE_A :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hE_le)
          _ = (x * evalBAGram G g0B.b g0B.j g0B.t c0b v0.2.1 v0.2.2 +
               y * evalBAGram G g0B.b g0B.j g0B.t c1b v1.2.1 v1.2.2 +
               z * evalBAGram G g0B.b g0B.j g0B.t c2b v2.2.1 v2.2.2) * SCALE_A := by rw [hlin_comb]
          _ = x * (evalBAGram G g0B.b g0B.j g0B.t c0b v0.2.1 v0.2.2 * SCALE_A) +
              y * (evalBAGram G g0B.b g0B.j g0B.t c1b v1.2.1 v1.2.2 * SCALE_A) +
              z * (evalBAGram G g0B.b g0B.j g0B.t c2b v2.2.1 v2.2.2 * SCALE_A) := by ring
          _ ≤ x * (aN * slopeVal kIdx v0.1 v0.2.1 v0.2.2 * MA1920) +
              y * (aN * slopeVal kIdx v1.1 v1.2.1 v1.2.2 * MA1920) +
              z * (aN * slopeVal kIdx v2.1 v2.2.1 v2.2.2 * MA1920) :=
              Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left x hL0') (Nat.mul_le_mul_left y hL1'))
                (Nat.mul_le_mul_left z hL2')
          _ = aN * (6 * S) * (1920 * (MA_u * CAP_UNIT)) := by dsimp [MA1920]; rw [h6S]; ring
          _ ≤ aN * (6 * S) * (1920 * ctx.M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 1920 hM)
          _ = (6 * 1920) * (aN * S * ctx.M) := by ring
      exact Nat.le_of_mul_le_mul_left htot (by decide)
    · have hcop := hcop_all (x : ℤ) (y : ℤ) (z : ℤ) (Nat.cast_nonneg x) (Nat.cast_nonneg y) (Nat.cast_nonneg z)
      set Qq := evalBAGram G (chShape (shape4 q)).b (chShape (shape4 q)).j (chShape (shape4 q)).t
        (chShape (shape4 q)).b (chShape (shape4 q)).j (chShape (shape4 q)).t
      have hquad_comb := evalBAGram_quad_comb_3_a G hq_ch.1 hq_ch.2
        (le_max_right _ _) h0t (le_max_right _ _) h1t (le_max_right _ _) h2t h6cb h6j h6t
      have hcop_nat : W_lo * SCALE_A * SCALE_A * Qq + MA1920 * aN * SCALE_A * S * W ≤
          MA1920 * W_lo * aN * aN * S * S := by
        have h6Sz : (6 : ℤ) * (S : ℤ) = (x : ℤ) * (slopeVal kIdx v0.1 v0.2.1 v0.2.2 : ℕ) +
            (y : ℤ) * (slopeVal kIdx v1.1 v1.2.1 v1.2.2 : ℕ) +
            (z : ℤ) * (slopeVal kIdx v2.1 v2.2.1 v2.2.2 : ℕ) := by exact_mod_cast h6S
        have h6Wz : (6 : ℤ) * (W : ℤ) = (x : ℤ) * (v0.1 + 5 * v0.2.1 + 9 * v0.2.2 : ℕ) +
            (y : ℤ) * (v1.1 + 5 * v1.2.1 + 9 * v1.2.2 : ℕ) +
            (z : ℤ) * (v2.1 + 5 * v2.2.1 + 9 * v2.2.2 : ℕ) := by exact_mod_cast h6W
        have h36Qz : (36 : ℤ) * (Qq : ℤ) =
            (x : ℤ) * x * (evalBAGram G c0b v0.2.1 v0.2.2 c0b v0.2.1 v0.2.2 : ℕ) +
            (y : ℤ) * y * (evalBAGram G c1b v1.2.1 v1.2.2 c1b v1.2.1 v1.2.2 : ℕ) +
            (z : ℤ) * z * (evalBAGram G c2b v2.2.1 v2.2.2 c2b v2.2.1 v2.2.2 : ℕ) +
            2 * x * y * (evalBAGram G c0b v0.2.1 v0.2.2 c1b v1.2.1 v1.2.2 : ℕ) +
            2 * x * z * (evalBAGram G c0b v0.2.1 v0.2.2 c2b v2.2.1 v2.2.2 : ℕ) +
            2 * y * z * (evalBAGram G c1b v1.2.1 v1.2.2 c2b v2.2.1 v2.2.2 : ℕ) := by exact_mod_cast hquad_comb
        have h72 : (0 : ℤ) ≤ (72 : ℤ) * ((MA1920 : ℤ) * W_lo * aN * aN * S * S -
            ((W_lo : ℤ) * SCALE_A * SCALE_A * Qq + MA1920 * aN * SCALE_A * S * W)) := by
          have hid : (72 : ℤ) * ((MA1920 : ℤ) * W_lo * aN * aN * S * S -
              ((W_lo : ℤ) * SCALE_A * SCALE_A * Qq + MA1920 * aN * SCALE_A * S * W)) =
              (MA1920 : ℤ) * (2 * W_lo * aN * aN * ((6 : ℤ) * S) * ((6 : ℤ) * S) -
                2 * aN * SCALE_A * ((6 : ℤ) * S) * ((6 : ℤ) * W)) -
              2 * W_lo * SCALE_A * SCALE_A * ((36 : ℤ) * Qq) := by ring
          rw [hid, h6Sz, h6Wz, h36Qz]
          dsimp only at hcop
          linarith
        have hz : (W_lo : ℤ) * SCALE_A * SCALE_A * Qq + MA1920 * aN * SCALE_A * S * W ≤
            MA1920 * W_lo * aN * aN * S * S := by linarith
        exact_mod_cast hz
      have hself : 1920 * (∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i) ≤ Qq := by
        by_cases ht0 : (shape4 q).t = 0
        · have hz : ∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hle1 := ctx.vP_row3_le_one i hi q hq ht0
            have : ctx.vP i q - 1 = 0 := by omega
            simp [this]
          rw [hz, mul_zero]; exact Nat.zero_le _
        · have ht_pos : 1 ≤ (shape4 q).t := by omega
          have ht_p : (shape4 q).t < K1.p := by
            have : 15000 < K1.p := by decide
            omega
          have hder_ne := (pderiv3_ne_zero_and_t ht_pos ht_p).1
          have hrel := isRelPrime_pderiv3 hq ht_pos ht_p
          have hbent := ctx.bent_bound g0B ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hg0_in
            hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 q (MvPolynomial.pderiv 3 q) hq.ne_zero hder_ne hrel
          have hsum_le : ∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i ≤
              ∑ i ∈ ctx.T, ctx.vP i q * ctx.vP i (MvPolynomial.pderiv 3 q) * ctx.w i :=
            Finset.sum_le_sum fun i hi =>
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ctx.vP_deriv3 i hi q hq.ne_zero hder_ne))
          have hdp := shape4_pderiv3_le q
          have hdp_in : InBox (chShape (shape4 (MvPolynomial.pderiv 3 q))) (chShape (shape4 q)) := by
            refine ⟨max_le ((hdp.1.trans (Nat.sub_le _ _)).trans (le_max_left _ _))
                ((hdp.2.1.trans (Nat.sub_le _ _)).trans (le_max_right _ _)),
              hdp.2.1.trans (Nat.sub_le _ _), hdp.2.2.trans (Nat.sub_le _ _)⟩
          have hBA_le : B_A g0B (chShape (shape4 q)) (chShape (shape4 (MvPolynomial.pderiv 3 q))) ≤ Qq := by
            rw [show Qq = B_A g0B (chShape (shape4 q)) (chShape (shape4 q)) from
              evalBAGram_eq_B_A hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 hq_ch hq_ch]
            exact B_A_mono_right hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 hq_ch hdp_in
          exact (Nat.mul_le_mul_left 1920 hsum_le).trans (hbent.trans hBA_le)
      have hcs_quad : 1920 * (E * E) ≤ ctx.M * Qq + 1920 * ctx.M * E := by
        have hcs := nat_weighted_cauchy_schwarz ctx.T (fun i => ctx.vP i q) ctx.w
        have hsq_eq : ∑ i ∈ ctx.T, ctx.vP i q ^ 2 * ctx.w i =
            (∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i) + E := by
          dsimp only [E]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hv0 : ctx.vP i q = 0
          · simp [hv0]
          · have hv1 : 1 ≤ ctx.vP i q := by omega
            zify [hv1]; ring
        have h1 : 1920 * (E * E) ≤ ctx.M * (1920 * (∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i) + 1920 * E) := by
          calc 1920 * (E * E) = 1920 * E ^ 2 := by ring
            _ ≤ 1920 * (ctx.M * ∑ i ∈ ctx.T, ctx.vP i q ^ 2 * ctx.w i) := Nat.mul_le_mul_left 1920 hcs
            _ = ctx.M * (1920 * (∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i) + 1920 * E) := by
                rw [hsq_eq]; ring
        calc 1920 * (E * E)
            ≤ ctx.M * (1920 * (∑ i ∈ ctx.T, ctx.vP i q * (ctx.vP i q - 1) * ctx.w i) + 1920 * E) := h1
          _ ≤ ctx.M * (Qq + 1920 * E) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hself _)
          _ = ctx.M * Qq + 1920 * ctx.M * E := by ring
      have hMA1920_pos : 0 < MA1920 := by
        dsimp only [MA1920]; exact Nat.mul_pos (Nat.mul_pos (by decide) hMA_pos) (by decide)
      have hMA1920_le : MA1920 ≤ 1920 * ctx.M := by
        calc MA1920 = 1920 * (MA_u * CAP_UNIT) := by dsimp [MA1920]; ring
          _ ≤ 1920 * ctx.M := Nat.mul_le_mul_left 1920 hM
      have hscale_le : SCALE_A ≤ aN * S := by
        have h1 : (MA1920 * W_lo * aN * S) * SCALE_A ≤ (MA1920 * W_lo * aN * S) * (aN * S) := by
          calc (MA1920 * W_lo * aN * S) * SCALE_A
              = MA1920 * aN * SCALE_A * S * W_lo := by ring
            _ ≤ MA1920 * aN * SCALE_A * S * W := Nat.mul_le_mul_left _ hWge
            _ ≤ W_lo * SCALE_A * SCALE_A * Qq + MA1920 * aN * SCALE_A * S * W := Nat.le_add_left _ _
            _ ≤ MA1920 * W_lo * aN * aN * S * S := hcop_nat
            _ = (MA1920 * W_lo * aN * S) * (aN * S) := by ring
        have hpos : 0 < MA1920 * W_lo * aN * S :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hMA1920_pos hWlo_pos) haN_pos) hS_pos
        exact Nat.le_of_mul_le_mul_left h1 hpos
      by_contra hlt; push Not at hlt
      have hME : ctx.M < E := by
        have h1 : SCALE_A * ctx.M < SCALE_A * E :=
          (Nat.mul_le_mul_right ctx.M hscale_le).trans_lt hlt
        exact Nat.lt_of_mul_lt_mul_left h1
      have hsub_le : 1920 * (E * (E - ctx.M)) ≤ ctx.M * Qq := by
        have : 1920 * (E * (E - ctx.M)) + 1920 * ctx.M * E = 1920 * (E * E) := by zify [hME.le]; ring
        omega
      have hQ_ub : W_lo * SCALE_A * SCALE_A * Qq ≤
          1920 * ctx.M * (W_lo * aN * aN * S * S - aN * SCALE_A * S * W_lo) := by
        have h1 : W_lo * SCALE_A * SCALE_A * Qq ≤ MA1920 * (W_lo * aN * aN * S * S - aN * SCALE_A * S * W) := by
          have hmul_sub : MA1920 * (W_lo * aN * aN * S * S - aN * SCALE_A * S * W) =
              MA1920 * W_lo * aN * aN * S * S - MA1920 * aN * SCALE_A * S * W := by
            rw [Nat.mul_sub]; congr 1 <;> ring
          rw [hmul_sub]; exact Nat.le_sub_of_add_le hcop_nat
        have h2 : W_lo * aN * aN * S * S - aN * SCALE_A * S * W ≤
            W_lo * aN * aN * S * S - aN * SCALE_A * S * W_lo :=
          Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hWge) _
        exact h1.trans (Nat.mul_le_mul hMA1920_le h2)
      have hchain : (1920 * W_lo) * ((SCALE_A * E) * (SCALE_A * E - SCALE_A * ctx.M)) ≤
          (1920 * W_lo) * ((aN * S * ctx.M) * (aN * S * ctx.M - SCALE_A * ctx.M)) := by
        have hl : (1920 * W_lo) * ((SCALE_A * E) * (SCALE_A * E - SCALE_A * ctx.M)) =
            W_lo * SCALE_A * SCALE_A * (1920 * (E * (E - ctx.M))) := by
          zify [hME.le, Nat.mul_le_mul_left SCALE_A hME.le]; ring
        have hr : (1920 * W_lo) * ((aN * S * ctx.M) * (aN * S * ctx.M - SCALE_A * ctx.M)) =
            ctx.M * (1920 * ctx.M * (W_lo * aN * aN * S * S - aN * SCALE_A * S * W_lo)) := by
          have hge1 : SCALE_A * ctx.M ≤ aN * S * ctx.M := Nat.mul_le_mul_right _ hscale_le
          have hge2 : aN * SCALE_A * S * W_lo ≤ W_lo * aN * aN * S * S := by
            calc aN * SCALE_A * S * W_lo = W_lo * aN * S * SCALE_A := by ring
              _ ≤ W_lo * aN * S * (aN * S) := Nat.mul_le_mul_left _ hscale_le
              _ = W_lo * aN * aN * S * S := by ring
          zify [hge1, hge2]; ring
        rw [hl, hr]
        exact (Nat.mul_le_mul_left _ hsub_le).trans (by
          calc W_lo * SCALE_A * SCALE_A * (ctx.M * Qq) = ctx.M * (W_lo * SCALE_A * SCALE_A * Qq) := by ring
            _ ≤ ctx.M * (1920 * ctx.M * (W_lo * aN * aN * S * S - aN * SCALE_A * S * W_lo)) :=
                Nat.mul_le_mul_left _ hQ_ub)
      have hstep := Nat.le_of_mul_le_mul_left hchain (Nat.mul_pos (by decide) hWlo_pos)
      have hsub_lt : aN * S * ctx.M - SCALE_A * ctx.M < SCALE_A * E - SCALE_A * ctx.M := by
        have hge1 : SCALE_A * ctx.M ≤ aN * S * ctx.M := Nat.mul_le_mul_right _ hscale_le
        omega
      have hstrict : (aN * S * ctx.M) * (aN * S * ctx.M - SCALE_A * ctx.M) <
          (SCALE_A * E) * (SCALE_A * E - SCALE_A * ctx.M) :=
        Nat.mul_lt_mul_of_lt_of_lt hlt hsub_lt
      omega

theorem checkAlphaAllN24kFast_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) {b_hi j_hi t_hi W_lo : ℕ}
    (hthi_pos : 1 ≤ t_hi) (hWlo_pos : 1 ≤ W_lo)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi)
    (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    {gOwnRow alpha_N : Array ℕ} (hgOwn : GOwnRowValid24k ctx.T ctx.w ctx.vP W_lo gOwnRow)
    (h : checkAlphaAllN24kFast W_lo (capW8000 W_lo) (g0Box b_hi j_hi t_hi) (mkBAGram (g0Box b_hi j_hi t_hi)) gOwnRow alpha_N = true) :
    alpha_N.size = 14 ∧ (∀ kIdx < 14, 0 < alpha_N[kIdx]!) ∧
    ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M := by
  unfold checkAlphaAllN24kFast at h
  have hsz_cond : ¬ (alpha_N.size != 14 || gOwnRow.size != 14) = true := by
    intro hb; rw [ite_eq_left hb] at h; simp at h
  rw [ite_eq_right hsz_cond] at h
  have hsz_a : alpha_N.size = 14 := by by_contra hne; exact hsz_cond (by simp [hne])
  have hsz_g : gOwnRow.size = 14 := by by_contra hne; exact hsz_cond (by simp [hne])
  have hMA_eq : Nat.mul (Nat.mul 1920 (capW8000 W_lo)) CAP_UNIT = 1920 * capW8000 W_lo * CAP_UNIT := by
    simp only [nmul_eq_a]
  rw [hMA_eq] at h
  have hall := checkAlphaGo24k_sound W_lo (capW8000 W_lo) (1920 * capW8000 W_lo * CAP_UNIT)
    (Nat.mul (Nat.mul 2 W_lo) (Nat.mul SCALE_A SCALE_A))
    ((1920 * capW8000 W_lo * CAP_UNIT : ℕ) : ℤ) (W_lo : ℤ) (SCALE_A : ℤ)
    (subcones27.toList.map (mkSubPre24k (mkBAGram (g0Box b_hi j_hi t_hi)) (g0Box b_hi j_hi t_hi)))
    0 alpha_N.toList gOwnRow.toList (by simp [hsz_a, hsz_g]) h
  have hall0 : ∀ (i : ℕ) (hi : i < alpha_N.toList.length),
      0 < alpha_N.toList[i] ∧ gOwnRow.toList[i]'(by simp [hsz_g]; simp [hsz_a] at hi; omega) * 1000 ≤ alpha_N.toList[i] * capW8000 W_lo ∧
      ∀ e ∈ subcones27.toList.map (mkSubPre24k (mkBAGram (g0Box b_hi j_hi t_hi)) (g0Box b_hi j_hi t_hi)),
        checkAlphaSub24k SCALE_A
          (Nat.mul (Nat.mul (Nat.mul 2 W_lo) alpha_N.toList[i]) (Nat.mul alpha_N.toList[i] (1920 * capW8000 W_lo * CAP_UNIT)))
          (Nat.mul (Nat.mul alpha_N.toList[i] (1920 * capW8000 W_lo * CAP_UNIT)) SCALE_A)
          (Nat.mul (Nat.mul 2 W_lo) (Nat.mul SCALE_A SCALE_A))
          ((1920 * capW8000 W_lo * CAP_UNIT : ℕ) : ℤ) (W_lo : ℤ) (SCALE_A : ℤ)
          i alpha_N.toList[i] (Nat.mul alpha_N.toList[i] (1920 * capW8000 W_lo * CAP_UNIT)) e = true :=
    fun i hi => by simpa only [Nat.zero_add] using hall i hi
  refine ⟨hsz_a, fun kIdx hk => ?_, fun f hf0 hndiv hft => ?_⟩
  · have hk' : kIdx < alpha_N.toList.length := by simpa [hsz_a] using hk
    rw [getElem!_pos alpha_N kIdx (by omega : kIdx < alpha_N.size)]
    exact (hall0 kIdx hk').1
  · induction f using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact (hf0 rfl).elim
    | h₂ u hu =>
      intro kIdx _
      have hz : ∑ i ∈ ctx.T, ctx.vP i u * ctx.w i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hnm : u ∉ ctx.P i := fun hmem => (ctx.hP i hi).ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)
        simp [ctx.vP_zero_of_not_mem i hi u hnm]
      rw [hz, mul_zero]; exact Nat.zero_le _
    | h₃ a p ha0 hp ih =>
      intro kIdx hk
      have hp_irred : Irreducible p := hp.irreducible
      have hndiv_a : ¬ (ctx.g0 ∣ a) := fun h => hndiv (dvd_mul_of_dvd_right h p)
      have hndiv_p : ¬ (ctx.g0 ∣ p) := fun h => hndiv (dvd_mul_of_dvd_left h a)
      have hsm := shape4_mul_eq hp_irred.ne_zero ha0
      have hat : (shape4 a).t ≤ 4320 := by have := hsm.2.2; omega
      have hpt : (shape4 p).t ≤ 4320 := by have := hsm.2.2; omega
      have h1 := ih ha0 hndiv_a hat kIdx hk
      have h2 := checkAlphaAllN24kFast_irred ctx hthi_pos hWlo_pos hbhi hjhi hthi hM hgOwn hsz_a hsz_g hall0 hp_irred hndiv_p hpt kIdx hk
      have hsum : ∑ i ∈ ctx.T, ctx.vP i (p * a) * ctx.w i =
          (∑ i ∈ ctx.T, ctx.vP i p * ctx.w i) + ∑ i ∈ ctx.T, ctx.vP i a * ctx.w i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [ctx.vP_mul i hi p a hp_irred.ne_zero ha0, add_mul]
      have hslope : slopeVal kIdx (shape4 (p * a)).b (shape4 (p * a)).j (shape4 (p * a)).t =
          slopeVal kIdx (shape4 p).b (shape4 p).j (shape4 p).t +
          slopeVal kIdx (shape4 a).b (shape4 a).j (shape4 a).t := by
        rw [hsm.1, hsm.2.1, hsm.2.2]; exact slopeVal_add kIdx _ _ _ _ _ _
      rw [hsum, hslope, mul_add, mul_add, add_mul]
      exact Nat.add_le_add h2 h1

end Koala6978.Jet4.Subcase2bSound24k_Alpha
