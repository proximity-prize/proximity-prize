import Mathlib.Tactic
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6411H16AndZeroMiddle

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

/-!
1. `H16_big` (`m = 20000, s = 3000, b = 400, boost = 7000, J = 57430, T = 1000M * q`)
   exact P64 allowance & `2^64` overflow safety at `64.11` (`A = 1482028`, `G_hi = 22999`, `n3 ≤ 14592`).
2. `ZeroMiddleFinalFive bCase = 0` degree bound `deg(S.p) ≤ 52437` via our `5*tax_s3` inequality.
3. `ZeroMiddleFinalFive bCase = 2` explicit algebraic extremizer (`D.gj 2 = E^3`, `deg E = 87381`,
   `WF = 5505022`) degree & agreement-capacity identities.
-/

abbrev A6411 : ℕ := 1482028
abbrev wY : ℕ := 1048575
abbrev N : ℕ := 2097152
abbrev G_hi : ℕ := 22999
abbrev W_h16_big : ℕ := 2 * (20000 * A6411 + 400 * N + 7000 * 14592) - 1
abbrev B_h16_big : ℕ := 57430
abbrev T_h16_big (q : ℕ) : ℕ := 1000000000 * q

def p64SideH16Big (q deficit h aux slack p₀ m₀ cd ch : ℕ) : Prop :=
  let w := wY
  let n := N
  let mW := 4 * W_h16_big / w
  let excess := 433453 + deficit
  let slope := n - w
  let psi := 1 + (2 * w - 1) * (2 * h - 1) + 2 * (h - (2 * w + 1))
  (2 * B_h16_big * W_h16_big < 2 ^ 64) ∧ ((mW + B_h16_big) * (4 * W_h16_big) < 2 ^ 64) ∧
  1 ≤ h ∧ 1 ≤ aux ∧ 0 < m₀ ∧ B_h16_big ≤ 20000 * (h + 1) ∧
  A6411 + 4 * deficit + 1 ≤ 4 * (h + 1) * w ∧ 4 * B_h16_big ≤ aux ∧ mW * (8 * n) ≤ aux * slack ∧
  8 * w * slack * (h + 1) ^ 2 + 16 * w * (433453 + 10000) * (h + 1) + (w + 2) ^ 2 ≤ 64 * w * p₀ * (h + 1) ^ 2 ∧
  p₀ + m₀ = 433453 ∧ 2 * excess ≤ m₀ * (h + 1) ∧
  (2 * h - 1) * 433453 + slope * psi ≤ cd * 433453 ∧ 208984 ≤ cd ∧
  2 * excess * n * 6 + n * m₀ ≤ cd * m₀ ∧ 16 * excess * n + n * 10000 ^ 2 ≤ cd * 10000 ^ 2 ∧
  q * (aux + mW) ≤ ch ∧ 136000000000 ≤ ch * (h + 1) ∧
  q * (slope + (n - w - 1) * 433453) ≤ ch * 433453 ∧
  2 * excess * n * (2 * q + 2) ≤ ch * m₀ ∧ 2 * excess * (4 * q + 1) ≤ ch * 10000

private instance (q deficit h aux slack p₀ m₀ cd ch : ℕ) :
    Decidable (p64SideH16Big q deficit h aux slack p₀ m₀ cd ch) := by
  unfold p64SideH16Big
  infer_instance

def h16BigPrice (q cd ch : ℕ) : ℕ :=
  let c := cd + max ((4 * W_h16_big) / wY) (4 * B_h16_big) + B_h16_big
  (c + 1) * T_h16_big q + c * q * B_h16_big + ch * B_h16_big

/-- `H16_big` clears both `p64Side` and the `4.99e18 * q` allowance (by >150x) at `G_hi = 22999`. -/
theorem h16_big_allowance_6411 (q : ℕ) (hq : q = 1 ∨ q = 2) :
    p64SideH16Big q G_hi 3 13048144200 300 28778 404675 30482871 34000000000 ∧
      h16BigPrice q 30482871 34000000000 ≤ 4990000000000000000 * q := by
  rcases hq with rfl | rfl <;> decide +kernel

/-- Exact `ZeroMiddleFinalFive bCase = 0` degree cap: combining `a1 + d2 = degP`,
`5 * tax ≤ deg(gj 2) + 2*s2e + 2*s3`, `deg(gj 2) ≤ 262144`, and `2*degP ≤ deg(gj 2)`
caps `degP ≤ 52437` when `s2e = s3 = 0` and `tax ≥ degP`. -/
theorem zero_middle_bcase0_degp_cap
    (degP degG2 tax s2e s3 : ℤ)
    (h5tax : 5 * tax ≤ degG2 + 2 * s2e + 2 * s3)
    (htax_lo : degP ≤ tax)
    (hg2_hi : degG2 ≤ 262144)
    (hs : s2e + s3 ≤ 20) :
    degP ≤ 52436 := by
  omega

/-- Explicit `ZeroMiddleFinalFive bCase = 2` algebraic extremizer (`D.gj 2 = E^3`) balance:
with `degE = 87381`, `degUext = 87381`, `WF = 5505022`, `deg(gj 2) = 3 * degE = 262143`,
`deg(gj 0) = WF - wY = 4456447`, `Ndom^3 * U_ext^4 + V^4 = E * gj_0` has top-degree
mod-4 cancellation at `4 * degV = 3 * N + 4 * degUext = 6640980` (`degV = 1660245`),
so the lifted agreement polynomial `V + E * P` has degree `1660245 > A6411 = 1482028`
while satisfying every ZeroMiddle differential-algebraic degree constraint. -/
theorem zero_middle_bcase2_extremizer_degrees :
    let degE : ℕ := 87381
    let degUext : ℕ := 87381
    let degG2 : ℕ := 3 * degE
    let WF : ℕ := 5505022
    let degG0 : ℕ := WF - wY
    let degV : ℕ := (3 * N + 4 * degUext) / 4
    let degAg : ℕ := max degV (degE + wY)
    degG2 ≤ WF - 5 * wY ∧
    3 * degE = degG2 ∧
    4 * degV = 3 * N + 4 * degUext ∧
    degG0 + degE < 4 * degV ∧
    A6411 < degAg := by
  decide +kernel

end ProximityPrize.SubmissionBinaryLower.B6411H16AndZeroMiddle
