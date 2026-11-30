import ProximityPrize.SubmissionBinaryLower.Binary6402Table4KPart6
import ProximityPrize.SubmissionBinaryLower.Binary6402Table4Common
import ProximityPrize.SubmissionBinaryLower.Binary6402Table4NonK
set_option Elab.async false

-- merged module Binary6402Table4KPart7
section Merged_Binary6402Table4KPart7

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6402T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4K

open B6401Params hiding A
open B6402HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6402IntFarkas B6402T4Rows B6401Char2ODE B6402Table4Common B6402Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

/- **Theorem (`T4BBranch`, `K ≠ 0`):** For any `S : KerD45Syzygy D` with `S.P0 = 0` and
`S.M21 ≠ 0`, `D` satisfies all rows of `buildT4BRows br` for an exact `br : T4BBranch`
(`br.q1Case < 3 ∧ br.odeCase < 7`)! -/
theorem odeCase36_6402 (a z b c : Prop) [Decidable a] [Decidable z] [Decidable b] [Decidable c]
    (h : let code : ℕ := if a then (if z then 0 else if b then (if c then 1 else 2) else 3)
                          else (if z then 4 else if b then 5 else 6)
         code=3 ∨ code=6) : ¬ z ∧ ¬ b := by
  by_cases ha : a <;> by_cases hz : z <;> by_cases hb : b <;> by_cases hc : c <;> simp_all

attribute [local irreducible] KerD45KData.mbadCnt KerD45KData.mLCnt KerD45KData.din2Cnt KerD45KData.din3Cnt KerD45KData.dinCnt KerD45KData.dmL2Cnt KerD45KData.dmL3Cnt KerD45KData.dmLCnt KerD45KData.d2k1UCnt KerD45KData.d2k0Cnt KerD45KData.mu1Cnt KerD45KData.ntUNorm KerD45KData.ntUMbad KerD45KData.ntUML

open scoped Classical
noncomputable def geometryVec {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : Fin 48 → ℕ :=
  let eK_cnt : ℕ := K.K1.natDegree - ((D.n2 - S.n2U) + (2 * D.n3 - S.n3U) + D.nt)
  let m_tot : ℕ := D.n0 + (D.n1 - S.n1U) + (D.n2 - S.n2U) + (D.n3 - S.n3U)
  let mu_tot : ℕ := K.M0s.natDegree - (S.n2U + S.n3U + K.mbadCnt - K.mLCnt)
  let e1_tot : ℕ := K.g2rem.natDegree
  let N1_deg : ℕ := S.n1U + K.dmLCnt
  let H_rem_deg : ℕ := K.Hrem.natDegree
  let M0_eff_deg : ℕ := D.n0 + D.n1 + (D.n2 - S.n2U) + (D.n3 - S.n3U) + K.mbadCnt
  let g4_rem : ℕ := (D.gj 2).natDegree - (K.d2k0Cnt + K.d2k1UCnt + (2 * D.n3 - S.n3U) + 2 * D.nt)
  let v : Fin 48 → ℕ := fun j =>
    match j.val with
    | 0 => D.n0 | 1 => D.n1 | 2 => D.n2 | 3 => D.n3 | 4 => D.nt
    | 5 => D.a0 | 6 => D.a1 | 7 => D.a2 | 8 => D.a3
    | 9 => 2 * S.p.natDegree | 10 => K.K1.natDegree | 11 => (D.gj 2).natDegree | 12 => (D.gj 1).natDegree
    | 13 => K.M0s.natDegree | 14 => S.R.natDegree | 15 => S.UP.natDegree | 16 => K.Lam1.natDegree
    | 17 => S.D1.natDegree | 18 => S.n1U | 19 => S.n2U | 20 => S.n3U | 21 => S.ntU
    | 22 => S.a1U | 23 => S.a2U | 24 => S.a3U | 25 => eK_cnt
    | 26 => K.mbadCnt | 27 => K.mLCnt | 28 => m_tot | 29 => mu_tot
    | 30 => e1_tot | 31 => K.dinCnt | 32 => K.d2k1UCnt | 33 => K.d2k0Cnt
    | 34 => K.dmLCnt | 35 => N1_deg | 36 => H_rem_deg | 37 => M0_eff_deg
    | 38 => g4_rem | 39 => K.mu1Cnt | 40 => K.muExK3
    | 41 => K.ntUNorm | 42 => K.ntUMbad | 43 => K.ntUML
    | 44 => K.din2Cnt | 45 => K.din3Cnt | 46 => K.dmL2Cnt | _ => K.dmL3Cnt
  v
noncomputable def geometryBranch {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) (c0 c1 : Fld) : T4BBranch :=
  let rGt : Bool := decide (2 * S.p.natDegree + wY < S.R.natDegree)
  let vCancel : Bool := decide (S.M20 = 0 ∨ S.M20.natDegree < (K.Lam1 * K.M0s).natDegree)
  let q1Case : ℕ :=
    if S.H1.natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1 then 0
    else if S.H1.natDegree ≤ 4 * S.p.natDegree + 2 * S.R.natDegree + (D.gj 1).natDegree then 1
    else 2
  let odeHolds : Prop := zRaw c0 c1 K.Hrem K.Qpoly = 0
  let isW2a1 : Prop :=
    3 * (N : ℤ) + 2 * ((D.gj 2).natDegree : ℤ) - 2 * (K.M0s.natDegree : ℤ) - 2 * (K.Lam1.natDegree : ℤ) -
      10 * (S.p.natDegree : ℤ) + 4 * (S.D1.natDegree : ℤ) ≤
      4 * ((D.n0 : ℤ) + (D.n1 : ℤ) - (S.n1U : ℤ)) + 4 * (K.mbadCnt : ℤ) -
      4 * ((D.n2 : ℤ) - (S.n2U : ℤ) + (D.n3 : ℤ) - (S.n3U : ℤ)) - 4 * (S.n3U : ℤ) -
      4 * ((K.mLCnt : ℤ) - (K.dmLCnt : ℤ)) +
      4 * ((K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) - (K.mu1Cnt : ℤ)) +
      4 * (K.Lam1.natDegree : ℤ) + 4 * (K.dinCnt : ℤ) +
      4 * ((S.D1.natDegree : ℤ) - (K.dinCnt : ℤ) - (K.dmLCnt : ℤ)) -
      2 * (2 * (S.ntU : ℤ)) - 2 * (2 * ((D.nt : ℤ) - (S.ntU : ℤ)))
  let odeCase : ℕ :=
    if odeHolds then
      if K.HK.derivative = 0 then 0
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then
        if isW2a1 then 1 else 2
      else 3
    else
      if K.HK.derivative = 0 then 4
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then 5
      else 6
  let br : T4BBranch := ⟨rGt, vCancel, q1Case, odeCase⟩
  br
theorem geometryBranch_bounds {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) (c0 c1 : Fld) :
    (geometryBranch S K c0 c1).q1Case<3 ∧ (geometryBranch S K c0 c1).odeCase<7 := by
  let rGt : Bool := decide (2 * S.p.natDegree + wY < S.R.natDegree)
  let vCancel : Bool := decide (S.M20 = 0 ∨ S.M20.natDegree < (K.Lam1 * K.M0s).natDegree)
  let q1Case : ℕ :=
    if S.H1.natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1 then 0
    else if S.H1.natDegree ≤ 4 * S.p.natDegree + 2 * S.R.natDegree + (D.gj 1).natDegree then 1
    else 2
  have hq1_lt : q1Case < 3 := by dsimp [q1Case]; split_ifs <;> decide
  let odeHolds : Prop := zRaw c0 c1 K.Hrem K.Qpoly = 0
  let isW2a1 : Prop :=
    3 * (N : ℤ) + 2 * ((D.gj 2).natDegree : ℤ) - 2 * (K.M0s.natDegree : ℤ) - 2 * (K.Lam1.natDegree : ℤ) -
      10 * (S.p.natDegree : ℤ) + 4 * (S.D1.natDegree : ℤ) ≤
      4 * ((D.n0 : ℤ) + (D.n1 : ℤ) - (S.n1U : ℤ)) + 4 * (K.mbadCnt : ℤ) -
      4 * ((D.n2 : ℤ) - (S.n2U : ℤ) + (D.n3 : ℤ) - (S.n3U : ℤ)) - 4 * (S.n3U : ℤ) -
      4 * ((K.mLCnt : ℤ) - (K.dmLCnt : ℤ)) +
      4 * ((K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) - (K.mu1Cnt : ℤ)) +
      4 * (K.Lam1.natDegree : ℤ) + 4 * (K.dinCnt : ℤ) +
      4 * ((S.D1.natDegree : ℤ) - (K.dinCnt : ℤ) - (K.dmLCnt : ℤ)) -
      2 * (2 * (S.ntU : ℤ)) - 2 * (2 * ((D.nt : ℤ) - (S.ntU : ℤ)))
  let odeCase : ℕ :=
    if odeHolds then
      if K.HK.derivative = 0 then 0
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then
        if isW2a1 then 1 else 2
      else 3
    else
      if K.HK.derivative = 0 then 4
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then 5
      else 6
  have hode_lt : odeCase < 7 := by dsimp [odeCase]; split_ifs <;> decide
  let br : T4BBranch := ⟨rGt, vCancel, q1Case, odeCase⟩
  exact ⟨hq1_lt,hode_lt⟩
def conditions_heq_nat (v : Fin 48 → ℕ) (br : T4BBranch) (WF : ℕ) : Prop :=
  (v ⟨44, by decide⟩ : ℤ) + (v ⟨45, by decide⟩ : ℤ) = (v ⟨31, by decide⟩ : ℤ) ∧
      (v ⟨46, by decide⟩ : ℤ) + (v ⟨47, by decide⟩ : ℤ) = (v ⟨34, by decide⟩ : ℤ) ∧
      (v ⟨2, by decide⟩ : ℤ) - (v ⟨19, by decide⟩ : ℤ) + 2 * (v ⟨3, by decide⟩ : ℤ) - (v ⟨20, by decide⟩ : ℤ) + (v ⟨4, by decide⟩ : ℤ) + (v ⟨25, by decide⟩ : ℤ) = (v ⟨10, by decide⟩ : ℤ) ∧
      (v ⟨18, by decide⟩ : ℤ) + (v ⟨34, by decide⟩ : ℤ) = (v ⟨35, by decide⟩ : ℤ) ∧
      (v ⟨0, by decide⟩ : ℤ) + (v ⟨1, by decide⟩ : ℤ) - (v ⟨18, by decide⟩ : ℤ) + (v ⟨2, by decide⟩ : ℤ) - (v ⟨19, by decide⟩ : ℤ) + (v ⟨3, by decide⟩ : ℤ) - (v ⟨20, by decide⟩ : ℤ) = (v ⟨28, by decide⟩ : ℤ) ∧
      (v ⟨0, by decide⟩ : ℤ) + (v ⟨1, by decide⟩ : ℤ) + (v ⟨2, by decide⟩ : ℤ) - (v ⟨19, by decide⟩ : ℤ) + (v ⟨3, by decide⟩ : ℤ) - (v ⟨20, by decide⟩ : ℤ) + (v ⟨26, by decide⟩ : ℤ) = (v ⟨37, by decide⟩ : ℤ) ∧
      (v ⟨19, by decide⟩ : ℤ) + (v ⟨20, by decide⟩ : ℤ) + (v ⟨26, by decide⟩ : ℤ) - (v ⟨27, by decide⟩ : ℤ) + (v ⟨29, by decide⟩ : ℤ) = (v ⟨13, by decide⟩ : ℤ) ∧
      2 * (v ⟨10, by decide⟩ : ℤ) + (v ⟨19, by decide⟩ : ℤ) + (v ⟨20, by decide⟩ : ℤ) - (v ⟨26, by decide⟩ : ℤ) + (v ⟨30, by decide⟩ : ℤ) = (v ⟨12, by decide⟩ : ℤ) ∧
      (v ⟨12, by decide⟩ : ℤ) - 2 * (v ⟨10, by decide⟩ : ℤ) + 2 * (v ⟨13, by decide⟩ : ℤ) - 3 * (v ⟨19, by decide⟩ : ℤ) - 3 * (v ⟨20, by decide⟩ : ℤ) + 3 * (v ⟨34, by decide⟩ : ℤ) - (v ⟨35, by decide⟩ : ℤ) - (v ⟨36, by decide⟩ : ℤ) = 0 ∧
      (v ⟨33, by decide⟩ : ℤ) + (v ⟨32, by decide⟩ : ℤ) + 2 * (v ⟨3, by decide⟩ : ℤ) - (v ⟨20, by decide⟩ : ℤ) + 2 * (v ⟨4, by decide⟩ : ℤ) + (v ⟨38, by decide⟩ : ℤ) = (v ⟨11, by decide⟩ : ℤ) ∧
      (v ⟨41, by decide⟩ : ℤ) + (v ⟨42, by decide⟩ : ℤ) + (v ⟨43, by decide⟩ : ℤ) = (v ⟨21, by decide⟩ : ℤ)
theorem geometry_heq_nat {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (c0 c1 : Fld) (L : Fld[X]) (hc0 : c0≠0)
    (hNdom_eq : Ndom=C c0*X+C c1*X^2+L^4) (hNdom_deg : Ndom.natDegree=N)
    (hL4 : 4*L.natDegree=N) (hd1 : Ndom.derivative=C c0) :
  conditions_heq_nat (geometryVec S K) (geometryBranch S K c0 c1) D.W_F := by
  classical
  let eK_cnt : ℕ := K.K1.natDegree - ((D.n2 - S.n2U) + (2 * D.n3 - S.n3U) + D.nt)
  let m_tot : ℕ := D.n0 + (D.n1 - S.n1U) + (D.n2 - S.n2U) + (D.n3 - S.n3U)
  let mu_tot : ℕ := K.M0s.natDegree - (S.n2U + S.n3U + K.mbadCnt - K.mLCnt)
  let e1_tot : ℕ := K.g2rem.natDegree
  let N1_deg : ℕ := S.n1U + K.dmLCnt
  let H_rem_deg : ℕ := K.Hrem.natDegree
  let M0_eff_deg : ℕ := D.n0 + D.n1 + (D.n2 - S.n2U) + (D.n3 - S.n3U) + K.mbadCnt
  let g4_rem : ℕ := (D.gj 2).natDegree - (K.d2k0Cnt + K.d2k1UCnt + (2 * D.n3 - S.n3U) + 2 * D.nt)
  let v : Fin 48 → ℕ := fun j =>
    match j.val with
    | 0 => D.n0 | 1 => D.n1 | 2 => D.n2 | 3 => D.n3 | 4 => D.nt
    | 5 => D.a0 | 6 => D.a1 | 7 => D.a2 | 8 => D.a3
    | 9 => 2 * S.p.natDegree | 10 => K.K1.natDegree | 11 => (D.gj 2).natDegree | 12 => (D.gj 1).natDegree
    | 13 => K.M0s.natDegree | 14 => S.R.natDegree | 15 => S.UP.natDegree | 16 => K.Lam1.natDegree
    | 17 => S.D1.natDegree | 18 => S.n1U | 19 => S.n2U | 20 => S.n3U | 21 => S.ntU
    | 22 => S.a1U | 23 => S.a2U | 24 => S.a3U | 25 => eK_cnt
    | 26 => K.mbadCnt | 27 => K.mLCnt | 28 => m_tot | 29 => mu_tot
    | 30 => e1_tot | 31 => K.dinCnt | 32 => K.d2k1UCnt | 33 => K.d2k0Cnt
    | 34 => K.dmLCnt | 35 => N1_deg | 36 => H_rem_deg | 37 => M0_eff_deg
    | 38 => g4_rem | 39 => K.mu1Cnt | 40 => K.muExK3
    | 41 => K.ntUNorm | 42 => K.ntUMbad | 43 => K.ntUML
    | 44 => K.din2Cnt | 45 => K.din3Cnt | 46 => K.dmL2Cnt | _ => K.dmL3Cnt
  let x : Fin 49 → ℚ := t4bVec v D.W_F
  let rGt : Bool := decide (2 * S.p.natDegree + wY < S.R.natDegree)
  let vCancel : Bool := decide (S.M20 = 0 ∨ S.M20.natDegree < (K.Lam1 * K.M0s).natDegree)
  let q1Case : ℕ :=
    if S.H1.natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1 then 0
    else if S.H1.natDegree ≤ 4 * S.p.natDegree + 2 * S.R.natDegree + (D.gj 1).natDegree then 1
    else 2
  let odeHolds : Prop := zRaw c0 c1 K.Hrem K.Qpoly = 0
  let isW2a1 : Prop :=
    3 * (N : ℤ) + 2 * ((D.gj 2).natDegree : ℤ) - 2 * (K.M0s.natDegree : ℤ) - 2 * (K.Lam1.natDegree : ℤ) -
      10 * (S.p.natDegree : ℤ) + 4 * (S.D1.natDegree : ℤ) ≤
      4 * ((D.n0 : ℤ) + (D.n1 : ℤ) - (S.n1U : ℤ)) + 4 * (K.mbadCnt : ℤ) -
      4 * ((D.n2 : ℤ) - (S.n2U : ℤ) + (D.n3 : ℤ) - (S.n3U : ℤ)) - 4 * (S.n3U : ℤ) -
      4 * ((K.mLCnt : ℤ) - (K.dmLCnt : ℤ)) +
      4 * ((K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) - (K.mu1Cnt : ℤ)) +
      4 * (K.Lam1.natDegree : ℤ) + 4 * (K.dinCnt : ℤ) +
      4 * ((S.D1.natDegree : ℤ) - (K.dinCnt : ℤ) - (K.dmLCnt : ℤ)) -
      2 * (2 * (S.ntU : ℤ)) - 2 * (2 * ((D.nt : ℤ) - (S.ntU : ℤ)))
  let odeCase : ℕ :=
    if odeHolds then
      if K.HK.derivative = 0 then 0
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then
        if isW2a1 then 1 else 2
      else 3
    else
      if K.HK.derivative = 0 then 4
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then 5
      else 6
  let br : T4BBranch := ⟨rGt, vCancel, q1Case, odeCase⟩
  change conditions_heq_nat v br D.W_F
  unfold conditions_heq_nat
  have hU := S.U_counts_ineqs
  have hK1b := K.K1_base_le
  have hM0sb := K.M0s_base_le
  have hg2tb := K.g2t_extra_le
  have hmb_mL : K.mbadCnt + K.mLCnt ≤ S.n2U + S.n3U := by
    have hZ : (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) ≤ (S.n2U : ℤ) + (S.n3U : ℤ) := by
      have h1 : (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) = ∑ i : Idx, ((if K.isMbad i then (1 : ℤ) else 0) + (if K.isML i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← K.mbadCnt_Z, ← K.mLCnt_Z]
      have h2 : (S.n2U : ℤ) + (S.n3U : ℤ) = ∑ i : Idx, ((if D.k i = 2 ∧ S.isU0 i then (1 : ℤ) else 0) + (if 3 ≤ D.k i ∧ S.isU0 i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← KerD45KData.n2U_Z, ← KerD45KData.n3U_Z]
      rw [h1, h2]; apply Finset.sum_le_sum; intro i _
      by_cases hU : S.isU0 i <;> by_cases hg : K.g2t.eval (BinaryIRSProfile.domain i) = 0 <;>
        by_cases hm : K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0 <;>
        simp only [KerD45KData.isMbad, KerD45KData.isML, hU, hg, hm, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, ↓reduceIte] <;>
        (try split_ifs) <;> omega
    omega
  have hdmL_le_mL : K.dmLCnt ≤ K.mLCnt := by
    have hZ : (K.dmLCnt : ℤ) ≤ (K.mLCnt : ℤ) := by
      have h1 : (K.dmLCnt : ℤ) = ∑ i : Idx, ((if D.k i = 2 ∧ K.isML i ∧ K.isD1 i then (1 : ℤ) else 0) +
          (if 3 ≤ D.k i ∧ K.isML i ∧ K.isD1 i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← K.dmL2Cnt_Z, ← K.dmL3Cnt_Z]; unfold KerD45KData.dmLCnt; push_cast; rfl
      have h2 : (K.mLCnt : ℤ) = ∑ i : Idx, (if K.isML i then (1 : ℤ) else 0) := K.mLCnt_Z
      rw [h1, h2]; apply Finset.sum_le_sum; intro i _
      by_cases hU : S.isU0 i <;> by_cases hD1 : K.isD1 i <;>
        by_cases hg : K.g2t.eval (BinaryIRSProfile.domain i) = 0 <;>
        by_cases hm : K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0 <;>
        simp only [KerD45KData.isML, hU, hD1, hg, hm, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, ↓reduceIte] <;>
        (try split_ifs) <;> omega
    omega
  have hHrem_eq_sum :
      (D.gj 1).natDegree - 2 * K.K1.natDegree + 2 * K.M0s.natDegree =
        3 * (S.n2U + S.n3U - K.dmLCnt) + N1_deg + H_rem_deg := by
    have hg1 := K.natDegree_g1_eq
    have hHr := K.natDegree_Hrem
    have hmul := congrArg Polynomial.natDegree K.Hraw_eq_N1_Shit3_Hrem
    rw [natDegree_mul (mt (comp_X_sq_eq_zero_iff K.M0s).mp K.hM0s_ne) K.hg2t_ne, natDegree_comp_X_sq,
      natDegree_mul (mul_ne_zero K.N1_ne (pow_ne_zero 3 K.Shit3_ne)) K.Hrem_ne,
      natDegree_mul K.N1_ne (pow_ne_zero 3 K.Shit3_ne), natDegree_pow] at hmul
    unfold KerD45KData.N1 KerD45KData.Shit3 at hmul
    rw [KerD45KData.linProd_natDegree, KerD45KData.linProd_natDegree, K.card_I_N1, K.card_I_hit3] at hmul
    dsimp [N1_deg, H_rem_deg]; omega
  have hg1_eq := K.natDegree_g1_eq
  have hgr_eq := K.natDegree_g2rem
  have hg2b := K.g2_din2_full_bound
  have h2n3_le : S.n3U ≤ 2 * D.n3 := by linarith only [hU.2.2.1]
  have hmL_le_s : K.mLCnt ≤ S.n2U + S.n3U + K.mbadCnt := by linarith only [hmb_mL]
  have hmb_le_s : K.mbadCnt ≤ S.n2U + S.n3U := by linarith only [hmb_mL]
  have hdmL_le_s : K.dmLCnt ≤ S.n2U + S.n3U := by linarith only [hdmL_le_mL, hmb_mL]
  have h2K1_le_g1 : 2 * K.K1.natDegree ≤ (D.gj 1).natDegree := by linarith only [hg1_eq]
  have heK_Z : (eK_cnt : ℤ) = (K.K1.natDegree : ℤ) - ((D.n2 : ℤ) - (S.n2U : ℤ) + (2 * (D.n3 : ℤ) - (S.n3U : ℤ)) + (D.nt : ℤ)) := by
    dsimp [eK_cnt]; rw [Nat.cast_sub (by linarith only [hK1b])]
    simp only [Nat.cast_add, Nat.cast_sub hU.2.1, Nat.cast_sub h2n3_le, Nat.cast_mul, Nat.cast_ofNat]
  have hm_Z : (m_tot : ℤ) = (D.n0 : ℤ) + ((D.n1 : ℤ) - (S.n1U : ℤ)) + ((D.n2 : ℤ) - (S.n2U : ℤ)) + ((D.n3 : ℤ) - (S.n3U : ℤ)) := by
    dsimp [m_tot]; simp only [Nat.cast_add, Nat.cast_sub hU.1, Nat.cast_sub hU.2.1, Nat.cast_sub hU.2.2.1]
  have hM0eff_Z : (M0_eff_deg : ℤ) = (D.n0 : ℤ) + (D.n1 : ℤ) + ((D.n2 : ℤ) - (S.n2U : ℤ)) + ((D.n3 : ℤ) - (S.n3U : ℤ)) + (K.mbadCnt : ℤ) := by
    dsimp [M0_eff_deg]; simp only [Nat.cast_add, Nat.cast_sub hU.2.1, Nat.cast_sub hU.2.2.1]
  have hmu_eq_Z : (mu_tot : ℤ) = (K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) := by
    dsimp [mu_tot]; rw [Nat.cast_sub (by linarith only [hM0sb]), Nat.cast_sub hmL_le_s]; push_cast; ring
  have hgr_Z : (e1_tot : ℤ) = (K.g2t.natDegree : ℤ) - ((S.n2U : ℤ) + (S.n3U : ℤ) - (K.mbadCnt : ℤ)) := by
    dsimp [e1_tot]; rw [hgr_eq, Nat.cast_sub (by linarith only [hg2tb]), Nat.cast_sub hmb_le_s]; push_cast; ring
  have hg1_Z : ((D.gj 1).natDegree : ℤ) = 2 * (K.K1.natDegree : ℤ) + (K.g2t.natDegree : ℤ) := by exact_mod_cast hg1_eq
  have hHrem_Z : ((D.gj 1).natDegree : ℤ) - 2 * (K.K1.natDegree : ℤ) + 2 * (K.M0s.natDegree : ℤ) =
      3 * ((S.n2U : ℤ) + (S.n3U : ℤ) - (K.dmLCnt : ℤ)) + (N1_deg : ℤ) + (H_rem_deg : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) hHrem_eq_sum
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h2K1_le_g1, Nat.cast_sub hdmL_le_s] at h; exact h
  have hg4rem_Z : (g4_rem : ℤ) = ((D.gj 2).natDegree : ℤ) - ((K.d2k0Cnt : ℤ) + (K.d2k1UCnt : ℤ) + (2 * (D.n3 : ℤ) - (S.n3U : ℤ)) + 2 * (D.nt : ℤ)) := by
    dsimp [g4_rem]; rw [Nat.cast_sub (by linarith only [hg2b])]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h2n3_le]
  exact (by
      simp only [v]
      have hnt_Z : (K.ntUNorm : ℤ) + (K.ntUMbad : ℤ) + (K.ntUML : ℤ) = (S.ntU : ℤ) := by exact_mod_cast K.ntU_split
      refine ⟨by unfold KerD45KData.dinCnt; push_cast; rfl,
              by unfold KerD45KData.dmLCnt; push_cast; rfl,
              by linarith only [heK_Z],
              by dsimp [N1_deg],
              by linarith only [hm_Z],
              by linarith only [hM0eff_Z],
              by linarith only [hmu_eq_Z],
              by linarith only [hg1_Z, hgr_Z],
              by linarith only [hHrem_Z],
              by linarith only [hg4rem_Z],
              by linarith only [hnt_Z]⟩)

end B6402Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402Table4KPart7

-- merged module Binary6402Table4KPart8
section Merged_Binary6402Table4KPart8

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6402T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4K

open B6401Params hiding A
open B6402HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6402IntFarkas B6402T4Rows B6401Char2ODE B6402Table4Common B6402Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index


open scoped Classical
def conditions_hub_nat1 (v : Fin 48 → ℕ) (br : T4BBranch) (WF : ℕ) : Prop :=
  (v ⟨44, by decide⟩ : ℤ) + (v ⟨46, by decide⟩ : ℤ) ≤ (v ⟨19, by decide⟩ : ℤ) ∧
      (v ⟨45, by decide⟩ : ℤ) + (v ⟨47, by decide⟩ : ℤ) ≤ (v ⟨20, by decide⟩ : ℤ) ∧
      (v ⟨18, by decide⟩ : ℤ) ≤ (v ⟨1, by decide⟩ : ℤ) ∧
      (v ⟨19, by decide⟩ : ℤ) ≤ (v ⟨2, by decide⟩ : ℤ) ∧
      (v ⟨20, by decide⟩ : ℤ) ≤ (v ⟨3, by decide⟩ : ℤ) ∧
      (v ⟨21, by decide⟩ : ℤ) ≤ (v ⟨4, by decide⟩ : ℤ) ∧
      (v ⟨22, by decide⟩ : ℤ) ≤ (v ⟨18, by decide⟩ : ℤ) ∧
      (v ⟨22, by decide⟩ : ℤ) ≤ (v ⟨6, by decide⟩ : ℤ) ∧
      (v ⟨6, by decide⟩ : ℤ) - (v ⟨22, by decide⟩ : ℤ) - (v ⟨1, by decide⟩ : ℤ) + (v ⟨18, by decide⟩ : ℤ) ≤ 0 ∧
      (v ⟨23, by decide⟩ : ℤ) ≤ (v ⟨19, by decide⟩ : ℤ) ∧
      (v ⟨23, by decide⟩ : ℤ) ≤ (v ⟨7, by decide⟩ : ℤ) ∧
      (v ⟨7, by decide⟩ : ℤ) - (v ⟨23, by decide⟩ : ℤ) - (v ⟨2, by decide⟩ : ℤ) + (v ⟨19, by decide⟩ : ℤ) ≤ 0 ∧
      (v ⟨24, by decide⟩ : ℤ) ≤ (v ⟨20, by decide⟩ : ℤ) ∧
      (v ⟨24, by decide⟩ : ℤ) ≤ (v ⟨8, by decide⟩ : ℤ) ∧
      (v ⟨8, by decide⟩ : ℤ) - (v ⟨24, by decide⟩ : ℤ) - (v ⟨3, by decide⟩ : ℤ) + (v ⟨20, by decide⟩ : ℤ) ≤ 0 ∧
      2 * (v ⟨6, by decide⟩ : ℤ) - (v ⟨22, by decide⟩ : ℤ) + 4 * (v ⟨7, by decide⟩ : ℤ) - (v ⟨23, by decide⟩ : ℤ) + 6 * (v ⟨8, by decide⟩ : ℤ) - (v ⟨24, by decide⟩ : ℤ) ≤ (WF : ℤ) - (wY : ℤ) + 1 ∧
      (v ⟨26, by decide⟩ : ℤ) ≤ (v ⟨25, by decide⟩ : ℤ) ∧
      (v ⟨26, by decide⟩ : ℤ) + (v ⟨27, by decide⟩ : ℤ) ≤ (v ⟨19, by decide⟩ : ℤ) + (v ⟨20, by decide⟩ : ℤ) ∧
      (v ⟨27, by decide⟩ : ℤ) ≤ (v ⟨16, by decide⟩ : ℤ) ∧
      2 * (v ⟨17, by decide⟩ : ℤ) ≤ (v ⟨9, by decide⟩ : ℤ) ∧
      (v ⟨31, by decide⟩ : ℤ) + (v ⟨32, by decide⟩ : ℤ) + (v ⟨33, by decide⟩ : ℤ) + (v ⟨34, by decide⟩ : ℤ) ≤ (v ⟨17, by decide⟩ : ℤ) ∧
      (v ⟨33, by decide⟩ : ℤ) ≤ (v ⟨0, by decide⟩ : ℤ) ∧
      (v ⟨32, by decide⟩ : ℤ) ≤ (v ⟨18, by decide⟩ : ℤ) ∧
      (v ⟨34, by decide⟩ : ℤ) ≤ (v ⟨27, by decide⟩ : ℤ)
theorem geometry_hub_nat1 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (c0 c1 : Fld) (L : Fld[X]) (hc0 : c0≠0)
    (hNdom_eq : Ndom=C c0*X+C c1*X^2+L^4) (hNdom_deg : Ndom.natDegree=N)
    (hL4 : 4*L.natDegree=N) (hd1 : Ndom.derivative=C c0) :
  conditions_hub_nat1 (geometryVec S K) (geometryBranch S K c0 c1) D.W_F := by
  classical
  let eK_cnt : ℕ := K.K1.natDegree - ((D.n2 - S.n2U) + (2 * D.n3 - S.n3U) + D.nt)
  let m_tot : ℕ := D.n0 + (D.n1 - S.n1U) + (D.n2 - S.n2U) + (D.n3 - S.n3U)
  let mu_tot : ℕ := K.M0s.natDegree - (S.n2U + S.n3U + K.mbadCnt - K.mLCnt)
  let e1_tot : ℕ := K.g2rem.natDegree
  let N1_deg : ℕ := S.n1U + K.dmLCnt
  let H_rem_deg : ℕ := K.Hrem.natDegree
  let M0_eff_deg : ℕ := D.n0 + D.n1 + (D.n2 - S.n2U) + (D.n3 - S.n3U) + K.mbadCnt
  let g4_rem : ℕ := (D.gj 2).natDegree - (K.d2k0Cnt + K.d2k1UCnt + (2 * D.n3 - S.n3U) + 2 * D.nt)
  let v : Fin 48 → ℕ := fun j =>
    match j.val with
    | 0 => D.n0 | 1 => D.n1 | 2 => D.n2 | 3 => D.n3 | 4 => D.nt
    | 5 => D.a0 | 6 => D.a1 | 7 => D.a2 | 8 => D.a3
    | 9 => 2 * S.p.natDegree | 10 => K.K1.natDegree | 11 => (D.gj 2).natDegree | 12 => (D.gj 1).natDegree
    | 13 => K.M0s.natDegree | 14 => S.R.natDegree | 15 => S.UP.natDegree | 16 => K.Lam1.natDegree
    | 17 => S.D1.natDegree | 18 => S.n1U | 19 => S.n2U | 20 => S.n3U | 21 => S.ntU
    | 22 => S.a1U | 23 => S.a2U | 24 => S.a3U | 25 => eK_cnt
    | 26 => K.mbadCnt | 27 => K.mLCnt | 28 => m_tot | 29 => mu_tot
    | 30 => e1_tot | 31 => K.dinCnt | 32 => K.d2k1UCnt | 33 => K.d2k0Cnt
    | 34 => K.dmLCnt | 35 => N1_deg | 36 => H_rem_deg | 37 => M0_eff_deg
    | 38 => g4_rem | 39 => K.mu1Cnt | 40 => K.muExK3
    | 41 => K.ntUNorm | 42 => K.ntUMbad | 43 => K.ntUML
    | 44 => K.din2Cnt | 45 => K.din3Cnt | 46 => K.dmL2Cnt | _ => K.dmL3Cnt
  let x : Fin 49 → ℚ := t4bVec v D.W_F
  let rGt : Bool := decide (2 * S.p.natDegree + wY < S.R.natDegree)
  let vCancel : Bool := decide (S.M20 = 0 ∨ S.M20.natDegree < (K.Lam1 * K.M0s).natDegree)
  let q1Case : ℕ :=
    if S.H1.natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1 then 0
    else if S.H1.natDegree ≤ 4 * S.p.natDegree + 2 * S.R.natDegree + (D.gj 1).natDegree then 1
    else 2
  let odeHolds : Prop := zRaw c0 c1 K.Hrem K.Qpoly = 0
  let isW2a1 : Prop :=
    3 * (N : ℤ) + 2 * ((D.gj 2).natDegree : ℤ) - 2 * (K.M0s.natDegree : ℤ) - 2 * (K.Lam1.natDegree : ℤ) -
      10 * (S.p.natDegree : ℤ) + 4 * (S.D1.natDegree : ℤ) ≤
      4 * ((D.n0 : ℤ) + (D.n1 : ℤ) - (S.n1U : ℤ)) + 4 * (K.mbadCnt : ℤ) -
      4 * ((D.n2 : ℤ) - (S.n2U : ℤ) + (D.n3 : ℤ) - (S.n3U : ℤ)) - 4 * (S.n3U : ℤ) -
      4 * ((K.mLCnt : ℤ) - (K.dmLCnt : ℤ)) +
      4 * ((K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) - (K.mu1Cnt : ℤ)) +
      4 * (K.Lam1.natDegree : ℤ) + 4 * (K.dinCnt : ℤ) +
      4 * ((S.D1.natDegree : ℤ) - (K.dinCnt : ℤ) - (K.dmLCnt : ℤ)) -
      2 * (2 * (S.ntU : ℤ)) - 2 * (2 * ((D.nt : ℤ) - (S.ntU : ℤ)))
  let odeCase : ℕ :=
    if odeHolds then
      if K.HK.derivative = 0 then 0
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then
        if isW2a1 then 1 else 2
      else 3
    else
      if K.HK.derivative = 0 then 4
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then 5
      else 6
  let br : T4BBranch := ⟨rGt, vCancel, q1Case, odeCase⟩
  change conditions_hub_nat1 v br D.W_F
  unfold conditions_hub_nat1
  have h5 := D.hWF_lo
  have hw := D.hwY_pos
  have hU := S.U_counts_ineqs
  have hK1b := K.K1_base_le
  have hD1b := K.D1_counts_le
  have hmb_mL : K.mbadCnt + K.mLCnt ≤ S.n2U + S.n3U := by
    have hZ : (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) ≤ (S.n2U : ℤ) + (S.n3U : ℤ) := by
      have h1 : (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) = ∑ i : Idx, ((if K.isMbad i then (1 : ℤ) else 0) + (if K.isML i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← K.mbadCnt_Z, ← K.mLCnt_Z]
      have h2 : (S.n2U : ℤ) + (S.n3U : ℤ) = ∑ i : Idx, ((if D.k i = 2 ∧ S.isU0 i then (1 : ℤ) else 0) + (if 3 ≤ D.k i ∧ S.isU0 i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← KerD45KData.n2U_Z, ← KerD45KData.n3U_Z]
      rw [h1, h2]; apply Finset.sum_le_sum; intro i _
      by_cases hU : S.isU0 i <;> by_cases hg : K.g2t.eval (BinaryIRSProfile.domain i) = 0 <;>
        by_cases hm : K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0 <;>
        simp only [KerD45KData.isMbad, KerD45KData.isML, hU, hg, hm, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, ↓reduceIte] <;>
        (try split_ifs) <;> omega
    omega
  have hdin2_dmL2 : K.din2Cnt + K.dmL2Cnt ≤ S.n2U := by
    have hZ : (K.din2Cnt : ℤ) + (K.dmL2Cnt : ℤ) ≤ (S.n2U : ℤ) := by
      have h1 : (K.din2Cnt : ℤ) + (K.dmL2Cnt : ℤ) = ∑ i : Idx, ((if D.k i = 2 ∧ K.isNorm i ∧ K.isD1 i then (1 : ℤ) else 0) +
          (if D.k i = 2 ∧ K.isML i ∧ K.isD1 i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← K.din2Cnt_Z, ← K.dmL2Cnt_Z]
      have h2 : (S.n2U : ℤ) = ∑ i : Idx, (if D.k i = 2 ∧ S.isU0 i then (1 : ℤ) else 0) := KerD45KData.n2U_Z
      rw [h1, h2]; apply Finset.sum_le_sum; intro i _
      by_cases hU : S.isU0 i <;> by_cases hD1 : K.isD1 i <;>
        by_cases hg : K.g2t.eval (BinaryIRSProfile.domain i) = 0 <;>
        by_cases hm : K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0 <;>
        simp only [KerD45KData.isNorm, KerD45KData.isML, hU, hD1, hg, hm, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, ↓reduceIte] <;>
        (try split_ifs) <;> omega
    omega
  have hdin3_dmL3 : K.din3Cnt + K.dmL3Cnt ≤ S.n3U := by
    have hZ : (K.din3Cnt : ℤ) + (K.dmL3Cnt : ℤ) ≤ (S.n3U : ℤ) := by
      have h1 : (K.din3Cnt : ℤ) + (K.dmL3Cnt : ℤ) = ∑ i : Idx, ((if 3 ≤ D.k i ∧ K.isNorm i ∧ K.isD1 i then (1 : ℤ) else 0) +
          (if 3 ≤ D.k i ∧ K.isML i ∧ K.isD1 i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← K.din3Cnt_Z, ← K.dmL3Cnt_Z]
      have h2 : (S.n3U : ℤ) = ∑ i : Idx, (if 3 ≤ D.k i ∧ S.isU0 i then (1 : ℤ) else 0) := KerD45KData.n3U_Z
      rw [h1, h2]; apply Finset.sum_le_sum; intro i _
      by_cases hU : S.isU0 i <;> by_cases hD1 : K.isD1 i <;>
        by_cases hg : K.g2t.eval (BinaryIRSProfile.domain i) = 0 <;>
        by_cases hm : K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0 <;>
        simp only [KerD45KData.isNorm, KerD45KData.isML, hU, hD1, hg, hm, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, ↓reduceIte] <;>
        (try split_ifs) <;> omega
    omega
  have hd2k0_le : K.d2k0Cnt ≤ D.n0 := by
    have hZ : (K.d2k0Cnt : ℤ) ≤ (D.n0 : ℤ) := by
      rw [K.d2k0Cnt_Z, KerD45KData.n0_Z]
      apply Finset.sum_le_sum; intro i _
      by_cases hD1 : K.isD1 i <;>
        simp only [hD1, and_true, and_false, true_and, false_and, ↓reduceIte] <;>
        (try split_ifs) <;> omega
    omega
  have hmu1_d2k1 : K.mu1Cnt + K.d2k1UCnt ≤ S.n1U := by
    have hZ : (K.mu1Cnt : ℤ) + (K.d2k1UCnt : ℤ) ≤ (S.n1U : ℤ) := by
      have h1 : (K.mu1Cnt : ℤ) + (K.d2k1UCnt : ℤ) = ∑ i : Idx,
          ((if D.k i = 1 ∧ S.isU0 i ∧ ¬ K.isD1 i ∧ K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0 then (1 : ℤ) else 0) +
           (if D.k i = 1 ∧ S.isU0 i ∧ K.isD1 i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← K.mu1Cnt_Z, ← K.d2k1UCnt_Z]
      have h2 : (S.n1U : ℤ) = ∑ i : Idx, (if D.k i = 1 ∧ S.isU0 i then (1 : ℤ) else 0) := KerD45KData.n1U_Z
      rw [h1, h2]; apply Finset.sum_le_sum; intro i _
      by_cases hU : S.isU0 i <;> by_cases hD1 : K.isD1 i <;>
        by_cases hm : K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0 <;>
        simp only [hU, hD1, hm, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, ↓reduceIte] <;>
        (try split_ifs) <;> omega
    omega
  have hdmL_le_mL : K.dmLCnt ≤ K.mLCnt := by
    have hZ : (K.dmLCnt : ℤ) ≤ (K.mLCnt : ℤ) := by
      have h1 : (K.dmLCnt : ℤ) = ∑ i : Idx, ((if D.k i = 2 ∧ K.isML i ∧ K.isD1 i then (1 : ℤ) else 0) +
          (if 3 ≤ D.k i ∧ K.isML i ∧ K.isD1 i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← K.dmL2Cnt_Z, ← K.dmL3Cnt_Z]; unfold KerD45KData.dmLCnt; push_cast; rfl
      have h2 : (K.mLCnt : ℤ) = ∑ i : Idx, (if K.isML i then (1 : ℤ) else 0) := K.mLCnt_Z
      rw [h1, h2]; apply Finset.sum_le_sum; intro i _
      by_cases hU : S.isU0 i <;> by_cases hD1 : K.isD1 i <;>
        by_cases hg : K.g2t.eval (BinaryIRSProfile.domain i) = 0 <;>
        by_cases hm : K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0 <;>
        simp only [KerD45KData.isML, hU, hD1, hg, hm, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, ↓reduceIte] <;>
        (try split_ifs) <;> omega
    omega
  have hdD : S.D1.natDegree ≤ S.p.natDegree := S.D1_natDegree.symm ▸ S.D2_natDegree_le_p
  have h1U_Z : (S.n1U : ℤ) ≤ (D.n1 : ℤ) := Nat.cast_le.mpr hU.1
  have h2U_Z : (S.n2U : ℤ) ≤ (D.n2 : ℤ) := Nat.cast_le.mpr hU.2.1
  have h3U_Z : (S.n3U : ℤ) ≤ (D.n3 : ℤ) := Nat.cast_le.mpr hU.2.2.1
  have h2n3_le : S.n3U ≤ 2 * D.n3 := by linarith only [hU.2.2.1]
  have hw_le_WF : wY ≤ D.W_F := by linarith only [h5, hw]
  have hK1b_Z : ((D.n2 : ℤ) - (S.n2U : ℤ)) + (2 * (D.n3 : ℤ) - (S.n3U : ℤ)) + (D.nt : ℤ) + (K.mbadCnt : ℤ) ≤ (K.K1.natDegree : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).mpr hK1b
    simp only [Nat.cast_add, Nat.cast_sub hU.2.1, Nat.cast_sub h2n3_le, Nat.cast_mul, Nat.cast_ofNat] at h; exact h
  have heK_Z : (eK_cnt : ℤ) = (K.K1.natDegree : ℤ) - ((D.n2 : ℤ) - (S.n2U : ℤ) + (2 * (D.n3 : ℤ) - (S.n3U : ℤ)) + (D.nt : ℤ)) := by
    dsimp [eK_cnt]; rw [Nat.cast_sub (by linarith only [hK1b])]
    simp only [Nat.cast_add, Nat.cast_sub hU.2.1, Nat.cast_sub h2n3_le, Nat.cast_mul, Nat.cast_ofNat]
  have hmu1_d2k1_Z : (K.mu1Cnt : ℤ) + (K.d2k1UCnt : ℤ) ≤ (S.n1U : ℤ) := by exact_mod_cast hmu1_d2k1
  exact (by
      simp only [v]
      have hf1_Z : (2 * (D.a1 : ℤ) - (S.a1U : ℤ)) + (4 * (D.a2 : ℤ) - (S.a2U : ℤ)) + (6 * (D.a3 : ℤ) - (S.a3U : ℤ)) ≤ (D.W_F : ℤ) - (wY : ℤ) + 1 := by
        have h := (Nat.cast_le (α := ℤ)).mpr S.f1_eval_P_U_bound
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hw_le_WF,
          Nat.cast_sub (show S.a1U ≤ 2 * D.a1 by linarith only [hU.2.2.2.2.2.2.2.1]),
          Nat.cast_sub (show S.a2U ≤ 4 * D.a2 by linarith only [hU.2.2.2.2.2.2.2.2.1]),
          Nat.cast_sub (show S.a3U ≤ 6 * D.a3 by linarith only [hU.2.2.2.2.2.2.2.2.2.1])] at h; exact h
      have hmL_Z : (K.mLCnt : ℤ) + 2 * (K.ntUML : ℤ) ≤ (K.Lam1.natDegree : ℤ) := by exact_mod_cast K.mL_ntUML_le_Lam1
      have hU11 : (D.a1 : ℤ) + (S.n1U : ℤ) ≤ (D.n1 : ℤ) + (S.a1U : ℤ) := by exact_mod_cast hU.2.2.2.2.2.2.2.2.2.2.1
      have hU12 : (D.a2 : ℤ) + (S.n2U : ℤ) ≤ (D.n2 : ℤ) + (S.a2U : ℤ) := by exact_mod_cast hU.2.2.2.2.2.2.2.2.2.2.2.1
      have hU13 : (D.a3 : ℤ) + (S.n3U : ℤ) ≤ (D.n3 : ℤ) + (S.a3U : ℤ) := by exact_mod_cast hU.2.2.2.2.2.2.2.2.2.2.2.2
      have hdD_Z : (S.D1.natDegree : ℤ) ≤ (S.p.natDegree : ℤ) := Nat.cast_le.mpr hdD
      refine ⟨by exact_mod_cast hdin2_dmL2, by exact_mod_cast hdin3_dmL3,
              h1U_Z, h2U_Z, h3U_Z, Nat.cast_le.mpr hU.2.2.2.1,
              Nat.cast_le.mpr hU.2.2.2.2.1, Nat.cast_le.mpr hU.2.2.2.2.2.2.2.1, by linarith only [hU11],
              Nat.cast_le.mpr hU.2.2.2.2.2.1, Nat.cast_le.mpr hU.2.2.2.2.2.2.2.2.1, by linarith only [hU12],
              Nat.cast_le.mpr hU.2.2.2.2.2.2.1, Nat.cast_le.mpr hU.2.2.2.2.2.2.2.2.2.1, by linarith only [hU13],
              by linarith only [hf1_Z], by linarith only [hK1b_Z, heK_Z],
              by exact_mod_cast hmb_mL, by linarith only [hmL_Z, Nat.cast_nonneg (α := ℤ) K.ntUML],
              by push_cast; linarith only [hdD_Z], by exact_mod_cast hD1b,
              Nat.cast_le.mpr hd2k0_le, by linarith only [hmu1_d2k1_Z, Nat.cast_nonneg (α := ℤ) K.mu1Cnt],
              Nat.cast_le.mpr hdmL_le_mL⟩)

end B6402Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402Table4KPart8

-- merged module Binary6402Table4KPart9
section Merged_Binary6402Table4KPart9

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6402T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4K

open B6401Params hiding A
open B6402HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6402IntFarkas B6402T4Rows B6401Char2ODE B6402Table4Common B6402Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index


open scoped Classical
def conditions_hub_nat2 (v : Fin 48 → ℕ) (br : T4BBranch) (WF : ℕ) : Prop :=
  (v ⟨27, by decide⟩ : ℤ) + 2 * (v ⟨43, by decide⟩ : ℤ) ≤ (v ⟨16, by decide⟩ : ℤ) ∧
      (v ⟨39, by decide⟩ : ℤ) + (v ⟨32, by decide⟩ : ℤ) ≤ (v ⟨18, by decide⟩ : ℤ) ∧
      (v ⟨39, by decide⟩ : ℤ) + (v ⟨40, by decide⟩ : ℤ) ≤ (v ⟨29, by decide⟩ : ℤ) ∧
      2 * (v ⟨20, by decide⟩ : ℤ) - 2 * (v ⟨31, by decide⟩ : ℤ) - 2 * (v ⟨34, by decide⟩ : ℤ) - (v ⟨26, by decide⟩ : ℤ) + 2 * (v ⟨41, by decide⟩ : ℤ) + 2 * (v ⟨43, by decide⟩ : ℤ) ≤ (v ⟨16, by decide⟩ : ℤ) + (v ⟨40, by decide⟩ : ℤ) ∧
      (v ⟨33, by decide⟩ : ℤ) + (v ⟨32, by decide⟩ : ℤ) + 2 * (v ⟨27, by decide⟩ : ℤ) - 2 * (v ⟨34, by decide⟩ : ℤ) ≤ (v ⟨30, by decide⟩ : ℤ) ∧
      (v ⟨33, by decide⟩ : ℤ) + (v ⟨18, by decide⟩ : ℤ) - (v ⟨39, by decide⟩ : ℤ) + 2 * (v ⟨27, by decide⟩ : ℤ) - 2 * (v ⟨34, by decide⟩ : ℤ) ≤ (v ⟨30, by decide⟩ : ℤ) ∧
      (v ⟨33, by decide⟩ : ℤ) + (v ⟨32, by decide⟩ : ℤ) + 2 * (v ⟨2, by decide⟩ : ℤ) - (v ⟨19, by decide⟩ : ℤ) + 4 * (v ⟨3, by decide⟩ : ℤ) - (v ⟨20, by decide⟩ : ℤ) + 2 * (v ⟨4, by decide⟩ : ℤ) ≤ (v ⟨12, by decide⟩ : ℤ) ∧
      3 * (v ⟨31, by decide⟩ : ℤ) + (v ⟨32, by decide⟩ : ℤ) + (v ⟨33, by decide⟩ : ℤ) + (v ⟨34, by decide⟩ : ℤ) ≤ (v ⟨11, by decide⟩ : ℤ) ∧
      3 * (v ⟨44, by decide⟩ : ℤ) + (v ⟨46, by decide⟩ : ℤ) + (v ⟨32, by decide⟩ : ℤ) + (v ⟨33, by decide⟩ : ℤ) + 2 * (v ⟨3, by decide⟩ : ℤ) - (v ⟨20, by decide⟩ : ℤ) + 2 * (v ⟨4, by decide⟩ : ℤ) ≤ (v ⟨11, by decide⟩ : ℤ) ∧
      4 * (v ⟨33, by decide⟩ : ℤ) + 3 * (v ⟨32, by decide⟩ : ℤ) + 12 * (v ⟨44, by decide⟩ : ℤ) + 2 * (v ⟨46, by decide⟩ : ℤ) + 4 * (v ⟨1, by decide⟩ : ℤ) - 3 * (v ⟨18, by decide⟩ : ℤ) +
        16 * (v ⟨2, by decide⟩ : ℤ) - 5 * (v ⟨19, by decide⟩ : ℤ) + 34 * (v ⟨3, by decide⟩ : ℤ) - 5 * (v ⟨20, by decide⟩ : ℤ) + 18 * (v ⟨4, by decide⟩ : ℤ) - (v ⟨11, by decide⟩ : ℤ) ≤ 8 * (WF : ℤ) - 20 * (wY : ℤ) + 4 ∧
      4 * (v ⟨33, by decide⟩ : ℤ) + 3 * (v ⟨32, by decide⟩ : ℤ) + 20 * (v ⟨44, by decide⟩ : ℤ) + 10 * (v ⟨46, by decide⟩ : ℤ) - 8 * (v ⟨25, by decide⟩ : ℤ) + 4 * (v ⟨1, by decide⟩ : ℤ) - 3 * (v ⟨18, by decide⟩ : ℤ) +
        16 * (v ⟨2, by decide⟩ : ℤ) - 5 * (v ⟨19, by decide⟩ : ℤ) + 34 * (v ⟨3, by decide⟩ : ℤ) - 5 * (v ⟨20, by decide⟩ : ℤ) + 18 * (v ⟨4, by decide⟩ : ℤ) - (v ⟨11, by decide⟩ : ℤ) ≤ 8 * (WF : ℤ) - 20 * (wY : ℤ) + 4 ∧
      (v ⟨12, by decide⟩ : ℤ) - 2 * (v ⟨10, by decide⟩ : ℤ) + 4 * (v ⟨17, by decide⟩ : ℤ) + 10 * (v ⟨13, by decide⟩ : ℤ) + 8 * (v ⟨16, by decide⟩ : ℤ) - (v ⟨11, by decide⟩ : ℤ) ≤ 8 * (WF : ℤ) - 20 * (wY : ℤ) + 4 ∧
      4 * (v ⟨33, by decide⟩ : ℤ) + 3 * (v ⟨32, by decide⟩ : ℤ) + 12 * (v ⟨44, by decide⟩ : ℤ) + 2 * (v ⟨46, by decide⟩ : ℤ) + 4 * (v ⟨1, by decide⟩ : ℤ) - 3 * (v ⟨18, by decide⟩ : ℤ) +
        16 * (v ⟨2, by decide⟩ : ℤ) - 5 * (v ⟨19, by decide⟩ : ℤ) + 34 * (v ⟨3, by decide⟩ : ℤ) - 5 * (v ⟨20, by decide⟩ : ℤ) + 18 * (v ⟨4, by decide⟩ : ℤ) + 2 * (v ⟨10, by decide⟩ : ℤ) -
        4 * (v ⟨17, by decide⟩ : ℤ) - (v ⟨12, by decide⟩ : ℤ) - 8 * (v ⟨16, by decide⟩ : ℤ) - 10 * (v ⟨13, by decide⟩ : ℤ) ≤ 0 ∧
      4 * (v ⟨33, by decide⟩ : ℤ) + 3 * (v ⟨32, by decide⟩ : ℤ) + 20 * (v ⟨44, by decide⟩ : ℤ) + 10 * (v ⟨46, by decide⟩ : ℤ) - 8 * (v ⟨25, by decide⟩ : ℤ) + 4 * (v ⟨1, by decide⟩ : ℤ) - 3 * (v ⟨18, by decide⟩ : ℤ) +
        16 * (v ⟨2, by decide⟩ : ℤ) - 5 * (v ⟨19, by decide⟩ : ℤ) + 34 * (v ⟨3, by decide⟩ : ℤ) - 5 * (v ⟨20, by decide⟩ : ℤ) + 18 * (v ⟨4, by decide⟩ : ℤ) + 2 * (v ⟨10, by decide⟩ : ℤ) -
        4 * (v ⟨17, by decide⟩ : ℤ) - (v ⟨12, by decide⟩ : ℤ) - 8 * (v ⟨16, by decide⟩ : ℤ) - 10 * (v ⟨13, by decide⟩ : ℤ) ≤ 0 ∧
      4 * (v ⟨33, by decide⟩ : ℤ) + 3 * (v ⟨32, by decide⟩ : ℤ) + (v ⟨18, by decide⟩ : ℤ) + 3 * (v ⟨19, by decide⟩ : ℤ) + 3 * (v ⟨20, by decide⟩ : ℤ) + 2 * (v ⟨3, by decide⟩ : ℤ) + 2 * (v ⟨4, by decide⟩ : ℤ) +
        2 * (v ⟨10, by decide⟩ : ℤ) - 4 * (v ⟨17, by decide⟩ : ℤ) - (v ⟨12, by decide⟩ : ℤ) - 2 * (v ⟨13, by decide⟩ : ℤ) ≤ 0 ∧
      (v ⟨1, by decide⟩ : ℤ) - (v ⟨18, by decide⟩ : ℤ) + 2 * (v ⟨2, by decide⟩ : ℤ) - (v ⟨19, by decide⟩ : ℤ) + 4 * (v ⟨3, by decide⟩ : ℤ) - (v ⟨20, by decide⟩ : ℤ) + 2 * (v ⟨4, by decide⟩ : ℤ) - (v ⟨16, by decide⟩ : ℤ) - (v ⟨13, by decide⟩ : ℤ) ≤ 0 ∧
      2 * (v ⟨31, by decide⟩ : ℤ) + (v ⟨34, by decide⟩ : ℤ) + (v ⟨27, by decide⟩ : ℤ) + (v ⟨2, by decide⟩ : ℤ) - (v ⟨19, by decide⟩ : ℤ) + 3 * (v ⟨3, by decide⟩ : ℤ) - (v ⟨20, by decide⟩ : ℤ) + 2 * (v ⟨4, by decide⟩ : ℤ) - (v ⟨10, by decide⟩ : ℤ) - (v ⟨16, by decide⟩ : ℤ) ≤ 0 ∧
      (v ⟨11, by decide⟩ : ℤ) ≤ (WF : ℤ) - 5 * (wY : ℤ) + 1 ∧
      (v ⟨2, by decide⟩ : ℤ) + 2 * (v ⟨3, by decide⟩ : ℤ) + (v ⟨4, by decide⟩ : ℤ) + (v ⟨10, by decide⟩ : ℤ) ≤ (v ⟨12, by decide⟩ : ℤ) ∧
      (v ⟨12, by decide⟩ : ℤ) ≤ (WF : ℤ) - 3 * (wY : ℤ) + 1 ∧
      5 * (v ⟨9, by decide⟩ : ℤ) - 4 * (v ⟨17, by decide⟩ : ℤ) + 2 * (v ⟨10, by decide⟩ : ℤ) + 2 * (v ⟨16, by decide⟩ : ℤ) ≤ (v ⟨11, by decide⟩ : ℤ) + (v ⟨12, by decide⟩ : ℤ) ∧
      2 * (v ⟨9, by decide⟩ : ℤ) + 4 * (v ⟨10, by decide⟩ : ℤ) + 4 * (v ⟨16, by decide⟩ : ℤ) + 8 * (v ⟨14, by decide⟩ : ℤ) - 8 * (v ⟨17, by decide⟩ : ℤ) - 2 * (v ⟨12, by decide⟩ : ℤ) ≤ 2 * (WF : ℤ) - 2 * (wY : ℤ) + 2 ∧
      5 * (v ⟨14, by decide⟩ : ℤ) + 2 * (v ⟨10, by decide⟩ : ℤ) + 2 * (v ⟨16, by decide⟩ : ℤ) - 4 * (v ⟨17, by decide⟩ : ℤ) ≤ 2 * (WF : ℤ) - 3 * (wY : ℤ) + 1 ∧
      (v ⟨22, by decide⟩ : ℤ) + (v ⟨23, by decide⟩ : ℤ) + (v ⟨24, by decide⟩ : ℤ) ≤ (v ⟨15, by decide⟩ : ℤ)
theorem geometry_hub_nat2 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (c0 c1 : Fld) (L : Fld[X]) (hc0 : c0≠0)
    (hNdom_eq : Ndom=C c0*X+C c1*X^2+L^4) (hNdom_deg : Ndom.natDegree=N)
    (hL4 : 4*L.natDegree=N) (hd1 : Ndom.derivative=C c0) :
  conditions_hub_nat2 (geometryVec S K) (geometryBranch S K c0 c1) D.W_F := by
  classical
  let eK_cnt : ℕ := K.K1.natDegree - ((D.n2 - S.n2U) + (2 * D.n3 - S.n3U) + D.nt)
  let m_tot : ℕ := D.n0 + (D.n1 - S.n1U) + (D.n2 - S.n2U) + (D.n3 - S.n3U)
  let mu_tot : ℕ := K.M0s.natDegree - (S.n2U + S.n3U + K.mbadCnt - K.mLCnt)
  let e1_tot : ℕ := K.g2rem.natDegree
  let N1_deg : ℕ := S.n1U + K.dmLCnt
  let H_rem_deg : ℕ := K.Hrem.natDegree
  let M0_eff_deg : ℕ := D.n0 + D.n1 + (D.n2 - S.n2U) + (D.n3 - S.n3U) + K.mbadCnt
  let g4_rem : ℕ := (D.gj 2).natDegree - (K.d2k0Cnt + K.d2k1UCnt + (2 * D.n3 - S.n3U) + 2 * D.nt)
  let v : Fin 48 → ℕ := fun j =>
    match j.val with
    | 0 => D.n0 | 1 => D.n1 | 2 => D.n2 | 3 => D.n3 | 4 => D.nt
    | 5 => D.a0 | 6 => D.a1 | 7 => D.a2 | 8 => D.a3
    | 9 => 2 * S.p.natDegree | 10 => K.K1.natDegree | 11 => (D.gj 2).natDegree | 12 => (D.gj 1).natDegree
    | 13 => K.M0s.natDegree | 14 => S.R.natDegree | 15 => S.UP.natDegree | 16 => K.Lam1.natDegree
    | 17 => S.D1.natDegree | 18 => S.n1U | 19 => S.n2U | 20 => S.n3U | 21 => S.ntU
    | 22 => S.a1U | 23 => S.a2U | 24 => S.a3U | 25 => eK_cnt
    | 26 => K.mbadCnt | 27 => K.mLCnt | 28 => m_tot | 29 => mu_tot
    | 30 => e1_tot | 31 => K.dinCnt | 32 => K.d2k1UCnt | 33 => K.d2k0Cnt
    | 34 => K.dmLCnt | 35 => N1_deg | 36 => H_rem_deg | 37 => M0_eff_deg
    | 38 => g4_rem | 39 => K.mu1Cnt | 40 => K.muExK3
    | 41 => K.ntUNorm | 42 => K.ntUMbad | 43 => K.ntUML
    | 44 => K.din2Cnt | 45 => K.din3Cnt | 46 => K.dmL2Cnt | _ => K.dmL3Cnt
  let x : Fin 49 → ℚ := t4bVec v D.W_F
  let rGt : Bool := decide (2 * S.p.natDegree + wY < S.R.natDegree)
  let vCancel : Bool := decide (S.M20 = 0 ∨ S.M20.natDegree < (K.Lam1 * K.M0s).natDegree)
  let q1Case : ℕ :=
    if S.H1.natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1 then 0
    else if S.H1.natDegree ≤ 4 * S.p.natDegree + 2 * S.R.natDegree + (D.gj 1).natDegree then 1
    else 2
  let odeHolds : Prop := zRaw c0 c1 K.Hrem K.Qpoly = 0
  let isW2a1 : Prop :=
    3 * (N : ℤ) + 2 * ((D.gj 2).natDegree : ℤ) - 2 * (K.M0s.natDegree : ℤ) - 2 * (K.Lam1.natDegree : ℤ) -
      10 * (S.p.natDegree : ℤ) + 4 * (S.D1.natDegree : ℤ) ≤
      4 * ((D.n0 : ℤ) + (D.n1 : ℤ) - (S.n1U : ℤ)) + 4 * (K.mbadCnt : ℤ) -
      4 * ((D.n2 : ℤ) - (S.n2U : ℤ) + (D.n3 : ℤ) - (S.n3U : ℤ)) - 4 * (S.n3U : ℤ) -
      4 * ((K.mLCnt : ℤ) - (K.dmLCnt : ℤ)) +
      4 * ((K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) - (K.mu1Cnt : ℤ)) +
      4 * (K.Lam1.natDegree : ℤ) + 4 * (K.dinCnt : ℤ) +
      4 * ((S.D1.natDegree : ℤ) - (K.dinCnt : ℤ) - (K.dmLCnt : ℤ)) -
      2 * (2 * (S.ntU : ℤ)) - 2 * (2 * ((D.nt : ℤ) - (S.ntU : ℤ)))
  let odeCase : ℕ :=
    if odeHolds then
      if K.HK.derivative = 0 then 0
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then
        if isW2a1 then 1 else 2
      else 3
    else
      if K.HK.derivative = 0 then 4
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then 5
      else 6
  let br : T4BBranch := ⟨rGt, vCancel, q1Case, odeCase⟩
  change conditions_hub_nat2 v br D.W_F
  unfold conditions_hub_nat2
  have h5 := D.hWF_lo
  have hw := D.hwY_pos
  have hU := S.U_counts_ineqs
  have hK1b := K.K1_base_le
  have hM0sb := K.M0s_base_le
  have hg2tb := K.g2t_extra_le
  have hmb_mL : K.mbadCnt + K.mLCnt ≤ S.n2U + S.n3U := by
    have hZ : (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) ≤ (S.n2U : ℤ) + (S.n3U : ℤ) := by
      have h1 : (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) = ∑ i : Idx, ((if K.isMbad i then (1 : ℤ) else 0) + (if K.isML i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← K.mbadCnt_Z, ← K.mLCnt_Z]
      have h2 : (S.n2U : ℤ) + (S.n3U : ℤ) = ∑ i : Idx, ((if D.k i = 2 ∧ S.isU0 i then (1 : ℤ) else 0) + (if 3 ≤ D.k i ∧ S.isU0 i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← KerD45KData.n2U_Z, ← KerD45KData.n3U_Z]
      rw [h1, h2]; apply Finset.sum_le_sum; intro i _
      by_cases hU : S.isU0 i <;> by_cases hg : K.g2t.eval (BinaryIRSProfile.domain i) = 0 <;>
        by_cases hm : K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0 <;>
        simp only [KerD45KData.isMbad, KerD45KData.isML, hU, hg, hm, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, ↓reduceIte] <;>
        (try split_ifs) <;> omega
    omega
  have hmu1_d2k1 : K.mu1Cnt + K.d2k1UCnt ≤ S.n1U := by
    have hZ : (K.mu1Cnt : ℤ) + (K.d2k1UCnt : ℤ) ≤ (S.n1U : ℤ) := by
      have h1 : (K.mu1Cnt : ℤ) + (K.d2k1UCnt : ℤ) = ∑ i : Idx,
          ((if D.k i = 1 ∧ S.isU0 i ∧ ¬ K.isD1 i ∧ K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0 then (1 : ℤ) else 0) +
           (if D.k i = 1 ∧ S.isU0 i ∧ K.isD1 i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← K.mu1Cnt_Z, ← K.d2k1UCnt_Z]
      have h2 : (S.n1U : ℤ) = ∑ i : Idx, (if D.k i = 1 ∧ S.isU0 i then (1 : ℤ) else 0) := KerD45KData.n1U_Z
      rw [h1, h2]; apply Finset.sum_le_sum; intro i _
      by_cases hU : S.isU0 i <;> by_cases hD1 : K.isD1 i <;>
        by_cases hm : K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0 <;>
        simp only [hU, hD1, hm, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, ↓reduceIte] <;>
        (try split_ifs) <;> omega
    omega
  have hdmL_le_mL : K.dmLCnt ≤ K.mLCnt := by
    have hZ : (K.dmLCnt : ℤ) ≤ (K.mLCnt : ℤ) := by
      have h1 : (K.dmLCnt : ℤ) = ∑ i : Idx, ((if D.k i = 2 ∧ K.isML i ∧ K.isD1 i then (1 : ℤ) else 0) +
          (if 3 ≤ D.k i ∧ K.isML i ∧ K.isD1 i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← K.dmL2Cnt_Z, ← K.dmL3Cnt_Z]; unfold KerD45KData.dmLCnt; push_cast; rfl
      have h2 : (K.mLCnt : ℤ) = ∑ i : Idx, (if K.isML i then (1 : ℤ) else 0) := K.mLCnt_Z
      rw [h1, h2]; apply Finset.sum_le_sum; intro i _
      by_cases hU : S.isU0 i <;> by_cases hD1 : K.isD1 i <;>
        by_cases hg : K.g2t.eval (BinaryIRSProfile.domain i) = 0 <;>
        by_cases hm : K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0 <;>
        simp only [KerD45KData.isML, hU, hD1, hg, hm, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, ↓reduceIte] <;>
        (try split_ifs) <;> omega
    omega
  have hdD : S.D1.natDegree ≤ S.p.natDegree := S.D1_natDegree.symm ▸ S.D2_natDegree_le_p
  have hg1_eq := K.natDegree_g1_eq
  have hgr_eq := K.natDegree_g2rem
  have hg2b := K.g2_din2_full_bound
  have hH1_eq := K.natDegree_H1_eq
  have hResY_eq := K.natDegree_ResY_eq
  have hResY_hi := D.natDegree_ResY_le_col1
  have hResY_u := K.ResY_uncond_bound
  have hResY_eK := K.ResY_eK_bound
  have h2n3_le : S.n3U ≤ 2 * D.n3 := by linarith only [hU.2.2.1]
  have h20w_le : 20 * wY ≤ 8 * D.W_F := by linarith only [h5, hw]
  have h3w_le1 : 3 * wY ≤ D.W_F + 1 := by linarith only [h5]
  have hmL_le_s : K.mLCnt ≤ S.n2U + S.n3U + K.mbadCnt := by linarith only [hmb_mL]
  have hmb_le_s : K.mbadCnt ≤ S.n2U + S.n3U := by linarith only [hmb_mL]
  have hmu1_le_n1U : K.mu1Cnt ≤ S.n1U := by linarith only [hmu1_d2k1]
  have hK1b_Z : ((D.n2 : ℤ) - (S.n2U : ℤ)) + (2 * (D.n3 : ℤ) - (S.n3U : ℤ)) + (D.nt : ℤ) + (K.mbadCnt : ℤ) ≤ (K.K1.natDegree : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).mpr hK1b
    simp only [Nat.cast_add, Nat.cast_sub hU.2.1, Nat.cast_sub h2n3_le, Nat.cast_mul, Nat.cast_ofNat] at h; exact h
  have hM0sb_Z : ((S.n2U : ℤ) + (S.n3U : ℤ) + (K.mbadCnt : ℤ) - (K.mLCnt : ℤ)) + (K.mu1Cnt : ℤ) + (K.muExK3 : ℤ) ≤ (K.M0s.natDegree : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).mpr hM0sb
    simp only [Nat.cast_add, Nat.cast_sub hmL_le_s] at h; exact h
  have hmu_eq_Z : (mu_tot : ℤ) = (K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) := by
    dsimp [mu_tot]; rw [Nat.cast_sub (by linarith only [hM0sb]), Nat.cast_sub hmL_le_s]; push_cast; ring
  have hg2tb_Z : ((S.n2U : ℤ) + (S.n3U : ℤ) - (K.mbadCnt : ℤ)) + (K.d2k0Cnt : ℤ) + ((S.n1U : ℤ) - (K.mu1Cnt : ℤ)) +
      2 * ((K.mLCnt : ℤ) - (K.dmLCnt : ℤ)) ≤ (K.g2t.natDegree : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).mpr hg2tb
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hmb_le_s, Nat.cast_sub hmu1_le_n1U, Nat.cast_sub hdmL_le_mL] at h; exact h
  have hgr_Z : (e1_tot : ℤ) = (K.g2t.natDegree : ℤ) - ((S.n2U : ℤ) + (S.n3U : ℤ) - (K.mbadCnt : ℤ)) := by
    dsimp [e1_tot]; rw [hgr_eq, Nat.cast_sub (by linarith only [hg2tb]), Nat.cast_sub hmb_le_s]; push_cast; ring
  have hg1_Z : ((D.gj 1).natDegree : ℤ) = 2 * (K.K1.natDegree : ℤ) + (K.g2t.natDegree : ℤ) := by exact_mod_cast hg1_eq
  have hH1_Z : (S.H1.natDegree : ℤ) = 4 * (S.D1.natDegree : ℤ) + 2 * (K.M0s.natDegree : ℤ) + (K.g2t.natDegree : ℤ) := by exact_mod_cast hH1_eq
  have hResY_eq_Z : (D.ResY.natDegree : ℤ) = 4 * (S.D1.natDegree : ℤ) + 8 * (K.Lam1.natDegree : ℤ) + 10 * (K.M0s.natDegree : ℤ) + (K.g2t.natDegree : ℤ) := by
    exact_mod_cast hResY_eq
  have hResY_hi_Z : (D.ResY.natDegree : ℤ) ≤ 8 * (D.W_F : ℤ) - 20 * (wY : ℤ) + 4 + ((D.gj 2).natDegree : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).mpr hResY_hi
    simp only [Nat.cast_add, Nat.cast_sub h20w_le, Nat.cast_mul, Nat.cast_ofNat] at h; exact h
  have hResY_u_Z : 4 * (K.d2k0Cnt : ℤ) + 3 * (K.d2k1UCnt : ℤ) + 12 * (K.din2Cnt : ℤ) + 2 * (K.dmL2Cnt : ℤ) +
      (4 * (D.n1 : ℤ) - 3 * (S.n1U : ℤ)) + (16 * (D.n2 : ℤ) - 5 * (S.n2U : ℤ)) +
      (34 * (D.n3 : ℤ) - 5 * (S.n3U : ℤ)) + 18 * (D.nt : ℤ) ≤ (D.ResY.natDegree : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).mpr hResY_u
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub (show 3 * S.n1U ≤ 4 * D.n1 by linarith only [hU.1]),
      Nat.cast_sub (show 5 * S.n2U ≤ 16 * D.n2 by linarith only [hU.2.1]),
      Nat.cast_sub (show 5 * S.n3U ≤ 34 * D.n3 by linarith only [hU.2.2.1])] at h; exact h
  have hg2b_Z : 3 * (K.din2Cnt : ℤ) + (K.dmL2Cnt : ℤ) + (K.d2k1UCnt : ℤ) + (K.d2k0Cnt : ℤ) +
      (2 * (D.n3 : ℤ) - (S.n3U : ℤ)) + 2 * (D.nt : ℤ) ≤ ((D.gj 2).natDegree : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).mpr hg2b
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h2n3_le] at h; exact h
  have hmu1_d2k1_Z : (K.mu1Cnt : ℤ) + (K.d2k1UCnt : ℤ) ≤ (S.n1U : ℤ) := by exact_mod_cast hmu1_d2k1
  exact (by
      simp only [v]
      have hmL_Z : (K.mLCnt : ℤ) + 2 * (K.ntUML : ℤ) ≤ (K.Lam1.natDegree : ℤ) := by exact_mod_cast K.mL_ntUML_le_Lam1
      have h321 := K.row321_bound
      have hg1d_Z : (K.d2k0Cnt : ℤ) + (K.d2k1UCnt : ℤ) + (2 * (D.n2 : ℤ) - (S.n2U : ℤ)) +
          (4 * (D.n3 : ℤ) - (S.n3U : ℤ)) + 2 * (D.nt : ℤ) ≤ ((D.gj 1).natDegree : ℤ) := by
        have h := (Nat.cast_le (α := ℤ)).mpr K.g1_d2_bound
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sub (show S.n2U ≤ 2 * D.n2 by linarith only [hU.2.1]),
          Nat.cast_sub (show S.n3U ≤ 4 * D.n3 by linarith only [hU.2.2.1])] at h; exact h
      have hH1d_Z : 4 * (K.d2k0Cnt : ℤ) + 3 * (K.d2k1UCnt : ℤ) + (S.n1U : ℤ) + 3 * (S.n2U : ℤ) +
          3 * (S.n3U : ℤ) + 2 * (D.n3 : ℤ) + 2 * (D.nt : ℤ) ≤ (S.H1.natDegree : ℤ) := by exact_mod_cast K.H1_d2_bound
      have hLM_Z : ((D.n1 : ℤ) - (S.n1U : ℤ)) + (2 * (D.n2 : ℤ) - (S.n2U : ℤ)) + (4 * (D.n3 : ℤ) - (S.n3U : ℤ)) +
          2 * (D.nt : ℤ) ≤ (K.Lam1.natDegree : ℤ) + (K.M0s.natDegree : ℤ) := by
        have h := (Nat.cast_le (α := ℤ)).mpr K.Lam1_M0s_U_bound
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hU.1,
          Nat.cast_sub (show S.n2U ≤ 2 * D.n2 by linarith only [hU.2.1]),
          Nat.cast_sub (show S.n3U ≤ 4 * D.n3 by linarith only [hU.2.2.1])] at h; exact h
      have hKt_Z : 2 * (K.dinCnt : ℤ) + (K.dmLCnt : ℤ) + (K.mLCnt : ℤ) + ((D.n2 : ℤ) - (S.n2U : ℤ)) +
          (3 * (D.n3 : ℤ) - (S.n3U : ℤ)) + 2 * (D.nt : ℤ) ≤ (K.K1.natDegree : ℤ) + (K.Lam1.natDegree : ℤ) := by
        have h := (Nat.cast_le (α := ℤ)).mpr K.K_tot_bound
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hU.2.1,
          Nat.cast_sub (show S.n3U ≤ 3 * D.n3 by linarith only [hU.2.2.1])] at h; exact h
      have hg2l_Z : ((D.gj 2).natDegree : ℤ) ≤ (D.W_F : ℤ) + 1 - 5 * (wY : ℤ) := by
        have h := (Nat.cast_le (α := ℤ)).mpr (D.natDegree_gj_le 2)
        simp only [Fin.val_two, Nat.cast_sub h5, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h; exact h
      have hg1l_Z : ((D.gj 1).natDegree : ℤ) ≤ (D.W_F : ℤ) + 1 - 3 * (wY : ℤ) := by
        have h := (Nat.cast_le (α := ℤ)).mpr (D.natDegree_gj_le 1)
        simp only [Fin.val_one, Nat.cast_sub h3w_le1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h; exact h
      have h338_Z : 2 * (5 * (S.p.natDegree : ℤ) - 2 * (S.D1.natDegree : ℤ) + (K.K1.natDegree : ℤ) + (K.Lam1.natDegree : ℤ)) ≤
          ((D.gj 2).natDegree : ℤ) + ((D.gj 1).natDegree : ℤ) := by
        have h := (Nat.cast_le (α := ℤ)).mpr K.row338_bound
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sub (show 2 * S.D1.natDegree ≤ 5 * S.p.natDegree by linarith only [hdD])] at h; exact h
      have h339 := K.row339_bound
      have h340 := K.row340_bound
      have hResY_eK' : 4 * (K.d2k0Cnt : ℤ) + 3 * (K.d2k1UCnt : ℤ) + 20 * (K.din2Cnt : ℤ) + 10 * (K.dmL2Cnt : ℤ) -
          8 * (eK_cnt : ℤ) + (4 * (D.n1 : ℤ) - 3 * (S.n1U : ℤ)) + (16 * (D.n2 : ℤ) - 5 * (S.n2U : ℤ)) +
          (34 * (D.n3 : ℤ) - 5 * (S.n3U : ℤ)) + 18 * (D.nt : ℤ) ≤ (D.ResY.natDegree : ℤ) := hResY_eK
      have hmu1_Z' : (K.mu1Cnt : ℤ) ≤ (S.n1U : ℤ) := Nat.cast_le.mpr hmu1_le_n1U
      have hdmL_Z' : (K.dmLCnt : ℤ) ≤ (K.mLCnt : ℤ) := Nat.cast_le.mpr hdmL_le_mL
      refine ⟨by linarith only [hmL_Z], by linarith only [hmu1_d2k1_Z], by linarith only [hM0sb_Z, hmu_eq_Z],
              by linarith only [h321],
              by linarith only [hg2tb_Z, hgr_Z, hmu1_d2k1_Z],
              by linarith only [hg2tb_Z, hgr_Z],
              by linarith only [hg1d_Z], by exact_mod_cast K.g2_din_bound, by linarith only [hg2b_Z],
              by linarith only [hResY_u_Z, hResY_hi_Z],
              by linarith only [hResY_eK', hResY_hi_Z],
              by linarith only [hResY_eq_Z, hg1_Z, hResY_hi_Z],
              by linarith only [hResY_u_Z, hResY_eq_Z, hg1_Z],
              by linarith only [hResY_eK', hResY_eq_Z, hg1_Z],
              by linarith only [hH1d_Z, hH1_Z, hg1_Z],
              by linarith only [hLM_Z],
              by linarith only [hKt_Z],
              by linarith only [hg2l_Z],
              by linarith only [hg1_Z, hK1b_Z, hg2tb_Z, Nat.cast_nonneg (α := ℤ) K.d2k0Cnt, hmu1_Z', hdmL_Z'],
              by linarith only [hg1l_Z],
              by push_cast; linarith only [h338_Z],
              by push_cast; linarith only [h339],
              by linarith only [h340],
              by exact_mod_cast S.aU_sum_le_UP⟩)

end B6402Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402Table4KPart9

-- merged module Binary6402Table4KPart10
section Merged_Binary6402Table4KPart10

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6402T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4K

open B6401Params hiding A
open B6402HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6402IntFarkas B6402T4Rows B6401Char2ODE B6402Table4Common B6402Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index


open scoped Classical
def conditions_hR_nat (v : Fin 48 → ℕ) (br : T4BBranch) (WF : ℕ) : Prop :=
  (br.rGt = true → (v ⟨9, by decide⟩ : ℤ) + (wY : ℤ) ≤ (v ⟨14, by decide⟩ : ℤ) ∧ (v ⟨15, by decide⟩ : ℤ) = (v ⟨14, by decide⟩ : ℤ)) ∧
      (br.rGt = false → (v ⟨14, by decide⟩ : ℤ) ≤ (v ⟨9, by decide⟩ : ℤ) + (wY : ℤ) ∧ (v ⟨15, by decide⟩ : ℤ) ≤ (v ⟨9, by decide⟩ : ℤ) + (wY : ℤ))
theorem geometry_hR_nat {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (c0 c1 : Fld) (L : Fld[X]) (hc0 : c0≠0)
    (hNdom_eq : Ndom=C c0*X+C c1*X^2+L^4) (hNdom_deg : Ndom.natDegree=N)
    (hL4 : 4*L.natDegree=N) (hd1 : Ndom.derivative=C c0) :
  conditions_hR_nat (geometryVec S K) (geometryBranch S K c0 c1) D.W_F := by
  classical
  let eK_cnt : ℕ := K.K1.natDegree - ((D.n2 - S.n2U) + (2 * D.n3 - S.n3U) + D.nt)
  let m_tot : ℕ := D.n0 + (D.n1 - S.n1U) + (D.n2 - S.n2U) + (D.n3 - S.n3U)
  let mu_tot : ℕ := K.M0s.natDegree - (S.n2U + S.n3U + K.mbadCnt - K.mLCnt)
  let e1_tot : ℕ := K.g2rem.natDegree
  let N1_deg : ℕ := S.n1U + K.dmLCnt
  let H_rem_deg : ℕ := K.Hrem.natDegree
  let M0_eff_deg : ℕ := D.n0 + D.n1 + (D.n2 - S.n2U) + (D.n3 - S.n3U) + K.mbadCnt
  let g4_rem : ℕ := (D.gj 2).natDegree - (K.d2k0Cnt + K.d2k1UCnt + (2 * D.n3 - S.n3U) + 2 * D.nt)
  let v : Fin 48 → ℕ := fun j =>
    match j.val with
    | 0 => D.n0 | 1 => D.n1 | 2 => D.n2 | 3 => D.n3 | 4 => D.nt
    | 5 => D.a0 | 6 => D.a1 | 7 => D.a2 | 8 => D.a3
    | 9 => 2 * S.p.natDegree | 10 => K.K1.natDegree | 11 => (D.gj 2).natDegree | 12 => (D.gj 1).natDegree
    | 13 => K.M0s.natDegree | 14 => S.R.natDegree | 15 => S.UP.natDegree | 16 => K.Lam1.natDegree
    | 17 => S.D1.natDegree | 18 => S.n1U | 19 => S.n2U | 20 => S.n3U | 21 => S.ntU
    | 22 => S.a1U | 23 => S.a2U | 24 => S.a3U | 25 => eK_cnt
    | 26 => K.mbadCnt | 27 => K.mLCnt | 28 => m_tot | 29 => mu_tot
    | 30 => e1_tot | 31 => K.dinCnt | 32 => K.d2k1UCnt | 33 => K.d2k0Cnt
    | 34 => K.dmLCnt | 35 => N1_deg | 36 => H_rem_deg | 37 => M0_eff_deg
    | 38 => g4_rem | 39 => K.mu1Cnt | 40 => K.muExK3
    | 41 => K.ntUNorm | 42 => K.ntUMbad | 43 => K.ntUML
    | 44 => K.din2Cnt | 45 => K.din3Cnt | 46 => K.dmL2Cnt | _ => K.dmL3Cnt
  let x : Fin 49 → ℚ := t4bVec v D.W_F
  let rGt : Bool := decide (2 * S.p.natDegree + wY < S.R.natDegree)
  let vCancel : Bool := decide (S.M20 = 0 ∨ S.M20.natDegree < (K.Lam1 * K.M0s).natDegree)
  let q1Case : ℕ :=
    if S.H1.natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1 then 0
    else if S.H1.natDegree ≤ 4 * S.p.natDegree + 2 * S.R.natDegree + (D.gj 1).natDegree then 1
    else 2
  let odeHolds : Prop := zRaw c0 c1 K.Hrem K.Qpoly = 0
  let isW2a1 : Prop :=
    3 * (N : ℤ) + 2 * ((D.gj 2).natDegree : ℤ) - 2 * (K.M0s.natDegree : ℤ) - 2 * (K.Lam1.natDegree : ℤ) -
      10 * (S.p.natDegree : ℤ) + 4 * (S.D1.natDegree : ℤ) ≤
      4 * ((D.n0 : ℤ) + (D.n1 : ℤ) - (S.n1U : ℤ)) + 4 * (K.mbadCnt : ℤ) -
      4 * ((D.n2 : ℤ) - (S.n2U : ℤ) + (D.n3 : ℤ) - (S.n3U : ℤ)) - 4 * (S.n3U : ℤ) -
      4 * ((K.mLCnt : ℤ) - (K.dmLCnt : ℤ)) +
      4 * ((K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) - (K.mu1Cnt : ℤ)) +
      4 * (K.Lam1.natDegree : ℤ) + 4 * (K.dinCnt : ℤ) +
      4 * ((S.D1.natDegree : ℤ) - (K.dinCnt : ℤ) - (K.dmLCnt : ℤ)) -
      2 * (2 * (S.ntU : ℤ)) - 2 * (2 * ((D.nt : ℤ) - (S.ntU : ℤ)))
  let odeCase : ℕ :=
    if odeHolds then
      if K.HK.derivative = 0 then 0
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then
        if isW2a1 then 1 else 2
      else 3
    else
      if K.HK.derivative = 0 then 4
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then 5
      else 6
  let br : T4BBranch := ⟨rGt, vCancel, q1Case, odeCase⟩
  change conditions_hR_nat v br D.W_F
  unfold conditions_hR_nat
  exact ⟨fun hrt => by
        have hr : 2 * S.p.natDegree + wY < S.R.natDegree := by simpa [br, rGt] using hrt
        have hUP := S.natDegree_UP_eq_of_gt hr
        dsimp [v]; push_cast
        have h1 : 2 * (S.p.natDegree : ℤ) + (wY : ℤ) < (S.R.natDegree : ℤ) := by exact_mod_cast hr
        have h2 : (S.UP.natDegree : ℤ) = (S.R.natDegree : ℤ) := by exact_mod_cast hUP
        exact ⟨by linarith only [h1], h2⟩,
     fun hrf => by
        have hle : S.R.natDegree ≤ 2 * S.p.natDegree + wY := by
          have : ¬ (2 * S.p.natDegree + wY < S.R.natDegree) := by simpa [br, rGt] using hrf
          exact Nat.le_of_not_lt this
        have hUP := S.natDegree_UP_le_of_le hle
        dsimp [v]; push_cast
        exact ⟨by exact_mod_cast hle, by exact_mod_cast hUP⟩⟩

end B6402Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402Table4KPart10

-- merged module Binary6402Table4KPart11
section Merged_Binary6402Table4KPart11

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6402T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4K

open B6401Params hiding A
open B6402HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6402IntFarkas B6402T4Rows B6401Char2ODE B6402Table4Common B6402Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index


open scoped Classical
def conditions_hV_nat (v : Fin 48 → ℕ) (br : T4BBranch) (WF : ℕ) : Prop :=
  (br.vCancel = true → (v ⟨13, by decide⟩ : ℤ) - (v ⟨9, by decide⟩ : ℤ) - (v ⟨10, by decide⟩ : ℤ) - (v ⟨14, by decide⟩ : ℤ) + 2 * (v ⟨17, by decide⟩ : ℤ) = 0) ∧
      (br.vCancel = false →
        (2 * (v ⟨9, by decide⟩ : ℤ) - 2 * (v ⟨11, by decide⟩ : ℤ) + 4 * (v ⟨13, by decide⟩ : ℤ) + 4 * (v ⟨16, by decide⟩ : ℤ) ≤ 2 * (WF : ℤ) - 2 * (wY : ℤ)) ∧
        (2 * (v ⟨13, by decide⟩ : ℤ) + 2 * (v ⟨16, by decide⟩ : ℤ) + (v ⟨15, by decide⟩ : ℤ) ≤ 2 * (WF : ℤ) - 5 * (wY : ℤ) + 1))
theorem geometry_hV_nat {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (c0 c1 : Fld) (L : Fld[X]) (hc0 : c0≠0)
    (hNdom_eq : Ndom=C c0*X+C c1*X^2+L^4) (hNdom_deg : Ndom.natDegree=N)
    (hL4 : 4*L.natDegree=N) (hd1 : Ndom.derivative=C c0) :
  conditions_hV_nat (geometryVec S K) (geometryBranch S K c0 c1) D.W_F := by
  classical
  let eK_cnt : ℕ := K.K1.natDegree - ((D.n2 - S.n2U) + (2 * D.n3 - S.n3U) + D.nt)
  let m_tot : ℕ := D.n0 + (D.n1 - S.n1U) + (D.n2 - S.n2U) + (D.n3 - S.n3U)
  let mu_tot : ℕ := K.M0s.natDegree - (S.n2U + S.n3U + K.mbadCnt - K.mLCnt)
  let e1_tot : ℕ := K.g2rem.natDegree
  let N1_deg : ℕ := S.n1U + K.dmLCnt
  let H_rem_deg : ℕ := K.Hrem.natDegree
  let M0_eff_deg : ℕ := D.n0 + D.n1 + (D.n2 - S.n2U) + (D.n3 - S.n3U) + K.mbadCnt
  let g4_rem : ℕ := (D.gj 2).natDegree - (K.d2k0Cnt + K.d2k1UCnt + (2 * D.n3 - S.n3U) + 2 * D.nt)
  let v : Fin 48 → ℕ := fun j =>
    match j.val with
    | 0 => D.n0 | 1 => D.n1 | 2 => D.n2 | 3 => D.n3 | 4 => D.nt
    | 5 => D.a0 | 6 => D.a1 | 7 => D.a2 | 8 => D.a3
    | 9 => 2 * S.p.natDegree | 10 => K.K1.natDegree | 11 => (D.gj 2).natDegree | 12 => (D.gj 1).natDegree
    | 13 => K.M0s.natDegree | 14 => S.R.natDegree | 15 => S.UP.natDegree | 16 => K.Lam1.natDegree
    | 17 => S.D1.natDegree | 18 => S.n1U | 19 => S.n2U | 20 => S.n3U | 21 => S.ntU
    | 22 => S.a1U | 23 => S.a2U | 24 => S.a3U | 25 => eK_cnt
    | 26 => K.mbadCnt | 27 => K.mLCnt | 28 => m_tot | 29 => mu_tot
    | 30 => e1_tot | 31 => K.dinCnt | 32 => K.d2k1UCnt | 33 => K.d2k0Cnt
    | 34 => K.dmLCnt | 35 => N1_deg | 36 => H_rem_deg | 37 => M0_eff_deg
    | 38 => g4_rem | 39 => K.mu1Cnt | 40 => K.muExK3
    | 41 => K.ntUNorm | 42 => K.ntUMbad | 43 => K.ntUML
    | 44 => K.din2Cnt | 45 => K.din3Cnt | 46 => K.dmL2Cnt | _ => K.dmL3Cnt
  let x : Fin 49 → ℚ := t4bVec v D.W_F
  let rGt : Bool := decide (2 * S.p.natDegree + wY < S.R.natDegree)
  let vCancel : Bool := decide (S.M20 = 0 ∨ S.M20.natDegree < (K.Lam1 * K.M0s).natDegree)
  let q1Case : ℕ :=
    if S.H1.natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1 then 0
    else if S.H1.natDegree ≤ 4 * S.p.natDegree + 2 * S.R.natDegree + (D.gj 1).natDegree then 1
    else 2
  let odeHolds : Prop := zRaw c0 c1 K.Hrem K.Qpoly = 0
  let isW2a1 : Prop :=
    3 * (N : ℤ) + 2 * ((D.gj 2).natDegree : ℤ) - 2 * (K.M0s.natDegree : ℤ) - 2 * (K.Lam1.natDegree : ℤ) -
      10 * (S.p.natDegree : ℤ) + 4 * (S.D1.natDegree : ℤ) ≤
      4 * ((D.n0 : ℤ) + (D.n1 : ℤ) - (S.n1U : ℤ)) + 4 * (K.mbadCnt : ℤ) -
      4 * ((D.n2 : ℤ) - (S.n2U : ℤ) + (D.n3 : ℤ) - (S.n3U : ℤ)) - 4 * (S.n3U : ℤ) -
      4 * ((K.mLCnt : ℤ) - (K.dmLCnt : ℤ)) +
      4 * ((K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) - (K.mu1Cnt : ℤ)) +
      4 * (K.Lam1.natDegree : ℤ) + 4 * (K.dinCnt : ℤ) +
      4 * ((S.D1.natDegree : ℤ) - (K.dinCnt : ℤ) - (K.dmLCnt : ℤ)) -
      2 * (2 * (S.ntU : ℤ)) - 2 * (2 * ((D.nt : ℤ) - (S.ntU : ℤ)))
  let odeCase : ℕ :=
    if odeHolds then
      if K.HK.derivative = 0 then 0
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then
        if isW2a1 then 1 else 2
      else 3
    else
      if K.HK.derivative = 0 then 4
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then 5
      else 6
  let br : T4BBranch := ⟨rGt, vCancel, q1Case, odeCase⟩
  change conditions_hV_nat v br D.W_F
  unfold conditions_hV_nat
  have h5 := D.hWF_lo
  have hw := D.hwY_pos
  have hw_le_WF : wY ≤ D.W_F := by linarith only [h5, hw]
  have h5w_le2 : 5 * wY ≤ 2 * D.W_F := by linarith only [h5, hw]
  exact ⟨fun hvt => by
        have hvc : S.M20 = 0 ∨ S.M20.natDegree < (K.Lam1 * K.M0s).natDegree := by simpa [br, vCancel] using hvt
        have hsum_M0 : K.Lam1 * K.M0s = S.M20 + S.D2 * K.p1 ^ 2 * K.q1 * K.K1 * K.Lam1 := by
          rw [K.hM0s_def, mul_add, ← K.hM20_fac]; ring
        have hq1_ne : K.q1 ≠ 0 := by
          intro hq0; rw [hq0] at hsum_M0; simp only [mul_zero, zero_mul, add_zero] at hsum_M0
          rcases hvc with h0 | hlt
          · rw [h0] at hsum_M0; exact mul_ne_zero K.hLam1_ne K.hM0s_ne hsum_M0
          · rw [hsum_M0] at hlt; exact lt_irrefl _ hlt
        have hR_deg : S.R.natDegree = S.D1.natDegree + K.q1.natDegree := by
          rw [← S.natDegree_q_eq_R, K.hq_fac, natDegree_mul S.D2_ne_zero hq1_ne, ← S.D1_natDegree]
        have hB_deg : (S.D2 * K.p1 ^ 2 * K.q1 * K.K1 * K.Lam1).natDegree =
            S.D1.natDegree + 2 * K.p1.natDegree + K.q1.natDegree + K.K1.natDegree + K.Lam1.natDegree := by
          rw [natDegree_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero S.D2_ne_zero (pow_ne_zero 2 K.hp1_ne)) hq1_ne) K.hK1_ne) K.hLam1_ne,
            natDegree_mul (mul_ne_zero (mul_ne_zero S.D2_ne_zero (pow_ne_zero 2 K.hp1_ne)) hq1_ne) K.hK1_ne,
            natDegree_mul (mul_ne_zero S.D2_ne_zero (pow_ne_zero 2 K.hp1_ne)) hq1_ne,
            natDegree_mul S.D2_ne_zero (pow_ne_zero 2 K.hp1_ne), natDegree_pow, ← S.D1_natDegree]
        have hdeg_eq : (K.Lam1 * K.M0s).natDegree = (S.D2 * K.p1 ^ 2 * K.q1 * K.K1 * K.Lam1).natDegree := by
          rcases hvc with h0 | hlt
          · rw [hsum_M0, h0, zero_add]
          · have hltB : S.M20.natDegree < (S.D2 * K.p1 ^ 2 * K.q1 * K.K1 * K.Lam1).natDegree := by
              have hle := natDegree_add_le S.M20 (S.D2 * K.p1 ^ 2 * K.q1 * K.K1 * K.Lam1)
              rw [← hsum_M0] at hle
              rcases max_cases S.M20.natDegree (S.D2 * K.p1 ^ 2 * K.q1 * K.K1 * K.Lam1).natDegree with ⟨hm, _⟩ | ⟨hm, _⟩
              · rw [hm] at hle; exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)
              · rw [hm] at hle; exact lt_of_lt_of_le hlt hle
            rw [hsum_M0, natDegree_add_eq_right_of_natDegree_lt hltB]
        rw [natDegree_mul K.hLam1_ne K.hM0s_ne, hB_deg] at hdeg_eq
        have hp_Z : (S.p.natDegree : ℤ) = (S.D1.natDegree : ℤ) + (K.p1.natDegree : ℤ) := by exact_mod_cast K.natDegree_p_eq
        have hR_Z : (S.R.natDegree : ℤ) = (S.D1.natDegree : ℤ) + (K.q1.natDegree : ℤ) := by exact_mod_cast hR_deg
        have hd_Z : (K.Lam1.natDegree : ℤ) + (K.M0s.natDegree : ℤ) =
            (S.D1.natDegree : ℤ) + 2 * (K.p1.natDegree : ℤ) + (K.q1.natDegree : ℤ) + (K.K1.natDegree : ℤ) + (K.Lam1.natDegree : ℤ) := by
          exact_mod_cast hdeg_eq
        dsimp [v]; push_cast; linarith only [hp_Z, hR_Z, hd_Z],
     fun hvf => by
        have hvc : ¬ (S.M20 = 0 ∨ S.M20.natDegree < (K.Lam1 * K.M0s).natDegree) := by simpa [br, vCancel] using hvf
        push Not at hvc
        rw [natDegree_mul K.hLam1_ne K.hM0s_ne] at hvc
        have h20 := S.two_mul_natDegree_p_mul_M20_le_with_g2
        rw [natDegree_mul S.hp hvc.1] at h20
        have hUP := S.natDegree_UP_mul_M20_le
        rw [natDegree_mul S.UP_ne_zero (mt (comp_X_sq_eq_zero_iff S.M20).mp hvc.1), natDegree_comp_X_sq] at hUP
        have hvc_Z : (K.Lam1.natDegree : ℤ) + (K.M0s.natDegree : ℤ) ≤ (S.M20.natDegree : ℤ) := by exact_mod_cast hvc.2
        have h20_Z : 2 * ((S.p.natDegree : ℤ) + (S.M20.natDegree : ℤ)) ≤ (D.W_F : ℤ) - (wY : ℤ) + ((D.gj 2).natDegree : ℤ) := by
          have h := (Nat.cast_le (α := ℤ)).mpr h20
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hw_le_WF] at h; exact h
        have hUP_Z : (S.UP.natDegree : ℤ) + 2 * (S.M20.natDegree : ℤ) ≤ 2 * (D.W_F : ℤ) - 5 * (wY : ℤ) + 1 := by
          have h := (Nat.cast_le (α := ℤ)).mpr hUP
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h5w_le2] at h; exact h
        dsimp [v]; push_cast; exact ⟨by linarith only [hvc_Z, h20_Z], by linarith only [hvc_Z, hUP_Z]⟩⟩

end B6402Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402Table4KPart11

-- merged module Binary6402Table4KPart12
section Merged_Binary6402Table4KPart12

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6402T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4K

open B6401Params hiding A
open B6402HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6402IntFarkas B6402T4Rows B6401Char2ODE B6402Table4Common B6402Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index


open scoped Classical
def conditions_hQ1_nat (v : Fin 48 → ℕ) (br : T4BBranch) (WF : ℕ) : Prop :=
  (br.q1Case = 0 → -4 * (v ⟨9, by decide⟩ : ℤ) + 4 * (v ⟨17, by decide⟩ : ℤ) - 2 * (v ⟨10, by decide⟩ : ℤ) + (v ⟨12, by decide⟩ : ℤ) + 2 * (v ⟨13, by decide⟩ : ℤ) ≤ (WF : ℤ) - (wY : ℤ) + 1) ∧
      (br.q1Case = 1 → -2 * (v ⟨9, by decide⟩ : ℤ) + 4 * (v ⟨17, by decide⟩ : ℤ) - 2 * (v ⟨10, by decide⟩ : ℤ) + 2 * (v ⟨13, by decide⟩ : ℤ) - 2 * (v ⟨14, by decide⟩ : ℤ) ≤ 0) ∧
      (br.q1Case ≠ 0 → br.q1Case ≠ 1 → -2 * (v ⟨10, by decide⟩ : ℤ) + 4 * (v ⟨17, by decide⟩ : ℤ) - (v ⟨11, by decide⟩ : ℤ) + (v ⟨12, by decide⟩ : ℤ) + 2 * (v ⟨13, by decide⟩ : ℤ) - 4 * (v ⟨14, by decide⟩ : ℤ) ≤ 0)
theorem geometry_hQ1_nat {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (c0 c1 : Fld) (L : Fld[X]) (hc0 : c0≠0)
    (hNdom_eq : Ndom=C c0*X+C c1*X^2+L^4) (hNdom_deg : Ndom.natDegree=N)
    (hL4 : 4*L.natDegree=N) (hd1 : Ndom.derivative=C c0) :
  conditions_hQ1_nat (geometryVec S K) (geometryBranch S K c0 c1) D.W_F := by
  classical
  let eK_cnt : ℕ := K.K1.natDegree - ((D.n2 - S.n2U) + (2 * D.n3 - S.n3U) + D.nt)
  let m_tot : ℕ := D.n0 + (D.n1 - S.n1U) + (D.n2 - S.n2U) + (D.n3 - S.n3U)
  let mu_tot : ℕ := K.M0s.natDegree - (S.n2U + S.n3U + K.mbadCnt - K.mLCnt)
  let e1_tot : ℕ := K.g2rem.natDegree
  let N1_deg : ℕ := S.n1U + K.dmLCnt
  let H_rem_deg : ℕ := K.Hrem.natDegree
  let M0_eff_deg : ℕ := D.n0 + D.n1 + (D.n2 - S.n2U) + (D.n3 - S.n3U) + K.mbadCnt
  let g4_rem : ℕ := (D.gj 2).natDegree - (K.d2k0Cnt + K.d2k1UCnt + (2 * D.n3 - S.n3U) + 2 * D.nt)
  let v : Fin 48 → ℕ := fun j =>
    match j.val with
    | 0 => D.n0 | 1 => D.n1 | 2 => D.n2 | 3 => D.n3 | 4 => D.nt
    | 5 => D.a0 | 6 => D.a1 | 7 => D.a2 | 8 => D.a3
    | 9 => 2 * S.p.natDegree | 10 => K.K1.natDegree | 11 => (D.gj 2).natDegree | 12 => (D.gj 1).natDegree
    | 13 => K.M0s.natDegree | 14 => S.R.natDegree | 15 => S.UP.natDegree | 16 => K.Lam1.natDegree
    | 17 => S.D1.natDegree | 18 => S.n1U | 19 => S.n2U | 20 => S.n3U | 21 => S.ntU
    | 22 => S.a1U | 23 => S.a2U | 24 => S.a3U | 25 => eK_cnt
    | 26 => K.mbadCnt | 27 => K.mLCnt | 28 => m_tot | 29 => mu_tot
    | 30 => e1_tot | 31 => K.dinCnt | 32 => K.d2k1UCnt | 33 => K.d2k0Cnt
    | 34 => K.dmLCnt | 35 => N1_deg | 36 => H_rem_deg | 37 => M0_eff_deg
    | 38 => g4_rem | 39 => K.mu1Cnt | 40 => K.muExK3
    | 41 => K.ntUNorm | 42 => K.ntUMbad | 43 => K.ntUML
    | 44 => K.din2Cnt | 45 => K.din3Cnt | 46 => K.dmL2Cnt | _ => K.dmL3Cnt
  let x : Fin 49 → ℚ := t4bVec v D.W_F
  let rGt : Bool := decide (2 * S.p.natDegree + wY < S.R.natDegree)
  let vCancel : Bool := decide (S.M20 = 0 ∨ S.M20.natDegree < (K.Lam1 * K.M0s).natDegree)
  let q1Case : ℕ :=
    if S.H1.natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1 then 0
    else if S.H1.natDegree ≤ 4 * S.p.natDegree + 2 * S.R.natDegree + (D.gj 1).natDegree then 1
    else 2
  let odeHolds : Prop := zRaw c0 c1 K.Hrem K.Qpoly = 0
  let isW2a1 : Prop :=
    3 * (N : ℤ) + 2 * ((D.gj 2).natDegree : ℤ) - 2 * (K.M0s.natDegree : ℤ) - 2 * (K.Lam1.natDegree : ℤ) -
      10 * (S.p.natDegree : ℤ) + 4 * (S.D1.natDegree : ℤ) ≤
      4 * ((D.n0 : ℤ) + (D.n1 : ℤ) - (S.n1U : ℤ)) + 4 * (K.mbadCnt : ℤ) -
      4 * ((D.n2 : ℤ) - (S.n2U : ℤ) + (D.n3 : ℤ) - (S.n3U : ℤ)) - 4 * (S.n3U : ℤ) -
      4 * ((K.mLCnt : ℤ) - (K.dmLCnt : ℤ)) +
      4 * ((K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) - (K.mu1Cnt : ℤ)) +
      4 * (K.Lam1.natDegree : ℤ) + 4 * (K.dinCnt : ℤ) +
      4 * ((S.D1.natDegree : ℤ) - (K.dinCnt : ℤ) - (K.dmLCnt : ℤ)) -
      2 * (2 * (S.ntU : ℤ)) - 2 * (2 * ((D.nt : ℤ) - (S.ntU : ℤ)))
  let odeCase : ℕ :=
    if odeHolds then
      if K.HK.derivative = 0 then 0
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then
        if isW2a1 then 1 else 2
      else 3
    else
      if K.HK.derivative = 0 then 4
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then 5
      else 6
  let br : T4BBranch := ⟨rGt, vCancel, q1Case, odeCase⟩
  change conditions_hQ1_nat v br D.W_F
  unfold conditions_hQ1_nat
  have h5 := D.hWF_lo
  have hw := D.hwY_pos
  have hg1_eq := K.natDegree_g1_eq
  have hH1_eq := K.natDegree_H1_eq
  have hw_le_WF : wY ≤ D.W_F := by linarith only [h5, hw]
  have hg1_Z : ((D.gj 1).natDegree : ℤ) = 2 * (K.K1.natDegree : ℤ) + (K.g2t.natDegree : ℤ) := by exact_mod_cast hg1_eq
  have hH1_Z : (S.H1.natDegree : ℤ) = 4 * (S.D1.natDegree : ℤ) + 2 * (K.M0s.natDegree : ℤ) + (K.g2t.natDegree : ℤ) := by exact_mod_cast hH1_eq
  exact ⟨fun hq0 => by
        have h0 : S.H1.natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1 := by
          dsimp [br, q1Case] at hq0; split_ifs at hq0 with c1 c2 <;> first | exact c1 | cases hq0
        have h0_Z : (S.H1.natDegree : ℤ) ≤ 8 * (S.p.natDegree : ℤ) + (D.W_F : ℤ) - (wY : ℤ) + 1 := by
          have h := (Nat.cast_le (α := ℤ)).mpr h0
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
            Nat.cast_sub (show wY ≤ 8 * S.p.natDegree + D.W_F by linarith only [hw_le_WF])] at h; exact h
        dsimp [v]; push_cast; linarith only [h0_Z, hH1_Z, hg1_Z],
     fun hq1 => by
        have h1 : S.H1.natDegree ≤ 4 * S.p.natDegree + 2 * S.R.natDegree + (D.gj 1).natDegree := by
          dsimp [br, q1Case] at hq1; split_ifs at hq1 with c1 c2 <;> first | exact c2 | cases hq1
        have h1_Z : (S.H1.natDegree : ℤ) ≤ 4 * (S.p.natDegree : ℤ) + 2 * (S.R.natDegree : ℤ) + ((D.gj 1).natDegree : ℤ) := by
          exact_mod_cast h1
        dsimp [v]; push_cast; linarith only [h1_Z, hH1_Z, hg1_Z],
     fun hq0 hq1 => by
        have h01 : ¬ (S.H1.natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1) ∧
            ¬ (S.H1.natDegree ≤ 4 * S.p.natDegree + 2 * S.R.natDegree + (D.gj 1).natDegree) := by
          dsimp [br, q1Case] at hq0 hq1; split_ifs at hq0 hq1 with c1 c2
          · exact absurd rfl hq0
          · exact absurd rfl hq1
          · exact ⟨c1, c2⟩
        have h2 : S.H1.natDegree ≤ 4 * S.R.natDegree + (D.gj 2).natDegree := by
          rcases KerD45KData.q1_trichotomy (S := S) with ha | hb | hc
          · exact absurd ha h01.1
          · exact absurd hb h01.2
          · exact hc
        have h2_Z : (S.H1.natDegree : ℤ) ≤ 4 * (S.R.natDegree : ℤ) + ((D.gj 2).natDegree : ℤ) := by exact_mod_cast h2
        simp only [v]; push_cast; linarith only [h2_Z, hH1_Z, hg1_Z]⟩

end B6402Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402Table4KPart12

-- merged module Binary6402Table4KPart13
section Merged_Binary6402Table4KPart13

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6402T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4K

open B6401Params hiding A
open B6402HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6402IntFarkas B6402T4Rows B6401Char2ODE B6402Table4Common B6402Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index


open scoped Classical
def conditions_ode0 (v : Fin 48 → ℕ) (br : T4BBranch) (WF : ℕ) : Prop :=
  (br.odeCase < 4 →
        ((v ⟨1, by decide⟩ : ℤ) - (v ⟨32, by decide⟩ : ℤ) + 2 * (v ⟨2, by decide⟩ : ℤ) - (v ⟨19, by decide⟩ : ℤ) + 4 * (v ⟨3, by decide⟩ : ℤ) - (v ⟨20, by decide⟩ : ℤ) + 2 * (v ⟨4, by decide⟩ : ℤ) - (v ⟨16, by decide⟩ : ℤ) - (v ⟨13, by decide⟩ : ℤ) ≤ 0) ∧
        ((v ⟨1, by decide⟩ : ℤ) + (v ⟨27, by decide⟩ : ℤ) - (v ⟨32, by decide⟩ : ℤ) - (v ⟨16, by decide⟩ : ℤ) - (v ⟨29, by decide⟩ : ℤ) ≤ 0) ∧
        (2 * ((v ⟨11, by decide⟩ : ℤ) - (v ⟨30, by decide⟩ : ℤ)) ≤ r15Rhs row0A_2 v))
theorem geometry_ode0 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (c0 c1 : Fld) (L : Fld[X]) (hc0 : c0≠0)
    (hNdom_eq : Ndom=C c0*X+C c1*X^2+L^4) (hNdom_deg : Ndom.natDegree=N)
    (hL4 : 4*L.natDegree=N) (hd1 : Ndom.derivative=C c0) :
  conditions_ode0 (geometryVec S K) (geometryBranch S K c0 c1) D.W_F := by
  classical
  let eK_cnt : ℕ := K.K1.natDegree - ((D.n2 - S.n2U) + (2 * D.n3 - S.n3U) + D.nt)
  let m_tot : ℕ := D.n0 + (D.n1 - S.n1U) + (D.n2 - S.n2U) + (D.n3 - S.n3U)
  let mu_tot : ℕ := K.M0s.natDegree - (S.n2U + S.n3U + K.mbadCnt - K.mLCnt)
  let e1_tot : ℕ := K.g2rem.natDegree
  let N1_deg : ℕ := S.n1U + K.dmLCnt
  let H_rem_deg : ℕ := K.Hrem.natDegree
  let M0_eff_deg : ℕ := D.n0 + D.n1 + (D.n2 - S.n2U) + (D.n3 - S.n3U) + K.mbadCnt
  let g4_rem : ℕ := (D.gj 2).natDegree - (K.d2k0Cnt + K.d2k1UCnt + (2 * D.n3 - S.n3U) + 2 * D.nt)
  let v : Fin 48 → ℕ := fun j =>
    match j.val with
    | 0 => D.n0 | 1 => D.n1 | 2 => D.n2 | 3 => D.n3 | 4 => D.nt
    | 5 => D.a0 | 6 => D.a1 | 7 => D.a2 | 8 => D.a3
    | 9 => 2 * S.p.natDegree | 10 => K.K1.natDegree | 11 => (D.gj 2).natDegree | 12 => (D.gj 1).natDegree
    | 13 => K.M0s.natDegree | 14 => S.R.natDegree | 15 => S.UP.natDegree | 16 => K.Lam1.natDegree
    | 17 => S.D1.natDegree | 18 => S.n1U | 19 => S.n2U | 20 => S.n3U | 21 => S.ntU
    | 22 => S.a1U | 23 => S.a2U | 24 => S.a3U | 25 => eK_cnt
    | 26 => K.mbadCnt | 27 => K.mLCnt | 28 => m_tot | 29 => mu_tot
    | 30 => e1_tot | 31 => K.dinCnt | 32 => K.d2k1UCnt | 33 => K.d2k0Cnt
    | 34 => K.dmLCnt | 35 => N1_deg | 36 => H_rem_deg | 37 => M0_eff_deg
    | 38 => g4_rem | 39 => K.mu1Cnt | 40 => K.muExK3
    | 41 => K.ntUNorm | 42 => K.ntUMbad | 43 => K.ntUML
    | 44 => K.din2Cnt | 45 => K.din3Cnt | 46 => K.dmL2Cnt | _ => K.dmL3Cnt
  let x : Fin 49 → ℚ := t4bVec v D.W_F
  let rGt : Bool := decide (2 * S.p.natDegree + wY < S.R.natDegree)
  let vCancel : Bool := decide (S.M20 = 0 ∨ S.M20.natDegree < (K.Lam1 * K.M0s).natDegree)
  let q1Case : ℕ :=
    if S.H1.natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1 then 0
    else if S.H1.natDegree ≤ 4 * S.p.natDegree + 2 * S.R.natDegree + (D.gj 1).natDegree then 1
    else 2
  let odeHolds : Prop := zRaw c0 c1 K.Hrem K.Qpoly = 0
  let isW2a1 : Prop :=
    3 * (N : ℤ) + 2 * ((D.gj 2).natDegree : ℤ) - 2 * (K.M0s.natDegree : ℤ) - 2 * (K.Lam1.natDegree : ℤ) -
      10 * (S.p.natDegree : ℤ) + 4 * (S.D1.natDegree : ℤ) ≤
      4 * ((D.n0 : ℤ) + (D.n1 : ℤ) - (S.n1U : ℤ)) + 4 * (K.mbadCnt : ℤ) -
      4 * ((D.n2 : ℤ) - (S.n2U : ℤ) + (D.n3 : ℤ) - (S.n3U : ℤ)) - 4 * (S.n3U : ℤ) -
      4 * ((K.mLCnt : ℤ) - (K.dmLCnt : ℤ)) +
      4 * ((K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) - (K.mu1Cnt : ℤ)) +
      4 * (K.Lam1.natDegree : ℤ) + 4 * (K.dinCnt : ℤ) +
      4 * ((S.D1.natDegree : ℤ) - (K.dinCnt : ℤ) - (K.dmLCnt : ℤ)) -
      2 * (2 * (S.ntU : ℤ)) - 2 * (2 * ((D.nt : ℤ) - (S.ntU : ℤ)))
  let odeCase : ℕ :=
    if odeHolds then
      if K.HK.derivative = 0 then 0
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then
        if isW2a1 then 1 else 2
      else 3
    else
      if K.HK.derivative = 0 then 4
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then 5
      else 6
  let br : T4BBranch := ⟨rGt, vCancel, q1Case, odeCase⟩
  change conditions_ode0 v br D.W_F
  unfold conditions_ode0
  have hU := S.U_counts_ineqs
  have hM0sb := K.M0s_base_le
  have hmb_mL : K.mbadCnt + K.mLCnt ≤ S.n2U + S.n3U := by
    have hZ : (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) ≤ (S.n2U : ℤ) + (S.n3U : ℤ) := by
      have h1 : (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) = ∑ i : Idx, ((if K.isMbad i then (1 : ℤ) else 0) + (if K.isML i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← K.mbadCnt_Z, ← K.mLCnt_Z]
      have h2 : (S.n2U : ℤ) + (S.n3U : ℤ) = ∑ i : Idx, ((if D.k i = 2 ∧ S.isU0 i then (1 : ℤ) else 0) + (if 3 ≤ D.k i ∧ S.isU0 i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← KerD45KData.n2U_Z, ← KerD45KData.n3U_Z]
      rw [h1, h2]; apply Finset.sum_le_sum; intro i _
      by_cases hU : S.isU0 i <;> by_cases hg : K.g2t.eval (BinaryIRSProfile.domain i) = 0 <;>
        by_cases hm : K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0 <;>
        simp only [KerD45KData.isMbad, KerD45KData.isML, hU, hg, hm, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, ↓reduceIte] <;>
        (try split_ifs) <;> omega
    omega
  have hmu1_d2k1 : K.mu1Cnt + K.d2k1UCnt ≤ S.n1U := by
    have hZ : (K.mu1Cnt : ℤ) + (K.d2k1UCnt : ℤ) ≤ (S.n1U : ℤ) := by
      have h1 : (K.mu1Cnt : ℤ) + (K.d2k1UCnt : ℤ) = ∑ i : Idx,
          ((if D.k i = 1 ∧ S.isU0 i ∧ ¬ K.isD1 i ∧ K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0 then (1 : ℤ) else 0) +
           (if D.k i = 1 ∧ S.isU0 i ∧ K.isD1 i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← K.mu1Cnt_Z, ← K.d2k1UCnt_Z]
      have h2 : (S.n1U : ℤ) = ∑ i : Idx, (if D.k i = 1 ∧ S.isU0 i then (1 : ℤ) else 0) := KerD45KData.n1U_Z
      rw [h1, h2]; apply Finset.sum_le_sum; intro i _
      by_cases hU : S.isU0 i <;> by_cases hD1 : K.isD1 i <;>
        by_cases hm : K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0 <;>
        simp only [hU, hD1, hm, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, ↓reduceIte] <;>
        (try split_ifs) <;> omega
    omega
  have hmL_le_s : K.mLCnt ≤ S.n2U + S.n3U + K.mbadCnt := by linarith only [hmb_mL]
  have hd2k1_le_n1 : K.d2k1UCnt ≤ D.n1 := by linarith only [hmu1_d2k1, hU.1]
  have hmu_eq_Z : (mu_tot : ℤ) = (K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) := by
    dsimp [mu_tot]; rw [Nat.cast_sub (by linarith only [hM0sb]), Nat.cast_sub hmL_le_s]; push_cast; ring
  exact fun hlt4 => by
        have hz : odeHolds := by
          by_contra hnz; dsimp [br, odeCase] at hlt4; rw [if_neg hnz] at hlt4; split_ifs at hlt4 <;> norm_num at hlt4
        have hoh := K.ode_holds_bounds hc0 hNdom_eq hNdom_deg hL4 hd1 hz
        have hoh1_Z : ((D.n1 : ℤ) - (K.d2k1UCnt : ℤ)) + (2 * (D.n2 : ℤ) - (S.n2U : ℤ)) + (4 * (D.n3 : ℤ) - (S.n3U : ℤ)) +
            2 * (D.nt : ℤ) ≤ (K.Lam1.natDegree : ℤ) + (K.M0s.natDegree : ℤ) := by
          have h := (Nat.cast_le (α := ℤ)).mpr hoh.1
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hd2k1_le_n1,
            Nat.cast_sub (show S.n2U ≤ 2 * D.n2 by linarith only [hU.2.1]),
            Nat.cast_sub (show S.n3U ≤ 4 * D.n3 by linarith only [hU.2.2.1])] at h; exact h
        refine ⟨by simp only [v]; linarith only [hoh1_Z], by simp only [v]; linarith only [hoh.2.1, hmu_eq_Z], ?_⟩
        unfold r15Rhs; simp only [v, e1_tot, row0A_2_vals]; push_cast; linarith only [hoh.2.2.1, hmu_eq_Z]

end B6402Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402Table4KPart13

-- merged module Binary6402Table4KPart14
section Merged_Binary6402Table4KPart14

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6402T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4K

open B6401Params hiding A
open B6402HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6402IntFarkas B6402T4Rows B6401Char2ODE B6402Table4Common B6402Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index


open scoped Classical
def conditions_ode1 (v : Fin 48 → ℕ) (br : T4BBranch) (WF : ℕ) : Prop :=
  (¬ br.odeCase < 4 →
        2 * (v ⟨9, by decide⟩ : ℤ) - 4 * (v ⟨17, by decide⟩ : ℤ) + 4 * (v ⟨44, by decide⟩ : ℤ) + 4 * (v ⟨32, by decide⟩ : ℤ) + 4 * (v ⟨34, by decide⟩ : ℤ) + 5 * (v ⟨33, by decide⟩ : ℤ) -
          2 * (v ⟨0, by decide⟩ : ℤ) - 2 * (v ⟨1, by decide⟩ : ℤ) + 2 * (v ⟨18, by decide⟩ : ℤ) + 2 * (v ⟨3, by decide⟩ : ℤ) + 6 * (v ⟨4, by decide⟩ : ℤ) ≤
          (v ⟨36, by decide⟩ : ℤ) + 2 * (v ⟨35, by decide⟩ : ℤ) + 2 * (v ⟨11, by decide⟩ : ℤ))
theorem geometry_ode1 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (c0 c1 : Fld) (L : Fld[X]) (hc0 : c0≠0)
    (hNdom_eq : Ndom=C c0*X+C c1*X^2+L^4) (hNdom_deg : Ndom.natDegree=N)
    (hL4 : 4*L.natDegree=N) (hd1 : Ndom.derivative=C c0) (hd2 : hasse 2 Ndom=C c1) :
  conditions_ode1 (geometryVec S K) (geometryBranch S K c0 c1) D.W_F := by
  classical
  let eK_cnt : ℕ := K.K1.natDegree - ((D.n2 - S.n2U) + (2 * D.n3 - S.n3U) + D.nt)
  let m_tot : ℕ := D.n0 + (D.n1 - S.n1U) + (D.n2 - S.n2U) + (D.n3 - S.n3U)
  let mu_tot : ℕ := K.M0s.natDegree - (S.n2U + S.n3U + K.mbadCnt - K.mLCnt)
  let e1_tot : ℕ := K.g2rem.natDegree
  let N1_deg : ℕ := S.n1U + K.dmLCnt
  let H_rem_deg : ℕ := K.Hrem.natDegree
  let M0_eff_deg : ℕ := D.n0 + D.n1 + (D.n2 - S.n2U) + (D.n3 - S.n3U) + K.mbadCnt
  let g4_rem : ℕ := (D.gj 2).natDegree - (K.d2k0Cnt + K.d2k1UCnt + (2 * D.n3 - S.n3U) + 2 * D.nt)
  let v : Fin 48 → ℕ := fun j =>
    match j.val with
    | 0 => D.n0 | 1 => D.n1 | 2 => D.n2 | 3 => D.n3 | 4 => D.nt
    | 5 => D.a0 | 6 => D.a1 | 7 => D.a2 | 8 => D.a3
    | 9 => 2 * S.p.natDegree | 10 => K.K1.natDegree | 11 => (D.gj 2).natDegree | 12 => (D.gj 1).natDegree
    | 13 => K.M0s.natDegree | 14 => S.R.natDegree | 15 => S.UP.natDegree | 16 => K.Lam1.natDegree
    | 17 => S.D1.natDegree | 18 => S.n1U | 19 => S.n2U | 20 => S.n3U | 21 => S.ntU
    | 22 => S.a1U | 23 => S.a2U | 24 => S.a3U | 25 => eK_cnt
    | 26 => K.mbadCnt | 27 => K.mLCnt | 28 => m_tot | 29 => mu_tot
    | 30 => e1_tot | 31 => K.dinCnt | 32 => K.d2k1UCnt | 33 => K.d2k0Cnt
    | 34 => K.dmLCnt | 35 => N1_deg | 36 => H_rem_deg | 37 => M0_eff_deg
    | 38 => g4_rem | 39 => K.mu1Cnt | 40 => K.muExK3
    | 41 => K.ntUNorm | 42 => K.ntUMbad | 43 => K.ntUML
    | 44 => K.din2Cnt | 45 => K.din3Cnt | 46 => K.dmL2Cnt | _ => K.dmL3Cnt
  let x : Fin 49 → ℚ := t4bVec v D.W_F
  let rGt : Bool := decide (2 * S.p.natDegree + wY < S.R.natDegree)
  let vCancel : Bool := decide (S.M20 = 0 ∨ S.M20.natDegree < (K.Lam1 * K.M0s).natDegree)
  let q1Case : ℕ :=
    if S.H1.natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1 then 0
    else if S.H1.natDegree ≤ 4 * S.p.natDegree + 2 * S.R.natDegree + (D.gj 1).natDegree then 1
    else 2
  let odeHolds : Prop := zRaw c0 c1 K.Hrem K.Qpoly = 0
  let isW2a1 : Prop :=
    3 * (N : ℤ) + 2 * ((D.gj 2).natDegree : ℤ) - 2 * (K.M0s.natDegree : ℤ) - 2 * (K.Lam1.natDegree : ℤ) -
      10 * (S.p.natDegree : ℤ) + 4 * (S.D1.natDegree : ℤ) ≤
      4 * ((D.n0 : ℤ) + (D.n1 : ℤ) - (S.n1U : ℤ)) + 4 * (K.mbadCnt : ℤ) -
      4 * ((D.n2 : ℤ) - (S.n2U : ℤ) + (D.n3 : ℤ) - (S.n3U : ℤ)) - 4 * (S.n3U : ℤ) -
      4 * ((K.mLCnt : ℤ) - (K.dmLCnt : ℤ)) +
      4 * ((K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) - (K.mu1Cnt : ℤ)) +
      4 * (K.Lam1.natDegree : ℤ) + 4 * (K.dinCnt : ℤ) +
      4 * ((S.D1.natDegree : ℤ) - (K.dinCnt : ℤ) - (K.dmLCnt : ℤ)) -
      2 * (2 * (S.ntU : ℤ)) - 2 * (2 * ((D.nt : ℤ) - (S.ntU : ℤ)))
  let odeCase : ℕ :=
    if odeHolds then
      if K.HK.derivative = 0 then 0
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then
        if isW2a1 then 1 else 2
      else 3
    else
      if K.HK.derivative = 0 then 4
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then 5
      else 6
  let br : T4BBranch := ⟨rGt, vCancel, q1Case, odeCase⟩
  change conditions_ode1 v br D.W_F
  unfold conditions_ode1
  have hN1_deg_eq : K.N1.natDegree = N1_deg := by
    unfold KerD45KData.N1; rw [KerD45KData.linProd_natDegree, K.card_I_N1]
  exact fun hge4 => by
        have hnz : ¬ odeHolds := by
          intro hz; apply hge4; dsimp [br, odeCase]; rw [if_pos hz]; split_ifs <;> norm_num
        have hfail := K.ode_fail_bound hd1 hd2 hnz
        have hN1_Z : (K.N1.natDegree : ℤ) = (N1_deg : ℤ) := by exact_mod_cast hN1_deg_eq
        simp only [v, H_rem_deg]; push_cast; linarith only [hfail, hN1_Z]

end B6402Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402Table4KPart14

-- merged module Binary6402Table4KPart15
section Merged_Binary6402Table4KPart15

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6402T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4K

open B6401Params hiding A
open B6402HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6402IntFarkas B6402T4Rows B6401Char2ODE B6402Table4Common B6402Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index


open scoped Classical
def conditions_ode2 (v : Fin 48 → ℕ) (br : T4BBranch) (WF : ℕ) : Prop :=
  ((br.odeCase = 0 ∨ br.odeCase = 4) →
        ((v ⟨37, by decide⟩ : ℤ) + 2 * (v ⟨16, by decide⟩ : ℤ) + 5 * (v ⟨9, by decide⟩ : ℤ) - 4 * (v ⟨17, by decide⟩ : ℤ) - (v ⟨11, by decide⟩ : ℤ) - (v ⟨30, by decide⟩ : ℤ) = 0) ∧
        (2 * ((v ⟨11, by decide⟩ : ℤ) - (v ⟨30, by decide⟩ : ℤ)) ≤ r15Rhs row0C0_2 v) ∧
        (2 * ((v ⟨11, by decide⟩ : ℤ) - (v ⟨30, by decide⟩ : ℤ)) ≤ r15Rhs row0C1_2 v))
theorem geometry_ode2 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (c0 c1 : Fld) (L : Fld[X]) (hc0 : c0≠0)
    (hNdom_eq : Ndom=C c0*X+C c1*X^2+L^4) (hNdom_deg : Ndom.natDegree=N)
    (hL4 : 4*L.natDegree=N) (hd1 : Ndom.derivative=C c0) :
  conditions_ode2 (geometryVec S K) (geometryBranch S K c0 c1) D.W_F := by
  classical
  let eK_cnt : ℕ := K.K1.natDegree - ((D.n2 - S.n2U) + (2 * D.n3 - S.n3U) + D.nt)
  let m_tot : ℕ := D.n0 + (D.n1 - S.n1U) + (D.n2 - S.n2U) + (D.n3 - S.n3U)
  let mu_tot : ℕ := K.M0s.natDegree - (S.n2U + S.n3U + K.mbadCnt - K.mLCnt)
  let e1_tot : ℕ := K.g2rem.natDegree
  let N1_deg : ℕ := S.n1U + K.dmLCnt
  let H_rem_deg : ℕ := K.Hrem.natDegree
  let M0_eff_deg : ℕ := D.n0 + D.n1 + (D.n2 - S.n2U) + (D.n3 - S.n3U) + K.mbadCnt
  let g4_rem : ℕ := (D.gj 2).natDegree - (K.d2k0Cnt + K.d2k1UCnt + (2 * D.n3 - S.n3U) + 2 * D.nt)
  let v : Fin 48 → ℕ := fun j =>
    match j.val with
    | 0 => D.n0 | 1 => D.n1 | 2 => D.n2 | 3 => D.n3 | 4 => D.nt
    | 5 => D.a0 | 6 => D.a1 | 7 => D.a2 | 8 => D.a3
    | 9 => 2 * S.p.natDegree | 10 => K.K1.natDegree | 11 => (D.gj 2).natDegree | 12 => (D.gj 1).natDegree
    | 13 => K.M0s.natDegree | 14 => S.R.natDegree | 15 => S.UP.natDegree | 16 => K.Lam1.natDegree
    | 17 => S.D1.natDegree | 18 => S.n1U | 19 => S.n2U | 20 => S.n3U | 21 => S.ntU
    | 22 => S.a1U | 23 => S.a2U | 24 => S.a3U | 25 => eK_cnt
    | 26 => K.mbadCnt | 27 => K.mLCnt | 28 => m_tot | 29 => mu_tot
    | 30 => e1_tot | 31 => K.dinCnt | 32 => K.d2k1UCnt | 33 => K.d2k0Cnt
    | 34 => K.dmLCnt | 35 => N1_deg | 36 => H_rem_deg | 37 => M0_eff_deg
    | 38 => g4_rem | 39 => K.mu1Cnt | 40 => K.muExK3
    | 41 => K.ntUNorm | 42 => K.ntUMbad | 43 => K.ntUML
    | 44 => K.din2Cnt | 45 => K.din3Cnt | 46 => K.dmL2Cnt | _ => K.dmL3Cnt
  let x : Fin 49 → ℚ := t4bVec v D.W_F
  let rGt : Bool := decide (2 * S.p.natDegree + wY < S.R.natDegree)
  let vCancel : Bool := decide (S.M20 = 0 ∨ S.M20.natDegree < (K.Lam1 * K.M0s).natDegree)
  let q1Case : ℕ :=
    if S.H1.natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1 then 0
    else if S.H1.natDegree ≤ 4 * S.p.natDegree + 2 * S.R.natDegree + (D.gj 1).natDegree then 1
    else 2
  let odeHolds : Prop := zRaw c0 c1 K.Hrem K.Qpoly = 0
  let isW2a1 : Prop :=
    3 * (N : ℤ) + 2 * ((D.gj 2).natDegree : ℤ) - 2 * (K.M0s.natDegree : ℤ) - 2 * (K.Lam1.natDegree : ℤ) -
      10 * (S.p.natDegree : ℤ) + 4 * (S.D1.natDegree : ℤ) ≤
      4 * ((D.n0 : ℤ) + (D.n1 : ℤ) - (S.n1U : ℤ)) + 4 * (K.mbadCnt : ℤ) -
      4 * ((D.n2 : ℤ) - (S.n2U : ℤ) + (D.n3 : ℤ) - (S.n3U : ℤ)) - 4 * (S.n3U : ℤ) -
      4 * ((K.mLCnt : ℤ) - (K.dmLCnt : ℤ)) +
      4 * ((K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) - (K.mu1Cnt : ℤ)) +
      4 * (K.Lam1.natDegree : ℤ) + 4 * (K.dinCnt : ℤ) +
      4 * ((S.D1.natDegree : ℤ) - (K.dinCnt : ℤ) - (K.dmLCnt : ℤ)) -
      2 * (2 * (S.ntU : ℤ)) - 2 * (2 * ((D.nt : ℤ) - (S.ntU : ℤ)))
  let odeCase : ℕ :=
    if odeHolds then
      if K.HK.derivative = 0 then 0
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then
        if isW2a1 then 1 else 2
      else 3
    else
      if K.HK.derivative = 0 then 4
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then 5
      else 6
  let br : T4BBranch := ⟨rGt, vCancel, q1Case, odeCase⟩
  change conditions_ode2 v br D.W_F
  unfold conditions_ode2
  have hU := S.U_counts_ineqs
  have hM0sb := K.M0s_base_le
  have hmb_mL : K.mbadCnt + K.mLCnt ≤ S.n2U + S.n3U := by
    have hZ : (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) ≤ (S.n2U : ℤ) + (S.n3U : ℤ) := by
      have h1 : (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) = ∑ i : Idx, ((if K.isMbad i then (1 : ℤ) else 0) + (if K.isML i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← K.mbadCnt_Z, ← K.mLCnt_Z]
      have h2 : (S.n2U : ℤ) + (S.n3U : ℤ) = ∑ i : Idx, ((if D.k i = 2 ∧ S.isU0 i then (1 : ℤ) else 0) + (if 3 ≤ D.k i ∧ S.isU0 i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← KerD45KData.n2U_Z, ← KerD45KData.n3U_Z]
      rw [h1, h2]; apply Finset.sum_le_sum; intro i _
      by_cases hU : S.isU0 i <;> by_cases hg : K.g2t.eval (BinaryIRSProfile.domain i) = 0 <;>
        by_cases hm : K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0 <;>
        simp only [KerD45KData.isMbad, KerD45KData.isML, hU, hg, hm, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, ↓reduceIte] <;>
        (try split_ifs) <;> omega
    omega
  have hM0eff_deg : K.M0eff.natDegree = M0_eff_deg := by
    unfold KerD45KData.M0eff; rw [KerD45KData.linProd_natDegree, K.card_I_M0eff]
  have hdD : S.D1.natDegree ≤ S.p.natDegree := S.D1_natDegree.symm ▸ S.D2_natDegree_le_p
  have hmL_le_s : K.mLCnt ≤ S.n2U + S.n3U + K.mbadCnt := by linarith only [hmb_mL]
  have hmu_eq_Z : (mu_tot : ℤ) = (K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) := by
    dsimp [mu_tot]; rw [Nat.cast_sub (by linarith only [hM0sb]), Nat.cast_sub hmL_le_s]; push_cast; ring
  exact fun hor => by
        have hHK' : K.HK.derivative = 0 := by
          by_contra hne
          rcases hor with h | h <;>
            (dsimp [br, odeCase] at h; by_cases hz : odeHolds
             · rw [if_pos hz, if_neg hne] at h; split_ifs at h <;> norm_num at h
             · rw [if_neg hz, if_neg hne] at h; split_ifs at h <;> norm_num at h)
        have hb := K.b1_holds_bounds hHK'
        have hb1_Z : (K.M0eff.natDegree : ℤ) + 2 * (K.Lam1.natDegree : ℤ) + 10 * (S.p.natDegree : ℤ) - 4 * (S.D1.natDegree : ℤ) =
            ((D.gj 2).natDegree : ℤ) + (K.g2rem.natDegree : ℤ) := by
          have h := congrArg (Nat.cast (R := ℤ)) hb.1
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
            Nat.cast_sub (show 4 * S.D1.natDegree ≤ K.M0eff.natDegree + 2 * K.Lam1.natDegree + 10 * S.p.natDegree by linarith only [hdD])] at h
          exact h
        have hM0eff_Z' : (K.M0eff.natDegree : ℤ) = (M0_eff_deg : ℤ) := by exact_mod_cast hM0eff_deg
        refine ⟨by simp only [v, e1_tot]; push_cast; linarith only [hb1_Z, hM0eff_Z'], ?_, ?_⟩
        · unfold r15Rhs; simp only [v, e1_tot, row0C0_2_vals]; push_cast; linarith only [hb.2.1, hmu_eq_Z]
        · unfold r15Rhs; simp only [v, e1_tot, row0C1_2_vals]; push_cast; linarith only [hb.2.2, hmu_eq_Z]

end B6402Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402Table4KPart15

-- merged module Binary6402Table4KPart16
section Merged_Binary6402Table4KPart16

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6402T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4K

open B6401Params hiding A
open B6402HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6402IntFarkas B6402T4Rows B6401Char2ODE B6402Table4Common B6402Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index


open scoped Classical
def conditions_ode3 (v : Fin 48 → ℕ) (br : T4BBranch) (WF : ℕ) : Prop :=
  ((br.odeCase = 1 ∨ br.odeCase = 2 ∨ br.odeCase = 5) →
        ((N : ℤ) ≤ 2 * (v ⟨37, by decide⟩ : ℤ) + 2 * (v ⟨16, by decide⟩ : ℤ) + 5 * (v ⟨9, by decide⟩ : ℤ) - 4 * (v ⟨17, by decide⟩ : ℤ)) ∧
        ((v ⟨37, by decide⟩ : ℤ) + 2 * (v ⟨16, by decide⟩ : ℤ) + 5 * (v ⟨9, by decide⟩ : ℤ) - 4 * (v ⟨17, by decide⟩ : ℤ) - (v ⟨11, by decide⟩ : ℤ) - (v ⟨30, by decide⟩ : ℤ) ≤ (N : ℤ)))
theorem geometry_ode3 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (c0 c1 : Fld) (L : Fld[X]) (hc0 : c0≠0)
    (hNdom_eq : Ndom=C c0*X+C c1*X^2+L^4) (hNdom_deg : Ndom.natDegree=N)
    (hL4 : 4*L.natDegree=N) (hd1 : Ndom.derivative=C c0) :
  conditions_ode3 (geometryVec S K) (geometryBranch S K c0 c1) D.W_F := by
  classical
  let eK_cnt : ℕ := K.K1.natDegree - ((D.n2 - S.n2U) + (2 * D.n3 - S.n3U) + D.nt)
  let m_tot : ℕ := D.n0 + (D.n1 - S.n1U) + (D.n2 - S.n2U) + (D.n3 - S.n3U)
  let mu_tot : ℕ := K.M0s.natDegree - (S.n2U + S.n3U + K.mbadCnt - K.mLCnt)
  let e1_tot : ℕ := K.g2rem.natDegree
  let N1_deg : ℕ := S.n1U + K.dmLCnt
  let H_rem_deg : ℕ := K.Hrem.natDegree
  let M0_eff_deg : ℕ := D.n0 + D.n1 + (D.n2 - S.n2U) + (D.n3 - S.n3U) + K.mbadCnt
  let g4_rem : ℕ := (D.gj 2).natDegree - (K.d2k0Cnt + K.d2k1UCnt + (2 * D.n3 - S.n3U) + 2 * D.nt)
  let v : Fin 48 → ℕ := fun j =>
    match j.val with
    | 0 => D.n0 | 1 => D.n1 | 2 => D.n2 | 3 => D.n3 | 4 => D.nt
    | 5 => D.a0 | 6 => D.a1 | 7 => D.a2 | 8 => D.a3
    | 9 => 2 * S.p.natDegree | 10 => K.K1.natDegree | 11 => (D.gj 2).natDegree | 12 => (D.gj 1).natDegree
    | 13 => K.M0s.natDegree | 14 => S.R.natDegree | 15 => S.UP.natDegree | 16 => K.Lam1.natDegree
    | 17 => S.D1.natDegree | 18 => S.n1U | 19 => S.n2U | 20 => S.n3U | 21 => S.ntU
    | 22 => S.a1U | 23 => S.a2U | 24 => S.a3U | 25 => eK_cnt
    | 26 => K.mbadCnt | 27 => K.mLCnt | 28 => m_tot | 29 => mu_tot
    | 30 => e1_tot | 31 => K.dinCnt | 32 => K.d2k1UCnt | 33 => K.d2k0Cnt
    | 34 => K.dmLCnt | 35 => N1_deg | 36 => H_rem_deg | 37 => M0_eff_deg
    | 38 => g4_rem | 39 => K.mu1Cnt | 40 => K.muExK3
    | 41 => K.ntUNorm | 42 => K.ntUMbad | 43 => K.ntUML
    | 44 => K.din2Cnt | 45 => K.din3Cnt | 46 => K.dmL2Cnt | _ => K.dmL3Cnt
  let x : Fin 49 → ℚ := t4bVec v D.W_F
  let rGt : Bool := decide (2 * S.p.natDegree + wY < S.R.natDegree)
  let vCancel : Bool := decide (S.M20 = 0 ∨ S.M20.natDegree < (K.Lam1 * K.M0s).natDegree)
  let q1Case : ℕ :=
    if S.H1.natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1 then 0
    else if S.H1.natDegree ≤ 4 * S.p.natDegree + 2 * S.R.natDegree + (D.gj 1).natDegree then 1
    else 2
  let odeHolds : Prop := zRaw c0 c1 K.Hrem K.Qpoly = 0
  let isW2a1 : Prop :=
    3 * (N : ℤ) + 2 * ((D.gj 2).natDegree : ℤ) - 2 * (K.M0s.natDegree : ℤ) - 2 * (K.Lam1.natDegree : ℤ) -
      10 * (S.p.natDegree : ℤ) + 4 * (S.D1.natDegree : ℤ) ≤
      4 * ((D.n0 : ℤ) + (D.n1 : ℤ) - (S.n1U : ℤ)) + 4 * (K.mbadCnt : ℤ) -
      4 * ((D.n2 : ℤ) - (S.n2U : ℤ) + (D.n3 : ℤ) - (S.n3U : ℤ)) - 4 * (S.n3U : ℤ) -
      4 * ((K.mLCnt : ℤ) - (K.dmLCnt : ℤ)) +
      4 * ((K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) - (K.mu1Cnt : ℤ)) +
      4 * (K.Lam1.natDegree : ℤ) + 4 * (K.dinCnt : ℤ) +
      4 * ((S.D1.natDegree : ℤ) - (K.dinCnt : ℤ) - (K.dmLCnt : ℤ)) -
      2 * (2 * (S.ntU : ℤ)) - 2 * (2 * ((D.nt : ℤ) - (S.ntU : ℤ)))
  let odeCase : ℕ :=
    if odeHolds then
      if K.HK.derivative = 0 then 0
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then
        if isW2a1 then 1 else 2
      else 3
    else
      if K.HK.derivative = 0 then 4
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then 5
      else 6
  let br : T4BBranch := ⟨rGt, vCancel, q1Case, odeCase⟩
  change conditions_ode3 v br D.W_F
  unfold conditions_ode3
  have hM0eff_deg : K.M0eff.natDegree = M0_eff_deg := by
    unfold KerD45KData.M0eff; rw [KerD45KData.linProd_natDegree, K.card_I_M0eff]
  have hdD : S.D1.natDegree ≤ S.p.natDegree := S.D1_natDegree.symm ▸ S.D2_natDegree_le_p
  exact fun hor => by
        have hfl : K.HK.derivative ≠ 0 ∧ K.HK.natDegree < N + K.HK.derivative.natDegree := by
          rcases hor with h | h | h <;>
            (dsimp [br, odeCase] at h; by_cases hz : odeHolds
             · rw [if_pos hz] at h; by_cases hH : K.HK.derivative = 0
               · rw [if_pos hH] at h; norm_num at h
               · rw [if_neg hH] at h; by_cases hlt : K.HK.natDegree < N + K.HK.derivative.natDegree
                 · exact ⟨hH, hlt⟩
                 · rw [if_neg hlt] at h; norm_num at h
             · rw [if_neg hz] at h; by_cases hH : K.HK.derivative = 0
               · rw [if_pos hH] at h; norm_num at h
               · rw [if_neg hH] at h; by_cases hlt : K.HK.natDegree < N + K.HK.derivative.natDegree
                 · exact ⟨hH, hlt⟩
                 · rw [if_neg hlt] at h; norm_num at h)
        have hw2 := (K.w2_degree_bounds hc0 hNdom_deg hd1 hfl.1).1 hfl.2
        have hw21_Z : (N : ℤ) ≤ 2 * (K.M0eff.natDegree : ℤ) + 2 * (K.Lam1.natDegree : ℤ) + 10 * (S.p.natDegree : ℤ) - 4 * (S.D1.natDegree : ℤ) := by
          have h := (Nat.cast_le (α := ℤ)).mpr hw2.1
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
            Nat.cast_sub (show 4 * S.D1.natDegree ≤ 2 * K.M0eff.natDegree + 2 * K.Lam1.natDegree + 10 * S.p.natDegree by linarith only [hdD])] at h
          exact h
        have hM0eff_Z' : (K.M0eff.natDegree : ℤ) = (M0_eff_deg : ℤ) := by exact_mod_cast hM0eff_deg
        simp only [v, e1_tot]; push_cast; exact ⟨by linarith only [hw21_Z, hM0eff_Z'], by linarith only [hw2.2, hM0eff_Z']⟩

end B6402Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402Table4KPart16

-- merged module Binary6402Table4KPart17
section Merged_Binary6402Table4KPart17

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6402T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4K

open B6401Params hiding A
open B6402HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6402IntFarkas B6402T4Rows B6401Char2ODE B6402Table4Common B6402Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index


open scoped Classical
def conditions_ode4 (v : Fin 48 → ℕ) (br : T4BBranch) (WF : ℕ) : Prop :=
  (br.odeCase = 1 →
        2 * (3 * (N : ℤ) + 2 * (v ⟨11, by decide⟩ : ℤ) - 2 * (v ⟨13, by decide⟩ : ℤ) - 2 * (v ⟨16, by decide⟩ : ℤ) - 5 * (v ⟨9, by decide⟩ : ℤ) + 4 * (v ⟨17, by decide⟩ : ℤ)) ≤ r15Rhs rowC04_2 v)
theorem geometry_ode4 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (c0 c1 : Fld) (L : Fld[X]) (hc0 : c0≠0)
    (hNdom_eq : Ndom=C c0*X+C c1*X^2+L^4) (hNdom_deg : Ndom.natDegree=N)
    (hL4 : 4*L.natDegree=N) (hd1 : Ndom.derivative=C c0) :
  conditions_ode4 (geometryVec S K) (geometryBranch S K c0 c1) D.W_F := by
  classical
  let eK_cnt : ℕ := K.K1.natDegree - ((D.n2 - S.n2U) + (2 * D.n3 - S.n3U) + D.nt)
  let m_tot : ℕ := D.n0 + (D.n1 - S.n1U) + (D.n2 - S.n2U) + (D.n3 - S.n3U)
  let mu_tot : ℕ := K.M0s.natDegree - (S.n2U + S.n3U + K.mbadCnt - K.mLCnt)
  let e1_tot : ℕ := K.g2rem.natDegree
  let N1_deg : ℕ := S.n1U + K.dmLCnt
  let H_rem_deg : ℕ := K.Hrem.natDegree
  let M0_eff_deg : ℕ := D.n0 + D.n1 + (D.n2 - S.n2U) + (D.n3 - S.n3U) + K.mbadCnt
  let g4_rem : ℕ := (D.gj 2).natDegree - (K.d2k0Cnt + K.d2k1UCnt + (2 * D.n3 - S.n3U) + 2 * D.nt)
  let v : Fin 48 → ℕ := fun j =>
    match j.val with
    | 0 => D.n0 | 1 => D.n1 | 2 => D.n2 | 3 => D.n3 | 4 => D.nt
    | 5 => D.a0 | 6 => D.a1 | 7 => D.a2 | 8 => D.a3
    | 9 => 2 * S.p.natDegree | 10 => K.K1.natDegree | 11 => (D.gj 2).natDegree | 12 => (D.gj 1).natDegree
    | 13 => K.M0s.natDegree | 14 => S.R.natDegree | 15 => S.UP.natDegree | 16 => K.Lam1.natDegree
    | 17 => S.D1.natDegree | 18 => S.n1U | 19 => S.n2U | 20 => S.n3U | 21 => S.ntU
    | 22 => S.a1U | 23 => S.a2U | 24 => S.a3U | 25 => eK_cnt
    | 26 => K.mbadCnt | 27 => K.mLCnt | 28 => m_tot | 29 => mu_tot
    | 30 => e1_tot | 31 => K.dinCnt | 32 => K.d2k1UCnt | 33 => K.d2k0Cnt
    | 34 => K.dmLCnt | 35 => N1_deg | 36 => H_rem_deg | 37 => M0_eff_deg
    | 38 => g4_rem | 39 => K.mu1Cnt | 40 => K.muExK3
    | 41 => K.ntUNorm | 42 => K.ntUMbad | 43 => K.ntUML
    | 44 => K.din2Cnt | 45 => K.din3Cnt | 46 => K.dmL2Cnt | _ => K.dmL3Cnt
  let x : Fin 49 → ℚ := t4bVec v D.W_F
  let rGt : Bool := decide (2 * S.p.natDegree + wY < S.R.natDegree)
  let vCancel : Bool := decide (S.M20 = 0 ∨ S.M20.natDegree < (K.Lam1 * K.M0s).natDegree)
  let q1Case : ℕ :=
    if S.H1.natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1 then 0
    else if S.H1.natDegree ≤ 4 * S.p.natDegree + 2 * S.R.natDegree + (D.gj 1).natDegree then 1
    else 2
  let odeHolds : Prop := zRaw c0 c1 K.Hrem K.Qpoly = 0
  let isW2a1 : Prop :=
    3 * (N : ℤ) + 2 * ((D.gj 2).natDegree : ℤ) - 2 * (K.M0s.natDegree : ℤ) - 2 * (K.Lam1.natDegree : ℤ) -
      10 * (S.p.natDegree : ℤ) + 4 * (S.D1.natDegree : ℤ) ≤
      4 * ((D.n0 : ℤ) + (D.n1 : ℤ) - (S.n1U : ℤ)) + 4 * (K.mbadCnt : ℤ) -
      4 * ((D.n2 : ℤ) - (S.n2U : ℤ) + (D.n3 : ℤ) - (S.n3U : ℤ)) - 4 * (S.n3U : ℤ) -
      4 * ((K.mLCnt : ℤ) - (K.dmLCnt : ℤ)) +
      4 * ((K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) - (K.mu1Cnt : ℤ)) +
      4 * (K.Lam1.natDegree : ℤ) + 4 * (K.dinCnt : ℤ) +
      4 * ((S.D1.natDegree : ℤ) - (K.dinCnt : ℤ) - (K.dmLCnt : ℤ)) -
      2 * (2 * (S.ntU : ℤ)) - 2 * (2 * ((D.nt : ℤ) - (S.ntU : ℤ)))
  let odeCase : ℕ :=
    if odeHolds then
      if K.HK.derivative = 0 then 0
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then
        if isW2a1 then 1 else 2
      else 3
    else
      if K.HK.derivative = 0 then 4
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then 5
      else 6
  let br : T4BBranch := ⟨rGt, vCancel, q1Case, odeCase⟩
  change conditions_ode4 v br D.W_F
  unfold conditions_ode4
  have hU := S.U_counts_ineqs
  have hM0sb := K.M0s_base_le
  have hmb_mL : K.mbadCnt + K.mLCnt ≤ S.n2U + S.n3U := by
    have hZ : (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) ≤ (S.n2U : ℤ) + (S.n3U : ℤ) := by
      have h1 : (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) = ∑ i : Idx, ((if K.isMbad i then (1 : ℤ) else 0) + (if K.isML i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← K.mbadCnt_Z, ← K.mLCnt_Z]
      have h2 : (S.n2U : ℤ) + (S.n3U : ℤ) = ∑ i : Idx, ((if D.k i = 2 ∧ S.isU0 i then (1 : ℤ) else 0) + (if 3 ≤ D.k i ∧ S.isU0 i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← KerD45KData.n2U_Z, ← KerD45KData.n3U_Z]
      rw [h1, h2]; apply Finset.sum_le_sum; intro i _
      by_cases hU : S.isU0 i <;> by_cases hg : K.g2t.eval (BinaryIRSProfile.domain i) = 0 <;>
        by_cases hm : K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0 <;>
        simp only [KerD45KData.isMbad, KerD45KData.isML, hU, hg, hm, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, ↓reduceIte] <;>
        (try split_ifs) <;> omega
    omega
  have hmL_le_s : K.mLCnt ≤ S.n2U + S.n3U + K.mbadCnt := by linarith only [hmb_mL]
  have hmu_eq_Z : (mu_tot : ℤ) = (K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) := by
    dsimp [mu_tot]; rw [Nat.cast_sub (by linarith only [hM0sb]), Nat.cast_sub hmL_le_s]; push_cast; ring
  exact fun hc1 => by
        have hfl : isW2a1 := by
          by_contra hnw; dsimp [br, odeCase] at hc1
          by_cases hz : odeHolds
          · rw [if_pos hz] at hc1; by_cases hH : K.HK.derivative = 0
            · rw [if_pos hH] at hc1; norm_num at hc1
            · rw [if_neg hH] at hc1; by_cases hlt : K.HK.natDegree < N + K.HK.derivative.natDegree
              · rw [if_pos hlt, if_neg hnw] at hc1; norm_num at hc1
              · rw [if_neg hlt] at hc1; norm_num at hc1
          · rw [if_neg hz] at hc1; split_ifs at hc1 <;> norm_num at hc1
        unfold r15Rhs; simp only [v, rowC04_2_vals]; push_cast; linarith only [hfl, hmu_eq_Z]

end B6402Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402Table4KPart17

-- merged module Binary6402Table4KPart18
section Merged_Binary6402Table4KPart18

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6402T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4K

open B6401Params hiding A
open B6402HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6402IntFarkas B6402T4Rows B6401Char2ODE B6402Table4Common B6402Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index


open scoped Classical
def conditions_ode5 (v : Fin 48 → ℕ) (br : T4BBranch) (WF : ℕ) : Prop :=
  (br.odeCase = 2 →
        2 * (4 * (N : ℤ) + (v ⟨11, by decide⟩ : ℤ) - (v ⟨12, by decide⟩ : ℤ) + 2 * (v ⟨10, by decide⟩ : ℤ) - 2 * (v ⟨13, by decide⟩ : ℤ)) ≤ r15Rhs rowC04_2 v)
theorem geometry_ode5 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (c0 c1 : Fld) (L : Fld[X]) (hc0 : c0≠0)
    (hNdom_eq : Ndom=C c0*X+C c1*X^2+L^4) (hNdom_deg : Ndom.natDegree=N)
    (hL4 : 4*L.natDegree=N) (hd1 : Ndom.derivative=C c0) :
  conditions_ode5 (geometryVec S K) (geometryBranch S K c0 c1) D.W_F := by
  classical
  let eK_cnt : ℕ := K.K1.natDegree - ((D.n2 - S.n2U) + (2 * D.n3 - S.n3U) + D.nt)
  let m_tot : ℕ := D.n0 + (D.n1 - S.n1U) + (D.n2 - S.n2U) + (D.n3 - S.n3U)
  let mu_tot : ℕ := K.M0s.natDegree - (S.n2U + S.n3U + K.mbadCnt - K.mLCnt)
  let e1_tot : ℕ := K.g2rem.natDegree
  let N1_deg : ℕ := S.n1U + K.dmLCnt
  let H_rem_deg : ℕ := K.Hrem.natDegree
  let M0_eff_deg : ℕ := D.n0 + D.n1 + (D.n2 - S.n2U) + (D.n3 - S.n3U) + K.mbadCnt
  let g4_rem : ℕ := (D.gj 2).natDegree - (K.d2k0Cnt + K.d2k1UCnt + (2 * D.n3 - S.n3U) + 2 * D.nt)
  let v : Fin 48 → ℕ := fun j =>
    match j.val with
    | 0 => D.n0 | 1 => D.n1 | 2 => D.n2 | 3 => D.n3 | 4 => D.nt
    | 5 => D.a0 | 6 => D.a1 | 7 => D.a2 | 8 => D.a3
    | 9 => 2 * S.p.natDegree | 10 => K.K1.natDegree | 11 => (D.gj 2).natDegree | 12 => (D.gj 1).natDegree
    | 13 => K.M0s.natDegree | 14 => S.R.natDegree | 15 => S.UP.natDegree | 16 => K.Lam1.natDegree
    | 17 => S.D1.natDegree | 18 => S.n1U | 19 => S.n2U | 20 => S.n3U | 21 => S.ntU
    | 22 => S.a1U | 23 => S.a2U | 24 => S.a3U | 25 => eK_cnt
    | 26 => K.mbadCnt | 27 => K.mLCnt | 28 => m_tot | 29 => mu_tot
    | 30 => e1_tot | 31 => K.dinCnt | 32 => K.d2k1UCnt | 33 => K.d2k0Cnt
    | 34 => K.dmLCnt | 35 => N1_deg | 36 => H_rem_deg | 37 => M0_eff_deg
    | 38 => g4_rem | 39 => K.mu1Cnt | 40 => K.muExK3
    | 41 => K.ntUNorm | 42 => K.ntUMbad | 43 => K.ntUML
    | 44 => K.din2Cnt | 45 => K.din3Cnt | 46 => K.dmL2Cnt | _ => K.dmL3Cnt
  let x : Fin 49 → ℚ := t4bVec v D.W_F
  let rGt : Bool := decide (2 * S.p.natDegree + wY < S.R.natDegree)
  let vCancel : Bool := decide (S.M20 = 0 ∨ S.M20.natDegree < (K.Lam1 * K.M0s).natDegree)
  let q1Case : ℕ :=
    if S.H1.natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1 then 0
    else if S.H1.natDegree ≤ 4 * S.p.natDegree + 2 * S.R.natDegree + (D.gj 1).natDegree then 1
    else 2
  let odeHolds : Prop := zRaw c0 c1 K.Hrem K.Qpoly = 0
  let isW2a1 : Prop :=
    3 * (N : ℤ) + 2 * ((D.gj 2).natDegree : ℤ) - 2 * (K.M0s.natDegree : ℤ) - 2 * (K.Lam1.natDegree : ℤ) -
      10 * (S.p.natDegree : ℤ) + 4 * (S.D1.natDegree : ℤ) ≤
      4 * ((D.n0 : ℤ) + (D.n1 : ℤ) - (S.n1U : ℤ)) + 4 * (K.mbadCnt : ℤ) -
      4 * ((D.n2 : ℤ) - (S.n2U : ℤ) + (D.n3 : ℤ) - (S.n3U : ℤ)) - 4 * (S.n3U : ℤ) -
      4 * ((K.mLCnt : ℤ) - (K.dmLCnt : ℤ)) +
      4 * ((K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) - (K.mu1Cnt : ℤ)) +
      4 * (K.Lam1.natDegree : ℤ) + 4 * (K.dinCnt : ℤ) +
      4 * ((S.D1.natDegree : ℤ) - (K.dinCnt : ℤ) - (K.dmLCnt : ℤ)) -
      2 * (2 * (S.ntU : ℤ)) - 2 * (2 * ((D.nt : ℤ) - (S.ntU : ℤ)))
  let odeCase : ℕ :=
    if odeHolds then
      if K.HK.derivative = 0 then 0
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then
        if isW2a1 then 1 else 2
      else 3
    else
      if K.HK.derivative = 0 then 4
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then 5
      else 6
  let br : T4BBranch := ⟨rGt, vCancel, q1Case, odeCase⟩
  change conditions_ode5 v br D.W_F
  unfold conditions_ode5
  have hU := S.U_counts_ineqs
  have hM0sb := K.M0s_base_le
  have hmb_mL : K.mbadCnt + K.mLCnt ≤ S.n2U + S.n3U := by
    have hZ : (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) ≤ (S.n2U : ℤ) + (S.n3U : ℤ) := by
      have h1 : (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) = ∑ i : Idx, ((if K.isMbad i then (1 : ℤ) else 0) + (if K.isML i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← K.mbadCnt_Z, ← K.mLCnt_Z]
      have h2 : (S.n2U : ℤ) + (S.n3U : ℤ) = ∑ i : Idx, ((if D.k i = 2 ∧ S.isU0 i then (1 : ℤ) else 0) + (if 3 ≤ D.k i ∧ S.isU0 i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← KerD45KData.n2U_Z, ← KerD45KData.n3U_Z]
      rw [h1, h2]; apply Finset.sum_le_sum; intro i _
      by_cases hU : S.isU0 i <;> by_cases hg : K.g2t.eval (BinaryIRSProfile.domain i) = 0 <;>
        by_cases hm : K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0 <;>
        simp only [KerD45KData.isMbad, KerD45KData.isML, hU, hg, hm, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, ↓reduceIte] <;>
        (try split_ifs) <;> omega
    omega
  have hmL_le_s : K.mLCnt ≤ S.n2U + S.n3U + K.mbadCnt := by linarith only [hmb_mL]
  have hmu_eq_Z : (mu_tot : ℤ) = (K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) := by
    dsimp [mu_tot]; rw [Nat.cast_sub (by linarith only [hM0sb]), Nat.cast_sub hmL_le_s]; push_cast; ring
  exact fun hc2 => by
        have hfl : odeHolds ∧ K.HK.derivative ≠ 0 ∧ ¬ isW2a1 := by
          by_contra hbad; dsimp [br, odeCase] at hc2
          by_cases hz : odeHolds
          · rw [if_pos hz] at hc2
            by_cases hH : K.HK.derivative = 0
            · rw [if_pos hH] at hc2; norm_num at hc2
            · rw [if_neg hH] at hc2
              by_cases hlt : K.HK.natDegree < N + K.HK.derivative.natDegree
              · rw [if_pos hlt] at hc2
                by_cases hw1 : isW2a1
                · rw [if_pos hw1] at hc2; norm_num at hc2
                · exact hbad ⟨hz, hH, hw1⟩
              · rw [if_neg hlt] at hc2; norm_num at hc2
          · rw [if_neg hz] at hc2; split_ifs at hc2 <;> norm_num at hc2
        have hoh := K.ode_holds_bounds hc0 hNdom_eq hNdom_deg hL4 hd1 hfl.1
        have hw2 := (hoh.2.2.2 hfl.2.1).resolve_left hfl.2.2
        unfold r15Rhs; simp only [v, rowC04_2_vals]; push_cast; linarith only [hw2, hmu_eq_Z]

end B6402Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402Table4KPart18

-- merged module Binary6402Table4KPart19
section Merged_Binary6402Table4KPart19

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6402T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4K

open B6401Params hiding A
open B6402HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6402IntFarkas B6402T4Rows B6401Char2ODE B6402Table4Common B6402Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index


open scoped Classical
def conditions_ode6 (v : Fin 48 → ℕ) (br : T4BBranch) (WF : ℕ) : Prop :=
  ((br.odeCase = 3 ∨ br.odeCase = 6) →
        ((N : ℤ) ≤ (v ⟨37, by decide⟩ : ℤ) + (v ⟨11, by decide⟩ : ℤ) + (v ⟨30, by decide⟩ : ℤ)) ∧
        ((v ⟨37, by decide⟩ : ℤ) + 2 * (v ⟨16, by decide⟩ : ℤ) + 5 * (v ⟨9, by decide⟩ : ℤ) - 4 * (v ⟨17, by decide⟩ : ℤ) - (v ⟨11, by decide⟩ : ℤ) - (v ⟨30, by decide⟩ : ℤ) ≤ (N : ℤ)))
theorem geometry_ode6 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (c0 c1 : Fld) (L : Fld[X]) (hc0 : c0≠0)
    (hNdom_eq : Ndom=C c0*X+C c1*X^2+L^4) (hNdom_deg : Ndom.natDegree=N)
    (hL4 : 4*L.natDegree=N) (hd1 : Ndom.derivative=C c0) :
  conditions_ode6 (geometryVec S K) (geometryBranch S K c0 c1) D.W_F := by
  classical
  let eK_cnt : ℕ := K.K1.natDegree - ((D.n2 - S.n2U) + (2 * D.n3 - S.n3U) + D.nt)
  let m_tot : ℕ := D.n0 + (D.n1 - S.n1U) + (D.n2 - S.n2U) + (D.n3 - S.n3U)
  let mu_tot : ℕ := K.M0s.natDegree - (S.n2U + S.n3U + K.mbadCnt - K.mLCnt)
  let e1_tot : ℕ := K.g2rem.natDegree
  let N1_deg : ℕ := S.n1U + K.dmLCnt
  let H_rem_deg : ℕ := K.Hrem.natDegree
  let M0_eff_deg : ℕ := D.n0 + D.n1 + (D.n2 - S.n2U) + (D.n3 - S.n3U) + K.mbadCnt
  let g4_rem : ℕ := (D.gj 2).natDegree - (K.d2k0Cnt + K.d2k1UCnt + (2 * D.n3 - S.n3U) + 2 * D.nt)
  let v : Fin 48 → ℕ := fun j =>
    match j.val with
    | 0 => D.n0 | 1 => D.n1 | 2 => D.n2 | 3 => D.n3 | 4 => D.nt
    | 5 => D.a0 | 6 => D.a1 | 7 => D.a2 | 8 => D.a3
    | 9 => 2 * S.p.natDegree | 10 => K.K1.natDegree | 11 => (D.gj 2).natDegree | 12 => (D.gj 1).natDegree
    | 13 => K.M0s.natDegree | 14 => S.R.natDegree | 15 => S.UP.natDegree | 16 => K.Lam1.natDegree
    | 17 => S.D1.natDegree | 18 => S.n1U | 19 => S.n2U | 20 => S.n3U | 21 => S.ntU
    | 22 => S.a1U | 23 => S.a2U | 24 => S.a3U | 25 => eK_cnt
    | 26 => K.mbadCnt | 27 => K.mLCnt | 28 => m_tot | 29 => mu_tot
    | 30 => e1_tot | 31 => K.dinCnt | 32 => K.d2k1UCnt | 33 => K.d2k0Cnt
    | 34 => K.dmLCnt | 35 => N1_deg | 36 => H_rem_deg | 37 => M0_eff_deg
    | 38 => g4_rem | 39 => K.mu1Cnt | 40 => K.muExK3
    | 41 => K.ntUNorm | 42 => K.ntUMbad | 43 => K.ntUML
    | 44 => K.din2Cnt | 45 => K.din3Cnt | 46 => K.dmL2Cnt | _ => K.dmL3Cnt
  let x : Fin 49 → ℚ := t4bVec v D.W_F
  let rGt : Bool := decide (2 * S.p.natDegree + wY < S.R.natDegree)
  let vCancel : Bool := decide (S.M20 = 0 ∨ S.M20.natDegree < (K.Lam1 * K.M0s).natDegree)
  let q1Case : ℕ :=
    if S.H1.natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1 then 0
    else if S.H1.natDegree ≤ 4 * S.p.natDegree + 2 * S.R.natDegree + (D.gj 1).natDegree then 1
    else 2
  let odeHolds : Prop := zRaw c0 c1 K.Hrem K.Qpoly = 0
  let isW2a1 : Prop :=
    3 * (N : ℤ) + 2 * ((D.gj 2).natDegree : ℤ) - 2 * (K.M0s.natDegree : ℤ) - 2 * (K.Lam1.natDegree : ℤ) -
      10 * (S.p.natDegree : ℤ) + 4 * (S.D1.natDegree : ℤ) ≤
      4 * ((D.n0 : ℤ) + (D.n1 : ℤ) - (S.n1U : ℤ)) + 4 * (K.mbadCnt : ℤ) -
      4 * ((D.n2 : ℤ) - (S.n2U : ℤ) + (D.n3 : ℤ) - (S.n3U : ℤ)) - 4 * (S.n3U : ℤ) -
      4 * ((K.mLCnt : ℤ) - (K.dmLCnt : ℤ)) +
      4 * ((K.M0s.natDegree : ℤ) - (S.n2U : ℤ) - (S.n3U : ℤ) - (K.mbadCnt : ℤ) + (K.mLCnt : ℤ) - (K.mu1Cnt : ℤ)) +
      4 * (K.Lam1.natDegree : ℤ) + 4 * (K.dinCnt : ℤ) +
      4 * ((S.D1.natDegree : ℤ) - (K.dinCnt : ℤ) - (K.dmLCnt : ℤ)) -
      2 * (2 * (S.ntU : ℤ)) - 2 * (2 * ((D.nt : ℤ) - (S.ntU : ℤ)))
  let odeCase : ℕ :=
    if odeHolds then
      if K.HK.derivative = 0 then 0
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then
        if isW2a1 then 1 else 2
      else 3
    else
      if K.HK.derivative = 0 then 4
      else if K.HK.natDegree < N + K.HK.derivative.natDegree then 5
      else 6
  let br : T4BBranch := ⟨rGt, vCancel, q1Case, odeCase⟩
  change conditions_ode6 v br D.W_F
  unfold conditions_ode6
  have hM0eff_deg : K.M0eff.natDegree = M0_eff_deg := by
    unfold KerD45KData.M0eff; rw [KerD45KData.linProd_natDegree, K.card_I_M0eff]
  exact fun hor => by
        have hfl0 := odeCase36_6402 odeHolds (K.HK.derivative=0)
          (K.HK.natDegree < N + K.HK.derivative.natDegree) isW2a1 (by exact hor)
        have hfl : K.HK.derivative ≠ 0 ∧ N + K.HK.derivative.natDegree ≤ K.HK.natDegree :=
          ⟨hfl0.1,Nat.le_of_not_gt hfl0.2⟩
        have hw2 := (K.w2_degree_bounds hc0 hNdom_deg hd1 hfl.1).2 hfl.2
        have hw21_Z : (N : ℤ) ≤ (K.M0eff.natDegree : ℤ) + ((D.gj 2).natDegree : ℤ) + (K.g2rem.natDegree : ℤ) := by exact_mod_cast hw2.1
        have hM0eff_Z' : (K.M0eff.natDegree : ℤ) = (M0_eff_deg : ℤ) := by exact_mod_cast hM0eff_deg
        dsimp [v, e1_tot]; push_cast; exact ⟨by linarith only [hw21_Z, hM0eff_Z'], by linarith only [hw2.2, hM0eff_Z']⟩

end B6402Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402Table4KPart19

-- merged module Binary6402Table4KPart20
section Merged_Binary6402Table4KPart20

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6402T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4K

open B6401Params hiding A
open B6402HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6402IntFarkas B6402T4Rows B6401Char2ODE B6402Table4Common B6402Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

theorem geometryRows
    (br : T4BBranch) (cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen : ℕ)
    (hcLoD : 0 < cLoDen) (hcHiD : 0 < cHiDen) (hloGD : 0 < loGDen) (hhiGD : 0 < hiGDen)
    (v : Fin 48 → ℕ) (WF : ℕ)
    (hBS : let x := t4bVec v WF
           let (ubB, eqB) := baseT4Rows 48 cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
           (∀ r ∈ ubB, RowSatLe x r) ∧ (∀ r ∈ eqB, RowSatEq x r))
    (h_heq_nat : conditions_heq_nat v br WF)
    (h_hub_nat1 : conditions_hub_nat1 v br WF)
    (h_hub_nat2 : conditions_hub_nat2 v br WF)
    (h_hR_nat : conditions_hR_nat v br WF)
    (h_hV_nat : conditions_hV_nat v br WF)
    (h_hQ1_nat : conditions_hQ1_nat v br WF)
    (h_ode0 : conditions_ode0 v br WF)
    (h_ode1 : conditions_ode1 v br WF)
    (h_ode2 : conditions_ode2 v br WF)
    (h_ode3 : conditions_ode3 v br WF)
    (h_ode4 : conditions_ode4 v br WF)
    (h_ode5 : conditions_ode5 v br WF)
    (h_ode6 : conditions_ode6 v br WF)
    (hode_lt : br.odeCase < 7) :
    (∀ r ∈ (buildT4BRows br cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen).1.toList, RowValid 49 r ∧ RowSatLe (t4bVec v WF) r) ∧
    (∀ r ∈ (buildT4BRows br cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen).2.toList, RowValid 49 r ∧ RowSatEq (t4bVec v WF) r) := by
  exact table4_K_rows_sat br cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
    hcLoD hcHiD hloGD hhiGD v WF hBS h_heq_nat h_hub_nat1 h_hub_nat2 h_hR_nat h_hV_nat h_hQ1_nat
    ⟨h_ode0,h_ode1,h_ode2,h_ode3,h_ode4,h_ode5,h_ode6⟩ hode_lt

end B6402Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402Table4KPart20

-- merged module Binary6402Table4KPart21
section Merged_Binary6402Table4KPart21

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6402T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4K

open B6401Params hiding A
open B6402HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6402IntFarkas B6402T4Rows B6401Char2ODE B6402Table4Common B6402Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

theorem valueAt (v : Fin 48 → ℕ) (wf j : ℕ) (hj : j<48) :
    t4bVec v wf ⟨j,by omega⟩=(v ⟨j,hj⟩ : ℚ)/(N : ℚ) := by unfold t4bVec; rw [dif_pos hj]
theorem valueLast (v : Fin 48 → ℕ) (wf : ℕ) : t4bVec v wf ⟨48,by decide⟩=(wf : ℚ)/(wY : ℚ) := by unfold t4bVec; rw [dif_neg (by decide)]
theorem valueNonneg (v : Fin 48 → ℕ) (wf : ℕ) (j : Fin 49) : 0≤t4bVec v wf j := by unfold t4bVec; split_ifs <;> positivity
theorem geometryValue0 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : geometryVec S K ⟨0,by decide⟩=D.n0 := by simp only [geometryVec]
theorem geometryCoord0 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : (t4bVec (geometryVec S K) D.W_F) ⟨0,by decide⟩=(D.n0 : ℚ)/(N : ℚ) := (valueAt (geometryVec S K) D.W_F 0 (by decide)).trans (congrArg (fun n : ℕ => (n:ℚ)/(N:ℚ)) (geometryValue0 S K))
theorem geometryValue1 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : geometryVec S K ⟨1,by decide⟩=D.n1 := by simp only [geometryVec]
theorem geometryCoord1 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : (t4bVec (geometryVec S K) D.W_F) ⟨1,by decide⟩=(D.n1 : ℚ)/(N : ℚ) := (valueAt (geometryVec S K) D.W_F 1 (by decide)).trans (congrArg (fun n : ℕ => (n:ℚ)/(N:ℚ)) (geometryValue1 S K))
theorem geometryValue2 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : geometryVec S K ⟨2,by decide⟩=D.n2 := by simp only [geometryVec]
theorem geometryCoord2 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : (t4bVec (geometryVec S K) D.W_F) ⟨2,by decide⟩=(D.n2 : ℚ)/(N : ℚ) := (valueAt (geometryVec S K) D.W_F 2 (by decide)).trans (congrArg (fun n : ℕ => (n:ℚ)/(N:ℚ)) (geometryValue2 S K))
theorem geometryValue3 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : geometryVec S K ⟨3,by decide⟩=D.n3 := by simp only [geometryVec]
theorem geometryCoord3 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : (t4bVec (geometryVec S K) D.W_F) ⟨3,by decide⟩=(D.n3 : ℚ)/(N : ℚ) := (valueAt (geometryVec S K) D.W_F 3 (by decide)).trans (congrArg (fun n : ℕ => (n:ℚ)/(N:ℚ)) (geometryValue3 S K))
theorem geometryValue4 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : geometryVec S K ⟨4,by decide⟩=D.nt := by simp only [geometryVec]
theorem geometryCoord4 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : (t4bVec (geometryVec S K) D.W_F) ⟨4,by decide⟩=(D.nt : ℚ)/(N : ℚ) := (valueAt (geometryVec S K) D.W_F 4 (by decide)).trans (congrArg (fun n : ℕ => (n:ℚ)/(N:ℚ)) (geometryValue4 S K))
theorem geometryValue5 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : geometryVec S K ⟨5,by decide⟩=D.a0 := by simp only [geometryVec]
theorem geometryCoord5 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : (t4bVec (geometryVec S K) D.W_F) ⟨5,by decide⟩=(D.a0 : ℚ)/(N : ℚ) := (valueAt (geometryVec S K) D.W_F 5 (by decide)).trans (congrArg (fun n : ℕ => (n:ℚ)/(N:ℚ)) (geometryValue5 S K))
theorem geometryValue6 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : geometryVec S K ⟨6,by decide⟩=D.a1 := by simp only [geometryVec]
theorem geometryCoord6 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : (t4bVec (geometryVec S K) D.W_F) ⟨6,by decide⟩=(D.a1 : ℚ)/(N : ℚ) := (valueAt (geometryVec S K) D.W_F 6 (by decide)).trans (congrArg (fun n : ℕ => (n:ℚ)/(N:ℚ)) (geometryValue6 S K))
theorem geometryValue7 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : geometryVec S K ⟨7,by decide⟩=D.a2 := by simp only [geometryVec]
theorem geometryCoord7 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : (t4bVec (geometryVec S K) D.W_F) ⟨7,by decide⟩=(D.a2 : ℚ)/(N : ℚ) := (valueAt (geometryVec S K) D.W_F 7 (by decide)).trans (congrArg (fun n : ℕ => (n:ℚ)/(N:ℚ)) (geometryValue7 S K))
theorem geometryValue8 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : geometryVec S K ⟨8,by decide⟩=D.a3 := by simp only [geometryVec]
theorem geometryCoord8 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : (t4bVec (geometryVec S K) D.W_F) ⟨8,by decide⟩=(D.a3 : ℚ)/(N : ℚ) := (valueAt (geometryVec S K) D.W_F 8 (by decide)).trans (congrArg (fun n : ℕ => (n:ℚ)/(N:ℚ)) (geometryValue8 S K))
theorem geometryCoord9 {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : (t4bVec (geometryVec S K) D.W_F) ⟨48,by decide⟩=(D.W_F : ℚ)/(wY : ℚ) := valueLast (geometryVec S K) D.W_F
theorem geometryNonneg {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) (j : Fin 49) : 0≤(t4bVec (geometryVec S K) D.W_F) j := valueNonneg _ _ j

end B6402Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402Table4KPart21

-- merged module Binary6402Table4KPart22
section Merged_Binary6402Table4KPart22

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6402T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4K

open B6401Params hiding A
open B6402HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6402IntFarkas B6402T4Rows B6401Char2ODE B6402Table4Common B6402Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

attribute [local irreducible] buildT4BRows baseT4Rows
theorem geometryFromData {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (c0 c1 : Fld) (L : Fld[X]) (hc0 : c0≠0)
    (hNdom_eq : Ndom=C c0*X+C c1*X^2+L^4) (hNdom_deg : Ndom.natDegree=N)
    (hL4 : 4*L.natDegree=N) (hd1 : Ndom.derivative=C c0) (hd2 : hasse 2 Ndom=C c1)
    (cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen : ℕ)
    (hcLoD : 0 < cLoDen) (hcHiD : 0 < cHiDen) (hloGD : 0 < loGDen) (hhiGD : 0 < hiGDen)
    (hcLo : (cLoNum : ℚ) / (cLoDen : ℚ) ≤ (D.W_F : ℚ) / (wY : ℚ))
    (hcHi : (D.W_F : ℚ) / (wY : ℚ) ≤ (cHiNum : ℚ) / (cHiDen : ℚ))
    (hloG : (loGDen : ℤ) * ((D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)) ≥ (loGNum * N : ℤ))
    (hhiG : hiGNum < hiGDen → (hiGDen : ℤ) * ((D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)) ≤ (hiGNum * N : ℤ)) :
    ∃ br : T4BBranch, br.q1Case < 3 ∧ br.odeCase < 7 ∧
      let rows := buildT4BRows br cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
      ∃ x : Fin 49 → ℚ,
        (∀ j, 0 ≤ x j) ∧
        x ⟨0, by decide⟩ = (D.n0 : ℚ) / (N : ℚ) ∧ x ⟨1, by decide⟩ = (D.n1 : ℚ) / (N : ℚ) ∧
        x ⟨2, by decide⟩ = (D.n2 : ℚ) / (N : ℚ) ∧ x ⟨3, by decide⟩ = (D.n3 : ℚ) / (N : ℚ) ∧
        x ⟨4, by decide⟩ = (D.nt : ℚ) / (N : ℚ) ∧ x ⟨48, by decide⟩ = (D.W_F : ℚ) / (wY : ℚ) ∧
        (∀ r ∈ rows.1.toList, RowValid 49 r ∧ RowSatLe x r) ∧
        (∀ r ∈ rows.2.toList, RowValid 49 r ∧ RowSatEq x r) := by
  classical
  let v := geometryVec S K
  let br := geometryBranch S K c0 c1
  let x := t4bVec v D.W_F
  have hq1_lt := (geometryBranch_bounds S K c0 c1).1
  have hode_lt := (geometryBranch_bounds S K c0 c1).2
  refine ⟨br, hq1_lt, hode_lt, x, geometryNonneg S K, (geometryCoord0 S K), (geometryCoord1 S K), (geometryCoord2 S K), (geometryCoord3 S K), (geometryCoord4 S K), (geometryCoord9 S K), ?_⟩
  have hBS := D.baseT4Rows_sat (nv := 49) (ic := 48) (by omega) (by omega)
    cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen hcLoD hcHiD hloGD hhiGD x
    (geometryCoord0 S K) (geometryCoord1 S K) (geometryCoord2 S K) (geometryCoord3 S K) (geometryCoord4 S K) (geometryCoord5 S K) (geometryCoord6 S K) (geometryCoord7 S K) (geometryCoord8 S K) (geometryCoord9 S K) hcLo hcHi hloG hhiG
  have sat := geometryRows br cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
    hcLoD hcHiD hloGD hhiGD v D.W_F hBS
    (geometry_heq_nat S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_hub_nat1 S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_hub_nat2 S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_hR_nat S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_hV_nat S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_hQ1_nat S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_ode0 S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_ode1 S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1 hd2)
    (geometry_ode2 S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_ode3 S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_ode4 S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_ode5 S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_ode6 S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    hode_lt
  exact sat

end B6402Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402Table4KPart22

-- merged module Binary6402Table4KPart23
section Merged_Binary6402Table4KPart23

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6402T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4K

open B6401Params hiding A
open B6402HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6402IntFarkas B6402T4Rows B6401Char2ODE B6402Table4Common B6402Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

attribute [local irreducible] buildT4BRows baseT4Rows
theorem table4_K_sat {D : KerD45Data} (S : KerD45Syzygy D) (hP0 : S.P0 = 0) (hM21 : S.M21 ≠ 0)
    (cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen : ℕ)
    (hcLoD : 0 < cLoDen) (hcHiD : 0 < cHiDen) (hloGD : 0 < loGDen) (hhiGD : 0 < hiGDen)
    (hcLo : (cLoNum : ℚ) / (cLoDen : ℚ) ≤ (D.W_F : ℚ) / (wY : ℚ))
    (hcHi : (D.W_F : ℚ) / (wY : ℚ) ≤ (cHiNum : ℚ) / (cHiDen : ℚ))
    (hloG : (loGDen : ℤ) * ((D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)) ≥ (loGNum * N : ℤ))
    (hhiG : hiGNum < hiGDen → (hiGDen : ℤ) * ((D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)) ≤ (hiGNum * N : ℤ)) :
    ∃ br : T4BBranch, br.q1Case < 3 ∧ br.odeCase < 7 ∧
      let rows := buildT4BRows br cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
      ∃ x : Fin 49 → ℚ,
        (∀ j, 0 ≤ x j) ∧
        x ⟨0, by decide⟩ = (D.n0 : ℚ) / (N : ℚ) ∧ x ⟨1, by decide⟩ = (D.n1 : ℚ) / (N : ℚ) ∧
        x ⟨2, by decide⟩ = (D.n2 : ℚ) / (N : ℚ) ∧ x ⟨3, by decide⟩ = (D.n3 : ℚ) / (N : ℚ) ∧
        x ⟨4, by decide⟩ = (D.nt : ℚ) / (N : ℚ) ∧ x ⟨48, by decide⟩ = (D.W_F : ℚ) / (wY : ℚ) ∧
        (∀ r ∈ rows.1.toList, RowValid 49 r ∧ RowSatLe x r) ∧
        (∀ r ∈ rows.2.toList, RowValid 49 r ∧ RowSatEq x r) := by
  classical
  obtain ⟨K⟩ : Nonempty (KerD45KData S) := ⟨mkKerD45KData S hP0 hM21⟩
  obtain ⟨c0, c1, L, hc0, hNdom_eq, hNdom_deg, hL4, hNdom_ne, hd1, hd2, _, _⟩ := Ndom_decomp
  exact geometryFromData S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1 hd2
    cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen hcLoD hcHiD hloGD hhiGD hcLo hcHi hloG hhiG

end B6402Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402Table4KPart23

-- merged module Binary6402Table4K
section Merged_Binary6402Table4K

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6402T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6402Table4K

open B6401Params hiding A
open B6402HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6402IntFarkas B6402T4Rows B6401Char2ODE B6402Table4Common B6402Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

/-! ### Part 5: Top-Level Exhaustive Table 4 Algebra Dichotomy (All 120 Branches + `EscapeUZero`) -/

/-- **Direct Syzygy Table 4 Dispatch (`table4_algebra_of_syzygy`):**
Given an explicit `S : KerD45Syzygy D` (with `S.p ≠ 0` and `U(X, P(X)) ≠ 0` already established),
`D` directly satisfies one of the Table 4A (`p0` / `b1c1`) or Table 4B (`K ≠ 0`) branches, with NO
`EscapeUZero` disjunct! -/
theorem table4_algebra_of_syzygy {D : KerD45Data} (S : KerD45Syzygy D)
    (cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen : ℕ)
    (hcLoD : 0 < cLoDen) (hcHiD : 0 < cHiDen) (hloGD : 0 < loGDen) (hhiGD : 0 < hiGDen)
    (hcLo : (cLoNum : ℚ) / (cLoDen : ℚ) ≤ (D.W_F : ℚ) / (wY : ℚ))
    (hcHi : (D.W_F : ℚ) / (wY : ℚ) ≤ (cHiNum : ℚ) / (cHiDen : ℚ))
    (hloG : (loGDen : ℤ) * ((D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)) ≥ (loGNum * N : ℤ))
    (hhiG : hiGNum < hiGDen → (hiGDen : ℤ) * ((D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)) ≤ (hiGNum * N : ℤ)) :
    (∃ br : T4ABranch,
      (match br with
       | .det | .p0Zero => True
       | .p0 m21Nz _ p0M10D4 q2M21M10 => m21Nz = false → p0M10D4 = true ∧ q2M21M10 = false
       | .b1c1 _ _ bCase => bCase < 6) ∧
      let rows := buildT4ARows br cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
      ∃ x : Fin (t4aNumVars br) → ℚ,
        (∀ j, 0 ≤ x j) ∧
        x ⟨0, by cases br <;> dsimp only [t4aNumVars] <;> omega⟩ = (D.n0 : ℚ) / (N : ℚ) ∧
        x ⟨1, by cases br <;> dsimp only [t4aNumVars] <;> omega⟩ = (D.n1 : ℚ) / (N : ℚ) ∧
        x ⟨2, by cases br <;> dsimp only [t4aNumVars] <;> omega⟩ = (D.n2 : ℚ) / (N : ℚ) ∧
        x ⟨3, by cases br <;> dsimp only [t4aNumVars] <;> omega⟩ = (D.n3 : ℚ) / (N : ℚ) ∧
        x ⟨4, by cases br <;> dsimp only [t4aNumVars] <;> omega⟩ = (D.nt : ℚ) / (N : ℚ) ∧
        x ⟨t4aNumVars br - 1, by cases br <;> dsimp only [t4aNumVars] <;> omega⟩ = (D.W_F : ℚ) / (wY : ℚ) ∧
        (∀ r ∈ rows.1.toList, RowValid (t4aNumVars br) r ∧ RowSatLe x r) ∧
        (∀ r ∈ rows.2.toList, RowValid (t4aNumVars br) r ∧ RowSatEq x r)) ∨
    (∃ br : T4BBranch, br.q1Case < 3 ∧ br.odeCase < 7 ∧
      let rows := buildT4BRows br cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
      ∃ x : Fin 49 → ℚ,
        (∀ j, 0 ≤ x j) ∧
        x ⟨0, by decide⟩ = (D.n0 : ℚ) / (N : ℚ) ∧ x ⟨1, by decide⟩ = (D.n1 : ℚ) / (N : ℚ) ∧
        x ⟨2, by decide⟩ = (D.n2 : ℚ) / (N : ℚ) ∧ x ⟨3, by decide⟩ = (D.n3 : ℚ) / (N : ℚ) ∧
        x ⟨4, by decide⟩ = (D.nt : ℚ) / (N : ℚ) ∧ x ⟨48, by decide⟩ = (D.W_F : ℚ) / (wY : ℚ) ∧
        (∀ r ∈ rows.1.toList, RowValid 49 r ∧ RowSatLe x r) ∧
        (∀ r ∈ rows.2.toList, RowValid 49 r ∧ RowSatEq x r)) := by
  by_cases hP0 : S.P0 ≠ 0
  · left
    obtain ⟨m21Nz, rGt, p0M10D4, q2M21M10, hvalid, hx⟩ :=
      table4_p0_sat S hP0 cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
        hcLoD hcHiD hloGD hhiGD hcLo hcHi hloG hhiG
    exact ⟨.p0 m21Nz rGt p0M10D4 q2M21M10, hvalid, hx⟩
  · push Not at hP0
    by_cases hM21 : S.M21 = 0
    · left
      obtain ⟨rGt, r4g4, bCase, hbLt, hx⟩ :=
        table4_b1c1_sat S hP0 hM21 cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
          hcLoD hcHiD hloGD hhiGD hcLo hcHi hloG hhiG
      exact ⟨.b1c1 rGt r4g4 bCase, hbLt, hx⟩
    · right
      exact table4_K_sat S hP0 hM21 cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
        hcLoD hcHiD hloGD hhiGD hcLo hcHi hloG hhiG

/-- **Master Exhaustive Table 4 Theorem:**
For ANY `D : KerD45Data` in bin `[cLo, cHi]` and bucket `[loG, hiG]`, EITHER:
1. `EscapeUZero D` (`U(X, P(X)) = 0` for a coprime syzygy `(p, c, b)` with `p ≠ 0`), OR
2. `D` satisfies one of the 36 valid Table 4A branches (`T4ABranch`: `det`, `p0Zero`, 10 `p0`, 24 `b1c1`), OR
3. `D` satisfies one of the 84 valid Table 4B branches (`T4BBranch`: `q1Case < 3 ∧ odeCase < 7`). -/
theorem table4_algebra_dichotomy (D : KerD45Data)
    (cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen : ℕ)
    (hcLoD : 0 < cLoDen) (hcHiD : 0 < cHiDen) (hloGD : 0 < loGDen) (hhiGD : 0 < hiGDen)
    (hcLo : (cLoNum : ℚ) / (cLoDen : ℚ) ≤ (D.W_F : ℚ) / (wY : ℚ))
    (hcHi : (D.W_F : ℚ) / (wY : ℚ) ≤ (cHiNum : ℚ) / (cHiDen : ℚ))
    (hloG : (loGDen : ℤ) * ((D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)) ≥ (loGNum * N : ℤ))
    (hhiG : hiGNum < hiGDen → (hiGDen : ℤ) * ((D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)) ≤ (hiGNum * N : ℤ)) :
    EscapeUZero D ∨
    (∃ br : T4ABranch,
      (match br with
       | .det | .p0Zero => True
       | .p0 m21Nz _ p0M10D4 q2M21M10 => m21Nz = false → p0M10D4 = true ∧ q2M21M10 = false
       | .b1c1 _ _ bCase => bCase < 6) ∧
      let rows := buildT4ARows br cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
      ∃ x : Fin (t4aNumVars br) → ℚ,
        (∀ j, 0 ≤ x j) ∧
        x ⟨0, by cases br <;> dsimp only [t4aNumVars] <;> omega⟩ = (D.n0 : ℚ) / (N : ℚ) ∧
        x ⟨1, by cases br <;> dsimp only [t4aNumVars] <;> omega⟩ = (D.n1 : ℚ) / (N : ℚ) ∧
        x ⟨2, by cases br <;> dsimp only [t4aNumVars] <;> omega⟩ = (D.n2 : ℚ) / (N : ℚ) ∧
        x ⟨3, by cases br <;> dsimp only [t4aNumVars] <;> omega⟩ = (D.n3 : ℚ) / (N : ℚ) ∧
        x ⟨4, by cases br <;> dsimp only [t4aNumVars] <;> omega⟩ = (D.nt : ℚ) / (N : ℚ) ∧
        x ⟨t4aNumVars br - 1, by cases br <;> dsimp only [t4aNumVars] <;> omega⟩ = (D.W_F : ℚ) / (wY : ℚ) ∧
        (∀ r ∈ rows.1.toList, RowValid (t4aNumVars br) r ∧ RowSatLe x r) ∧
        (∀ r ∈ rows.2.toList, RowValid (t4aNumVars br) r ∧ RowSatEq x r)) ∨
    (∃ br : T4BBranch, br.q1Case < 3 ∧ br.odeCase < 7 ∧
      let rows := buildT4BRows br cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
      ∃ x : Fin 49 → ℚ,
        (∀ j, 0 ≤ x j) ∧
        x ⟨0, by decide⟩ = (D.n0 : ℚ) / (N : ℚ) ∧ x ⟨1, by decide⟩ = (D.n1 : ℚ) / (N : ℚ) ∧
        x ⟨2, by decide⟩ = (D.n2 : ℚ) / (N : ℚ) ∧ x ⟨3, by decide⟩ = (D.n3 : ℚ) / (N : ℚ) ∧
        x ⟨4, by decide⟩ = (D.nt : ℚ) / (N : ℚ) ∧ x ⟨48, by decide⟩ = (D.W_F : ℚ) / (wY : ℚ) ∧
        (∀ r ∈ rows.1.toList, RowValid 49 r ∧ RowSatLe x r) ∧
        (∀ r ∈ rows.2.toList, RowValid 49 r ∧ RowSatEq x r)) := by
  by_cases hdet : D.detM ≠ 0
  · right; left
    exact ⟨.det, trivial, D.table4_det_sat hdet cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
      hcLoD hcHiD hloGD hhiGD hcLo hcHi hloG hhiG⟩
  · push Not at hdet
    obtain ⟨p, c, b, hne, hcop, hsyz⟩ := D.exists_coprime_syzygy hdet
    by_cases hp : p = 0
    · subst hp
      right; left
      have hne' : c ≠ 0 ∨ b ≠ 0 := hne.resolve_left (not_not.mpr rfl)
      have hcop' : ∀ d : Fld[X], d ∣ c → d ∣ b → IsUnit d := fun d hdc hdb => hcop d (dvd_zero d) hdc hdb
      have hsyz' : ∀ j : Fin 3, c * D.Cj j + b * D.Bj j = 0 := fun j => by
        simpa using hsyz j
      exact ⟨.p0Zero, trivial, D.table4_p0Zero_sat hne' hcop' hsyz'
        cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
        hcLoD hcHiD hloGD hhiGD hcLo hcHi hloG hhiG⟩
    · by_cases hUP : p.comp (X ^ 2) * D.P + b.comp (X ^ 2) + X * c.comp (X ^ 2) = 0
      · left; exact ⟨p, c, b, hp, hcop, hsyz, hUP⟩
      · right
        exact table4_algebra_of_syzygy ⟨p, c, b, hp, hcop, hsyz, hUP⟩
          cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
          hcLoD hcHiD hloGD hhiGD hcLo hcHi hloG hhiG


end B6402Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6402Table4K
