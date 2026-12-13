import ProximityPrize.SubmissionBinaryLower.NativeCompanionInfinity6434
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionNonzeroLog6438
import ProximityPrize.SubmissionBinaryLower.NativeCompanionNonzeroBridge6438
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDerivativeClosure6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralRdegree6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareSize6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionFinite6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 6200

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

private theorem nz_res6438 (p : K[X]) (pn : p ≠ 0) : planeMap p ≠ 0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

/-- End-to-end `A.P ≠ 0` resolution at 64.38 prices:
- Left disjunct: closes `product`, `flat`, and all four derivative-split logarithm
  regimes (`∂ g₁ ≠ 0`, `∂ g₀ = 0`, `∂(f₁/a) = 0`, `∂ w = 0`) against the existing
  64.38 companion objective (`275525`).
- Right disjunct: on the isolated generic `Reg10` obstruction (all four derivatives
  nonzero), proves both the tightened `Obj2` residual floor (`275350`, exact LP min
  `275350.9067`) and the isolated fourth-objective bound (`276128`, `-60000 * z`). -/
theorem native_companion_nonzero_resolution6438 {D : KerD45Data}
    (s : KerD45Syzygy D) (p0 : s.P0 ≠ 0)
    (p q r : K[X]) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient D) ≠ 0)
    (R T : E) (Tn : T ≠ 0)
    (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Φn : A.secondPhi B ≠ 0) (Pnz : A.P ≠ 0)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 445000)
    (gateI : 3 * ((D.W_F : ℤ) - 5242874) + 4 * ((D.n0 + D.n1 : ℕ) : ℤ) < 1048576)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0) :
    (275525 * 1000000 ≤ 1000000 * ((D.W_F : ℤ) - 5242874) + 2486891 * (D.n0 : ℤ) +
        1243347 * (D.n1 : ℤ) - 1104111 * (D.n3 : ℤ) -
        63522 * ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℤ)) ∨
    ((275350 * 1000000 ≤ 1000000 * ((D.W_F : ℤ) - 5242874) + 2486891 * (D.n0 : ℤ) +
        1243347 * (D.n1 : ℤ) - 1104111 * (D.n3 : ℤ) -
        63522 * ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℤ)) ∧
     (276128 * 1000000 ≤ 1000000 * ((D.W_F : ℤ) - 5242874) + 2486891 * (D.n0 : ℤ) +
        1243347 * (D.n1 : ℤ) - 1104111 * (D.n3 : ℤ) -
        60000 * ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℤ))) := by
  let t : ℤ := (D.W_F : ℤ) - 5242874
  let l : ℤ := (D.n0 + D.n1 : ℕ)
  let a : ℤ := (D.gj 2).natDegree
  let h : ℤ := ((D.gj 1).natDegree : ℤ) - 2097152
  let Kd := nativeDeterminantValue p q r
  let k := spatialDegree Kd
  let E₀ := planeMap q * nativeShiftedQuotient s q r
  let e := spatialDegree E₀
  let ε := max 0 (spatialDegree (planeValue s) - wY)
  let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
  let ρ := spatialDegree R
  let d₁ := spatialDegree A.layer.next
  let dy : ℤ := A.layer.den.natDegree
  let dz : ℤ := max B.num.natDegree B.den.natDegree
  let d₂ := spatialDegree B.next
  let dp := spatialDegree A.P
  let fo := spatialDegree (rationalOdd A.layer.next)
  let b := NativeAlphaData.bound4 D s
  let pole : ℤ := A.secondPhiPoleDegree B
  let z : ℤ := (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
  have bn : D.gj 1 ≠ 0 := fun z => p0 (native_P0_zero_of_middle_zero s z)
  have w0 : 5242874 ≤ D.W_F := by
    have hw := D.hWF_lo
    change 5242875 ≤ D.W_F + 1 at hw
    omega
  have w : (wY : ℤ) = 1048575 := by decide
  have qdeg := native_nonsquare_q_degree bn q qn q2 width On
  have uN := native_shifted_quotient_nonzero s p0 q r q2 r2
  have kN : Kd ≠ 0 := native_determinant_nonzero s p q r p2 q2 r2
  have EN : E₀ ≠ 0 := mul_ne_zero (nz_res6438 _ qn) uN
  have phiCap : 2 * φ + ε + 3 ≤ 2 * t := by
    have u := native_wronskian_cap_with_excess s 2 1 q qn q2
    change 2 * (q.natDegree : ℤ) + ε ≤ 2 * (D.W_F : ℤ) + 1 - 2 * (2 : ℤ) * wY - 2 * (1 : ℤ) * wY - 2 * wY at u
    change (q.natDegree : ℤ) = 1048576 + φ at qdeg
    unfold t; omega
  have kcap : k + ε + 5 ≤ 2 * t := by
    have hk := native_wronskian_quotient_cap s kN p2 q2 r2
    change k + ε + 5 ≤ 2 * ((D.W_F : ℤ) + 1 - 5242875) at hk
    unfold t; omega
  have fdeg : φ = d₁ + 2 * dy := by
    have eq := congrArg spatialDegree A.layer.odd_eq
    have dn := nz_res6438 _ A.layer.den_ne
    rw [spatialDegree_mul A.layer.next_ne (pow_ne_zero _ dn), spatialDegree_pow dn, spatialDegree_algebraMap] at eq
    exact eq
  have aCap : a ≤ t := by
    have ha := D.natDegree_gj_le 2
    change (D.gj 2).natDegree ≤ D.W_F + 1 - 5242875 at ha
    unfold a t; omega
  have hCap : h + 2 ≤ t := by
    have hh := D.natDegree_gj_le 1
    change (D.gj 1).natDegree ≤ D.W_F + 1 - 3145725 at hh
    unfold h t; omega
  have ⟨Rn, Rlo⟩ := native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
  have Rlo' : 524288 + 4 * (D.n3 : ℤ) ≤ ρ + k + 3 * l := Rlo
  have poleLower : -spatialDegree (A.secondPhi B) ≤ pole := by
    let Φ := extend (algebraMap K (AlgebraicClosure K)) (A.secondPhi B)
    rw [← spatialDegree_extend (algebraMap K (AlgebraicClosure K)) _ Φn]
    change -(((ratModel Φ).num.natDegree : ℤ) - (ratModel Φ).denom.natDegree) ≤
      ((ratModel Φ).denom.natDegree : ℤ)
    have hn0 : 0 ≤ ((ratModel Φ).num.natDegree : ℤ) := by positivity
    linarith only [hn0]
  have poleBudget : 2097152 - b - 4 * dz ≤ 4 * pole := by
    have hp := A.second_phi_infinity B Tn Φn norm
    change 2097152 - b - 4 * dz ≤ -4 * spatialDegree (A.secondPhi B) at hp
    linarith only [hp, poleLower]
  have degreeBudget : 4 * dz + 2 * d₂ ≤ d₁ := A.second_layer_degree_lower B
  have loss : (1048576 + φ) - e = -spatialDegree (nativeShiftedQuotient s q r) := by
    unfold e E₀
    rw [spatialDegree_mul (nz_res6438 _ qn) uN, spatialDegree_algebraMap, qdeg]
    ring
  have finite := native_alpha_nonzero_phi_signed_bounds6430 A B p0 bn qn r p2 q2 r2 Rn Tn Φn
    norm width cap primitive
  have polar : e ≤ k ∨ e ≤ 2 * a + 4 * ρ := by
    let b₀ := planeMap (C (Ndom.coeff 1)) * (planeMap (D.gj 2)) ^ 2 * R ^ 4
    have cn' := nz_res6438 _ (C_ne_zero.mpr locator_structure.2.1)
    have an := nz_res6438 _ D.g2_ne_zero
    have rel : E₀ = Kd + b₀ := native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
    have bdeg : spatialDegree b₀ = 2 * a + 4 * ρ := by
      unfold b₀
      rw [spatialDegree_mul (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
        spatialDegree_mul cn' (pow_ne_zero _ an), spatialDegree_pow an, spatialDegree_pow Rn,
        spatialDegree_algebraMap, spatialDegree_algebraMap, natDegree_C]
      push_cast
      simp only [a, ρ, zero_add]
    have hd := spatialDegree_add_le (rel ▸ EN)
    rw [← rel, bdeg] at hd
    exact le_max_iff.mp hd
  have comp := native_shifted_degree_max s q r qn uN qdeg (native_r_wronskian_degree_cap s r r2)
  have zCap : z ≤ t := by
    obtain ⟨g, gn, _, fact⟩ := B6407ExteriorHasse.denominator_factor (D.gj 2) D.g2_ne_zero
    have hdn : B6407ScaledShearPullback.denominator (D.gj 2) ≠ 0 :=
      fun hz => D.g2_ne_zero (by simpa [hz] using fact.symm)
    have hd := congrArg Polynomial.natDegree fact
    rw [Polynomial.natDegree_mul gn hdn] at hd
    unfold z; unfold a at aCap; omega
  have extra : (1048576 + φ) - e + 2 * pole + d₁ - 2 * d₂ ≤ 3 * k + 10 * l - 12 * (D.n3 : ℤ) + a - z := by
    rw [loss]; exact finite.2.1
  have total := Companion32.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive
  have od := congrArg spatialDegree B.odd_eq
  have dn := nz_res6438 _ B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ dn), spatialDegree_pow dn, spatialDegree_algebraMap] at od
  have eCap : 2 * e ≤ 2 * φ + a + h + b := by
    have ec := A.shifted_e_degree_cap_6438 p0 bn qn r p2 q2 r2 Tn norm
    change (q.natDegree : ℤ) = 1048576 + φ at qdeg
    unfold e E₀ a h b; omega
  have m10 : 0 ≤ ε := le_max_left _ _
  have splitC : 2 * e - 2 * φ - 2 * t + 7 - ε ≤ 0 ∨ (e ≤ 2 * φ + 2 * ε - 2 ∧ e ≤ 2 * a + 4 * ρ) := by
    rcases comp with h1 | h2
    · left; linarith only [h1, m10]
    rcases polar with q1 | q2'
    · left; linarith only [h2, q1, kcap]
    exact Or.inr ⟨h2, q2'⟩
  have quartic : b = max (t - a - 4) (max (4 * ε - 4) (h - a + 2 * ε - 2)) := rfl
  have splitF : b - t + a - 2 * ε + 4 ≤ 0 ∨ b ≤ 4 * ε - 4 := by
    rw [quartic]
    rcases max_choice (t - a - 4) (max (4 * ε - 4) (h - a + 2 * ε - 2)) with hw | hw <;> rw [hw]
    · left; linarith only [m10]
    rcases max_choice (4 * ε - 4) (h - a + 2 * ε - 2) with hw | hw <;> rw [hw]
    · exact Or.inr le_rfl
    · left; linarith only [hCap]
  have fu : b - t + a - 4 * ε + 4 ≤ 0 := by
    rcases splitF with f | f
    · linarith only [f, m10]
    · linarith only [f, aCap]
  have ss : 4 * (a + ρ + fo - d₁ - dy - t) + 2 * φ + ε + 7 ≤ 0 := by
    rcases A.second_plane_degree_cap bn qn Rn p2 q2 width with hw | hw
    · linarith only [hw, phiCap]
    · linarith only [hw, aCap]
  have bb : 4 * (dp + ρ - dy - t) + 2 * φ + ε + 11 ≤ 0 := by
    rcases A.first_plane_degree_cap bn qn Pnz Rn p2 q2 width On with hw | hw
    · linarith only [hw, phiCap]
    · linarith only [hw, hCap]
  have degP : 2 * dp + d₁ + 1 ≤ a + h := by
    have hb := A.first_cross_degree bn Pnz
    unfold a h dp d₁; linarith only [hb]
  have m28 : 2 * (1048576 + φ - e) + 2 * pole ≤ 4 * k + dp + d₂ + 14 * l - 16 * (D.n3 : ℤ) := by
    have f := finite.1 Pnz; linarith only [loss, f]
  have df : d₂ ≤ fo := by change fo = d₂ + 2 * (B.den.natDegree : ℤ) at od; omega
  have m30 : 0 ≤ 6 * (k - 4 * (D.n3 : ℤ)) - 4 * (1048576 + φ - e) - 2 * pole + a + 11 * d₂ -
      4 * d₁ - z + 28 * l - 6 * (D.n1 : ℤ) + 3 * dp := by
    have h30 := total.1 Pnz; linarith only [loss, h30]
  have poles : 2097152 - b - 2 * (fo - d₂) ≤ 4 * pole ∨ 524288 - ρ - dz ≤ pole := by
    have large : b - 2097152 < 4 * ρ := by
      change max (t - a - 4) (max (4 * ε - 4) (h - a + 2 * ε - 2)) - 2097152 < 4 * ρ
      have an : 0 ≤ a := by unfold a; positivity
      have ln : 0 ≤ l := by unfold l; positivity
      have v0 : 0 ≤ (D.n3 : ℤ) := by positivity
      change 3 * t + 4 * l < 1048576 at gateI
      have t0 : 0 ≤ t := by unfold t; clear * - w0; omega
      clear * - kcap Rlo' gateI an ln m10 v0 hCap t0; omega
    have hsp := A.split_infinity_6434 B Rn Tn Φn norm large
    change fo = d₂ + 2 * (B.den.natDegree : ℤ) at od
    rcases hsp with hL | hR
    · exact Or.inl (by linarith only [poleLower, od, hL])
    · exact Or.inr (by linarith only [poleLower, hR])
  have xphi :
      1048576 + 2 * d₁ + 4 * dy - e - fo + d₂ ≤ 2 * pole ∨
      (2097152 - b + 4 * dy - 2 * (dp - d₂) ≤ 4 * pole ∧
       1048576 - 2 * ρ + 2 * dy - (dp - d₂) ≤ 2 * pole) := by
    have hxp := A.cross_phi_infinity_split6438 B p0 bn qn r p2 q2 r2 Rn Tn Φn Pnz width norm
    rcases hxp with hA | ⟨hB1, hB2⟩
    · exact Or.inl (by linarith only [poleLower, hA])
    · exact Or.inr ⟨by linarith only [poleLower, hB1], by linarith only [poleLower, hB2]⟩
  have parts : l = (D.n0 : ℤ) + (D.n1 : ℤ) := by simp [l]
  have n0 : (0 : ℤ) ≤ D.n0 := by positivity
  have n1 : (0 : ℤ) ≤ D.n1 := by positivity
  have nv : (0 : ℤ) ≤ D.n3 := by positivity
  have m6 : 0 ≤ dz := by unfold dz; positivity
  have y0 : 0 ≤ dy := by unfold dy; positivity
  obtain ⟨route, paid⟩ := Companion35.total_refined6438 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm
    width cap primitive Pnz
  cases route with
  | product =>
    left
    change 0 ≤ 2 * (k - 4 * (D.n3 : ℤ)) - 8 * d₂ + 5 * d₁ + 8 * l + 2 * dp +
        2 * ((b - 2097152) / 2) at paid
    have lo : 2 * ((b - 2097152) / 2) ≤ b - 2097152 := by omega
    exact nonzero_product_flat6438 t l D.n3 z D.n0 D.n1 a h k e ε φ ρ d₁ dy dz d₂ dp fo b pole
      n0 n1 nv parts m6 aCap hCap m10 kcap phiCap fdeg poleBudget degreeBudget Rlo' extra
      splitC splitF fu ss bb degP m28 df m30 poles (Or.inl (by linarith only [paid, lo]))
  | flat =>
    left
    dsimp only [Companion35.refinedScore6438] at paid
    exact nonzero_product_flat6438 t l D.n3 z D.n0 D.n1 a h k e ε φ ρ d₁ dy dz d₂ dp fo b pole
      n0 n1 nv parts m6 aCap hCap m10 kcap phiCap fdeg poleBudget degreeBudget Rlo' extra
      splitC splitF fu ss bb degP m28 df m30 poles (Or.inr (by linarith only [paid, loss]))
  | logDg1Nz =>
    left
    obtain ⟨nzrow, extraRow⟩ := paid
    exact nonzero_log_closed_cases6438 t l D.n3 z D.n0 D.n1 a h k e ε φ ρ d₁ dy dz d₂ dp fo b pole
      n0 n1 nv parts y0 aCap hCap m10 kcap phiCap fdeg poleBudget degreeBudget extra eCap
      splitC splitF fu ss bb degP m28 df m30 poles xphi (by linarith only [nzrow, loss])
      (Or.inl (by linarith only [extraRow, loss]))
  | logDg0Zero =>
    left
    obtain ⟨nzrow, extraRow⟩ := paid
    exact nonzero_log_closed_cases6438 t l D.n3 z D.n0 D.n1 a h k e ε φ ρ d₁ dy dz d₂ dp fo b pole
      n0 n1 nv parts y0 aCap hCap m10 kcap phiCap fdeg poleBudget degreeBudget extra eCap
      splitC splitF fu ss bb degP m28 df m30 poles xphi (by linarith only [nzrow, loss])
      (Or.inr (Or.inl (by linarith only [extraRow, loss])))
  | logDfaZero =>
    left
    obtain ⟨nzrow, extraRow⟩ := paid
    exact nonzero_log_closed_cases6438 t l D.n3 z D.n0 D.n1 a h k e ε φ ρ d₁ dy dz d₂ dp fo b pole
      n0 n1 nv parts y0 aCap hCap m10 kcap phiCap fdeg poleBudget degreeBudget extra eCap
      splitC splitF fu ss bb degP m28 df m30 poles xphi (by linarith only [nzrow, loss])
      (Or.inr (Or.inr (Or.inl extraRow)))
  | logDwZero =>
    left
    obtain ⟨nzrow, extraRow⟩ := paid
    exact nonzero_log_closed_cases6438 t l D.n3 z D.n0 D.n1 a h k e ε φ ρ d₁ dy dz d₂ dp fo b pole
      n0 n1 nv parts y0 aCap hCap m10 kcap phiCap fdeg poleBudget degreeBudget extra eCap
      splitC splitF fu ss bb degP m28 df m30 poles xphi (by linarith only [nzrow, loss])
      (Or.inr (Or.inr (Or.inr (by linarith only [extraRow, loss]))))
  | logGenericReg10 =>
    right
    dsimp only [Companion35.refinedScore6438] at paid
    exact nonzero_log_generic_bounds6438 t l D.n3 z D.n0 D.n1 a k e ε φ ρ d₁ dy dz d₂ dp fo b pole
      zCap n0 nv parts m6 aCap m10 kcap phiCap fdeg poleBudget degreeBudget extra
      splitC splitF fu ss bb df poles xphi (by linarith only [paid, loss])

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
