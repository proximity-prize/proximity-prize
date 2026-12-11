import ProximityPrize.SubmissionBinaryLower.NativePlaneLabels6407
import ProximityPrize.SubmissionBinaryLower.BandHighFitPrice6411
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6411BandEscape

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A linePow eval_linePow arklibBoundPowQ)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ
  PjZ CjZ BjZ degZ_PjZ_le degZ_CjZ_le degZ_BjZ_le
  degZ_prod_poly_le degZ_mul_poly_le card_evalZ_poly_eq_zero_le
  makeEscapeUZ makeEscapeUZ_ne_zero makeEscapeUZ_natDegree_le makeEscapeUZ_degZ_le triEval_makeEscapeUZ)
open B6407HardScalarResidual (fits)
open B6407NativeLabelAssembly
open B6407Table4Common
open BCHKSSubstitutionVanish B6407TangentInterpolation
open B6407LabelFibre

open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

theorem load_of_extended_gap (D : KerD45Data) (upper : D.W_F<5872020)
    (gap : B6401FactorBound.G_val D.W_F D.k D.Az≤26999) :
    2*D.W_F-6*wY+2<∑ i∈D.Az,2*D.k i := by
  have g := B6401FactorBound.sum_2k_sub_1_le_G_val D.W_F D.k D.Az
  have h := D.hWF_lo
  have many := D.hAz_card
  change 1481948≤D.Az.card at many
  rw [Finset.sum_sub_distrib,Finset.sum_const] at g
  simp only [nsmul_eq_mul,Nat.cast_id,mul_one] at g
  have cast : ((∑ i∈D.Az,2*D.k i : ℕ):ℤ)=∑ i∈D.Az,2*(D.k i:ℤ) := by
    push_cast
    rfl
  rw [←cast] at g
  norm_num [wY] at h g ⊢
  omega

private lemma syzygy_prop_of_minor_ne_zero' {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]
    {P1 C1 B1 P2 C2 B2 p1 c1 b1 p2 c2 b2 : R}
    (h11 : p1 * P1 + c1 * C1 + b1 * B1 = 0) (h12 : p1 * P2 + c1 * C2 + b1 * B2 = 0)
    (h21 : p2 * P1 + c2 * C1 + b2 * B1 = 0) (h22 : p2 * P2 + c2 * C2 + b2 * B2 = 0)
    (hΔ : C1 * B2 + C2 * B1 ≠ 0) :
    p1 * c2 = p2 * c1 ∧ p1 * b2 = p2 * b1 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  have hc1 : c1 * (C1 * B2 + C2 * B1) = p1 * (P1 * B2 + P2 * B1) := by
    linear_combination B2 * h11 + B1 * h12 - (p1 * (P1 * B2 + P2 * B1) + b1 * B1 * B2) * h2
  have hc2 : c2 * (C1 * B2 + C2 * B1) = p2 * (P1 * B2 + P2 * B1) := by
    linear_combination B2 * h21 + B1 * h22 - (p2 * (P1 * B2 + P2 * B1) + b2 * B1 * B2) * h2
  have hb1 : b1 * (C1 * B2 + C2 * B1) = p1 * (P1 * C2 + P2 * C1) := by
    linear_combination C2 * h11 + C1 * h12 - (p1 * (P1 * C2 + P2 * C1) + c1 * C1 * C2) * h2
  have hb2 : b2 * (C1 * B2 + C2 * B1) = p2 * (P1 * C2 + P2 * C1) := by
    linear_combination C2 * h21 + C1 * h22 - (p2 * (P1 * C2 + P2 * C1) + c2 * C1 * C2) * h2
  constructor
  · apply mul_right_cancel₀ hΔ
    calc p1 * c2 * (C1 * B2 + C2 * B1) = p1 * (c2 * (C1 * B2 + C2 * B1)) := by ring
      _ = p1 * (p2 * (P1 * B2 + P2 * B1)) := by rw [hc2]
      _ = p2 * (p1 * (P1 * B2 + P2 * B1)) := by ring
      _ = p2 * (c1 * (C1 * B2 + C2 * B1)) := by rw [← hc1]
      _ = p2 * c1 * (C1 * B2 + C2 * B1) := by ring
  · apply mul_right_cancel₀ hΔ
    calc p1 * b2 * (C1 * B2 + C2 * B1) = p1 * (b2 * (C1 * B2 + C2 * B1)) := by ring
      _ = p1 * (p2 * (P1 * C2 + P2 * C1)) := by rw [hb2]
      _ = p2 * (p1 * (P1 * C2 + P2 * C1)) := by ring
      _ = p2 * (b1 * (C1 * B2 + C2 * B1)) := by rw [← hb1]
      _ = p2 * b1 * (C1 * B2 + C2 * B1) := by ring

private lemma char2_det3_cofactor_syzygy' {R : Type*} [CommRing R] [CharP R 2]
    (P0 P1 P2 C0 C1 C2 B0 B1 B2 : R)
    (hdet : P0 * C1 * B2 + C0 * B1 * P2 + B0 * P1 * C2 + P2 * C1 * B0 + C2 * B1 * P0 + B2 * P1 * C0 = 0) :
    let P : Fin 3 → R := ![P0, P1, P2]
    let C : Fin 3 → R := ![C0, C1, C2]
    let B : Fin 3 → R := ![B0, B1, B2]
    ∀ r1 r2 j : Fin 3,
      (C r1 * B r2 + C r2 * B r1) * P j +
      (P r1 * B r2 + P r2 * B r1) * C j +
      (P r1 * C r2 + P r2 * C r1) * B j = 0 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  intro P C B r1 r2 j
  by_cases h12 : r1 = r2
  · subst h12; simp only [CharTwo.add_self_eq_zero, zero_mul]
  · by_cases hj1 : j = r1
    · rw [hj1]; linear_combination (P r1 * C r1 * B r2 + P r1 * C r2 * B r1 + P r2 * C r1 * B r1) * h2
    · by_cases hj2 : j = r2
      · rw [hj2]; linear_combination (P r2 * C r1 * B r2 + P r2 * C r2 * B r1 + P r1 * C r2 * B r2) * h2
      · fin_cases r1 <;> fin_cases r2 <;> fin_cases j <;>
          try (exfalso; first | exact h12 rfl | exact hj1 rfl | exact hj2 rfl)
        all_goals (dsimp [P, C, B]; linear_combination hdet)

private lemma char2_det3_eq_sum' {R : Type*} [CommRing R] [CharP R 2] (M : Matrix (Fin 3) (Fin 3) R) :
    M.det =
      M 0 0 * M 1 1 * M 2 2 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 +
      M 2 0 * M 1 1 * M 0 2 + M 2 1 * M 1 2 * M 0 0 + M 2 2 * M 1 0 * M 0 1 := by
  rw [Matrix.det_fin_three]
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination -(M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 0 * M 2 2 + M 0 2 * M 1 1 * M 2 0) * h2

private theorem native_minor_exists' (D : KerD45Data)
    (load : 2 * D.W_F - 6 * wY + 2 < ∑ i ∈ D.Az, 2 * D.k i) :
    ∃ j : Fin 3, D.Cj j * D.Bj 2 + D.Cj 2 * D.Bj j ≠ 0 := by
  by_contra! h
  have h2ne : D.Bj 2 ≠ 0 ∨ D.Cj 2 ≠ 0 := by
    by_contra! hall; apply D.g2_ne_zero; unfold KerD45Data.gj
    rw [hall.1, hall.2, Polynomial.zero_comp, mul_zero, add_zero]
  let g := EuclideanDomain.gcd (D.Bj 2) (D.Cj 2)
  have hg_ne : g ≠ 0 := fun hz => h2ne.elim (fun x => x (EuclideanDomain.gcd_eq_zero_iff.mp hz).1)
    (fun x => x (EuclideanDomain.gcd_eq_zero_iff.mp hz).2)
  obtain ⟨c, hc⟩ := EuclideanDomain.gcd_dvd_left (D.Bj 2) (D.Cj 2)
  obtain ⟨b, hb⟩ := EuclideanDomain.gcd_dvd_right (D.Bj 2) (D.Cj 2)
  have ne : c ≠ 0 ∨ b ≠ 0 := by
    rcases h2ne with hB | hC
    · left; intro z; exact hB (by rw [hc, z, mul_zero])
    · right; intro z; exact hC (by rw [hb, z, mul_zero])
  have cop : ∀ d : K[X], d ∣ c → d ∣ b → IsUnit d := by
    intro d dc db
    have d1 : g * d ∣ D.Bj 2 := by rw [hc]; exact mul_dvd_mul_left g dc
    have d2 : g * d ∣ D.Cj 2 := by rw [hb]; exact mul_dvd_mul_left g db
    obtain ⟨v, hv⟩ := EuclideanDomain.dvd_gcd d1 d2
    exact isUnit_iff_exists_inv.mpr ⟨v, mul_left_cancel₀ hg_ne (by
      calc g * (d * v) = g * d * v := by ring
        _ = g := hv.symm
        _ = g * 1 := (mul_one g).symm)⟩
  have syz : ∀ j : Fin 3, c * D.Cj j + b * D.Bj j = 0 := by
    intro j; apply mul_left_cancel₀ hg_ne; rw [mul_zero]
    calc _ = (g * c) * D.Cj j + (g * b) * D.Bj j := by ring
      _ = D.Cj j * D.Bj 2 + D.Cj 2 * D.Bj j := by rw [← hc, ← hb]; ring
      _ = 0 := h j
  exact B6407QuarticPencil.zero_first_impossible D load ne cop syz

theorem escape_equation_of_large {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (seed : wYZ q f.F ≤ 1902) (upper : f.WF < 5872020)
    (S : Finset K) (hSbig : 5706 < S.card) (P : K → K[X]) (Az : K → Finset I)
    (d : ∀ z ∈ S, NativeAt f z (P z) (Az z))
    (detLoad : 3 * f.WF - 8 * wY + 1 < 2 * (∑ i : I, KerD45Data.detOrd (f.k i)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 26999) :
    ∃ (Q : BiPoly (Polynomial K)) (E₀ : Finset K),
      Q ≠ 0 ∧ Q.natDegree ≤ 1 ∧ (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 3804) ∧
      E₀.card ≤ 3804 ∧
      ∀ z (hz : z ∈ S), z ∉ E₀ → EscapeUZero (d z hz).D → triEval Q z (P z) = 0 := by
  classical
  let MZ : Matrix (Fin 3) (Fin 3) (K[X][X]) := Matrix.of fun j c =>
    match c with
    | ⟨0, _⟩ => PjZ f.fc j
    | ⟨1, _⟩ => CjZ f.fc j
    | ⟨2, _⟩ => BjZ f.fc j
  have cc : ∀ e : KerDIdx wY f.WF 1, (f.fc e).natDegree ≤ 1902 := by
    intro e
    by_cases nz : f.fc e = 0
    · simp [nz]
    have h := coord_wYZ_le_of_wYZ_ne (by decide : 0 < wY) f.fc
      (show wYZ q (∑ e, cC (f.fc e) * kerDBasisPoly e.1) ≤ 1902 by rw [← f.eq]; exact seed) e nz
    omega
  have pmap (z : K) (hz : z ∈ S) (j : Fin 3) := map_PjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
  have cmap (z : K) (hz : z ∈ S) (j : Fin 3) := map_CjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
  have bmap (z : K) (hz : z ∈ S) (j : Fin 3) := map_BjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
  have mmap (z : K) (hz : z ∈ S) : MZ.det.map (evalRingHom z) = (d z hz).D.detM := by
    rw [← Polynomial.coe_mapRingHom, RingHom.map_det (mapRingHom (evalRingHom z)) MZ]
    unfold KerD45Data.detM KerD45Data.coeffMat
    congr 1; apply Matrix.ext; intro i j
    fin_cases j
    · exact pmap z hz i
    · exact cmap z hz i
    · exact bmap z hz i
  have allDet (z : K) (hz : z ∈ S) : (d z hz).D.detM = 0 := by
    apply B6407QuarticPencil.det_excess; rwa [(d z hz).weight, (d z hz).orders]
  have detZ : MZ.det = 0 := by
    by_contra det
    have cap (a : ℕ) : (MZ.det.coeff a).natDegree ≤ 3 * 1902 := by
      rw [Matrix.det_apply, finsetSum_coeff]
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ => ?_)
      dsimp only [Function.comp_apply]
      have sm (v : ℤˣ) (p : K[X][X]) : ((v • p).coeff a).natDegree ≤ (p.coeff a).natDegree := by
        rw [Units.smul_def]; rcases Int.units_eq_one_or v with rfl | rfl <;> simp
      refine (sm _ _).trans ?_
      refine (degZ_prod_poly_le Finset.univ (fun i => MZ (σ i) i) 1902 (fun i _ b => ?_) a).trans (by simp)
      dsimp only [MZ, Matrix.of_apply]
      fin_cases i
      · exact degZ_PjZ_le f.fc cc _ b
      · exact degZ_CjZ_le f.fc cc _ b
      · exact degZ_BjZ_le f.fc cc _ b
    have cnt := card_evalZ_poly_eq_zero_le MZ.det det cap S
    have same : (S.filter fun z => MZ.det.map (evalRingHom z) = 0) = S := by
      ext z; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hz; exact (mmap z hz).trans (allDet z hz)
    rw [same] at cnt; omega
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have rep : 2 * (d z₀ hz₀).D.W_F - 6 * wY + 2 < ∑ i ∈ (d z₀ hz₀).D.Az, 2 * (d z₀ hz₀).D.k i := by
    apply load_of_extended_gap
    · rw [(d z₀ hz₀).weight]; exact upper
    · rw [(d z₀ hz₀).weight, (d z₀ hz₀).orders, (d z₀ hz₀).fitSet]; exact gap z₀ hz₀
  obtain ⟨r₁, minor⟩ := native_minor_exists' (d z₀ hz₀).D rep
  let pZ := CjZ f.fc r₁ * BjZ f.fc 2 + CjZ f.fc 2 * BjZ f.fc r₁
  let cZ := PjZ f.fc r₁ * BjZ f.fc 2 + PjZ f.fc 2 * BjZ f.fc r₁
  let bZ := PjZ f.fc r₁ * CjZ f.fc 2 + PjZ f.fc 2 * CjZ f.fc r₁
  have map_p (z : K) (hz : z ∈ S) : pZ.map (evalRingHom z) =
      (d z hz).D.Cj r₁ * (d z hz).D.Bj 2 + (d z hz).D.Cj 2 * (d z hz).D.Bj r₁ := by
    simp only [pZ, Polynomial.map_add, Polynomial.map_mul, cmap z hz, bmap z hz]
  have pn : pZ ≠ 0 := fun z => by
    have e := map_p z₀ hz₀; rw [z, Polynomial.map_zero] at e; exact minor e.symm
  have pb (i : ℕ) : (pZ.coeff i).natDegree ≤ 2 * 1902 := by
    unfold pZ; rw [Polynomial.coeff_add]
    exact (natDegree_add_le _ _).trans (max_le
      (degZ_mul_poly_le (degZ_CjZ_le f.fc cc r₁) (degZ_BjZ_le f.fc cc 2) i)
      (degZ_mul_poly_le (degZ_CjZ_le f.fc cc 2) (degZ_BjZ_le f.fc cc r₁) i))
  have cb (i : ℕ) : (cZ.coeff i).natDegree ≤ 2 * 1902 := by
    unfold cZ; rw [Polynomial.coeff_add]
    exact (natDegree_add_le _ _).trans (max_le
      (degZ_mul_poly_le (degZ_PjZ_le f.fc cc r₁) (degZ_BjZ_le f.fc cc 2) i)
      (degZ_mul_poly_le (degZ_PjZ_le f.fc cc 2) (degZ_BjZ_le f.fc cc r₁) i))
  have bb (i : ℕ) : (bZ.coeff i).natDegree ≤ 2 * 1902 := by
    unfold bZ; rw [Polynomial.coeff_add]
    exact (natDegree_add_le _ _).trans (max_le
      (degZ_mul_poly_le (degZ_PjZ_le f.fc cc r₁) (degZ_CjZ_le f.fc cc 2) i)
      (degZ_mul_poly_le (degZ_PjZ_le f.fc cc 2) (degZ_CjZ_le f.fc cc r₁) i))
  have syz (j : Fin 3) : pZ * PjZ f.fc j + cZ * CjZ f.fc j + bZ * BjZ f.fc j = 0 := by
    have sum := char2_det3_eq_sum' MZ; rw [detZ] at sum
    have h := char2_det3_cofactor_syzygy'
      (PjZ f.fc 0) (PjZ f.fc 1) (PjZ f.fc 2)
      (CjZ f.fc 0) (CjZ f.fc 1) (CjZ f.fc 2)
      (BjZ f.fc 0) (BjZ f.fc 1) (BjZ f.fc 2) (by simpa [MZ] using sum.symm) r₁ 2
    have pe (i : Fin 3) : (![PjZ f.fc 0, PjZ f.fc 1, PjZ f.fc 2] : Fin 3 → _) i = PjZ f.fc i := by fin_cases i <;> rfl
    have ce (i : Fin 3) : (![CjZ f.fc 0, CjZ f.fc 1, CjZ f.fc 2] : Fin 3 → _) i = CjZ f.fc i := by fin_cases i <;> rfl
    have be (i : Fin 3) : (![BjZ f.fc 0, BjZ f.fc 1, BjZ f.fc 2] : Fin 3 → _) i = BjZ f.fc i := by fin_cases i <;> rfl
    simpa [pZ, cZ, bZ, pe, ce, be] using h j
  let Q := makeEscapeUZ pZ cZ bZ
  let E₀ := S.filter fun z => pZ.map (evalRingHom z) = 0
  have ep : E₀.card ≤ 3804 := card_evalZ_poly_eq_zero_le pZ pn pb S
  refine ⟨Q, E₀, makeEscapeUZ_ne_zero pn, makeEscapeUZ_natDegree_le pZ cZ bZ,
    makeEscapeUZ_degZ_le pb cb bb, ep, ?_⟩
  intro z hz out es
  obtain ⟨p, c, b, pne, _, s, zero⟩ := es
  have pzn : pZ.map (evalRingHom z) ≠ 0 := fun h => out (Finset.mem_filter.mpr ⟨hz, h⟩)
  change triEval (makeEscapeUZ pZ cZ bZ) z (P z) = 0
  rw [triEval_makeEscapeUZ]
  have ms (j : Fin 3) : pZ.map (evalRingHom z) * (d z hz).D.Pj j +
      cZ.map (evalRingHom z) * (d z hz).D.Cj j + bZ.map (evalRingHom z) * (d z hz).D.Bj j = 0 := by
    have h := congrArg (Polynomial.map (evalRingHom z)) (syz j)
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_zero, pmap z hz, cmap z hz, bmap z hz] using h
  have ⟨cp, bp⟩ := syzygy_prop_of_minor_ne_zero' (ms r₁) (ms 2) (s r₁) (s 2) (by rwa [map_p z hz] at pzn)
  have n : p.comp (X ^ 2) ≠ 0 := fun e => pne ((comp_X_sq_eq_zero_iff _).mp e)
  apply mul_left_cancel₀ n; rw [mul_zero]
  have c2 : (pZ.map (evalRingHom z)).comp (X ^ 2) * c.comp (X ^ 2) =
      p.comp (X ^ 2) * (cZ.map (evalRingHom z)).comp (X ^ 2) := by rw [← mul_comp, ← mul_comp, cp]
  have b2 : (pZ.map (evalRingHom z)).comp (X ^ 2) * b.comp (X ^ 2) =
      p.comp (X ^ 2) * (bZ.map (evalRingHom z)).comp (X ^ 2) := by rw [← mul_comp, ← mul_comp, bp]
  have e : p.comp (X ^ 2) * P z + b.comp (X ^ 2) + X * c.comp (X ^ 2) = 0 := by
    rw [← (d z hz).message]; exact zero
  linear_combination (pZ.map (evalRingHom z)).comp (X ^ 2) * e - b2 - X * c2


#print axioms escape_equation_of_large
end ProximityPrize.SubmissionBinaryLower.B6411BandEscape
