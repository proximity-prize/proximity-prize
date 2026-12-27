-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.PluckerShear
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Koala7000.Plucker
noncomputable section
open Polynomial MvPolynomial Finset
open Koala7000.TriNodeRank (TriSupport triCount LocalJet localShear localTrunc coeff_localTrunc)
open Koala6971.Order2 (TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul)
open K1_14_1 (otherBlock)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open scoped Polynomial BigOperators
section SimplePoleKerSec
variable {F : Type} [Field F]
theorem mobius_centered_mem_ker (i : Fin 2) (B L D g : ℕ) (a b c' : F) (hb : b ≠ 0)
    {ι : Type*} [Fintype ι] (V : ι → LocalJet F)
    (hVD : ∀ m, ∀ e ∈ (V m).support, e 0 ≤ D)
    (hVker : ∀ m, ∀ r ≤ g, localTrunc F L (localShear F (hasseY r (V m))) = 0)
    (q : ι → Polynomial F)

    (polyEntry : (Fin 3 →₀ ℕ) → ℕ → Polynomial F)
    (hdeg : ∀ e a, (polyEntry e a).natDegree ≤ B)
    (Q : TrueSource2 F)
    (hQ_coeff : ∀ e aX, ((Q.coeff e).coeff aX) = embedUnivarSeed i (mobiusHomog B a b c' (polyEntry e aX)))
    (hQ_eval : ∀ (R : Type) [CommRing R] [Algebra F R] (u : R) (y z v : R) (base : Polynomial F →+* R),
      (∀ s : F, base (Polynomial.C s) = algebraMap F R s) →
      (∑ e ∈ Q.support, ∑ k ∈ (Q.coeff e).support,
        Polynomial.aeval u (polyEntry e k) * base (Polynomial.monomial k 1) * y ^ e 0 * z ^ e 1 * v ^ e 2) =
      ∑ m : ι, Polynomial.aeval u (q m) * MvPolynomial.eval₂Hom base ![y - u, z, v] (V m)) :
    ∀ r ≤ g,
      (MvPolynomial.C (Polynomial.X ^ L) : JetPolys2 (SeedFrac F)) ∣
        forward2Gen Polynomial.X (Polynomial.C (residue i a b c')) (sourceHasse2Gen i r Q) := by
  classical

  let SF := SeedFrac F
  letI : Field SF := inferInstanceAs (Field (SeedFrac F))
  let JR := JetPolys2 SF
  letI : CommRing JR := inferInstanceAs (CommRing (JetPolys2 (SeedFrac F)))
  let inc : F →+* SF := algebraMap F SF
  let zi : SF := algebraMap (Seed F) SF (MvPolynomial.X i)
  let u0 : SF := inc b + inc c' * zi
  have hu0 : u0 ≠ 0 := by
    have hpoly : (MvPolynomial.C b + MvPolynomial.C c' * MvPolynomial.X i : Seed F) ≠ 0 := by
      intro h
      have hv := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : F))) h
      simp at hv; exact hb hv
    intro hz
    apply hpoly
    apply IsFractionRing.injective (Seed F) SF
    rw [map_zero]; convert hz using 1
    simp only [u0, inc, zi, map_add, map_mul, IsScalarTower.algebraMap_apply F (Seed F) SF,
      MvPolynomial.algebraMap_eq]

  let ratio : SF := -(inc c') * u0⁻¹
  let invPoly : Polynomial SF :=
    ∑ k ∈ Finset.range (g + 1), Polynomial.C (u0⁻¹ * ratio ^ k) * Polynomial.X ^ k
  have hinv_mod :
      (Polynomial.C u0 + Polynomial.C (inc c') * Polynomial.X) * invPoly =
        1 - Polynomial.C (ratio ^ (g + 1)) * Polynomial.X ^ (g + 1) := by
    have h1 : Polynomial.C u0 + Polynomial.C (inc c') * Polynomial.X =
        Polynomial.C u0 * (1 - Polynomial.C ratio * Polynomial.X) := by
      have hmul_u0 : Polynomial.C u0 * Polynomial.C ratio = -Polynomial.C (inc c') := by
        rw [← map_mul, show u0 * ratio = -(inc c') from by
          dsimp only [ratio]; rw [mul_left_comm, mul_inv_cancel₀ hu0, mul_one]]
        rw [map_neg]
      calc Polynomial.C u0 + Polynomial.C (inc c') * Polynomial.X
          = Polynomial.C u0 - (-Polynomial.C (inc c')) * Polynomial.X := by ring
        _ = Polynomial.C u0 - (Polynomial.C u0 * Polynomial.C ratio) * Polynomial.X := by rw [hmul_u0]
        _ = Polynomial.C u0 * (1 - Polynomial.C ratio * Polynomial.X) := by ring
    have h2 : invPoly = Polynomial.C u0⁻¹ * ∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k := by
      unfold invPoly
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [map_mul, map_pow, mul_pow]; ring
    rw [h1, h2]
    have hgeom : (1 - Polynomial.C ratio * Polynomial.X) *
        (∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k) =
        1 - (Polynomial.C ratio * Polynomial.X) ^ (g + 1) := by
      calc (1 - Polynomial.C ratio * Polynomial.X) * ∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k
          = (∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k) *
              (1 - Polynomial.C ratio * Polynomial.X) := mul_comm _ _
        _ = 1 - (Polynomial.C ratio * Polynomial.X) ^ (g + 1) := geom_sum_mul_neg _ _
    calc Polynomial.C u0 * (1 - Polynomial.C ratio * Polynomial.X) *
            (Polynomial.C u0⁻¹ * ∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k)
        = (Polynomial.C u0 * Polynomial.C u0⁻¹) *
            ((1 - Polynomial.C ratio * Polynomial.X) * ∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k) := by ring
      _ = 1 * (1 - (Polynomial.C ratio * Polynomial.X) ^ (g + 1)) := by
          rw [← map_mul, mul_inv_cancel₀ hu0, map_one, hgeom]
      _ = 1 - Polynomial.C (ratio ^ (g + 1)) * Polynomial.X ^ (g + 1) := by
          rw [one_mul, mul_pow, ← map_pow]

  let c0 : SF := residue i a b c'
  have hc0_eq : c0 = inc a * zi * u0⁻¹ := by
    unfold c0 residue
    simp only [inc, zi, u0, div_eq_mul_inv]
    rfl
  let cEps : Polynomial SF :=
    (Polynomial.C (inc a * zi) + Polynomial.C (inc a) * Polynomial.X) * invPoly
  have hcEps0 : cEps.coeff 0 = c0 := by
    simp only [cEps, invPoly, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_zero,
      mul_zero, add_zero, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single 0]
    · simp [hc0_eq, mul_assoc]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h'; exact (h' (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim

  let Δ : Polynomial SF := Polynomial.C c0 - cEps
  have hX_dvd_Δ : Polynomial.X ∣ Δ := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, hcEps0, sub_self]

  let sfToJR : SF →+* JR := (MvPolynomial.C (R := Polynomial SF)).comp Polynomial.C
  let liftJR : Polynomial SF →+* Polynomial JR := Polynomial.mapRingHom sfToJR

  let Y0 : JR := MvPolynomial.C Polynomial.X * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C c0)
  let Y1 : JR := MvPolynomial.C Polynomial.X * MvPolynomial.X 1 + MvPolynomial.X 0
  let Y2 : JR := MvPolynomial.C Polynomial.X * MvPolynomial.X 2 + MvPolynomial.X 1

  let seedShift : Seed F →+* Polynomial SF :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp inc)
      (fun j => if j = i then Polynomial.C zi + Polynomial.X else Polynomial.C (algebraMap (Seed F) SF (MvPolynomial.X j)))
  have hseedShift_coeff (s : Seed F) (r : ℕ) :
      (seedShift s).coeff r = algebraMap (Seed F) SF (K1_14_1_3.seedCoeff (R := F) i r s) := by

    have hcomp : seedShift = (Polynomial.mapRingHom (algebraMap (Seed F) SF)).comp (K1_14_1_3.translation i).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [seedShift, K1_14_1_3.translation, inc, IsScalarTower.algebraMap_apply F (Seed F) SF,
          MvPolynomial.algebraMap_eq]
      · intro j
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          seedShift, K1_14_1_3.translation, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X,
          Polynomial.coe_mapRingHom]
        split_ifs with hji
        · subst hji; simp [zi]
        · simp
    rw [hcomp, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    rfl

  let FQ : Polynomial JR :=
    ∑ e ∈ Q.support, ∑ k ∈ (Q.coeff e).support,
      liftJR (seedShift ((Q.coeff e).coeff k)) *
        Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1 : SF)) * Y0 ^ e 0 * Y1 ^ e 1 * Y2 ^ e 2)

  have hFQ_coeff (r : ℕ) :
      FQ.coeff r = forward2Gen Polynomial.X (Polynomial.C c0) (sourceHasse2Gen i r Q) := by
    rw [show FQ.coeff r = ∑ e ∈ Q.support, ∑ k ∈ (Q.coeff e).support,
        sfToJR ((seedShift ((Q.coeff e).coeff k)).coeff r) *
          (MvPolynomial.C (Polynomial.monomial k (1 : SF)) * Y0 ^ e 0 * Y1 ^ e 1 * Y2 ^ e 2) from by
      simp only [FQ, Polynomial.finsetSum_coeff, liftJR, Polynomial.coe_mapRingHom]
      apply Finset.sum_congr rfl; intro e _
      apply Finset.sum_congr rfl; intro k _
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_map]]

    conv_rhs =>
      rw [show sourceHasse2Gen i r Q = ∑ e ∈ Q.support, MvPolynomial.monomial e
        (∑ k ∈ (Q.coeff e).support, Polynomial.monomial k (K1_14_1_3.seedCoeff (R := F) i r ((Q.coeff e).coeff k))) from rfl]
      rw [map_sum]
    apply Finset.sum_congr rfl; intro e _
    rw [forward_constant_monomial, Polynomial.map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    rw [hseedShift_coeff, Polynomial.map_monomial]
    change MvPolynomial.C (Polynomial.C ((algebraMap (Seed F) SF) ((K1_14_1_3.seedCoeff i r) ((Q.coeff e).coeff k)))) *
        (MvPolynomial.C (Polynomial.monomial k (1 : SF)) * Y0 ^ e 0 * Y1 ^ e 1 * Y2 ^ e 2) = _
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul MvPolynomial.C, Polynomial.C_mul_monomial, mul_one]

  let linDen : Polynomial SF := Polynomial.C u0 + Polynomial.C (inc c') * Polynomial.X
  have hmod_entry (p : Polynomial F) (hp : p.natDegree ≤ B) :
      Polynomial.X ^ (g + 1) ∣
        seedShift (embedUnivarSeed i (mobiusHomog B a b c' p)) -
          linDen ^ B * Polynomial.aeval cEps (p.map (Polynomial.C.comp inc)) := by

    have hshift_eval (q : Polynomial F) :
        seedShift (embedUnivarSeed i q) = Polynomial.aeval (Polynomial.C zi + Polynomial.X) (q.map (Polynomial.C.comp inc)) := by
      induction q using Polynomial.induction_on' with
      | add q1 q2 h1 h2 =>
        rw [show embedUnivarSeed i (q1 + q2) = embedUnivarSeed i q1 + embedUnivarSeed i q2 from map_add _ _ _,
          map_add, Polynomial.map_add, map_add, h1, h2]
      | monomial k s =>
        simp [embedUnivarSeed, seedShift, Polynomial.aeval_monomial, Polynomial.map_monomial]
    rw [hshift_eval, mobiusHomog]
    have hlin_cEps : Polynomial.X ^ (g + 1) ∣
        (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) - linDen * cEps := by
      have heq : (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) - linDen * cEps =
          (Polynomial.C (inc a * zi) + Polynomial.C (inc a) * Polynomial.X) *
            (Polynomial.C (ratio ^ (g + 1)) * Polynomial.X ^ (g + 1)) := by
        have hmul : linDen * cEps = (Polynomial.C (inc a * zi) + Polynomial.C (inc a) * Polynomial.X) *
            (linDen * invPoly) := by dsimp only [cEps]; ring
        rw [hmul, hinv_mod]
        simp only [map_mul]; ring
      rw [heq]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have hpow_dvd (k : ℕ) :
        Polynomial.X ^ (g + 1) ∣
          (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) ^ k - (linDen * cEps) ^ k :=
      dvd_trans hlin_cEps (sub_dvd_pow_sub_pow _ _ k)

    have hidSF (x : Polynomial SF) : algebraMap (Polynomial SF) (Polynomial SF) x = x := rfl
    have hL : Polynomial.aeval (Polynomial.C zi + Polynomial.X) ((mobiusHomog B a b c' p).map (Polynomial.C.comp inc)) =
        ∑ k ∈ Finset.range (B + 1),
          Polynomial.C (inc (p.coeff k)) * (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) ^ k *
            linDen ^ (B - k) := by
      unfold mobiusHomog
      rw [Polynomial.map_sum, map_sum]
      apply Finset.sum_congr rfl; intro k _
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C,
        Polynomial.map_X, map_mul, map_pow, map_add, Polynomial.aeval_C, Polynomial.aeval_X,
        RingHom.comp_apply, hidSF]
      have hlin_eq : Polynomial.C (inc b) + Polynomial.C (inc c') * (Polynomial.C zi + Polynomial.X) = linDen := by
        simp only [linDen, u0, map_add, map_mul]; ring
      rw [hlin_eq]
    have hR : linDen ^ B * Polynomial.aeval cEps (p.map (Polynomial.C.comp inc)) =
        ∑ k ∈ Finset.range (B + 1),
          Polynomial.C (inc (p.coeff k)) * (linDen * cEps) ^ k * linDen ^ (B - k) := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
      rw [Polynomial.map_sum, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      rw [Finset.mem_range] at hk
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, RingHom.comp_apply, hidSF]
      have hBk : linDen ^ k * linDen ^ (B - k) = linDen ^ B := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hcEps_pow : cEps ^ k =
          (Polynomial.C (inc a * zi) + Polynomial.C (inc a) * Polynomial.X) ^ k * invPoly ^ k := mul_pow _ _ k
      rw [← hBk, mul_pow linDen cEps, hcEps_pow]; ring
    rw [← mobiusHomog, hL, hR, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    have : Polynomial.C (inc (p.coeff k)) * (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) ^ k * linDen ^ (B - k) -
        Polynomial.C (inc (p.coeff k)) * (linDen * cEps) ^ k * linDen ^ (B - k) =
        Polynomial.C (inc (p.coeff k)) * linDen ^ (B - k) *
          ((Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) ^ k - (linDen * cEps) ^ k) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right (hpow_dvd k) _

  let baseJR : Polynomial F →+* Polynomial JR :=
    Polynomial.C.comp (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
  let F_model : Polynomial JR :=
    liftJR (linDen ^ B) *
      ∑ m : ι, Polynomial.aeval (liftJR cEps) ((q m).map (Polynomial.C.comp (sfToJR.comp inc))) *
        MvPolynomial.eval₂Hom baseJR ![Polynomial.C Y0 - liftJR cEps, Polynomial.C Y1, Polynomial.C Y2] (V m)
  have hFQ_mod : Polynomial.X ^ (g + 1) ∣ FQ - F_model := by

    let algJR : Algebra F (Polynomial JR) := (Polynomial.C.comp (sfToJR.comp inc)).toAlgebra
    letI : Algebra F (Polynomial JR) := algJR
    have hidJR (x : Polynomial JR) : algebraMap (Polynomial JR) (Polynomial JR) x = x := rfl
    have hbaseF : ∀ s : F, baseJR (Polynomial.C s) = algebraMap F (Polynomial JR) s := fun s => by
      change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.C s))) =
        Polynomial.C (MvPolynomial.C (Polynomial.C (inc s)))
      rw [Polynomial.map_C]
    have heval := hQ_eval (Polynomial JR) (liftJR cEps) (Polynomial.C Y0) (Polynomial.C Y1) (Polynomial.C Y2) baseJR hbaseF
    have hFmodel_eq : F_model =
        ∑ e ∈ Q.support, ∑ k ∈ (Q.coeff e).support,
          liftJR (linDen ^ B * Polynomial.aeval cEps ((polyEntry e k).map (Polynomial.C.comp inc))) *
            Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1 : SF)) * Y0 ^ e 0 * Y1 ^ e 1 * Y2 ^ e 2) := by
      have hidSF (x : Polynomial SF) : algebraMap (Polynomial SF) (Polynomial SF) x = x := rfl
      have haeval_lift (p : Polynomial F) :
          Polynomial.aeval (liftJR cEps) p = liftJR (Polynomial.aeval cEps (p.map (Polynomial.C.comp inc))) := by
        induction p using Polynomial.induction_on' with
        | add p1 p2 h1 h2 => simp [h1, h2]
        | monomial k s =>
          simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X, RingHom.comp_apply, hidSF]
          have : algebraMap F (Polynomial JR) s = liftJR (Polynomial.C (inc s)) := by
            change Polynomial.C (MvPolynomial.C (Polynomial.C (inc s))) = Polynomial.map sfToJR (Polynomial.C (inc s))
            rw [Polynomial.map_C]; rfl
          rw [this]
      have haeval_q (m : ι) :
          Polynomial.aeval (liftJR cEps) ((q m).map (Polynomial.C.comp (sfToJR.comp inc))) =
            Polynomial.aeval (liftJR cEps) (q m) := by
        induction q m using Polynomial.induction_on' with
        | add p1 p2 h1 h2 => rw [Polynomial.map_add, map_add, map_add, h1, h2]
        | monomial k s =>
          simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X, RingHom.comp_apply, hidJR]
          rfl
      dsimp only [F_model]
      simp_rw [haeval_q, ← heval, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro e _
      apply Finset.sum_congr rfl; intro k _
      rw [haeval_lift, map_mul]
      have hmonk : baseJR (Polynomial.monomial k (1 : F)) =
          Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1 : SF))) := by
        change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.monomial k (1 : F)))) = _
        rw [Polynomial.map_monomial, map_one]
      rw [hmonk]
      simp only [← map_pow Polynomial.C, map_mul Polynomial.C]
      ring
    rw [hFmodel_eq]
    dsimp only [FQ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun e _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [← sub_mul, ← map_sub, hQ_coeff e k]
    have hdvd1 := map_dvd liftJR (hmod_entry (polyEntry e k) (hdeg e k))
    have hXmap : liftJR (Polynomial.X ^ (g + 1)) = Polynomial.X ^ (g + 1) := by
      simp [liftJR]
    rw [hXmap] at hdvd1
    exact dvd_mul_of_dvd_left hdvd1 _

  have hY0_sub : Polynomial.C Y0 - liftJR cEps =
      Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0) + liftJR Δ := by
    have hC0 : liftJR (Polynomial.C c0) = Polynomial.C (MvPolynomial.C (Polynomial.C c0)) := by
      change Polynomial.map sfToJR (Polynomial.C c0) = _
      rw [Polynomial.map_C]; rfl
    have hΔ : liftJR Δ = Polynomial.C (MvPolynomial.C (Polynomial.C c0)) - liftJR cEps := by
      dsimp only [Δ]; rw [map_sub, hC0]
    rw [hΔ]; dsimp only [Y0]; rw [map_add]; ring
  have hFmodel_coeff (r : ℕ) (hr : r ≤ g) :
      (MvPolynomial.C (Polynomial.X ^ L) : JR) ∣ F_model.coeff r := by

    have hdvd_mul (d0 : JR) (A P : Polynomial JR) (hP : ∀ t ≤ g, d0 ∣ P.coeff t) :
        ∀ t ≤ g, d0 ∣ (A * P).coeff t := by
      intro t ht
      rw [Polynomial.coeff_mul]
      refine Finset.dvd_sum fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      exact dvd_mul_of_dvd_right (hP x.2 (by omega)) _
    dsimp only [F_model]
    refine hdvd_mul _ _ _ (fun t ht => ?_) r hr
    rw [Polynomial.finsetSum_coeff]
    refine Finset.dvd_sum fun m _ => ?_
    refine hdvd_mul _ _ _ (fun s hs => ?_) t ht

    let algJR : Algebra F (Polynomial JR) := (Polynomial.C.comp (sfToJR.comp inc)).toAlgebra
    letI : Algebra F (Polynomial JR) := algJR
    have hbaseF2 : ∀ x : F, baseJR (Polynomial.C x) = algebraMap F (Polynomial JR) x := fun x => by
      change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.C x))) =
        Polynomial.C (MvPolynomial.C (Polynomial.C (inc x)))
      rw [Polynomial.map_C]
    rw [hY0_sub, eval₂_add_hasseY baseJR hbaseF2
      (Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0)) (liftJR Δ)
      (Polynomial.C Y1) (Polynomial.C Y2) D (V m) (hVD m)]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.dvd_sum fun j _ => ?_
    by_cases hj : j ≤ g
    · have hevalC :
          MvPolynomial.eval₂Hom baseJR
            ![Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0), Polynomial.C Y1, Polynomial.C Y2]
            (hasseY j (V m)) =
          Polynomial.C (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
            ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0, Y1, Y2] (hasseY j (V m))) := by
        have hcomp : MvPolynomial.eval₂Hom baseJR
            ![Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0), Polynomial.C Y1, Polynomial.C Y2] =
            Polynomial.C.comp (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
              ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0, Y1, Y2]) := by
          apply MvPolynomial.ringHom_ext
          · intro p
            rw [MvPolynomial.eval₂Hom_C]
            change Polynomial.C _ = Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p))
            rw [MvPolynomial.eval₂Hom_C]
          · intro k
            fin_cases k
            · rw [MvPolynomial.eval₂Hom_X']
              change Polynomial.C _ = Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0))
              rw [MvPolynomial.eval₂Hom_X']; rfl
            · rw [MvPolynomial.eval₂Hom_X']
              change Polynomial.C _ = Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1))
              rw [MvPolynomial.eval₂Hom_X']; rfl
            · rw [MvPolynomial.eval₂Hom_X']
              change Polynomial.C _ = Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2))
              rw [MvPolynomial.eval₂Hom_X']; rfl
        exact RingHom.congr_fun hcomp (hasseY j (V m))
      have hY1 : Y1 = MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1 := add_comm _ _
      have hY2 : Y2 = MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2 := add_comm _ _
      rw [hevalC, hY1, hY2, Polynomial.coeff_mul_C]
      exact dvd_mul_of_dvd_right (fwdX_C_dvd_of_localTrunc_zero inc L (hasseY j (V m)) (hVker m j hj)) _
    ·
      have hdvd_X : Polynomial.X ^ (g + 1) ∣ (liftJR Δ) ^ j := by
        have h1 : Polynomial.X ∣ liftJR Δ := by
          have := map_dvd liftJR hX_dvd_Δ
          simpa [liftJR] using this
        exact dvd_trans (pow_dvd_pow Polynomial.X (by omega : g + 1 ≤ j)) (pow_dvd_pow_of_dvd h1 j)
      obtain ⟨U, hU⟩ := dvd_mul_of_dvd_left hdvd_X
        (MvPolynomial.eval₂Hom baseJR
          ![Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0), Polynomial.C Y1, Polynomial.C Y2]
          (hasseY j (V m)))
      rw [hU, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
      exact dvd_zero _

  intro r hr
  rw [← hFQ_coeff r]
  have hdiff0 : (FQ - F_model).coeff r = 0 := by
    obtain ⟨U, hU⟩ := hFQ_mod
    rw [hU, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  have heq : FQ.coeff r = F_model.coeff r := sub_eq_zero.mp (by rwa [← Polynomial.coeff_sub])
  rw [heq]
  exact hFmodel_coeff r hr
end SimplePoleKerSec
end
end Koala7000.Plucker
end
