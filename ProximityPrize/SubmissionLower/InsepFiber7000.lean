import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.RingTheory.LocalRing.Basic
import ProximityPrize.SubmissionLower.CurveRR7000
import ProximityPrize.SubmissionLower.LocalSurface2D7000
import ProximityPrize.SubmissionLower.SurfaceAtlas7000
import ProximityPrize.SubmissionLower.SurfaceBlowup7000
import ProximityPrize.SubmissionLower.SurfaceInter7000
import ProximityPrize.SubmissionLower.SurfaceCanonical7000
import ProximityPrize.SubmissionLower.SmoothAdjunction7000
import ProximityPrize.SubmissionLower.CurveFiberDeg7000
import ProximityPrize.SubmissionLower.TameJung7000
import ProximityPrize.SubmissionLower.BranchContactCore7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Inseparable-Implies-X-Separable Dichotomy (`InsepFiber7000`)

For any prime divisor `D_j` horizontal over `ℙ¹_z` in a tame cover `K / C(X, z)` (`d < char C`),
if `L_j / C(zbar)` is inseparable (`Dt zbar = 0`), then `zbar = y^p`, `D_j` is horizontal over
`ℙ¹_X`, and `Dt Xbar ≠ 0` (so `L_j / C(Xbar)` is finite separable).
-/

namespace InsepFiber7000

noncomputable section

open scoped BigOperators Classical Polynomial
open IsLocalRing IsDedekindDomain
open LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000
open SurfaceInter7000 SurfaceCanonical7000 SmoothAdjunction7000
open CurveFiberDeg7000 TameJung7000 BranchContactCore7000

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]

/-- Two-variable polynomial evaluation `C[X][X] →ₐ[C] L` sending `C X ↦ u` and `X ↦ v`. -/
private def ev2Hom {C L : Type*} [Field C] [Field L] [Algebra C L] (u v : L) : C[X][X] →ₐ[C] L :=
  { Polynomial.eval₂RingHom (Polynomial.aeval (R := C) u).toRingHom v with
    commutes' := fun c => by
      change Polynomial.eval₂ (Polynomial.aeval (R := C) u).toRingHom v (Polynomial.C (Polynomial.C c)) =
        algebraMap C L c
      rw [Polynomial.eval₂_C]
      exact (Polynomial.aeval (R := C) u).commutes c }

private lemma ev2Hom_C {C L : Type*} [Field C] [Field L] [Algebra C L] (u v : L) (g : C[X]) :
    ev2Hom (C := C) u v (Polynomial.C g) = Polynomial.aeval (R := C) u g :=
  Polynomial.eval₂_C _ _

private lemma ev2Hom_X {C L : Type*} [Field C] [Field L] [Algebra C L] (u v : L) :
    ev2Hom (C := C) u v Polynomial.X = v :=
  Polynomial.eval₂_X _ _

private lemma aeval_mem_adjoin_pair {C L : Type*} [Field C] [Field L] [Algebra C L]
    {u : L} {M : IntermediateField C L} (hu : u ∈ M) (g : C[X]) :
    Polynomial.aeval (R := C) u g ∈ M := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂ => rw [map_add]; exact M.add_mem h₁ h₂
  | monomial m c =>
    rw [Polynomial.aeval_monomial]
    exact M.mul_mem (M.algebraMap_mem c) (pow_mem hu m)

private lemma ev2Hom_mem_adjoin {C L : Type*} [Field C] [Field L] [Algebra C L]
    {u v : L} {M : IntermediateField C L} (hu : u ∈ M) (hv : v ∈ M) (F : C[X][X]) :
    ev2Hom (C := C) u v F ∈ M := by
  induction F using Polynomial.induction_on' with
  | add F₁ F₂ h₁ h₂ => rw [map_add]; exact M.add_mem h₁ h₂
  | monomial n g =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ev2Hom_C, ev2Hom_X]
    exact M.mul_mem (aeval_mem_adjoin_pair hu g) (pow_mem hv n)

/-- Step 1: If `zbar = y_z^p` in `L = ResidueField D_j.1` and `[K : K0Field C] < p`, then `D_j`
cannot be vertical over `X` (`ord_{D_j}(X) = 0` and `ord_{D_j}(X - c) = 0` for all `c : C`). -/
private lemma X_horiz_of_pth_root_zbar {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    {D_j : S.toProjModel.PrimeDiv}
    (hDj_z0 : S.ordVal D_j (zk C K) = 0)
    (hDj_zhoriz : ∀ c : C, S.ordVal D_j (zk C K - algebraMap C K c) = 0)
    {p : ℕ} (hp : p.Prime) (hd_lt_p : Module.finrank (K0Field C) K < p)
    (y_z : IsLocalRing.ResidueField D_j.1)
    (hy_z : y_z ^ p = IsLocalRing.residue D_j.1
      ⟨zk C K, (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)⟩) :
    S.ordVal D_j (Xk C K) = 0 ∧ ∀ c : C, S.ordVal D_j (Xk C K - algebraMap C K c) = 0 := by
  let L := IsLocalRing.ResidueField D_j.1
  let zbar : L := IsLocalRing.residue D_j.1
    ⟨zk C K, (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)⟩
  have hzbar_nc : zbar ∉ Set.range (algebraMap C L) := by
    rintro ⟨c, hc⟩
    have hsub_m : (⟨zk C K - algebraMap C K c, D_j.1.sub_mem
        ((dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega))
        (D_j.1.algebraMap_mem c)⟩ : D_j.1) ∈ maximalIdeal D_j.1 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]; change zbar - algebraMap C L c = 0; rw [hc, sub_self]
    have hpos : 0 < S.ordVal D_j (zk C K - algebraMap C K c) :=
      (dvrOrd_pos_iff D_j.1 (zk_sub_const_ne_zero c)).mpr ⟨_, hsub_m⟩
    have := hDj_zhoriz c; omega
  have hAD_pos : 0 < inter S (poleDivX S) (Finsupp.single D_j 1) := by
    have hAD_nn : 0 ≤ inter S (poleDivX S) (Finsupp.single D_j 1) := by
      rw [← poleDiv_X0_eq S]; exact inter_poleDiv_single_nonneg S BranchContactCore7000.Xk_notMem_range D_j
    by_contra hle
    have hAD0 : inter S (poleDivX S) (Finsupp.single D_j 1) = 0 := by omega
    have hBD_le_d : inter S (poleDivZ S) (Finsupp.single D_j 1) ≤ (Module.finrank (K0Field C) K : ℤ) := by
      have hAB : inter S (poleDivX S) (poleDivZ S) = (Module.finrank (K0Field C) K : ℤ) :=
        TameJung7000.inter_poleDivX_poleDivZ S hnoX
      have hpoleZ_eff : ∀ E : S.toProjModel.PrimeDiv →₀ ℤ, 0 ≤ E → 0 ≤ inter S (poleDivZ S) E := fun E hE => by
        conv_rhs => rw [← Finsupp.sum_single E]
        rw [Finsupp.sum, map_sum]
        refine Finset.sum_nonneg fun W _ => ?_
        rw [show Finsupp.single W (E W) = E W • Finsupp.single W 1 from by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, smul_eq_mul]
        exact mul_nonneg (div_nonneg_apply hE W)
          (by rw [← poleDiv_z0_eq S]; exact inter_poleDiv_single_nonneg S BranchContactCore7000.zk_notMem_range W)
      rcases (vertical_iff_inter_poleDiv_eq_zero S BranchContactCore7000.Xk_notMem_range hnoX D_j).mpr
          (by rw [poleDiv_X0_eq S]; exact hAD0) with hneg | ⟨x₀, hpos⟩
      · have hDj_le : Finsupp.single D_j 1 ≤ poleDivX S := fun W => by
          by_cases hW : W = D_j
          · subst hW; rw [Finsupp.single_eq_same, poleDivX_apply]; change 1 ≤ max 0 (-S.ordVal W (Xk C K)); omega
          · rw [Finsupp.single_eq_of_ne hW]; exact div_nonneg_apply (poleDivX_nonneg S) W
        have hrem_nn : 0 ≤ poleDivX S - Finsupp.single D_j 1 := fun W => by
          rw [Finsupp.zero_apply, Finsupp.sub_apply]; have := hDj_le W; omega
        have hrem_B := hpoleZ_eff _ hrem_nn
        rw [map_sub, inter_comm S (poleDivZ S) (poleDivX S), hAB] at hrem_B; linarith
      · let F := zeroDiv S (Xk C K - algebraMap C K x₀)
        have hFeq : F = poleDivX S + S.principalDiv (Xk C K - algebraMap C K x₀) := by
          have h1 := principalDiv_eq_zeroDiv_sub_poleDiv S (Xk_sub_const_ne_zero x₀)
          have h2 : poleDiv S (Xk C K - algebraMap C K x₀) = poleDivX S := by
            rw [poleDiv_sub_const S x₀ (Xk_sub_const_ne_zero x₀), poleDiv_X0_eq S]
          dsimp only [F]; rw [← h2, h1]; abel
        have hFB : inter S (poleDivZ S) F = (Module.finrank (K0Field C) K : ℤ) := by
          rw [hFeq, map_add, inter_comm S (poleDivZ S) (poleDivX S), hAB, inter_principalDiv_right, add_zero]
        have hDj_le : Finsupp.single D_j 1 ≤ F := fun W => by
          by_cases hW : W = D_j
          · subst hW; rw [Finsupp.single_eq_same, zeroDiv_apply]; omega
          · rw [Finsupp.single_eq_of_ne hW]; exact div_nonneg_apply (zeroDiv_nonneg S _) W
        have hrem_nn : 0 ≤ F - Finsupp.single D_j 1 := fun W => by
          rw [Finsupp.zero_apply, Finsupp.sub_apply]; have := hDj_le W; omega
        have hrem_B := hpoleZ_eff _ hrem_nn
        rw [map_sub, hFB] at hrem_B; linarith
    have hy_nc : y_z ∉ Set.range (algebraMap C L) := by
      rintro ⟨c, hc⟩; exact hzbar_nc ⟨c ^ p, by rw [map_pow, hc, hy_z]⟩
    obtain ⟨hzbar_nc', hfin_z, hBD_eq⟩ :=
      inter_poleDiv_single_horiz_eq_finrank S BranchContactCore7000.zk_notMem_range hnoZ hDj_z0 hDj_zhoriz
    rw [poleDiv_z0_eq S] at hBD_eq
    have hp_le : p ≤ Module.finrank (RatFunc C) (LxOf hzbar_nc') := by
      let yL : LxOf hzbar_nc' := y_z
      have hli : LinearIndependent (RatFunc C) (fun i : Fin p => yL ^ (i : ℕ)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hclear : ∀ i : Fin p, ∃ a b : C[X], b ≠ 0 ∧
            c i = algebraMap C[X] (RatFunc C) a / algebraMap C[X] (RatFunc C) b := fun i => by
          obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := C[X]) (c i)
          exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩
        choose ca cb hcb hcab using hclear
        let D0 : C[X] := ∏ i : Fin p, cb i
        have hD0_ne : D0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hcb i
        let q : Fin p → C[X] := fun i => ca i * ∏ j ∈ Finset.univ.erase i, cb j
        have hq_eq : ∀ i : Fin p, algebraMap C[X] (RatFunc C) D0 * c i = algebraMap C[X] (RatFunc C) (q i) := fun i => by
          dsimp only [D0, q]
          rw [← Finset.mul_prod_erase Finset.univ cb (Finset.mem_univ i), hcab i, map_mul, map_mul]
          have hcbR : algebraMap C[X] (RatFunc C) (cb i) ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr (hcb i)
          field_simp [hcbR]
        let P : C[X] := ∑ i : Fin p, (q i).comp (Polynomial.X ^ p) * Polynomial.X ^ (i : ℕ)
        have hP_ev : Polynomial.aeval (R := C) y_z P = 0 := by
          dsimp only [P]; rw [map_sum]
          let r0 : RatFunc C := algebraMap C[X] (RatFunc C) D0
          have hmul0 : ∑ i : Fin p, r0 • (c i • yL ^ (i : ℕ)) = 0 := by
            rw [← Finset.smul_sum, hc, smul_zero]
          have hterm : ∀ i : Fin p,
              (Polynomial.aeval (R := C) y_z ((q i).comp (Polynomial.X ^ p) * Polynomial.X ^ (i : ℕ)) : LxOf hzbar_nc') =
              r0 • (c i • yL ^ (i : ℕ)) := fun i => by
            rw [smul_smul, hq_eq i]
            change Polynomial.aeval (R := C) y_z ((q i).comp (Polynomial.X ^ p) * Polynomial.X ^ (i : ℕ)) =
              ratFuncHomOfTrans hzbar_nc' (algebraMap C[X] (RatFunc C) (q i)) * y_z ^ (i : ℕ)
            rw [map_mul, Polynomial.aeval_comp, map_pow, map_pow, Polynomial.aeval_X, hy_z,
              ratFuncHomOfTrans_algebraMap_poly]
          change (∑ i : Fin p,
            (Polynomial.aeval (R := C) y_z ((q i).comp (Polynomial.X ^ p) * Polynomial.X ^ (i : ℕ)) : LxOf hzbar_nc')) = 0
          simp_rw [hterm]; exact hmul0
        have hP0 : P = 0 := aeval_injective_of_notMem_range hy_nc (by rwa [map_zero])
        have hcomp_coeff : ∀ (g : C[X]) (k : ℕ),
            (g.comp (Polynomial.X ^ p)).coeff k = if p ∣ k then g.coeff (k / p) else 0 := fun g => by
          induction g using Polynomial.induction_on' with
          | add g₁ g₂ h₁ h₂ =>
            intro k; rw [Polynomial.add_comp, Polynomial.coeff_add, h₁ k, h₂ k, Polynomial.coeff_add]
            split_ifs <;> simp
          | monomial m c =>
            intro k
            rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
              Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul,
              Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial,
              Polynomial.coeff_monomial, Polynomial.coeff_monomial]
            by_cases hdvd : p ∣ k
            · simp only [hdvd, ↓reduceIte]
              obtain ⟨q₀, rfl⟩ := hdvd
              rw [Nat.mul_div_cancel_left q₀ hp.pos]
              by_cases hmq : m = q₀
              · subst hmq; rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
              · rw [Finsupp.single_eq_of_ne (fun h => hmq (Nat.eq_of_mul_eq_mul_left hp.pos h.symm)),
                  Finsupp.single_eq_of_ne (Ne.symm hmq)]
            · simp only [hdvd, ↓reduceIte]
              exact Finsupp.single_eq_of_ne (fun h => hdvd ⟨m, h⟩)
        intro i
        have hqi0 : q i = 0 := by
          ext m
          have hcoeff := congr_arg (fun f : C[X] => f.coeff (p * m + (i : ℕ))) hP0
          rw [Polynomial.coeff_zero] at hcoeff
          dsimp only [P] at hcoeff
          rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff
          simp_rw [Polynomial.lcoeff_apply] at hcoeff
          rw [Finset.sum_eq_single i] at hcoeff
          · rw [Polynomial.coeff_mul_X_pow, hcomp_coeff,
              Nat.mul_div_cancel_left m hp.pos] at hcoeff
            simpa [dvd_mul_right p m] using hcoeff
          · intro j _ hji
            rw [Polynomial.coeff_mul_X_pow']
            split_ifs with hle'
            · rw [hcomp_coeff]
              have hndvd : ¬ p ∣ (p * m + (i : ℕ) - (j : ℕ)) := by
                intro ⟨k, hk⟩
                have hi_lt : (i : ℕ) < p := i.2
                have hj_lt : (j : ℕ) < p := j.2
                have hne_val : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
                have h1 : p * m + (i : ℕ) = p * k + (j : ℕ) := by omega
                have h2 := congr_arg (· % p) h1
                simp [Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at h2
                exact hne_val h2
              simp only [hndvd, ↓reduceIte]
            · rfl
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        have hD0c : algebraMap C[X] (RatFunc C) D0 * c i = 0 := by rw [hq_eq i, hqi0, map_zero]
        have hD0R : algebraMap C[X] (RatFunc C) D0 ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hD0_ne
        exact (mul_eq_zero.mp hD0c).resolve_left hD0R
      simpa using hli.fintype_card_le_finrank
    omega
  have hnv : ¬ (S.ordVal D_j (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S.ordVal D_j (Xk C K - algebraMap C K c₀)) := by
    rw [vertical_iff_inter_poleDiv_eq_zero S BranchContactCore7000.Xk_notMem_range hnoX D_j, poleDiv_X0_eq S]; omega
  push Not at hnv
  have h0 : S.ordVal D_j (Xk C K) = 0 := by have := hnv.2 0; rw [map_zero, sub_zero] at this; omega
  refine ⟨h0, fun c => ?_⟩
  have hin : Xk C K ∈ D_j.1 := (dvrOrd_nonneg_iff D_j.1 Xk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at h0; omega)
  have hge : 0 ≤ S.ordVal D_j (Xk C K - algebraMap C K c) :=
    (dvrOrd_nonneg_iff D_j.1 (Xk_sub_const_ne_zero c)).mpr (D_j.1.sub_mem hin (D_j.1.algebraMap_mem c))
  have := hnv.2 c; omega

/-- Helper: clear denominators of any polynomial `P ∈ (RatFunc C)[X]` into `C[X][X]`. -/
private lemma clear_denominators_ratFuncPoly {C : Type*} [Field C] (P : Polynomial (RatFunc C)) :
    ∃ (d : C[X]) (F : C[X][X]), d ≠ 0 ∧
      F.map (algebraMap C[X] (RatFunc C)) = Polynomial.C (algebraMap C[X] (RatFunc C) d) * P := by
  have hclear : ∀ i : ℕ, ∃ a b : C[X], b ≠ 0 ∧
      P.coeff i = algebraMap C[X] (RatFunc C) a / algebraMap C[X] (RatFunc C) b := fun i => by
    obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := C[X]) (P.coeff i)
    exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩
  choose ca cb hcb hcab using hclear
  refine ⟨∏ i ∈ Finset.range (P.natDegree + 1), cb i,
    ∑ i ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial i (ca i * ∏ j ∈ (Finset.range (P.natDegree + 1)).erase i, cb j),
    Finset.prod_ne_zero_iff.mpr fun i _ => hcb i, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  by_cases hi : i ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_eq_single i]
    · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same, hcab i, map_mul,
        ← Finset.mul_prod_erase _ cb hi, map_mul]
      have hcbR : algebraMap C[X] (RatFunc C) (cb i) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr (hcb i)
      field_simp [hcbR]
    · intro j _ hji; rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hji.symm]
    · intro hnot; exact absurd hi hnot
  · have hgt : P.natDegree < i := by simp only [Finset.mem_range] at hi; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, Finset.sum_eq_zero, map_zero]
    intro j hj
    rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by simp only [Finset.mem_range] at hj; omega)]

/-- Helper: given `Xbar, zbar ∈ L` with `Xbar` transcendental over `C` and `L / C(Xbar)` finite,
the kernel of `ev2Hom Xbar zbar : C[X][X] →ₐ[C] L` is principal, generated by an irreducible `f₀`. -/
private lemma exists_irred_generator_ker_ev2 {C L : Type*} [Field C] [IsAlgClosed C] [Field L] [Algebra C L]
    {Xbar zbar : L} (hXbar_nc : Xbar ∉ Set.range (algebraMap C L))
    (hfin_X : FiniteDimensional (RatFunc C) (LxOf hXbar_nc)) :
    ∃ f₀ : C[X][X], Irreducible f₀ ∧ ev2Hom (C := C) Xbar zbar f₀ = 0 ∧
      ∀ F : C[X][X], ev2Hom (C := C) Xbar zbar F = 0 ↔ f₀ ∣ F := by
  have := hfin_X
  let zL : LxOf hXbar_nc := zbar
  have hz_int : IsIntegral (RatFunc C) zL := Algebra.IsIntegral.isIntegral zL
  obtain ⟨Pz, hPz_def⟩ : ∃ Pz : Polynomial (RatFunc C), Pz = minpoly (RatFunc C) zL := ⟨_, rfl⟩
  have hPz_irr : Irreducible Pz := hPz_def ▸ minpoly.irreducible hz_int
  have hPz_ne0 : Pz ≠ 0 := hPz_irr.ne_zero
  have hker_toRat : ∀ F : C[X][X], ev2Hom (C := C) Xbar zbar F = 0 ↔
      Pz ∣ F.map (algebraMap C[X] (RatFunc C)) := fun F => by
    have hev_eq : (Polynomial.aeval (R := RatFunc C) zL (F.map (algebraMap C[X] (RatFunc C))) : L) =
        ev2Hom (C := C) Xbar zbar F := by
      induction F using Polynomial.induction_on' with
      | add F₁ F₂ h₁ h₂ =>
        rw [Polynomial.map_add, map_add, map_add]
        exact congr_arg₂ (· + ·) h₁ h₂
      | monomial n g =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_C, Polynomial.map_X, map_mul, map_pow, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X, ev2Hom_C, ev2Hom_X]
        change ratFuncHomOfTrans hXbar_nc (algebraMap C[X] (RatFunc C) g) * zbar ^ n = _
        rw [ratFuncHomOfTrans_algebraMap_poly]
    constructor
    · intro hF0; rw [hPz_def]; exact minpoly.dvd (RatFunc C) zL (hev_eq.trans hF0)
    · rintro ⟨G, hG⟩
      rw [← hev_eq, hG, hPz_def, map_mul, minpoly.aeval, zero_mul]; rfl
  obtain ⟨D0, F0, hD0_ne, hF0_rat⟩ := clear_denominators_ratFuncPoly Pz
  have hF0_ne0 : F0 ≠ 0 := fun h0 => by
    rw [h0, Polynomial.map_zero] at hF0_rat
    have hD0R : Polynomial.C (algebraMap C[X] (RatFunc C) D0) ≠ 0 :=
      Polynomial.C_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hD0_ne)
    exact hPz_ne0 ((mul_eq_zero.mp hF0_rat.symm).resolve_left hD0R)
  obtain ⟨f₀, hf₀_def⟩ : ∃ f₀ : C[X][X], f₀ = F0.primPart := ⟨_, rfl⟩
  have hf₀_prim : f₀.IsPrimitive := hf₀_def ▸ Polynomial.isPrimitive_primPart F0
  have hF0_eq : Polynomial.C F0.content * f₀ = F0 := hf₀_def ▸ F0.eq_C_content_mul_primPart.symm
  have hcont_ne0 : F0.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hF0_ne0
  obtain ⟨cRat, hcRat_def⟩ : ∃ cRat : Polynomial (RatFunc C),
      cRat = Polynomial.C (algebraMap C[X] (RatFunc C) D0 / algebraMap C[X] (RatFunc C) F0.content) := ⟨_, rfl⟩
  have hf₀_rat : f₀.map (algebraMap C[X] (RatFunc C)) = cRat * Pz := by
    have h1 := congr_arg (Polynomial.map (algebraMap C[X] (RatFunc C))) hF0_eq
    rw [Polynomial.map_mul, Polynomial.map_C, hF0_rat] at h1
    have hcR : algebraMap C[X] (RatFunc C) F0.content ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hcont_ne0
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcR)
    rw [h1, ← mul_assoc, hcRat_def, ← map_mul, mul_div_cancel₀ _ hcR]
  have hunit_c : IsUnit cRat := by
    rw [hcRat_def]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (div_ne_zero
      ((map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hD0_ne)
      ((map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hcont_ne0)))
  have hass : Associated Pz (f₀.map (algebraMap C[X] (RatFunc C))) :=
    ⟨hunit_c.unit, by rw [hf₀_rat]; exact mul_comm Pz cRat⟩
  have hf₀_irr_rat : Irreducible (f₀.map (algebraMap C[X] (RatFunc C))) := hass.irreducible_iff.mp hPz_irr
  have hf₀_irr : Irreducible f₀ :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hf₀_prim).mpr hf₀_irr_rat
  have hf₀_q : ev2Hom (C := C) Xbar zbar f₀ = 0 := (hker_toRat f₀).mpr (by rw [hf₀_rat]; exact dvd_mul_left Pz _)
  refine ⟨f₀, hf₀_irr, hf₀_q, fun F => ?_⟩
  rw [hker_toRat F]
  constructor
  · intro hPz_dvd
    obtain ⟨Q, hQ⟩ := hass.dvd_iff_dvd_left.mp hPz_dvd
    obtain ⟨dQ, G, hdQ_ne, hG_rat⟩ := clear_denominators_ratFuncPoly Q
    have hmul_eq : Polynomial.C dQ * F = f₀ * G := by
      apply Polynomial.map_injective (algebraMap C[X] (RatFunc C)) (IsFractionRing.injective C[X] (RatFunc C))
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hG_rat, hQ]; ring
    have hdQ_dvd_Gcont : dQ ∣ G.content := by
      have hcont_eq := congr_arg Polynomial.content hmul_eq
      rw [Polynomial.content_C_mul, Polynomial.content_mul, hf₀_prim.content_eq_one, one_mul] at hcont_eq
      exact normalize_dvd_iff.mp ⟨F.content, hcont_eq.symm⟩
    have hdQ_dvd_G : Polynomial.C dQ ∣ G := by
      rw [G.eq_C_content_mul_primPart]
      exact dvd_mul_of_dvd_left (map_dvd Polynomial.C hdQ_dvd_Gcont) _
    obtain ⟨G', hG'⟩ := hdQ_dvd_G
    rw [hG', mul_left_comm] at hmul_eq
    exact ⟨G', mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hdQ_ne) hmul_eq⟩
  · rintro ⟨G, rfl⟩
    exact ⟨cRat * G.map (algebraMap C[X] (RatFunc C)), by rw [Polynomial.map_mul, hf₀_rat]; ring⟩

/-- Helper: if `M = C(u, v) ⊆ L`, `u` is transcendental over `C`, `L / C(u)` is finite,
and `f ∈ C[X][X]` satisfies `ev2Hom u v f = 0` and `ev2Hom u v f.derivative ≠ 0`, then
`M` is finite and separable over `C(u)`. -/
private lemma finite_and_separable_adjoin_pair {C L : Type*} [Field C] [IsAlgClosed C] [Field L] [Algebra C L]
    {u v : L} {M : IntermediateField C L}
    (hM_eq : M = IntermediateField.adjoin C ({u, v} : Set L))
    (hu_nc : u ∉ Set.range (algebraMap C L))
    (hfin_u : FiniteDimensional (RatFunc C) (LxOf hu_nc))
    (f : C[X][X])
    (hf0 : ev2Hom (C := C) u v f = 0)
    (hfder : ev2Hom (C := C) u v f.derivative ≠ 0) :
    let hu_M : u ∈ M := by rw [hM_eq]; exact IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
    let w : M := ⟨u, hu_M⟩
    let hw_nc : w ∉ Set.range (algebraMap C M) := fun ⟨c, hc⟩ => hu_nc ⟨c, congr_arg Subtype.val hc⟩
    FiniteDimensional (RatFunc C) (LxOf hw_nc) ∧ Algebra.IsSeparable (RatFunc C) (LxOf hw_nc) := by
  have hu_M : u ∈ M := by rw [hM_eq]; exact IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
  have hv_M : v ∈ M := by rw [hM_eq]; exact IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ rfl)
  let w : M := ⟨u, hu_M⟩
  have hw_nc : w ∉ Set.range (algebraMap C M) := fun ⟨c, hc⟩ => hu_nc ⟨c, congr_arg Subtype.val hc⟩
  have hcomp : M.val.comp (ratFuncHomOfTrans hw_nc) = ratFuncHomOfTrans hu_nc := by
    ext q
    obtain ⟨a, b, _, hq⟩ := IsFractionRing.div_surjective (A := C[X]) q
    rw [← hq, map_div₀, map_div₀]
    congr 1 <;>
    · change M.val (ratFuncHomOfTrans hw_nc (algebraMap C[X] (RatFunc C) _)) = _
      rw [ratFuncHomOfTrans_algebraMap_poly, ratFuncHomOfTrans_algebraMap_poly]
      exact (Polynomial.aeval_algHom_apply M.val w _).symm
  have := hfin_u
  have hfinW : FiniteDimensional (RatFunc C) (LxOf hw_nc) := by
    let emb : LxOf hw_nc →ₗ[RatFunc C] LxOf hu_nc :=
      { toFun := fun x => M.val x
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => by
          let xM : M := x
          have hxM : M.val (ratFuncHomOfTrans hw_nc r * xM) =
              ratFuncHomOfTrans hu_nc r * M.val xM := by
            have hr := AlgHom.congr_fun hcomp r
            dsimp only [AlgHom.comp_apply] at hr
            rw [map_mul, hr]
          exact hxM }
    exact Module.Finite.of_injective emb (fun _ _ h => Subtype.ext h)
  let vL : LxOf hw_nc := ⟨v, hv_M⟩
  let embM : LxOf hw_nc →ₐ[C] L := M.val
  have hev_F : ∀ F : C[X][X],
      embM (Polynomial.aeval (R := RatFunc C) vL (F.map (algebraMap C[X] (RatFunc C)))) =
        ev2Hom (C := C) u v F := fun F => by
    induction F using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [Polynomial.map_add, map_add, map_add, map_add]
      exact congr_arg₂ (· + ·) ha hb
    | monomial n g =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, ev2Hom_C, ev2Hom_X]
      dsimp only [embM]
      change M.val (ratFuncHomOfTrans hw_nc (algebraMap C[X] (RatFunc C) g)) * v ^ n = _
      have h2 := AlgHom.congr_fun hcomp (algebraMap C[X] (RatFunc C) g)
      change M.val (ratFuncHomOfTrans hw_nc (algebraMap C[X] (RatFunc C) g)) =
        ratFuncHomOfTrans hu_nc (algebraMap C[X] (RatFunc C) g) at h2
      rw [h2, ratFuncHomOfTrans_algebraMap_poly]
  have hv_sep : (minpoly (RatFunc C) vL).Separable := by
    have h1 : Polynomial.aeval (R := RatFunc C) vL (f.map (algebraMap C[X] (RatFunc C))) = 0 := by
      apply Subtype.ext; exact (hev_F f).trans hf0
    have hdvd_f := minpoly.dvd (RatFunc C) vL h1
    have hder_ne0 : Polynomial.aeval (R := RatFunc C) vL (f.map (algebraMap C[X] (RatFunc C))).derivative ≠ 0 := by
      intro h0; apply hfder
      rw [Polynomial.derivative_map] at h0
      rw [← hev_F f.derivative, h0, map_zero]
    have hirr_m := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := RatFunc C) vL)
    have hmd_ne0 : (minpoly (RatFunc C) vL).derivative ≠ 0 := by
      intro h0
      obtain ⟨Q, hQ⟩ := hdvd_f
      have hder := congr_arg Polynomial.derivative hQ
      rw [Polynomial.derivative_mul, h0, zero_mul, zero_add] at hder
      have hev := congr_arg (Polynomial.aeval (R := RatFunc C) vL) hder
      rw [map_mul, minpoly.aeval, zero_mul] at hev
      exact hder_ne0 hev
    exact (Polynomial.separable_iff_derivative_ne_zero hirr_m).mpr hmd_ne0
  have htop : IntermediateField.adjoin (RatFunc C) ({vL} : Set (LxOf hw_nc)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    let S_ad : IntermediateField C (LxOf hw_nc) :=
      (IntermediateField.adjoin (RatFunc C) ({vL} : Set (LxOf hw_nc))).restrictScalars C
    have hM_le : M ≤ S_ad.map embM :=
      calc M = IntermediateField.adjoin C ({u, v} : Set L) := hM_eq
        _ ≤ S_ad.map embM := IntermediateField.adjoin_le_iff.mpr (by
          rintro y (rfl | rfl)
          · let wL : LxOf hw_nc := w
            refine ⟨wL, ?_, rfl⟩
            have hw_eq : wL = algebraMap (RatFunc C) (LxOf hw_nc) RatFunc.X :=
              (ratFuncHomOfTrans_X hw_nc).symm
            change wL ∈ IntermediateField.adjoin (RatFunc C) _
            rw [hw_eq]; exact IntermediateField.algebraMap_mem _ _
          · exact ⟨vL, IntermediateField.subset_adjoin _ _ rfl, rfl⟩)
    obtain ⟨y, hy, hyEq⟩ := hM_le (x : M).2
    have hxy : x = y := Subtype.ext hyEq.symm
    rwa [hxy]
  have hsep_ad : Algebra.IsSeparable (RatFunc C)
      (IntermediateField.adjoin (RatFunc C) ({vL} : Set (LxOf hw_nc))) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (RatFunc C) (LxOf hw_nc)).mpr hv_sep
  let eTop := IntermediateField.equivOfEq htop |>.trans IntermediateField.topEquiv
  exact ⟨hfinW, Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl (RatFunc C)) eTop.toRingEquiv (by ext r; rfl)⟩

/-- Step 2a: If `Xbar = y_x^p` and `zbar = y_z^p` in `L`, then `y_x` and `y_z` cannot BOTH lie
in `M = C(Xbar, zbar)`. -/
private lemma not_both_pth_roots_mem_adjoin {C L : Type*} [Field C] [IsAlgClosed C] [Field L] [Algebra C L]
    {p : ℕ} (hp : p.Prime) [CharP C p]
    {Xbar zbar y_x y_z : L}
    (hy_x : y_x ^ p = Xbar) (hy_z : y_z ^ p = zbar)
    (hXbar_nc : Xbar ∉ Set.range (algebraMap C L)) (hzbar_nc : zbar ∉ Set.range (algebraMap C L))
    (hfin_X : FiniteDimensional (RatFunc C) (LxOf hXbar_nc))
    (hfin_Z : FiniteDimensional (RatFunc C) (LxOf hzbar_nc))
    {f₀ : C[X][X]} (hf₀_irr : Irreducible f₀)
    (hf₀_q : ev2Hom (C := C) Xbar zbar f₀ = 0)
    (hq_iff : ∀ F : C[X][X], ev2Hom (C := C) Xbar zbar F = 0 ↔ f₀ ∣ F) :
    let M : IntermediateField C L := IntermediateField.adjoin C ({Xbar, zbar} : Set L)
    y_x ∉ M ∨ y_z ∉ M := by
  dsimp only
  let M : IntermediateField C L := IntermediateField.adjoin C ({Xbar, zbar} : Set L)
  by_contra hboth; push Not at hboth
  obtain ⟨hyx_M, hyz_M⟩ := hboth
  have hM_pth : ∀ w : M, ∃ r : M, r ^ p = w := by
    have : Fact p.Prime := ⟨hp⟩
    let S_p : IntermediateField C L :=
      { carrier := { w : L | ∃ r : M, (r : L) ^ p = w }
        mul_mem' := by rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩; exact ⟨r₁ * r₂, by push_cast; rw [mul_pow]⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := by
          rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
          have : CharP L p := charP_of_injective_algebraMap (algebraMap C L).injective p
          exact ⟨r₁ + r₂, by push_cast; rw [add_pow_char]⟩
        zero_mem' := ⟨0, by simp [hp.ne_zero]⟩
        inv_mem' := by rintro _ ⟨r, rfl⟩; exact ⟨r⁻¹, by push_cast; rw [inv_pow]⟩
        algebraMap_mem' := fun c => by
          obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - Polynomial.C c) (by
            rw [Polynomial.degree_X_pow_sub_C hp.pos]; exact Nat.cast_ne_zero.mpr hp.ne_zero)
          rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
            sub_eq_zero] at hr
          exact ⟨algebraMap C M r, by change (algebraMap C L r) ^ p = _; rw [← map_pow, hr]⟩ }
    have hM_le : M ≤ S_p := IntermediateField.adjoin_le_iff.mpr (by
      rintro x (rfl | rfl)
      · exact ⟨⟨y_x, hyx_M⟩, hy_x⟩
      · exact ⟨⟨y_z, hyz_M⟩, hy_z⟩)
    intro w; obtain ⟨r, hr⟩ := hM_le w.2; exact ⟨r, Subtype.ext hr⟩
  have hder_ne : f₀.derivative ≠ 0 ∨ polyCoeffDer (polyDerivDer (C := C) (A := C)) f₀ ≠ 0 := by
    by_contra hboth0; push Not at hboth0
    obtain ⟨hdz, hdx⟩ := hboth0
    have hdvd_ij : ∀ i j : ℕ, (f₀.coeff i).coeff j ≠ 0 → p ∣ i ∧ p ∣ j := fun i j hne => by
      constructor
      · have hi := congr_arg (fun g : C[X][X] => (g.coeff (i - 1)).coeff j) hdz
        rw [Polynomial.coeff_zero, Polynomial.coeff_zero] at hi
        by_cases hi0 : i = 0
        · rw [hi0]; exact dvd_zero p
        · rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ i),
            show ((i - 1 : ℕ) : C[X]) + 1 = (i : C[X]) from by
              rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ i)],
            Polynomial.coeff_mul_natCast] at hi
          exact (CharP.cast_eq_zero_iff C p i).mp ((mul_eq_zero.mp hi).resolve_left hne)
      · have hj := congr_arg (fun g : C[X][X] => (g.coeff i).coeff (j - 1)) hdx
        rw [Polynomial.coeff_zero, Polynomial.coeff_zero, coeff_polyCoeffDer] at hj
        by_cases hj0 : j = 0
        · rw [hj0]; exact dvd_zero p
        · change ((f₀.coeff i).derivative).coeff (j - 1) = 0 at hj
          rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ j),
            show ((j - 1 : ℕ) : C) + 1 = (j : C) from by
              rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ j)]] at hj
          exact (CharP.cast_eq_zero_iff C p j).mp ((mul_eq_zero.mp hj).resolve_left hne)
    have hroot : ∀ c : C, ∃ r : C, r ^ p = c := fun c => by
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - Polynomial.C c) (by
        rw [Polynomial.degree_X_pow_sub_C hp.pos]; exact Nat.cast_ne_zero.mpr hp.ne_zero)
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        sub_eq_zero] at hr
      exact ⟨r, hr⟩
    let g : C[X][X] := ∑ i ∈ f₀.support, Polynomial.monomial (i / p)
      (∑ j ∈ (f₀.coeff i).support, Polynomial.monomial (j / p) (hroot ((f₀.coeff i).coeff j)).choose)
    have hg_pow : g ^ p = f₀ := by
      have : CharP C[X] p := charP_of_injective_ringHom Polynomial.C_injective p
      have : CharP C[X][X] p := charP_of_injective_ringHom Polynomial.C_injective p
      have : Fact p.Prime := ⟨hp⟩
      dsimp only [g]
      rw [← frobenius_def, map_sum]; simp_rw [frobenius_def]
      conv_rhs => rw [Polynomial.as_sum_support f₀]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Polynomial.monomial_pow, ← frobenius_def, map_sum]; simp_rw [frobenius_def]
      have hi_dvd : p ∣ i := by
        obtain ⟨j, hj⟩ : ∃ j, (f₀.coeff i).coeff j ≠ 0 := by
          by_contra h; push Not at h
          exact (Polynomial.mem_support_iff.mp hi) (by ext j; rw [Polynomial.coeff_zero]; exact h j)
        exact (hdvd_ij i j hj).1
      rw [Nat.div_mul_cancel hi_dvd]
      congr 1
      conv_rhs => rw [Polynomial.as_sum_support (f₀.coeff i)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Polynomial.monomial_pow, (hroot ((f₀.coeff i).coeff j)).choose_spec,
        Nat.div_mul_cancel (hdvd_ij i j (Polynomial.mem_support_iff.mp hj)).2]
    have hnu_g : ¬ IsUnit g := fun hu => hf₀_irr.not_isUnit (hg_pow ▸ hu.pow p)
    have hfactor : f₀ = g * g ^ (p - 1) := by
      rw [← hg_pow, ← pow_succ', show p - 1 + 1 = p by have := hp.pos; omega]
    rcases hf₀_irr.isUnit_or_isUnit hfactor with h1 | h2
    · exact hnu_g h1
    · have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
      exact hnu_g ((isUnit_pow_iff hp1).mp h2)
  have hcontra_sep : ∀ (w : M) (hw_nc : w ∉ Set.range (algebraMap C M)),
      FiniteDimensional (RatFunc C) (LxOf hw_nc) → Algebra.IsSeparable (RatFunc C) (LxOf hw_nc) → False := by
    intro w hw_nc hfinW hsepW
    let : Algebra (RatFunc C) (LxOf hw_nc) := inferInstance
    let DW : Derivation C (LxOf hw_nc) (LxOf hw_nc) := extDerivation (L := LxOf hw_nc) (derRatFuncX C)
    obtain ⟨r, hr⟩ := hM_pth w
    let wL : LxOf hw_nc := w
    let rL : LxOf hw_nc := r
    have h1 : DW wL = 1 := by
      have hw_eq : wL = algebraMap (RatFunc C) (LxOf hw_nc) RatFunc.X :=
        (ratFuncHomOfTrans_X hw_nc).symm
      calc DW wL
          = DW (algebraMap (RatFunc C) (LxOf hw_nc) RatFunc.X) := congr_arg DW hw_eq
        _ = 1 := by dsimp only [DW]; rw [extDerivation_algebraMap, derRatFuncX_X, map_one]
    have h0 : DW wL = 0 := by
      have hr' : rL ^ p = wL := hr
      have : CharP (LxOf hw_nc) p := charP_of_injective_algebraMap (algebraMap C M).injective p
      calc DW wL
          = DW (rL ^ p) := congr_arg DW hr'.symm
        _ = 0 := by rw [DW.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    exact one_ne_zero (h1.symm.trans h0)
  rcases hder_ne with hdz | hdx
  · have hf₀_deg : 0 < f₀.natDegree := by
      by_contra h0; push Not at h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero (p := f₀) (by omega), Polynomial.derivative_C] at hdz
      exact hdz rfl
    have hndvd : ¬ f₀ ∣ f₀.derivative := fun hd => by
      have hle := Polynomial.natDegree_le_of_dvd hd hdz
      have hlt := Polynomial.natDegree_derivative_lt (ne_of_gt hf₀_deg)
      omega
    have hev_dz : ev2Hom (C := C) Xbar zbar f₀.derivative ≠ 0 := fun h0 => hndvd ((hq_iff _).mp h0)
    obtain ⟨hfinW, hsepW⟩ := finite_and_separable_adjoin_pair rfl hXbar_nc hfin_X f₀ hf₀_q hev_dz
    exact hcontra_sep _ _ hfinW hsepW
  · let f₁ : C[X][X] := swapPoly2 C f₀
    have hf₁_der_ne0 : f₁.derivative ≠ 0 := by
      have hswap_der : ∀ F : C[X][X],
          (swapPoly2 C F).derivative = swapPoly2 C (polyCoeffDer (polyDerivDer (C := C) (A := C)) F) := by
        intro F
        induction F using Polynomial.induction_on' with
        | add a b ha hb => simp only [map_add, ha, hb]
        | monomial n g =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, swapPoly2_X]
          have hC_der : (swapPoly2 C (Polynomial.C g)).derivative = swapPoly2 C (Polynomial.C g.derivative) := by
            induction g using Polynomial.induction_on' with
            | add a b ha hb =>
              rw [Polynomial.C_add, map_add, Polynomial.derivative_add, Polynomial.derivative_add,
                Polynomial.C_add, map_add, ha, hb]
            | monomial m c =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow, map_mul, map_pow,
                swapPoly2_C_X, Polynomial.derivative_mul, Polynomial.derivative_pow]
              have hcc : swapPoly2 C (Polynomial.C (Polynomial.C c)) = Polynomial.C (Polynomial.C c) :=
                (swapPoly2 C).commutes c
              rw [hcc, Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X, mul_one,
                Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
                Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
                Polynomial.C_mul, Polynomial.C_mul, map_natCast, Polynomial.C_pow,
                map_mul, map_mul, map_natCast, map_natCast, map_natCast, map_pow, hcc, swapPoly2_C_X]
          rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_C,
            mul_zero, mul_zero, add_zero, hC_der]
          have hpd_mon : polyCoeffDer (polyDerivDer (C := C) (A := C)) (Polynomial.C g * Polynomial.X ^ n) =
              Polynomial.C g.derivative * Polynomial.X ^ n := by
            rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial]
            refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
            change (polyCoeffDer (polyDerivDer (C := C) (A := C)) (Polynomial.monomial n g)).coeff k =
              (Polynomial.monomial n g.derivative).coeff k
            rw [coeff_polyCoeffDer, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
            by_cases hk : n = k
            · subst hk; simp [polyDerivDer]
            · simp [hk, map_zero]
          rw [hpd_mon, map_mul, map_pow, swapPoly2_X]
      rw [hswap_der]; intro h0; exact hdx ((swapPoly2 C).injective (h0.trans (map_zero _).symm))
    have hev2_swap : ∀ F : C[X][X], ev2Hom (C := C) zbar Xbar F = ev2Hom (C := C) Xbar zbar (swapPoly2 C F) := fun F => by
      induction F using Polynomial.induction_on' with
      | add a b ha hb => simp only [map_add, ha, hb]
      | monomial n g =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
          ev2Hom_C, ev2Hom_X, swapPoly2_X, ev2Hom_C, Polynomial.aeval_X]
        congr 1
        induction g using Polynomial.induction_on' with
        | add g₁ g₂ h₁ h₂ => rw [Polynomial.C_add, map_add, map_add, map_add, h₁, h₂]
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow,
            map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            swapPoly2_C_X, ev2Hom_X]
          have hcc : swapPoly2 C (Polynomial.C (Polynomial.C c)) = Polynomial.C (Polynomial.C c) :=
            (swapPoly2 C).commutes c
          rw [hcc]; congr 1; exact ((ev2Hom (C := C) Xbar zbar).commutes c).symm
    have hker'_iff : ∀ F : C[X][X], ev2Hom (C := C) zbar Xbar F = 0 ↔ f₁ ∣ F := fun F => by
      rw [hev2_swap F, hq_iff (swapPoly2 C F)]
      constructor
      · rintro ⟨G, hG⟩; exact ⟨swapPoly2 C G, by
          have := congr_arg (swapPoly2 C) hG; rw [swapPoly2_swapPoly2, map_mul] at this; exact this⟩
      · rintro ⟨G, hG⟩; exact ⟨swapPoly2 C G, by
          have := congr_arg (swapPoly2 C) hG; rw [map_mul, swapPoly2_swapPoly2] at this; exact this⟩
    have hf₁_deg : 0 < f₁.natDegree := by
      by_contra h0; push Not at h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero (p := f₁) (by omega), Polynomial.derivative_C] at hf₁_der_ne0
      exact hf₁_der_ne0 rfl
    have hndvd : ¬ f₁ ∣ f₁.derivative := fun hd => by
      have hle := Polynomial.natDegree_le_of_dvd hd hf₁_der_ne0
      have hlt := Polynomial.natDegree_derivative_lt (ne_of_gt hf₁_deg)
      omega
    have hev'_dz : ev2Hom (C := C) zbar Xbar f₁.derivative ≠ 0 := fun h0 => hndvd ((hker'_iff _).mp h0)
    have hM_swap : M = IntermediateField.adjoin C ({zbar, Xbar} : Set L) := by
      dsimp only [M]; rw [Set.pair_comm]
    obtain ⟨hfinW, hsepW⟩ :=
      finite_and_separable_adjoin_pair hM_swap hzbar_nc hfin_Z f₁ ((hker'_iff f₁).mpr dvd_rfl) hev'_dz
    exact hcontra_sep _ _ hfinW hsepW

/-- Helper: if `u ∈ M ⊆ L`, `u` is transcendental over `C`, and `L / C(u)` is finite, then `L / M`
is finite. -/
private lemma finiteDimensional_over_adjoin {C L : Type*} [Field C] [IsAlgClosed C] [Field L] [Algebra C L]
    {u : L} {M : IntermediateField C L} (hu_M : u ∈ M)
    (hu_nc : u ∉ Set.range (algebraMap C L))
    (hfin_u : FiniteDimensional (RatFunc C) (LxOf hu_nc)) :
    FiniteDimensional M L := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := RatFunc C) (M := LxOf hu_nc)
  let sL : Finset L := s
  let toL : LxOf hu_nc → L := id
  refine Module.Finite.of_fg_top ⟨sL, eq_top_iff.mpr fun w _ => ?_⟩
  let wL : LxOf hu_nc := w
  have hw : wL ∈ Submodule.span (RatFunc C) (s : Set (LxOf hu_nc)) := hs ▸ trivial
  refine Submodule.span_induction (p := fun z _ => toL z ∈ Submodule.span M (sL : Set L))
    (fun x hx => Submodule.subset_span hx) (Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) (fun r x _ hx => ?_) hw
  have hr_M : ratFuncHomOfTrans hu_nc r ∈ M := by
    obtain ⟨a, b, _, hr_eq⟩ := IsFractionRing.div_surjective (A := C[X]) r
    rw [← hr_eq, map_div₀, ratFuncHomOfTrans_algebraMap_poly, ratFuncHomOfTrans_algebraMap_poly]
    exact M.div_mem (aeval_mem_adjoin_pair hu_M a) (aeval_mem_adjoin_pair hu_M b)
  exact Submodule.smul_mem _ ⟨ratFuncHomOfTrans hu_nc r, hr_M⟩ hx

/-- Step 2b: If `y ∉ M` and `y^p ∈ M` in characteristic `p`, then `p ≤ [L : M]`. -/
private lemma p_le_finrank_of_pth_root_notMem {C L : Type*} [Field C] [Field L] [Algebra C L]
    {p : ℕ} (hp : p.Prime) [CharP C p]
    {M : IntermediateField C L} [FiniteDimensional M L]
    {y : L} (hy_notM : y ∉ M) (hyp_M : y ^ p ∈ M) :
    p ≤ Module.finrank M L := by
  have hInt : IsIntegral M y := ⟨Polynomial.X ^ p - Polynomial.C ⟨y ^ p, hyp_M⟩,
    Polynomial.monic_X_pow_sub_C _ hp.ne_zero, by simp⟩
  have hdvd : minpoly M y ∣ Polynomial.X ^ p - Polynomial.C ⟨y ^ p, hyp_M⟩ := minpoly.dvd M y (by simp)
  have hnatdeg : (minpoly M y).natDegree = p := by
    have hle_p : (minpoly M y).natDegree ≤ p := by
      have h := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_pow_sub_C_ne_zero hp.pos _)
      rwa [Polynomial.natDegree_X_pow_sub_C] at h
    have hpos_deg : 0 < (minpoly M y).natDegree := minpoly.natDegree_pos hInt
    by_contra hne_p
    have hlt_p : (minpoly M y).natDegree < p := by omega
    have hmap_dvd : (minpoly M y).map (algebraMap M L) ∣ (Polynomial.X - Polynomial.C y) ^ p := by
      have h1 := Polynomial.map_dvd (algebraMap M L) hdvd
      have : CharP L p := charP_of_injective_algebraMap (algebraMap C L).injective p
      have : CharP L[X] p := charP_of_injective_ringHom Polynomial.C_injective p
      have : Fact p.Prime := ⟨hp⟩
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] at h1
      have hpow : (Polynomial.X - Polynomial.C y : L[X]) ^ p = Polynomial.X ^ p - Polynomial.C (y ^ p) := by
        rw [sub_pow_char, Polynomial.C_pow]
      change Polynomial.map (algebraMap (↥M) L) (minpoly (↥M) y) ∣ Polynomial.X ^ p - Polynomial.C (y ^ p) at h1
      rwa [← hpow] at h1
    obtain ⟨k, _, hass⟩ := (dvd_prime_pow (Polynomial.irreducible_X_sub_C y).prime p).mp hmap_dvd
    have hmon1 : ((minpoly M y).map (algebraMap M L)).Monic := (minpoly.monic hInt).map _
    have hmon2 : ((Polynomial.X - Polynomial.C y : L[X]) ^ k).Monic := (Polynomial.monic_X_sub_C y).pow k
    have hmap_eq : (minpoly M y).map (algebraMap M L) = (Polynomial.X - Polynomial.C y) ^ k :=
      Polynomial.eq_of_monic_of_associated hmon1 hmon2 hass
    have hk_eq : k = (minpoly M y).natDegree := by
      have h1 := congr_arg Polynomial.natDegree hmap_eq
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap M L).injective,
        Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h1
      exact h1.symm
    have hk_pos : 1 ≤ k := by omega
    have hk_lt : k < p := by omega
    have hcoeff_eq := congr_arg (fun f : L[X] => f.coeff (k - 1)) hmap_eq
    rw [Polynomial.coeff_map] at hcoeff_eq
    have hbinom : ((Polynomial.X - Polynomial.C y : L[X]) ^ k).coeff (k - 1) = - ((k : L) * y) := by
      rw [sub_eq_add_neg, add_pow, ← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single (k - 1)]
      · rw [Nat.sub_sub_self hk_pos, pow_one, ← Polynomial.C_neg,
          show Polynomial.X ^ (k - 1) * Polynomial.C (-y) * (k.choose (k - 1) : L[X]) =
            Polynomial.C (-y * (k.choose (k - 1) : L)) * Polynomial.X ^ (k - 1) from by
              rw [Polynomial.C_mul, Polynomial.C_neg, map_natCast]; ring,
          Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl,
          Nat.choose_symm_of_eq_add (Nat.sub_add_cancel hk_pos).symm, Nat.choose_one_right]; ring
      · intro j _ hne
        rw [← Polynomial.C_neg, ← Polynomial.C_pow,
          show Polynomial.X ^ j * Polynomial.C ((-y) ^ (k - j)) * (k.choose j : L[X]) =
            Polynomial.C (((-y) ^ (k - j)) * (k.choose j : L)) * Polynomial.X ^ j from by
              rw [Polynomial.C_mul, map_natCast]; ring,
          Polynomial.coeff_C_mul_X_pow, ite_eq_right hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hbinom] at hcoeff_eq
    have hk_ne0 : (k : C) ≠ 0 := by
      rw [ne_eq, CharP.cast_eq_zero_iff C p k]; exact Nat.not_dvd_of_pos_of_lt (by omega) hk_lt
    have hy_eq : y = algebraMap C L (-(k : C)⁻¹) * algebraMap M L ((minpoly M y).coeff (k - 1)) := by
      rw [hcoeff_eq, map_neg, map_inv₀, map_natCast]
      have hkL : (k : L) ≠ 0 := by
        rw [show (k : L) = algebraMap C L (k : C) by simp]
        exact (map_ne_zero_iff _ (algebraMap C L).injective).mpr hk_ne0
      field_simp [hkL]
    exact hy_notM (hy_eq ▸ M.mul_mem (M.algebraMap_mem _) ((minpoly M y).coeff (k - 1)).2)
  have hli : LinearIndependent M (fun i : Fin p => y ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    let hpb := Algebra.adjoin.powerBasis' hInt
    have hdim : hpb.dim = p := by dsimp only [hpb]; rw [Algebra.adjoin.powerBasis'_dim, hnatdeg]
    have hli' := hpb.basis.linearIndependent
    have hc' : ∑ j : Fin hpb.dim, c (Fin.cast hdim j) • hpb.basis j = 0 := by
      apply Subtype.ext
      change (Subalgebra.val _) (∑ j : Fin hpb.dim, c (Fin.cast hdim j) • hpb.basis j) = 0
      rw [map_sum]
      have hterm : ∀ j : Fin hpb.dim,
          (Subalgebra.val _) (c (Fin.cast hdim j) • hpb.basis j) =
            c (Fin.cast hdim j) • y ^ (j : ℕ) := fun j => by
        change ((c (Fin.cast hdim j) • hpb.basis j : Algebra.adjoin M ({y} : Set L)) : L) = _
        rw [Subalgebra.coe_smul, hpb.basis_eq_pow, Subalgebra.coe_pow]
        dsimp only [hpb]; rw [Algebra.adjoin.powerBasis'_gen]
      simp_rw [hterm]
      convert hc using 1
      refine Fintype.sum_equiv (Fin.castOrderIso hdim).toEquiv _ _ fun j => ?_
      simp
    have h0 := Fintype.linearIndependent_iff.mp hli' _ hc'
    intro i; simpa using h0 (Fin.cast hdim.symm i)
  simpa using hli.fintype_card_le_finrank

omit [IsAlgClosed C] [Algebra.IsSeparable (K0Field C) K] in
/-- Step 2c: Valuation-ring linear independence bound `[L : C(Xbar, zbar)] ≤ [K : K0Field C]`. -/
private lemma finrank_adjoin_le_finrank_K0 {S : SmoothProjSurface C K}
    {D_j : S.toProjModel.PrimeDiv}
    (hX_in : Xk C K ∈ D_j.1) (hz_in : zk C K ∈ D_j.1)
    {f₀ : C[X][X]} (hf₀_irr : Irreducible f₀)
    (hf₀_q : ev2Hom (C := C) (IsLocalRing.residue D_j.1 ⟨Xk C K, hX_in⟩)
      (IsLocalRing.residue D_j.1 ⟨zk C K, hz_in⟩) f₀ = 0)
    (hq_iff : ∀ F : C[X][X], ev2Hom (C := C) (IsLocalRing.residue D_j.1 ⟨Xk C K, hX_in⟩)
      (IsLocalRing.residue D_j.1 ⟨zk C K, hz_in⟩) F = 0 ↔ f₀ ∣ F)
    (hfin_ML : FiniteDimensional
      (IntermediateField.adjoin C ({IsLocalRing.residue D_j.1 ⟨Xk C K, hX_in⟩,
        IsLocalRing.residue D_j.1 ⟨zk C K, hz_in⟩} : Set (IsLocalRing.ResidueField D_j.1)))
      (IsLocalRing.ResidueField D_j.1)) :
    Module.finrank
      (IntermediateField.adjoin C ({IsLocalRing.residue D_j.1 ⟨Xk C K, hX_in⟩,
        IsLocalRing.residue D_j.1 ⟨zk C K, hz_in⟩} : Set (IsLocalRing.ResidueField D_j.1)))
      (IsLocalRing.ResidueField D_j.1) ≤ Module.finrank (K0Field C) K := by
  let L := IsLocalRing.ResidueField D_j.1
  let Xbar : L := IsLocalRing.residue D_j.1 ⟨Xk C K, hX_in⟩
  let zbar : L := IsLocalRing.residue D_j.1 ⟨zk C K, hz_in⟩
  let M : IntermediateField C L := IntermediateField.adjoin C ({Xbar, zbar} : Set L)
  have hX_M : Xbar ∈ M := IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
  have hz_M : zbar ∈ M := IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ rfl)
  let A0 := (P1xP1Model C).affineChart (0 : Fin 4)
  have : IsFractionRing A0 (K0Field C) := (P1xP1Model C).affineChart_isFractionRing (0 : Fin 4)
  let e0 := P1xP1_chartEquiv C (0 : Fin 4)
  have hF_in : ∀ G : C[X][X], algebraMap (K0Field C) K (e0 G).1 ∈ D_j.1 := fun G => by
    induction G using Polynomial.induction_on' with
    | add G₁ G₂ h₁ h₂ => rw [map_add, Subalgebra.coe_add, map_add]; exact D_j.1.add_mem h₁ h₂
    | monomial n g =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow]
      dsimp only [e0]; rw [P1xP1_chartEquiv_zero_X, map_mul, map_pow]
      have hg_in : algebraMap (K0Field C) K (e0 (Polynomial.C g)).1 ∈ D_j.1 := by
        induction g using Polynomial.induction_on' with
        | add g₁ g₂ h₁ h₂ => rw [Polynomial.C_add, map_add, Subalgebra.coe_add, map_add]; exact D_j.1.add_mem h₁ h₂
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow, map_mul, map_pow,
            Subalgebra.coe_mul, Subalgebra.coe_pow]
          dsimp only [e0]; rw [P1xP1_chartEquiv_zero_C_X, map_mul, map_pow]
          have hcc : algebraMap (K0Field C) K ((P1xP1_chartEquiv C 0) (Polynomial.C (Polynomial.C c))).1 = algebraMap C K c := by
            change algebraMap (K0Field C) K ((P1xP1_chartEquiv C 0) (algebraMap C _ c)).1 = _
            rw [(P1xP1_chartEquiv C 0).commutes]
            change algebraMap (K0Field C) K (algebraMap C (K0Field C) c) = algebraMap C K c
            rw [← IsScalarTower.algebraMap_apply C (K0Field C) K]
          rw [hcc]; exact D_j.1.mul_mem (D_j.1.algebraMap_mem c) (pow_mem hX_in m)
      exact D_j.1.mul_mem hg_in (pow_mem hz_in n)
  have he0_res_C : ∀ g : C[X],
      IsLocalRing.residue D_j.1 ⟨algebraMap (K0Field C) K (e0 (Polynomial.C g)).1, hF_in (Polynomial.C g)⟩ =
        Polynomial.aeval (R := C) Xbar g := fun g => by
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ =>
      have hadd : (⟨algebraMap (K0Field C) K (e0 (Polynomial.C (g₁ + g₂))).1, hF_in _⟩ : D_j.1) =
          ⟨algebraMap (K0Field C) K (e0 (Polynomial.C g₁)).1, hF_in _⟩ +
          ⟨algebraMap (K0Field C) K (e0 (Polynomial.C g₂)).1, hF_in _⟩ := by
        apply Subtype.ext; dsimp only
        rw [Polynomial.C_add, map_add, Subalgebra.coe_add, map_add]; rfl
      rw [hadd, map_add, map_add, h₁, h₂]
    | monomial m c =>
      have hm2 : (⟨algebraMap (K0Field C) K (e0 (Polynomial.C (Polynomial.monomial m c))).1, hF_in _⟩ : D_j.1) =
          algebraMap C D_j.1 c * ⟨Xk C K, hX_in⟩ ^ m := by
        apply Subtype.ext; dsimp only
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow, map_mul, map_pow,
          Subalgebra.coe_mul, Subalgebra.coe_pow]
        dsimp only [e0]; rw [P1xP1_chartEquiv_zero_C_X, map_mul, map_pow]
        have hcc : algebraMap (K0Field C) K ((P1xP1_chartEquiv C 0) (Polynomial.C (Polynomial.C c))).1 = algebraMap C K c := by
          change algebraMap (K0Field C) K ((P1xP1_chartEquiv C 0) (algebraMap C _ c)).1 = _
          rw [(P1xP1_chartEquiv C 0).commutes]
          change algebraMap (K0Field C) K (algebraMap C (K0Field C) c) = algebraMap C K c
          rw [← IsScalarTower.algebraMap_apply C (K0Field C) K]
        rw [hcc]; rfl
      rw [hm2, map_mul, map_pow, Polynomial.aeval_monomial]; rfl
  have he0_res : ∀ F : C[X][X],
      IsLocalRing.residue D_j.1 ⟨algebraMap (K0Field C) K (e0 F).1, hF_in F⟩ =
        ev2Hom (C := C) Xbar zbar F := fun F => by
    induction F using Polynomial.induction_on' with
    | add G₁ G₂ h₁ h₂ =>
      have hadd : (⟨algebraMap (K0Field C) K (e0 (G₁ + G₂)).1, hF_in (G₁ + G₂)⟩ : D_j.1) =
          ⟨algebraMap (K0Field C) K (e0 G₁).1, hF_in G₁⟩ +
          ⟨algebraMap (K0Field C) K (e0 G₂).1, hF_in G₂⟩ := by
        apply Subtype.ext; dsimp only; rw [map_add, Subalgebra.coe_add, map_add]; rfl
      rw [hadd, map_add, map_add, h₁, h₂]
    | monomial n g =>
      have hmul : (⟨algebraMap (K0Field C) K (e0 (Polynomial.monomial n g)).1, hF_in _⟩ : D_j.1) =
          ⟨algebraMap (K0Field C) K (e0 (Polynomial.C g)).1, hF_in _⟩ * ⟨zk C K, hz_in⟩ ^ n := by
        apply Subtype.ext; dsimp only
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow]
        dsimp only [e0]; rw [P1xP1_chartEquiv_zero_X, map_mul, map_pow]; rfl
      rw [hmul, map_mul, map_pow, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ev2Hom_C, ev2Hom_X,
        he0_res_C g]
  have hex_fac : ∀ H : C[X][X], H ≠ 0 → ∃ (m : ℕ) (H₁ : C[X][X]), H = f₀ ^ m * H₁ ∧ ¬ f₀ ∣ H₁ := fun H hH0 => by
    set m := (UniqueFactorizationMonoid.normalizedFactors H).count (normalize f₀)
    have hf₀_p : Prime f₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf₀_irr
    have hdvd_m : f₀ ^ m ∣ H := by
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero m hf₀_p.ne_zero) hH0,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hf₀_irr,
        Multiset.nsmul_singleton, Multiset.le_iff_count]
      intro x
      by_cases hx : x = normalize f₀
      · subst hx; simp [m]
      · rw [Multiset.count_replicate, ite_eq_right (Ne.symm hx)]; exact Nat.zero_le _
    obtain ⟨H₁, hH₁⟩ := hdvd_m
    refine ⟨m, H₁, hH₁, fun hd => ?_⟩
    obtain ⟨H₂, rfl⟩ := hd
    have hdvd_succ : f₀ ^ (m + 1) ∣ H := ⟨H₂, by rw [hH₁, pow_succ]; ring⟩
    have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero (m + 1) hf₀_p.ne_zero) hH0).mp hdvd_succ
    have hc := Multiset.count_le_of_le (normalize f₀) hle
    rw [UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hf₀_irr,
      Multiset.nsmul_singleton, Multiset.count_replicate_self] at hc
    omega
  have hK0_res_M : ∀ (r : K0Field C) (hr : algebraMap (K0Field C) K r ∈ D_j.1),
      IsLocalRing.residue D_j.1 ⟨algebraMap (K0Field C) K r, hr⟩ ∈ M := by
    intro r hr
    obtain ⟨⟨aA, sA⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors A0) r
    obtain ⟨F, rfl⟩ := e0.surjective aA
    obtain ⟨G, hGs⟩ := e0.surjective sA.1
    have hG0 : G ≠ 0 := fun h0 => nonZeroDivisors.ne_zero sA.2 (by rw [← hGs, h0, map_zero])
    by_cases hF0 : F = 0
    · have hr0 : r = 0 := by
        have hs0 : (sA : A0).1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero sA.2 (Subtype.ext h0)
        have h1 : r * (sA : A0).1 = 0 := by
          change r * (sA : A0).1 = (e0 F).1 at hrs
          rw [hrs, hF0, map_zero]; rfl
        exact (mul_eq_zero.mp h1).resolve_right hs0
      have hzero : (⟨algebraMap (K0Field C) K r, hr⟩ : D_j.1) = 0 := by
        apply Subtype.ext; dsimp only; rw [hr0, map_zero]; rfl
      rw [hzero, map_zero]; exact M.zero_mem
    · obtain ⟨mF, F₁, hF_eq, hF₁_ndvd⟩ := hex_fac F hF0
      obtain ⟨mG, G₁, hG_eq, hG₁_ndvd⟩ := hex_fac G hG0
      have hF₁_ev : ev2Hom (C := C) Xbar zbar F₁ ≠ 0 := fun h0 => hF₁_ndvd ((hq_iff F₁).mp h0)
      have hG₁_ev : ev2Hom (C := C) Xbar zbar G₁ ≠ 0 := fun h0 => hG₁_ndvd ((hq_iff G₁).mp h0)
      have hord0_of_ev : ∀ H : C[X][X], ev2Hom (C := C) Xbar zbar H ≠ 0 →
          algebraMap (K0Field C) K (e0 H).1 ≠ 0 ∧ S.ordVal D_j (algebraMap (K0Field C) K (e0 H).1) = 0 := fun H hH => by
        have hne : algebraMap (K0Field C) K (e0 H).1 ≠ 0 := fun h0 => hH (by
          rw [← he0_res H, show (⟨algebraMap (K0Field C) K (e0 H).1, hF_in H⟩ : D_j.1) = 0 from Subtype.ext h0, map_zero])
        refine ⟨hne, ?_⟩
        have hnn : 0 ≤ S.ordVal D_j (algebraMap (K0Field C) K (e0 H).1) :=
          (dvrOrd_nonneg_iff D_j.1 hne).mpr (hF_in H)
        by_contra hne0
        have hpos : 0 < S.ordVal D_j (algebraMap (K0Field C) K (e0 H).1) := by omega
        have hm := ((dvrOrd_pos_iff D_j.1 hne).mp hpos).2
        exact hH ((he0_res H).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
      obtain ⟨hF₁K_ne0, hF₁_ord0⟩ := hord0_of_ev F₁ hF₁_ev
      obtain ⟨hG₁K_ne0, hG₁_ord0⟩ := hord0_of_ev G₁ hG₁_ev
      have hf₀K_ne0 : algebraMap (K0Field C) K (e0 f₀).1 ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (fun h0 =>
          hf₀_irr.ne_zero (e0.injective (Subtype.ext h0)))
      have hf₀_ord_pos : 0 < S.ordVal D_j (algebraMap (K0Field C) K (e0 f₀).1) :=
        (dvrOrd_pos_iff D_j.1 hf₀K_ne0).mpr ⟨hF_in f₀,
          Ideal.Quotient.eq_zero_iff_mem.mp ((he0_res f₀).trans hf₀_q)⟩
      have hGK_ne0 : algebraMap (K0Field C) K (e0 G).1 ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (fun h0 =>
          hG0 (e0.injective (Subtype.ext h0)))
      have hFK_ne0 : algebraMap (K0Field C) K (e0 F).1 ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (fun h0 =>
          hF0 (e0.injective (Subtype.ext h0)))
      have hr_eq : algebraMap (K0Field C) K r =
          algebraMap (K0Field C) K (e0 F).1 / algebraMap (K0Field C) K (e0 G).1 := by
        have h1 := congr_arg (algebraMap (K0Field C) K) hrs
        rw [map_mul, ← hGs] at h1
        exact eq_div_of_mul_eq hGK_ne0 h1
      have hr_ord_nn : 0 ≤ S.ordVal D_j (algebraMap (K0Field C) K r) :=
        (dvrOrd_nonneg_iff D_j.1 (by rw [hr_eq]; exact div_ne_zero hFK_ne0 hGK_ne0)).mpr hr
      have hord_F : S.ordVal D_j (algebraMap (K0Field C) K (e0 F).1) =
          (mF : ℤ) * S.ordVal D_j (algebraMap (K0Field C) K (e0 f₀).1) := by
        rw [hF_eq, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow, map_mul, map_pow,
          ordVal_mul S D_j (pow_ne_zero _ hf₀K_ne0) hF₁K_ne0, ordVal_pow S D_j hf₀K_ne0, hF₁_ord0, add_zero]
      have hord_G : S.ordVal D_j (algebraMap (K0Field C) K (e0 G).1) =
          (mG : ℤ) * S.ordVal D_j (algebraMap (K0Field C) K (e0 f₀).1) := by
        rw [hG_eq, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow, map_mul, map_pow,
          ordVal_mul S D_j (pow_ne_zero _ hf₀K_ne0) hG₁K_ne0, ordVal_pow S D_j hf₀K_ne0, hG₁_ord0, add_zero]
      rw [hr_eq, ordVal_div S D_j hFK_ne0 hGK_ne0, hord_F, hord_G] at hr_ord_nn
      have hm_le : mG ≤ mF := by nlinarith
      have hmul_D : (⟨algebraMap (K0Field C) K r, hr⟩ : D_j.1) * ⟨algebraMap (K0Field C) K (e0 G₁).1, hF_in _⟩ =
          ⟨algebraMap (K0Field C) K (e0 f₀).1, hF_in _⟩ ^ (mF - mG) *
            ⟨algebraMap (K0Field C) K (e0 F₁).1, hF_in _⟩ := by
        apply Subtype.ext; push_cast
        rw [hr_eq, hF_eq, hG_eq, map_mul, map_pow, map_mul, map_pow,
          Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_mul, Subalgebra.coe_pow,
          map_mul, map_pow, map_mul, map_pow]
        have hpow_sp : (algebraMap (K0Field C) K (e0 f₀).1) ^ mF =
            (algebraMap (K0Field C) K (e0 f₀).1) ^ (mF - mG) * (algebraMap (K0Field C) K (e0 f₀).1) ^ mG := by
          rw [← pow_add, Nat.sub_add_cancel hm_le]
        rw [hpow_sp]; field_simp [pow_ne_zero mG hf₀K_ne0, hG₁K_ne0]
      have hres_mul := congr_arg (IsLocalRing.residue D_j.1) hmul_D
      rw [map_mul, map_mul, map_pow, he0_res G₁, he0_res f₀, he0_res F₁] at hres_mul
      have hres_eq : IsLocalRing.residue D_j.1 ⟨algebraMap (K0Field C) K r, hr⟩ =
          (ev2Hom (C := C) Xbar zbar f₀) ^ (mF - mG) * ev2Hom (C := C) Xbar zbar F₁ /
            ev2Hom (C := C) Xbar zbar G₁ := eq_div_of_mul_eq hG₁_ev hres_mul
      rw [hres_eq]
      exact M.div_mem (M.mul_mem (pow_mem (ev2Hom_mem_adjoin hX_M hz_M f₀) _)
        (ev2Hom_mem_adjoin hX_M hz_M F₁)) (ev2Hom_mem_adjoin hX_M hz_M G₁)
  let bM := Module.finBasis M L
  choose e he using fun i => IsLocalRing.residue_surjective (bM i)
  have hli_K0 : LinearIndependent (K0Field C) (fun i => (e i).1) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    by_contra hne_all
    push Not at hne_all
    let S_nz : Finset (Fin (Module.finrank M L)) := Finset.univ.filter fun i => a i ≠ 0
    have hSnz_ne : S_nz.Nonempty := by
      obtain ⟨i, hi⟩ := hne_all; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
      Finset.exists_min_image S_nz (fun i => S.ordVal D_j (algebraMap (K0Field C) K (a i))) hSnz_ne
    have ha0 : a i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have ha0K : algebraMap (K0Field C) K (a i₀) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr ha0
    have hb_in : ∀ i, algebraMap (K0Field C) K (a i / a i₀) ∈ D_j.1 := fun i => by
      by_cases hai : a i = 0
      · rw [hai, zero_div, map_zero]; exact D_j.1.zero_mem
      · have hne_div : algebraMap (K0Field C) K (a i / a i₀) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (div_ne_zero hai ha0)
        rw [← dvrOrd_nonneg_iff D_j.1 hne_div]
        change 0 ≤ S.ordVal D_j (algebraMap (K0Field C) K (a i / a i₀))
        rw [map_div₀, ordVal_div S D_j ((map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr hai) ha0K]
        have hle := hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩)
        omega
    have hsum_div : ∑ i : Fin (Module.finrank M L),
        (⟨algebraMap (K0Field C) K (a i / a i₀), hb_in i⟩ : D_j.1) * e i = 0 := by
      apply Subtype.ext; push_cast
      have h1 : ∑ i, algebraMap (K0Field C) K (a i / a i₀) * (e i).1 =
          (algebraMap (K0Field C) K (a i₀))⁻¹ * ∑ i, a i • (e i).1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, map_div₀]; field_simp [ha0K]
      rw [h1, ha, mul_zero]
    have hsum_res := congr_arg (IsLocalRing.residue D_j.1) hsum_div
    rw [map_sum, map_zero] at hsum_res
    let cM : Fin (Module.finrank M L) → M := fun i =>
      ⟨IsLocalRing.residue D_j.1 ⟨algebraMap (K0Field C) K (a i / a i₀), hb_in i⟩, hK0_res_M _ (hb_in i)⟩
    have hcM_eq : ∑ i, cM i • bM i = 0 := by
      rw [← hsum_res]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, he i]; rfl
    have hcM0 := Fintype.linearIndependent_iff.mp bM.linearIndependent cM hcM_eq i₀
    have hcM_one : (cM i₀ : L) = 1 := by
      dsimp only [cM]
      have h1 : (⟨algebraMap (K0Field C) K (a i₀ / a i₀), hb_in i₀⟩ : D_j.1) = 1 := by
        apply Subtype.ext; dsimp only; rw [div_self ha0, map_one]; rfl
      rw [h1, map_one]
    exact one_ne_zero (hcM_one.symm.trans (congr_arg Subtype.val hcM0))
  simpa using hli_K0.fintype_card_le_finrank

/-- **Inseparable-Implies-`X`-Separable Dichotomy**:
If `D_j` is horizontal over `z` (`B · D_j ≥ 1`), `[K : C(X, z)] < ringChar C` (or `ringChar C = 0`),
and `Dt zbar = 0` (for a separating basis `t` of `L_j = ResidueField D_j.1`), then:
1. `char C = p > 0` (`p.Prime`), `∃ y : L_j, y ^ p = zbar`,
2. `D_j` is horizontal over `X` (`A · D_j ≥ 1`, `ord_{D_j}(X0) = 0`, `∀ c, ord_{D_j}(X0 - c) = 0`),
3. `Dt Xbar ≠ 0`, so `L_j / C(Xbar)` IS finite and separable! -/
theorem inseparable_implies_X_separable {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C)
    {D_j : S.toProjModel.PrimeDiv}
    (hDj_z0 : S.ordVal D_j (zk C K) = 0)
    (hDj_zhoriz : ∀ c : C, S.ordVal D_j (zk C K - algebraMap C K c) = 0)
    [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
    (hDz0 : extDerivation (L := IsLocalRing.ResidueField D_j.1) (derRatFuncX C)
      (IsLocalRing.residue D_j.1 ⟨zk C K, (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)⟩) = 0) :
    let L := IsLocalRing.ResidueField D_j.1
    let zbar : L := IsLocalRing.residue D_j.1 ⟨zk C K, (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)⟩
    (∃ (p : ℕ) (_ : p.Prime) (_ : CharP C p) (y : L), y ^ p = zbar) ∧
    (S.ordVal D_j (Xk C K) = 0 ∧ ∀ c : C, S.ordVal D_j (Xk C K - algebraMap C K c) = 0) ∧
    (∀ hX_in : Xk C K ∈ D_j.1,
      extDerivation (L := L) (derRatFuncX C) (IsLocalRing.residue D_j.1 ⟨Xk C K, hX_in⟩) ≠ 0) := by
  dsimp only
  let L := IsLocalRing.ResidueField D_j.1
  have hz_in : zk C K ∈ D_j.1 :=
    (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0; omega)
  let zbar : L := IsLocalRing.residue D_j.1 ⟨zk C K, hz_in⟩
  have hzbar_nc : zbar ∉ Set.range (algebraMap C L) := by
    rintro ⟨c, hc⟩
    have hsub_m : (⟨zk C K - algebraMap C K c, D_j.1.sub_mem hz_in (D_j.1.algebraMap_mem c)⟩ : D_j.1) ∈
        maximalIdeal D_j.1 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]; change zbar - algebraMap C L c = 0; rw [hc, sub_self]
    have hpos : 0 < S.ordVal D_j (zk C K - algebraMap C K c) :=
      (dvrOrd_pos_iff D_j.1 (zk_sub_const_ne_zero c)).mpr ⟨_, hsub_m⟩
    have := hDj_zhoriz c; omega
  obtain ⟨p, hp, hCharP, y_z, hy_z⟩ := exists_pth_root_of_der_eq_zero (C := C) (L := L) hzbar_nc hDz0
  have hringChar : ringChar C = p := ringChar.eq C p
  have hd_lt_p : Module.finrank (K0Field C) K < p := by
    rcases htame with h0 | hlt
    · rw [hringChar] at h0; exact absurd h0 hp.ne_zero
    · rwa [hringChar] at hlt
  have hX_horiz := X_horiz_of_pth_root_zbar hnoX hnoZ hDj_z0 hDj_zhoriz hp hd_lt_p y_z hy_z
  refine ⟨⟨p, hp, hCharP, y_z, hy_z⟩, hX_horiz, ?_⟩
  intro hX_in hDx0
  let Xbar : L := IsLocalRing.residue D_j.1 ⟨Xk C K, hX_in⟩
  have hXbar_nc : Xbar ∉ Set.range (algebraMap C L) := by
    rintro ⟨c, hc⟩
    have hsub_m : (⟨Xk C K - algebraMap C K c, D_j.1.sub_mem hX_in (D_j.1.algebraMap_mem c)⟩ : D_j.1) ∈
        maximalIdeal D_j.1 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]; change Xbar - algebraMap C L c = 0; rw [hc, sub_self]
    have hpos : 0 < S.ordVal D_j (Xk C K - algebraMap C K c) :=
      (dvrOrd_pos_iff D_j.1 (Xk_sub_const_ne_zero c)).mpr ⟨_, hsub_m⟩
    have := hX_horiz.2 c; omega
  obtain ⟨p', _, hCharP', y_x, hy_x⟩ := exists_pth_root_of_der_eq_zero (C := C) (L := L) hXbar_nc hDx0
  have hp_eq : p' = p := CharP.eq C hCharP' hCharP
  subst p'
  have hfin_X : FiniteDimensional (RatFunc C) (LxOf hXbar_nc) :=
    (inter_poleDiv_single_horiz_eq_finrank S BranchContactCore7000.Xk_notMem_range hnoX hX_horiz.1 hX_horiz.2).choose_spec.1
  have hfin_Z : FiniteDimensional (RatFunc C) (LxOf hzbar_nc) :=
    (inter_poleDiv_single_horiz_eq_finrank S BranchContactCore7000.zk_notMem_range hnoZ hDj_z0 hDj_zhoriz).choose_spec.1
  obtain ⟨f₀, hf₀_irr, hf₀_q, hq_iff⟩ := exists_irred_generator_ker_ev2 hXbar_nc hfin_X
  have hnot_both := not_both_pth_roots_mem_adjoin hp hy_x hy_z hXbar_nc hzbar_nc hfin_X hfin_Z hf₀_irr hf₀_q hq_iff
  let M : IntermediateField C L := IntermediateField.adjoin C ({Xbar, zbar} : Set L)
  have hX_M : Xbar ∈ M := IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
  have hz_M : zbar ∈ M := IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ rfl)
  have hfin_ML : FiniteDimensional M L := finiteDimensional_over_adjoin hX_M hXbar_nc hfin_X
  have hp_le_LM : p ≤ Module.finrank M L := by
    rcases hnot_both with hyx | hyz
    · exact p_le_finrank_of_pth_root_notMem hp hyx (by rw [hy_x]; exact hX_M)
    · exact p_le_finrank_of_pth_root_notMem hp hyz (by rw [hy_z]; exact hz_M)
  have hLM_le_d : Module.finrank M L ≤ Module.finrank (K0Field C) K :=
    finrank_adjoin_le_finrank_K0 hX_in hz_in hf₀_irr hf₀_q hq_iff hfin_ML
  omega

end
end InsepFiber7000
