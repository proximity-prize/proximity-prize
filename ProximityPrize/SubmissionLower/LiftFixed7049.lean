import ProximityPrize.SubmissionLower.LiftPlane7049

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049.Lift

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open Koala7000.Bezout3Cap (DimLE4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Five
open Koala7044.Seed
open scoped Classical BigOperators ENat

noncomputable section

local instance ringLiftFixed7049 : CommRing Poly5 := inferInstance

open K1 (K)
open Koala7014.CascadePair (mixedDeg4_surf_indep sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2
  minimalPrime_surfCut_dim1)
open Koala7014.CascadePair.Surface (md md_add md_scale md_mono md_strip swap nn)
open Koala7000.StaticDiff (vertical_prime_count one_le_mixedDeg4_J0J0_of_vertical_surf
  algY_equation one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
variable {S : Ideal Poly4} {A B C : Class4} {D : ℕ}

lemma fixed_bound {u del} (M : P1.ModelAt 35619 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178798 M Γ) (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 4527)
    (hp : S.IsPrime) (hdim : DimLE4 S 2 ∧ ¬ DimLE4 S 1) (hn : ¬ FreeYZ S)
    (hd : md S J0Class4 UClass4 ≤ D) (hd' : D ≤ 140)
    {Δ : Finset K} (hs : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, S ≤ pointKer4 (jetPoint M F γ)) :
    10 * (Δ.card : ℚ) ≤ 10 * md S J0Class4 J0Class4 +
      198 * D * md S J0Class4 Y0Class4 + 10 * md S J0Class4 UClass4 := by
  have hJ := nn hdim.1 J0Class4 J0Class4
  have hY := nn hdim.1 J0Class4 Y0Class4
  have hU := nn hdim.1 J0Class4 UClass4
  by_cases hS_vert : ∃ f : Polynomial BaseField, f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X 3) f ∈ S
  · have hver : (Δ.card : ℚ) ≤ md S J0Class4 J0Class4 := by
      by_cases hne : Δ.Nonempty
      · obtain ⟨γ0,hγ0⟩ := hne
        have hon0 := hon γ0 hγ0
        have hcard1 : Δ.card ≤ 1 := vertical_prime_count M F hp hS_vert hon
        have hlin : MvPolynomial.X 3 - MvPolynomial.C (jetPoint M F γ0 3) ∈ S := by
          obtain ⟨f, hfne, hfin⟩ := hS_vert
          have hex : ∃ n, ∃ g : Polynomial BaseField, g ≠ 0 ∧ g.natDegree = n ∧ Polynomial.aeval (MvPolynomial.X 3) g ∈ S :=
            ⟨f.natDegree, f, hfne, rfl, hfin⟩
          obtain ⟨g, hgne, _, hgin⟩ := Nat.find_spec hex
          have hmin_d : ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) q ∈ S →
              Nat.find hex ≤ q.natDegree := fun q hq hqin => Nat.find_min' hex ⟨q, hq, rfl, hqin⟩
          have hev0 : g.eval (jetPoint M F γ0 3) = 0 := by
            have h0 := RingHom.mem_ker.mp (hon0 hgin)
            have hcomp : ∀ q : Polynomial BaseField, MvPolynomial.eval (jetPoint M F γ0) (Polynomial.aeval (MvPolynomial.X 3) q) =
                q.eval (jetPoint M F γ0 3) := fun q => by
              induction q using Polynomial.induction_on' with
              | add a b ha hb => simp [map_add, ha, hb]
              | monomial n c => simp [Polynomial.eval_monomial]
            rwa [hcomp] at h0
          obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hev0
          have hmul : Polynomial.aeval (MvPolynomial.X (3 : Fin 4) : Poly4) g =
              (MvPolynomial.X 3 - MvPolynomial.C (jetPoint M F γ0 3)) * Polynomial.aeval (MvPolynomial.X 3) q := by
            rw [hq, map_mul]; simp
          rw [hmul] at hgin
          rcases hp.mem_or_mem hgin with h1 | h2
          · exact h1
          · exfalso
            have hqne : q ≠ 0 := fun h0 => hgne (by rw [hq, h0, mul_zero])
            have hdg := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (jetPoint M F γ0 3)) hqne
            rw [← hq, Polynomial.natDegree_X_sub_C] at hdg
            have := hmin_d q hqne h2; omega
        have h1le := one_le_mixedDeg4_J0J0_of_vertical_surf
          (cs := ![unitClass4, unitClass4, J0Class4, J0Class4])
          (coversCoords4_of_unit (i := 0) (by simp [leClass4, leCap4]))
          (fun i => by fin_cases i <;> first | exact chamber4_unit | exact chamber4_J0)
          (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4, J0Class4])
          rfl rfl hp hdim.1 hdim.2 hon0 hlin
        have hswap_J : mixedDeg4 ![J0Class4, J0Class4, unitClass4, unitClass4] S {0, 1} =
            mixedDeg4 ![unitClass4, unitClass4, J0Class4, J0Class4] S {2, 3} :=
          mixedDeg4_surf_indep hdim.1 chamber4_J0 chamber4_J0 chamber4_unit chamber4_unit
            (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])

        rw [md,hswap_J]
        exact le_trans (by exact_mod_cast hcard1) h1le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty,Nat.cast_zero]
        exact hJ
    have : 0 ≤ 198 * (D : ℚ) * md S J0Class4 Y0Class4 := by positivity
    linarith
  unfold FreeYZ at hn
  push Not at hn
  obtain ⟨R,hRne,hR1,hR2,hRin⟩ := hn
  have hdomZ : ∀ g : Polynomial BaseField, g ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) g ∉ S :=
    fun g hg hmem => hS_vert ⟨g, hg, by rwa [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]⟩
  have hswY : mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S {0, 1} =
      mixedDeg4 ![unitClass4, unitClass4, J0Class4, Y0Class4] S {2, 3} :=
    mixedDeg4_surf_indep hdim.1 chamber4_J0 chamber4_Y0 chamber4_unit chamber4_unit
      (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])
  have hswU : mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1} =
      mixedDeg4 ![unitClass4, unitClass4, J0Class4, UClass4] S {2, 3} :=
    mixedDeg4_surf_indep hdim.1 chamber4_J0 chamber4_U chamber4_unit chamber4_unit
      (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])

  obtain ⟨r,hr,hir,h1,h2,hpos,hsmall,ha,hc⟩ := algY_equation
    (csY := ![unitClass4,unitClass4,J0Class4,Y0Class4])
    (csU := ![unitClass4,unitClass4,J0Class4,UClass4])
    (coversCoords4_of_unit (i := 0) (by simp [leClass4, leCap4]))
    (fun i => by fin_cases i <;> first | exact chamber4_unit | exact chamber4_J0 | exact chamber4_Y0)
    (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4, J0Class4]) rfl rfl
    (coversCoords4_of_unit (i := 0) (by simp [leClass4, leCap4]))
    (fun i => by fin_cases i <;> first | exact chamber4_unit | exact chamber4_J0 | exact chamber4_U)
    (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4, J0Class4]) rfl rfl

    hp hdim.1 hdim.2 hdomZ hRne hRin hR1 hR2
  rw [← hswU] at hsmall
  rw [← hswY] at ha
  change (r.degreeOf 0 : ℚ) ≤ md S J0Class4 UClass4 at hsmall
  change (r.degreeOf 3 : ℚ) ≤ md S J0Class4 Y0Class4 at ha
  have hle : r.degreeOf 0 ≤ D := by exact_mod_cast hsmall.trans hd
  have hcount := tang_bound M F hlo hhi hir h1 h2 hpos (hle.trans hd') hc hs
    (fun γ hγ => RingHom.mem_ker.mp (hon γ hγ hr))
  have hook : 10 * (Δ.card : ℚ) ≤ 198 * (r.degreeOf 0 : ℚ) * r.degreeOf 3 + 10 * r.degreeOf 0 := by
    exact_mod_cast hcount
  have hmul : 198 * (r.degreeOf 0 : ℚ) * r.degreeOf 3 ≤ 198 * (D : ℚ) * md S J0Class4 Y0Class4 := by
    gcongr
  linarith

end
end Koala7049.Lift
