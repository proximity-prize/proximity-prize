import ProximityPrize.SubmissionLower.QuadQuarticFinish
import ProximityPrize.SubmissionLower.QuadBalancedDvd
import ProximityPrize.SubmissionLower.QuadPoleSolve
import ProximityPrize.SubmissionLower.TwinJetRelation

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell
open Finset MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise Classical
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k}
  {R H : MvPolynomial (Fin 4) (Polynomial k)} {D : Polynomial k} {S : Axis k}
  {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
local notation "jets" => fieldJet E ρ fam
variable {Λ : Finset k} {g : k → Polynomial k} {P₀ Q₀ : Plane.QuadTaylor.Form k}
open Plane.QuadTaylor
theorem FamilyFlow.jet_polynomial17 [Infinite k] (hf : FamilyFlow ρ fam D S Λ g P₀ Q₀)
    (h : FormalFlow P₀ Q₀ H)
    (hPrime : Prime H) (hb : H.totalDegree ≤ 18) (hw : weightedTotalDegree Fin.val H ≤ 7)
    (hW : degreeOf 3 H = 2)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
      (g z).derivative.derivative.derivative] (pderiv 3 H) ≠ 0) :
    degreeOf 2 Q₀ = 0 := by
  by_contra hout
  have hv := Nat.pos_of_ne_zero hout
  obtain ⟨m,R₀,B,hfac,hB,hR,hs⟩ := hf.layered
  have hP := hf.pair.2.1 P₀ (by simp)
  have hQ := hf.pair.2.1 Q₀ (by simp)
  have hne : R₀^m*B ≠ 0 := hfac ▸ hf.pair.1
  have hm : 0 < m := by
    by_contra! h₀
    rw [Nat.eq_zero_of_le_zero h₀,pow_zero,one_mul] at hfac
    rw [hfac,hB] at hv
    omega
  have hR' := left_ne_zero_of_mul hne
  have hr : R₀ ≠ 0 := by intro hr; simp [hr,zero_pow hm.ne'] at hR'
  have ht : degreeOf 2 Q₀ = m*degreeOf 2 R₀ := by
    rw [hfac,degreeOf_mul_eq hR' (right_ne_zero_of_mul hne),degreeOf_pow_eq _ _ _ hr,hB,add_zero]
  have hv' : degreeOf 2 R₀=1 := by
    by_contra hn'
    rw [show degreeOf 2 R₀=0 by omega,Nat.mul_zero] at ht
    omega
  rw [hv',mul_one] at ht
  have hm30 : m≤30 := ht ▸ hQ.2.1
  by_cases hm' : 2≤m
  · exact h.no_multiple hw hPrime hW hf.prepared hm' hm30 hf.pair.1 hP.2.1 hv' hs hB hfac hf.vprim
  rw [show m=1 by omega,pow_one] at hfac
  obtain ⟨hd,_⟩ := h.single_balanced_dvd hw hPrime hW hf.prepared hf.pair.1
      hP.2.1 hv' hs hB hfac hf.vprim
  have hu : Singular.Vertical.Setup P₀ Q₀ H :=
    ⟨h,hw,hb,hW,hPrime,hd,hP.1,hQ.1,hP.2.2,hQ.2.2,hf.prepared,
     hf.pair.1,hf.vprim,R₀,B,hv',hs,hB,hfac⟩
  have hbound := hu.bound σ hσ ha Λ g hf.injective hfix hf.eq hn
  exact (not_lt_of_ge (hbound.trans (by decide : 1800000000000000 ≤ 47000000000000000))) hf.many

theorem Widespread.jet_polynomial17 [Infinite k]
    (hw : Widespread ρ fam E H) (hh : MidPrimeCase fam jets R H)
    (hb : H.totalDegree ≤ 18) (hu : Raw.index H ≤ 7) (ht : Clipped.endWeight H = 2)
    (τ : JetTrace ρ fam D S)
    (hfixed : ∀ z ∈ fam.labels, Koala73.Slices.Orbit.turn (fam.g z) = fam.g z)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z) :
    ∃ (Λ : Finset k) (g : k → Polynomial k) (P Q : Plane.QuadTaylor.Form k),
      FamilyFlow ρ fam D S Λ g P Q ∧ FormalFlow P Q H ∧ degreeOf 2 Q = 0 ∧
      Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H) ∧
      (∀ z∈Λ, (g z).map σ=g z) ∧
      (∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
        (g z).derivative.derivative.derivative] H = 0) ∧
      (∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
        (g z).derivative.derivative.derivative] (pderiv 3 H) ≠ 0) := by
  obtain ⟨Γ,y,P,Q,hf,h,_,he,hn⟩ := hw.flow_clear hh hb hu ht τ
  have ha := hw.stable hh hb hu σ hσ (by
    intro z hz
    ext i
    rw [Polynomial.coeff_map,Polynomial.coeff_map]
    have h₀ : ((fam.g z).coeff i)^2130706433 = (fam.g z).coeff i := by
      have h₁ := Koala73.Slices.Orbit.turn_coeff (fam.g z) i
      rw [hfixed z hz] at h₁
      exact h₁.symm
    have h₁ : (ρ ((fam.g z).coeff i))^2130706433=ρ ((fam.g z).coeff i) := by rw [←map_pow,h₀]
    exact (congrArg σ h₁.symm).trans ((map_pow σ _ 2130706433).trans (hσ _)))
  have hf₀ := hf.inverse_fixed hfixed σ hσ
  rw [Clipped.endWeight_eq] at ht
  exact ⟨Γ,y,P,Q,hf,h,hf.jet_polynomial17 h hh.prime hb hu ht σ hσ ha hf₀ hn,ha,hf₀,he,hn⟩

end Aster71.Swell
end
