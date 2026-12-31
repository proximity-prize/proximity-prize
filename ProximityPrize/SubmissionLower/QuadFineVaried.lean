import ProximityPrize.SubmissionLower.QuadFineFactors

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)

local notation "L" => RatFunc K
local notation "M" => RatFunc (RatFunc K)
local notation "ιₐ" => (algebraMap K[X] L)
local notation "ιᵦ" => (algebraMap L[X] M)
local notation "cc" => (RatFunc.C : K →+* L)
local notation "dd" => (RatFunc.C : L →+* M)
local notation "px" => (RatFunc.X : L)

local notation "κ" => (algebraMap L[X] M)

theorem varied_of_ratio {c : Coef K[X]} {U V : L[X]} {J : M} {s t : L}
    (hN : U.natDegree ≤ 359) (hD : V.natDegree ≤ 359)
    (hvar : U.eval s * V.eval t - U.eval t * V.eval s ≠ 0)
    (he : ((normal c).map (extend K)).eqn 1 (κ U / κ V) J) : Varied c := by
  have hu : U ≠ 0 := by intro h; simp [h] at hvar
  have hv : V ≠ 0 := by intro h; simp [h] at hvar
  refine ⟨_,J,?_,(natDegree_le_of_dvd (RatFunc.num_div_dvd U hv) hu).trans hN,
    (natDegree_le_of_dvd (RatFunc.denom_div_dvd U V) hv).trans hD,he⟩
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨b,hb⟩
  have h₀ := (div_eq_iff (RatFunc.algebraMap_ne_zero hv)).mp hb
  rw [←RatFunc.algebraMap_C,←map_mul] at h₀
  have h₁ := RatFunc.algebraMap_injective _ h₀
  rw [h₁,eval_mul,eval_mul,eval_C,eval_C] at hvar
  apply hvar
  ring

theorem varied_chart (ι : k →+* K) (ξ y γ v s : K) (a b : k)
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H ≤ 7)
    (hp : degreeOf 3 P ≤ 359) (hq : degreeOf 3 Q ≤ 359)
    (hvar : eval₂Hom ι ![ξ,y,v,s] (Label.fixed a P*Label.fixed b Q-Label.fixed b P*Label.fixed a Q)≠0)
    (he : curve ι ξ y γ s (part H 2 1) ≠ 0) :
    Varied (coef H (curve ι ξ y γ s)) := by
  let c := coef H (curve ι ξ y γ s)
  let ψ := strand ι ξ y γ
  let ω := (ιᵦ).comp ψ
  let φ := extend K
  let U := C (ιₐ (c.e^2))*ψ P
  let V := ψ Q
  have hv : (ψ P).eval (cc (ι a)) * V.eval (cc (ι b)) -
      (ψ P).eval (cc (ι b)) * V.eval (cc (ι a)) ≠ 0 := strand_var ι ξ y γ v s a b hvar
  have hUV : U.eval (cc (ι a)) * V.eval (cc (ι b)) -
      U.eval (cc (ι b)) * V.eval (cc (ι a)) ≠ 0 := by
    unfold U
    rw [eval_mul,eval_mul,eval_C,eval_C,mul_assoc,mul_assoc,←mul_sub]
    exact mul_ne_zero (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 he)) hv
  have hn : ω Q≠0 :=
    RatFunc.algebraMap_ne_zero (show V ≠ 0 from fun h₀ => hUV (by simp [h₀]))
  let d := coef H ω
  have hd : d=c.map φ := strand_map ι ξ y γ s H
  let α := (ω Q)⁻¹
  let W := α^3*ω (Ray.chartJetFull P Q)
  have hv' : d.R (α*ω P) W = 0 :=
    divide_through d (mul_inv_cancel₀ hn) rfl ⟨_,rfl,(h.scaled hw ω).1⟩
  have hU : ιᵦ U/ιᵦ V=d.e^2*(α*ω P) := by
    have had : ιᵦ (C (ιₐ (c.e^2)))=φ (c.e^2) := by
      rw [RatFunc.algebraMap_C]
      exact DFunLike.congr_fun (RatFunc.algebraMap_eq_C (K:=L)).symm _
    have hde : d.e = φ c.e := by rw [hd];rfl
    rw [show U=C (ιₐ (c.e^2))*ψ P from rfl,map_mul,had,map_pow,←hde]
    change d.e^2*ω P/ω Q=d.e^2*((ω Q)⁻¹*ω P)
    ring
  refine varied_of_ratio (U:=U) (V:=V) ((natDegree_C_mul_le ..).trans
      ((strand_degree ..).trans hp)) ((strand_degree ..).trans hq) hUV (J:=d.e^3*d.E*W) ?_
  change ((normal c).map φ).eqn 1 _ _
  rw [←normalize_map,←hd,hU]
  exact transformed d _ _ hv'

end Fine

end Aster71.Plane.QuadTaylor.Singular
end
