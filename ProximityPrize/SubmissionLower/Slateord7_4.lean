-- SweepScalar
import ProximityPrize.SubmissionLower.Arc010
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {n p : ℕ}
  {P : Ideal (MvPolynomial Coord E)} {H F Q : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {B : Box Coord} {s v l r : ℕ} {c : ℚ} {J : Type}
  {T : Finset J} {u : J → Coord → E}
theorem Heavy.wide_scalar_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T u s v l c r) (hs : Speeds B l s v) (hc : Controlled B D T u s v)
    (hp : 17000 < p) (hr : 49000 ≤ r)
    (hH : H ∈ P) (hH' : pderiv 3 H ∉ P) (hb : H.totalDegree ≤ 229)
    (hD : D H ∈ Ideal.span {H})
    (haux : ∀ Q ∈ P, Prime Q → Q ∣ H → pderiv 3 Q ∉ P →
      ∃ F, F ∉ Ideal.span {Q} ∧ F.totalDegree ≤ 7652 ∧ ∀ z ∈ T, eval (u z) F = 0) :
    Tangent D P := by
  have ht := (Tangent.principal hD).inside ((Ideal.span_singleton_le_iff_mem _).mpr hH)
    (Ideal.mem_span_singleton_self H) 17000
  obtain ⟨Q,hq,hq',hd,hq₁,hq₂⟩ := regular_factor h.prime hH hH' ht
  have h₀ : H ≠ 0 := by rintro rfl; exact hH' (by simp)
  have hb' := (totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
  by_cases he : affineDegree P ≤ 106
  · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
    intro F hf hf'
    have hl : F.totalDegree ≤ 106 := by exact_mod_cast hf'.trans he
    exact h.impose hs hc (fun z hz => by rw [←aeval_eq_eval]; exact h.sites z hz F hf) (by omega)
  obtain ⟨F,hf,hf',hfv⟩ := haux Q hq hq' hd hq₁
  have t := h.impose hs hc hfv (n:=17000) (by omega)
  apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
  have h₁ : (Q.totalDegree:ℚ) ≤ 229 := by exact_mod_cast hb'
  have h₂ : (F.totalDegree:ℚ) ≤ 7652 := by exact_mod_cast hf'
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  norm_num
  linarith only [h₃,he]

end Aster71
end

set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {M : Motion E Coord} {R : MvPolynomial Coord E} {c : ℚ} {m : ℕ}

theorem Heavy.wide_implies_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T j s v l c m) (hs : Speeds B l s v) (hp : 17000 < p)
    (hr : 49000 ≤ m)
    (hQ : Law Q 3 b w) (hb : 2*(b-1) ≤ s) (hw : 2*(w-3)+1 ≤ v)
    (hx : ∀ z ∈ T, Aligned d (j z) 3)
    (ha : ∀ z ∈ T, eval (j z) (pderiv 3 Q) ≠ 0)
    (hH : Q ∈ P) (hH' : pderiv 3 Q ∉ P) (bmax : b ≤ 229)
    (hR : R ∈ P) (hR' : Prime R) (hR'' : R.totalDegree ≤ 229)
    (haux : ∃ F, F ∉ Ideal.span {R} ∧ F.totalDegree ≤ 7652 ∧
      ∀ z ∈ T, eval (j z) F = 0) :
    Tangent ((scalarMotion d Q).differential d) P := by
  have hv (z : K) (hz : z ∈ T) : eval (j z) Q = 0 := by
    rw [←aeval_eq_eval];exact h.sites z hz Q hH
  refine h.wide_scalar_tangent hs (hQ.controlled hs hb hw hx hv ha) hp hr hH hH'
    (hQ.ordinary.trans bmax) (by rw [scalar_fixed]; exact Ideal.zero_mem _) ?_
  intro F _ hF _ _
  by_cases hd : F ∣ R
  · obtain ⟨L,hL,hL',hs⟩ := haux
    have hd' : R ∣ F := (hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
    exact ⟨L,fun he => hL (Ideal.mem_span_singleton.mpr (hd'.trans
      (Ideal.mem_span_singleton.mp he))),hL',hs⟩
  exact ⟨R,fun he => hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
    fun z hz => by rw [←aeval_eq_eval];exact h.sites z hz R hR⟩

end Aster71
end
