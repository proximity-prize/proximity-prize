import ProximityPrize.SubmissionLower.QuadScalarSame
import ProximityPrize.SubmissionLower.QuadQuarticFinish
import ProximityPrize.SubmissionLower.QuadQuarticCommon
import ProximityPrize.SubmissionLower.QuadFirstCount
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial Aster71.Plane.Quad Singular
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
  {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι" => (RatFunc.C : k →+* RatFunc k)
local notation "ιp" => (algebraMap (Polynomial k) (RatFunc k))
local notation "Ξ" => (RatFunc.X : RatFunc k)
set_option maxHeartbeats 1700000
set_option maxRecDepth 17000
private theorem sample_zero_axis {Q : Form k} (hq : degreeOf 2 Q=0)
    {g : Polynomial k} {z : k} (he : sample z g Q=0) (v : k) :
    Label.axis Ξ (ιp g) (ι v) (ι z) Q=0 := by
  let ev := eval₂Hom Polynomial.C ![Polynomial.X,g,Polynomial.C v,Polynomial.C z]
  have hev : ev Q = sample z g Q := by
    unfold ev sample
    refine eval₂Hom_congr' rfl (fun i hi _ => ?_) rfl
    fin_cases i
    · rfl
    · rfl
    · exact (mem_vars_iff_degreeOf_ne_zero.mp hi hq).elim
    · rfl
  have hh : Label.axis Ξ (ιp g) (ι v) (ι z)= (ιp).comp ev := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [Label.axis,ev,RingHom.comp_apply,eval₂Hom_C,RatFunc.algebraMap_C]
    intro i
    simp only [Label.axis,ev,RingHom.comp_apply,eval₂Hom_X']
    fin_cases i
    · exact RatFunc.algebraMap_X.symm
    · rfl
    · exact (RatFunc.algebraMap_C v).symm
    · exact (RatFunc.algebraMap_C z).symm
  rw [hh,RingHom.comp_apply,hev,he,map_zero]

private theorem map_width (σ : k →+* k) (i : Fin 4) (F : Form k) :
    degreeOf i (MvPolynomial.map σ F)=degreeOf i F := by
  rw [degreeOf_eq_sup,support_map_of_injective _ σ.injective,←degreeOf_eq_sup]

theorem label_zero_bound
    (hqd : degreeOf 2 Q=0) (hQ : Q≠0) (hQy : degreeOf 1 Q≤85) (hQz : degreeOf 3 Q≤359)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (Λ : Finset k) (g : k → Polynomial k) (hg : Set.InjOn g ↑Λ)
    (hfix : ∀ z∈Λ, (g z).map σ=g z) (h₀ : ∀ z∈Λ, sample z (g z) Q=0) :
    Λ.card≤85*(2130706433*359+1)+359*(85+1) := by
  letI : Fact (Nat.Prime 2130706433) :=
    ⟨(CharP.char_is_prime_or_zero k 2130706433).resolve_right (by decide)⟩
  have hff (z : k) (hz : z∈Λ) : (g z).map (frobenius k 2130706433)=g z := by
    ext i
    have hc := congrArg (fun f : Polynomial k => f.coeff i) (hfix z hz)
    simp only [Polynomial.coeff_map] at hc
    rw [Polynomial.coeff_map]
    exact (congrArg (fun w : k => w^2130706433) hc).symm.trans (hσ _)
  exact Label.bound (frobenius k 2130706433) Λ g hg hff (fun _ _ => rfl) hQ hQy hQz (by decide)
    (fun z hz v => sample_zero_axis hqd (h₀ z hz) v)

private theorem cubic_conjugate_same
    (h : FormalFlow P Q H) (σ : k →+* k)
    (h' : FormalFlow (MvPolynomial.map σ P) (MvPolynomial.map σ Q) H) (hw : weightedTotalDegree Fin.val H≤7) (hH : degreeOf 3 H=2)
    (hU : part H 2 1=0) (hC : degreeOf 2 (part H 3 0)=0)
    (hd : degreeOf 2 P=3) (hqd : degreeOf 2 Q=0)
    (hPy : degreeOf 1 P≤85) (hQy : degreeOf 1 Q≤85)
    (z : k) (g : Polynomial k) (hfix : g.map σ=g)
    (he : sample z g Q*g.derivative.derivative=sample z g P) (hqn : sample z g Q≠0)
    (hn : MvPolynomial.eval ![g,g.derivative,g.derivative.derivative,g.derivative.derivative.derivative]
      (pderiv 3 H) ≠ 0) :
    Label.Same P Q (MvPolynomial.map σ P) (MvPolynomial.map σ Q) z (σ z) := by
  let R := MvPolynomial.map σ P
  let S := MvPolynomial.map σ Q
  have hy : ∀ F∈({P,Q,R,S}:Set (Form k)), degreeOf 1 F≤85 := by
    intro F hF
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hF
    rcases hF with he|he|he|he
    · exact he.symm ▸ hPy
    · exact he.symm ▸ hQy
    · exact he.symm ▸ (map_width σ 1 P).le.trans hPy
    · exact he.symm ▸ (map_width σ 1 Q).le.trans hQy
  have hmaps (F : Form k) : sample (σ z) g (MvPolynomial.map σ F) = (sample z g F).map σ := by
    have hf := sample_map σ z g F
    rwa [hfix] at hf
  have hse : sample (σ z) g S*g.derivative.derivative=sample (σ z) g R := by
    change sample (σ z) g (MvPolynomial.map σ Q)*_=sample (σ z) g (MvPolynomial.map σ P)
    rw [hmaps,hmaps]
    have hh := congrArg (Polynomial.map σ) he
    simpa only [Polynomial.map_mul,←Polynomial.derivative_map,hfix] using hh
  have hsq : sample (σ z) g S≠0 := by
    change sample (σ z) g (MvPolynomial.map σ Q)≠0
    rw [hmaps]
    exact (map_ne_zero_iff (Polynomial.mapRingHom σ) (Polynomial.map_injective σ σ.injective)).mpr hqn
  exact cubic_same h h' hw hH hU hC hd ((map_width σ 2 P).trans hd) hqd
    ((map_width σ 2 Q).trans hqd) hy g z (σ z) he hse hqn hsq hn

/-- The regular paths of two conjugate descriptions belong to the same
finite label set once the slope law is cubic with velocity-free coefficients. -/
theorem cubic_family_bound
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hH : degreeOf 3 H=2) (hU : part H 2 1=0) (hC : degreeOf 2 (part H 3 0)=0)
    (hd : degreeOf 2 P=3) (hqd : degreeOf 2 Q=0) (hQ : Q≠0)
    (hPy : degreeOf 1 P≤85) (hQy : degreeOf 1 Q≤85)
    (hPz : degreeOf 3 P≤359) (hQz : degreeOf 3 Q≤359)
    (hprep : Dense.Prepared P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (Λ : Finset k) (g : k → Polynomial k)
    (hg : Set.InjOn g ↑Λ) (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (he : ∀ z∈Λ, sample z (g z) Q * (g z).derivative.derivative = sample z (g z) P)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H) ≠ 0) :
    Λ.card ≤ 66000000000000 := by
  classical
  let bad := fun z => sample z (g z) Q=0
  let Γ := Λ.filter bad
  let Δ := Λ.filter (fun z => ¬bad z)
  have hs : Γ⊆Λ := Finset.filter_subset _ _
  have hΓ := label_zero_bound hqd hQ hQy hQz σ hσ Γ g (hg.mono (Finset.coe_subset.mpr hs))
    (fun z hz => hfix z (hs hz)) (fun z hz => (Finset.mem_filter.mp hz).2)
  let R := MvPolynomial.map σ P
  let S := MvPolynomial.map σ Q
  have hS : S≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective σ σ.injective)).mpr hQ
  have hRz : degreeOf 3 R≤359 := (map_width σ 3 P).le.trans hPz
  have hSz : degreeOf 3 S≤359 := (map_width σ 3 Q).le.trans hQz
  have hflow : FormalFlow R S H := h.conjugate σ hσ ha
  have hd' : ∀ z∈Δ, Label.Same P Q R S z (σ z) := by
    intro z hz
    obtain ⟨hz₀,hz₁⟩ := Finset.mem_filter.mp hz
    exact cubic_conjugate_same h σ hflow hw hH hU hC hd hqd hPy hQy z (g z)
      (hfix z hz₀) (he z hz₀) hz₁ (hn z hz₀)
  have hΔ := Label.distinct P Q R S σ hσ hprep hS hPz hQz hRz hSz Δ hd'
  have hadd : Γ.card+Δ.card=Λ.card := Finset.card_filter_add_card_filter_not ..
  rw [←hadd]
  exact (Nat.add_le_add hΓ hΔ).trans (by decide)

end Aster71.Plane.QuadTaylor.FormalFlow
end
set_option maxHeartbeats 1550000
set_option maxRecDepth 16000

noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial Aster71.Plane.Quad Singular

variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
  {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}

/-- For a polynomial cubic slope the missing squared-slope mixed term
forces a small label count. -/
theorem cubic_elimination
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hH : degreeOf 3 H=2) (hU : part H 2 1=0)
    (hd : 3≤degreeOf 2 P) (hd' : degreeOf 2 P<2130706433)
    (hqd : degreeOf 2 Q=0) (hQ : Q≠0)
    (hPy : degreeOf 1 P≤85) (hQy : degreeOf 1 Q≤85)
    (hPz : degreeOf 3 P≤359) (hQz : degreeOf 3 Q≤359)
    (hprep : Dense.Prepared P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (Λ : Finset k) (g : k → Polynomial k)
    (hg : Set.InjOn g ↑Λ) (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (he : ∀ z∈Λ, sample z (g z) Q * (g z).derivative.derivative = sample z (g z) P)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H) ≠ 0) :
    Λ.card ≤ 66000000000000 := by
  obtain ⟨hd₀,hE⟩ := cubic_label_width h hw hH hU hQ hqd hd hd'
  by_cases hc : degreeOf 2 (part H 3 0)=0
  · exact cubic_family_bound h hw hH hU hc hd₀ hqd hQ hPy hQy hPz hQz hprep σ hσ ha Λ g hg hfix he hn
  have hc₀ : part H 3 0≠0 := fun e => hc (by simp [e])
  have hc₁ : degreeOf 2 (part H 3 0)=1 := by
    have ht := part_degree hw hc₀
    omega
  exact (odd_cubic_not_prepared h hw hH hE hc₁ hU hd' hqd hQ hprep).elim

end Aster71.Plane.QuadTaylor.FormalFlow
