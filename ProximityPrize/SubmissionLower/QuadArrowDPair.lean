import ProximityPrize.SubmissionLower.QuadScalarSame
import ProximityPrize.SubmissionLower.QuadQuarticFinish
import ProximityPrize.SubmissionLower.QuadQuarticCommon
import ProximityPrize.SubmissionLower.QuadFirstCount
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.QuadRegular
import Mathlib.Tactic.Push
import ProximityPrize.SubmissionLower.TwinJetFlow
import ProximityPrize.SubmissionLower.QuadPoleHead
import ProximityPrize.SubmissionLower.QuadFineAcross
import ProximityPrize.SubmissionLower.QuadThinTags
import ProximityPrize.SubmissionLower.QuadCubicRat
import ProximityPrize.SubmissionLower.QuadArrowRow
import ProximityPrize.SubmissionLower.QuadEulerGrid
import Mathlib.Algebra.Polynomial.Div
import ProximityPrize.SubmissionLower.QuadAnglePivot
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import ProximityPrize.SubmissionLower.QuadReliefGrade
import Mathlib.RingTheory.Localization.FractionRing
import ProximityPrize.SubmissionLower.QuadAngleTerms
import Mathlib.Algebra.BigOperators.Intervals
import ProximityPrize.SubmissionLower.QuadFinePack
import ProximityPrize.SubmissionLower.QuadFineGeneric
import ProximityPrize.SubmissionLower.QuadDualPencil
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.BigOperators.Fin
import ProximityPrize.SubmissionLower.QuadArrowGather
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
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
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine
section
open FormalFlow MvPolynomial Vertical
variable {k : Type} [Field k] {P Q R S : Form k}
  {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι" => (RatFunc.C : k →+* RatFunc k)
local notation "ιp" => (algebraMap (Polynomial k) (RatFunc k))
local notation "Ξ" => (RatFunc.X : RatFunc k)
set_option maxHeartbeats 1550000
set_option maxRecDepth 15000
private abbrev sourceF (σ : k →+* k) (P Q : Form k) :=
  offset P Q (MvPolynomial.map σ P) (MvPolynomial.map σ Q)

private abbrev sourceG (σ : k →+* k) (P Q : Form k)
    (H : MvPolynomial (Fin 4) (Polynomial k)) :=
  twin (echo H P Q) Q (echo H (MvPolynomial.map σ P) (MvPolynomial.map σ Q)) (MvPolynomial.map σ Q)

private theorem shallow_linear_factor {K : Type} [Field K] {F : Polynomial K} {x : K}
    (hF : F≠0) (hd : F.natDegree≤1) (hx : F.eval x=0) :
    ∃ a : K, a≠0 ∧ F=Polynomial.C a*(Polynomial.X-Polynomial.C x) := by
  obtain ⟨U,hU⟩ := Polynomial.dvd_iff_isRoot.mpr hx
  have hUn : U≠0 := fun e => hF (by rw [hU,e,mul_zero])
  rw [hU,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hUn,
    Polynomial.natDegree_X_sub_C] at hd
  let a := U.coeff 0
  have ha : U=Polynomial.C a := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  exact ⟨a,fun e => hUn (ha.trans (by rw [e,map_zero])),by rw [hU,ha,mul_comm]⟩

theorem RatioAt.of_linear {K : Type} [Field K] {F G : Polynomial K} {x : K}
    (hF : F≠0) (hd : F.natDegree≤1) (hx : F.eval x=0) (hu : G.eval x≠0) (hG : G.natDegree≤6) :
    RatioAt F G x := by
  obtain ⟨a,ha,ha'⟩ := shallow_linear_factor hF hd hx
  refine ⟨hF,hx,⟨Polynomial.C a⁻¹ * G,?_⟩,hu,hG⟩
  rw [ha',mul_assoc,mul_left_comm (Polynomial.C a) _ _,←mul_assoc (Polynomial.C a) _ G,
    ←map_mul,mul_inv_cancel₀ ha,map_one,one_mul]

private theorem velocity_side_width (F : Form k) : degreeOf 2 (Rank.side F)≤degreeOf 2 F+1 := by
  refine (degreeOf_add_le ..).trans (max_le ((PoleChart.partial_degree 2 0 F).trans (Nat.le_succ _))
    ((degreeOf_mul_le ..).trans ?_))
  rw [degreeOf_X_self,add_comm 1]
  exact Nat.add_le_add_right (PoleChart.partial_degree 2 1 F) _

theorem term_width (hw : weightedTotalDegree Fin.val H≤7) {i j n : ℕ}
    (h : 7≤n+2*i+3*j) : degreeOf 2 (part H i j)≤n := by
  by_cases h₀ : part H i j=0
  · simp [h₀]
  · have := part_degree hw h₀
    omega

theorem echo_width (hw : weightedTotalDegree Fin.val H≤7)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) : degreeOf 2 (echo H P Q)≤5 := by
  have h₁ : degreeOf 2 (Q*Rank.side P)≤3 :=
    (degreeOf_mul_le ..).trans ((Nat.add_le_add_right hq.le _).trans (by
      have := velocity_side_width P; omega))
  have h₂ : degreeOf 2 (P*pderiv 2 P)≤4 :=
    (degreeOf_mul_le ..).trans ((Nat.add_le_add_left (PoleChart.partial_degree 2 2 P) _).trans (by omega))
  have h₃ : degreeOf 2 (P*Rank.side Q)≤3 :=
    (degreeOf_mul_le ..).trans ((Nat.add_le_add_left (velocity_side_width Q) _).trans (by omega))
  have hu : degreeOf 2 (pulse P Q)≤4 :=
    (degreeOf_sub_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le (h₁.trans (by decide)) h₂)) (h₃.trans (by decide)))
  have hE := term_width hw (by decide : 7≤1+2*0+3*2)
  have hA := term_width hw (by decide : 7≤0+2*2+3*1)
  have hB := term_width hw (by decide : 7≤2+2*1+3*1)
  have hC := term_width hw (by decide : 7≤4+2*0+3*1)
  have htwo : degreeOf 2 (2:Form k)=0 := by
    rw [show (2:Form k)=MvPolynomial.C (2:k) by exact (map_natCast MvPolynomial.C 2).symm,degreeOf_C]
  unfold echo
  refine (degreeOf_add_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le
    ((degreeOf_add_le ..).trans (max_le ?_ ?_)) ?_)) ?_)
  · exact (degreeOf_mul_le ..).trans ((Nat.add_le_add_right (degreeOf_mul_le ..) _).trans (by omega))
  · exact (degreeOf_mul_le ..).trans ((Nat.add_le_add_left (degreeOf_pow_le ..) _).trans (by omega))
  · exact (degreeOf_mul_le ..).trans ((Nat.add_le_add_right (degreeOf_mul_le ..) _).trans (by omega))
  · exact (degreeOf_mul_le ..).trans ((Nat.add_le_add_left (degreeOf_pow_le ..) _).trans (by omega))

private theorem pulse_sample {g : Polynomial k} {z : k}
    (he : sample z g Q * g.derivative.derivative = sample z g P)
    (hq : sample z g Q≠0) (hqd : degreeOf 2 Q=0) :
    sample z g (pulse P Q)=sample z g Q^2*g.derivative.derivative.derivative := by
  have hDQ : pderiv 2 Q=0 :=
    pderiv_eq_zero_of_notMem_vars fun e => mem_vars_iff_degreeOf_ne_zero.mp e hqd
  have hsp : Line.speed P Q=Q*pulse P Q := by
    simp only [Line.speed,flow,pulse,Rank.side,hDQ,mul_zero,add_zero]
    ring
  have hh := Line.speed_sample he
  rw [hsp,map_mul] at hh
  apply mul_left_cancel₀ hq
  exact hh.trans (by ring)

private theorem echo_sample {g : Polynomial k} {z : k}
    (hw : weightedTotalDegree Fin.val H≤7)
    (he : sample z g Q*g.derivative.derivative=sample z g P)
    (hq : sample z g Q≠0) (hqd : degreeOf 2 Q=0) :
    sample z g (echo H P Q)=sample z g Q^2*MvPolynomial.eval
      ![g,g.derivative,g.derivative.derivative,g.derivative.derivative.derivative] (pderiv 3 H) := by
  have hE := Line.p3 hw (sample z g) g.derivative.derivative g.derivative.derivative.derivative
  rw [Line.image_sample] at hE
  rw [hE]
  simp only [echo,map_mul,map_add,map_pow,map_ofNat,pulse_sample he hq hqd,←he]
  ring

private theorem velocity_maps (g : Polynomial k) (z t : k) (σ : k →+* k) :
    let f := (ιp).comp (run g z t)
    let L := curve ι Ξ (ιp g) 0 (ι z)
    let R := curve ι Ξ (ιp g) 0 (ι t)
    ((sourceF σ P Q).map f = L P*R (MvPolynomial.map σ Q)-R (MvPolynomial.map σ P)*L Q) ∧
    ((sourceG σ P Q H).map f =
      L (echo H P Q)*R (MvPolynomial.map σ Q)^2+R (echo H (MvPolynomial.map σ P) (MvPolynomial.map σ Q))*L Q^2) := by
  have hl (A : Form k) := (map_pack g z t A).1
  have hr (A : Form k) := (map_pack g z t A).2
  exact ⟨by simp only [sourceF,offset,Polynomial.map_sub,Polynomial.map_mul,hl,hr],
    by simp only [sourceG,twin,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,hl,hr]⟩

theorem physical_shape [CharP k 2130706433]
    (σ : k →+* k) (g : Polynomial k) (z : k)
    (hw : weightedTotalDegree Fin.val H≤7) (hp : degreeOf 2 P≤2) (hqv : degreeOf 2 Q=0)
    (he : sample z g Q*g.derivative.derivative=sample z g P)
    (he' : sample (σ z) g (MvPolynomial.map σ Q)*g.derivative.derivative=
      sample (σ z) g (MvPolynomial.map σ P))
    (hq : sample z g Q≠0) (hq' : sample (σ z) g (MvPolynomial.map σ Q)≠0)
    (hn : MvPolynomial.eval ![g,g.derivative,g.derivative.derivative,g.derivative.derivative.derivative]
      (pderiv 3 H) ≠ 0) :
    let f := (ιp).comp (run g z (σ z))
    (((sourceF σ P Q).map f).eval (ιp g.derivative)=0) ∧
      (((sourceG σ P Q H).map f).eval (ιp g.derivative)≠0) ∧
      ((sourceG σ P Q H).map f).natDegree≤6 := by
  dsimp only
  let R := MvPolynomial.map σ P
  let S := MvPolynomial.map σ Q
  have hSv : degreeOf 2 S=0 := (mapped_width σ 2 Q).trans hqv
  have hRv : degreeOf 2 R≤2 := (mapped_width σ 2 P).le.trans hp
  obtain ⟨hF,hG⟩ := velocity_maps (P:=P) (Q:=Q) (H:=H) g z (σ z) σ
  have hs (t : k) (A : Form k) : (curve ι Ξ (ιp g) 0 (ι t) A).eval (ιp g.derivative) =
      ιp (sample t g A) := by
    simpa only [sub_zero] using at_sample g 0 t A
  have hz := congrArg (ιp) (show sample z g P*sample (σ z) g S - sample (σ z) g R*sample z g Q=0 by
    rw [←he,←he'];ring)
  have ht : (2 : RatFunc k) ≠ 0 := by
    letI : CharP (RatFunc k) 2130706433 := charP_of_injective_ringHom (ι).injective _
    simpa using (mt (CharP.cast_eq_zero_iff (RatFunc k) 2130706433 2).mp (by decide))
  refine ⟨?_,?_,?_⟩
  · rw [hF,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,hs,hs,hs,hs]
    simpa only [map_sub,map_mul,map_zero] using hz
  · rw [hG,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_pow,hs,hs,hs,hs,
      echo_sample hw he hq hqv,echo_sample hw he' hq' hSv]
    let hval := MvPolynomial.eval
      ![g,g.derivative,g.derivative.derivative,g.derivative.derivative.derivative] (pderiv 3 H)
    have hl : ιp (sample z g Q)≠0 := fun e => hq ((RatFunc.algebraMap_injective k) (e.trans (map_zero _).symm))
    have hr : ιp (sample (σ z) g S)≠0 := fun e => hq' ((RatFunc.algebraMap_injective k) (e.trans (map_zero _).symm))
    have hval' : ιp hval≠0 := fun e => hn ((RatFunc.algebraMap_injective k) (e.trans (map_zero _).symm))
    simp only [map_mul,map_pow]
    have heq : (ιp (sample z g Q))^2*ιp hval*(ιp (sample (σ z) g S))^2 +
      (ιp (sample (σ z) g S))^2*ιp hval*(ιp (sample z g Q))^2 =
      2*ιp hval*(ιp (sample z g Q))^2*(ιp (sample (σ z) g S))^2 := by ring
    change _ ≠ 0
    rw [heq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ht hval') (pow_ne_zero _ hl)) (pow_ne_zero _ hr)
  · rw [hG]
    have hE := (curve_width ι Ξ (ιp g) 0 (ι z) (echo H P Q)).trans (echo_width hw hp hqv)
    have hE' := (curve_width ι Ξ (ιp g) 0 (ι (σ z)) (echo H R S)).trans (echo_width hw hRv hSv)
    have h₀ := (curve_width ι Ξ (ιp g) 0 (ι z) Q).trans_eq hqv
    have h₁ := (curve_width ι Ξ (ιp g) 0 (ι (σ z)) S).trans_eq hSv
    dsimp only [R,S] at hE' h₁
    refine (Polynomial.natDegree_add_le ..).trans (max_le ((Polynomial.natDegree_mul_le ..).trans ?_)
      ((Polynomial.natDegree_mul_le ..).trans ?_))
    · rw [Polynomial.natDegree_pow]; omega
    · rw [Polynomial.natDegree_pow]; omega



end
section
open FormalFlow MvPolynomial Vertical Aster71.Plane.Quad
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
  {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι" => (RatFunc.C : k →+* RatFunc k)
local notation "ιp" => (algebraMap (Polynomial k) (RatFunc k))
local notation "Ξ" => (RatFunc.X : RatFunc k)
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
private theorem same_of_zero_offset (σ : k →+* k) {g : Polynomial k} {z : k}
    (h : FormalFlow P Q H) (h' : FormalFlow (MvPolynomial.map σ P) (MvPolynomial.map σ Q) H)
    (hw : weightedTotalDegree Fin.val H≤7) (hPy : degreeOf 1 P≤85) (hQy : degreeOf 1 Q≤85)
    (he : sample z g Q*g.derivative.derivative=sample z g P)
    (hq : sample z g Q≠0) (hq' : sample (σ z) g (MvPolynomial.map σ Q)≠0)
    (hn : MvPolynomial.eval ![g,g.derivative,g.derivative.derivative,g.derivative.derivative.derivative]
      (pderiv 3 H) ≠ 0)
    (hzero : ((physicalF σ P Q).map ((ιp).comp (run g z (σ z))))=0) :
    Label.Same P Q (MvPolynomial.map σ P) (MvPolynomial.map σ Q) z (σ z) := by
  let R := MvPolynomial.map σ P
  let S := MvPolynomial.map σ Q
  have hy : ∀ F∈({P,Q,R,S}:Set (Form k)), degreeOf 1 F≤85 := by
    intro F hF
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hF
    rcases hF with e|e|e|e
    · exact e.symm ▸ hPy
    · exact e.symm ▸ hQy
    · exact e.symm ▸ (mapped_width σ 1 P).le.trans hPy
    · exact e.symm ▸ (mapped_width σ 1 Q).le.trans hQy
  apply line_identity h h' hw hy g z (σ z) he hq hq' hn
  intro v
  have hl (A : Form k) := (map_pack g z (σ z) A).1
  have hr (A : Form k) := (map_pack g z (σ z) A).2
  simp only [physicalF,offset,Polynomial.map_sub,Polynomial.map_mul,hl,hr] at hzero
  have hval := congrArg (Polynomial.eval (ιp v)) hzero
  have heval (t : k) (A : Form k) : (curve ι Ξ (ιp g) 0 (ι t) A).eval (ιp v) =
      ιp (eval₂Hom Polynomial.C ![Polynomial.X,g,v,Polynomial.C t] A) := by
    simpa only [sub_zero] using curve_at g v 0 t A
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_zero,heval,←map_sub,←map_mul] at hval
  apply sub_eq_zero.mp
  exact (RatFunc.algebraMap_injective k) (hval.trans (map_zero _).symm)

theorem shallow_regular
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) (hQ : Q≠0)
    (hPy : degreeOf 1 P≤85) (hQy : degreeOf 1 Q≤85)
    (hPz : degreeOf 3 P≤359) (hQz : degreeOf 3 Q≤359)
    (hprep : Dense.Prepared P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (Λ : Finset k) (g : k → Polynomial k) (hg : Set.InjOn g ↑Λ)
    (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (he : ∀ z∈Λ, sample z (g z) Q * (g z).derivative.derivative = sample z (g z) P)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H) ≠ 0)
    :
    ∃ Γ ⊆ Λ, Λ.card≤Γ.card+66000000000000 ∧ ∀ z∈Γ,
      let φ := (ιp).comp (run (g z) z (σ z))
      sample z (g z) Q≠0 ∧ (physicalF σ P Q).map φ≠0 ∧
      ((physicalF σ P Q).map φ).eval (ιp (g z).derivative)=0 ∧
      ((physicalG σ P Q H).map φ).eval (ιp (g z).derivative)≠0 ∧
      ((physicalG σ P Q H).map φ).natDegree≤6 := by
  classical
  let bad (z : k) := sample z (g z) Q=0
  let φ (z : k) := (ιp).comp (run (g z) z (σ z))
  let same (z : k) := (physicalF σ P Q).map (φ z)=0
  let A := Λ.filter bad
  let B := Λ.filter (fun z => ¬bad z)
  let C := B.filter same
  let Γ := B.filter (fun z => ¬same z)
  have hA : A⊆Λ := Finset.filter_subset _ _
  have hB : B⊆Λ := Finset.filter_subset _ _
  have hΓ : Γ⊆Λ := (Finset.filter_subset _ _).trans hB
  have hzero := label_zero_bound hq hQ hQy hQz σ hσ A g (hg.mono (Finset.coe_subset.mpr hA))
    (fun z hz => hfix z (hA hz)) (fun z hz => (Finset.mem_filter.mp hz).2)
  let R := MvPolynomial.map σ P
  let S := MvPolynomial.map σ Q
  have hflow : FormalFlow R S H := h.conjugate σ hσ ha
  have hmaps (z : k) (hz : z∈Λ) (F : Form k) :
      sample (σ z) (g z) (MvPolynomial.map σ F) = (sample z (g z) F).map σ := by
    have hf := sample_map σ z (g z) F
    rwa [hfix z hz] at hf
  have hQ' : S≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective σ σ.injective)).mpr hQ
  have hqs (z : k) (hz : z∈B) : sample (σ z) (g z) S≠0 := by
    have hqr : sample z (g z) Q≠0 := (Finset.mem_filter.mp hz).2
    change sample (σ z) (g z) (MvPolynomial.map σ Q)≠0
    rw [hmaps z (hB hz)]
    exact (map_ne_zero_iff (Polynomial.mapRingHom σ) (Polynomial.map_injective σ σ.injective)).mpr hqr
  have hsame (z : k) (hz : z∈C) : Label.Same P Q R S z (σ z) := by
    have ⟨hz₁,hz₂⟩ := Finset.mem_filter.mp hz
    have hqr : sample z (g z) Q≠0 := (Finset.mem_filter.mp hz₁).2
    exact same_of_zero_offset σ h hflow hw hPy hQy (he z (hB hz₁)) hqr (hqs z hz₁) (hn z (hB hz₁)) hz₂
  have hc := Label.distinct P Q R S σ hσ hprep hQ' hPz hQz
    ((mapped_width σ 3 P).le.trans hPz) ((mapped_width σ 3 Q).le.trans hQz) C hsame
  have hsum₁ : A.card+B.card=Λ.card := Finset.card_filter_add_card_filter_not ..
  have hsum₂ : C.card+Γ.card=B.card := Finset.card_filter_add_card_filter_not ..
  have hh : Λ.card≤Γ.card+66000000000000 := by
    calc
      Λ.card = Γ.card+(A.card+C.card) := by rw [←hsum₁,←hsum₂]; omega
      _ ≤ Γ.card+66000000000000 := Nat.add_le_add_left ((Nat.add_le_add hzero hc).trans (by decide)) _
  refine ⟨Γ,hΓ,hh,?_⟩
  intro z hz
  obtain ⟨hz₀,hz₁⟩ := Finset.mem_filter.mp hz
  have hs : sample z (g z) Q≠0 := (Finset.mem_filter.mp hz₀).2
  have he' : sample (σ z) (g z) S*(g z).derivative.derivative=sample (σ z) (g z) R := by
    have hf := congrArg (Polynomial.map σ) (he z (hB hz₀))
    change sample (σ z) (g z) (MvPolynomial.map σ Q)*_=sample (σ z) (g z) (MvPolynomial.map σ P)
    rw [hmaps z (hB hz₀),hmaps z (hB hz₀)]
    simpa only [Polynomial.map_mul,←Polynomial.derivative_map,hfix z (hB hz₀)] using hf
  obtain ⟨h₁,h₂,h₃⟩ := physical_shape σ (g z) z hw hp hq (he z (hB hz₀)) he'
    hs (hqs z hz₀) (hn z (hB hz₀))
  exact ⟨hs,hz₁,h₁,h₂,h₃⟩

/-- A linear polynomial slope, or a quadratic one with only linear
cross-differences on the regular paths, feeds the same first-order tables. -/
theorem shallow_first
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) (hQ : Q≠0)
    (hPy : degreeOf 1 P≤85) (hQy : degreeOf 1 Q≤85)
    (hPz : degreeOf 3 P≤359) (hQz : degreeOf 3 Q≤359)
    (hprep : Dense.Prepared P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (Λ : Finset k) (g : k → Polynomial k) (hg : Set.InjOn g ↑Λ)
    (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (he : ∀ z∈Λ, sample z (g z) Q * (g z).derivative.derivative = sample z (g z) P)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H) ≠ 0)
    (hlinear : ∀ z∈Λ, sample z (g z) Q≠0 →
      ((physicalF σ P Q).map ((ιp).comp (run (g z) z (σ z)))).natDegree≤1) :
    ∃ Γ ⊆ Λ, Λ.card≤Γ.card+66000000000000 ∧
      ∃ v : k, ∀ z∈Γ, Solves (g z) z (σ z) (published σ P Q H v) := by
  obtain ⟨Γ,hΓ,hh,htests⟩ :=
    shallow_regular h hw hp hq hQ hPy hQy hPz hQz hprep σ hσ ha Λ g hg hfix he hn
  let φ (z : k) := (ιp).comp (run (g z) z (σ z))
  obtain ⟨v,hv⟩ := rPair_extract Γ ι φ (fun z => ιp (g z).derivative)
    (physicalF σ P Q) (physicalG σ P Q H) (by
      intro z _ b
      simp [φ,run,RatFunc.algebraMap_C]) (by
      intro z hz
      obtain ⟨hq,hn,h₁,h₂,h₃⟩ := htests z hz
      have hR := RatioAt.of_linear hn (hlinear z (hΓ hz) hq) h₁ h₂ h₃
      exact ⟨hR.offset,hR.center,hR.divide,hR.unit,hR.cap⟩)
  refine ⟨Γ,hΓ,hh,v,?_⟩
  intro z hz
  obtain ⟨hN,hV⟩ := hv z hz
  constructor
  · intro hz₀
    apply hN
    change ιp (run (g z) z (σ z) (published σ P Q H v).2)=0
    rw [hz₀,map_zero]
  · apply RatFunc.algebraMap_injective k
    rw [mul_comm,map_mul]
    exact hV.symm

end
end Aster71.Plane.QuadTaylor.Singular.Fine
end
set_option maxHeartbeats 620000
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

local notation "F₀" => RatFunc k
local notation "ι" => (RatFunc.C : k →+* F₀)
local notation "ιp" => (algebraMap (Polynomial k) F₀)
local notation "Ξ" => (RatFunc.X : F₀)


section
open MvPolynomial

private theorem down (i j : Fin 4) (P : Form k) :
    degreeOf i (pderiv j P) ≤ degreeOf i P := by
  refine degreeOf_le_iff.mpr fun m hm => ?_
  have h := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_pderiv] at h
  have hh := monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h))
  rw [Finsupp.add_apply] at hh
  exact (Nat.le_add_right ..).trans hh

private theorem up [CharP k 2130706433] (h : degreeOf 2 P ≤ 30)
    (hd : degreeOf 2 (pderiv 2 P) ≤ 2) : degreeOf 2 P ≤ 3 := by
  refine degreeOf_le_iff.mpr fun m hm => ?_
  by_contra! hn
  let n := m - Finsupp.single 2 1
  have hn' : n + Finsupp.single 2 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have eq : m 2 = n 2 + 1 := by
    simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using
      congrArg (fun f : Fin 4 →₀ ℕ => f 2) hn'.symm
  have nh : n ∈ (pderiv 2 P).support := by
    rw [MvPolynomial.mem_support_iff,coeff_pderiv,hn',←Nat.cast_add_one,←eq]
    refine mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) ?_
    rw [Ne,CharP.cast_eq_zero_iff k 2130706433]
    have := (monomial_le_degreeOf 2 hm).trans h
    intro hd'
    have := Nat.le_of_dvd (show 0<m 2 by omega) hd'
    omega
  have := (monomial_le_degreeOf 2 nh).trans hd
  omega

end

theorem Contest.vThree {θ : k →+* K} {ξ y s x : K} {σ : k →+* k} {τ : K →+* K}
    (c : Contest θ ξ y s x σ τ P Q H) :
    (curve θ ξ y 0 s P).natDegree≤3 := by
  obtain ⟨ha,hb,hsize⟩ := c.f.order
  have hp : c.p.point.N.natDegree≤3 := by
    rw [c.f.left.2.1]
    exact (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans
      (max_le (c.r.dw.trans (by decide)) (by omega))) (by omega))
  let m := coef H (curve θ ξ y 0 0)
  have hne0 : m.e ≠0 := by
    intro h
    apply c.he
    have heq : curve θ ξ y 0 s (part H 2 1)=0 := by rw [curve_part θ ξ y 0 s 0]; exact h
    rw [←add_zero c.v,←curve_eval,heq,eval_zero]
  change (m.e^2*(C c.α⁻¹*curve θ ξ y 0 s P)).natDegree ≤ 3 at hp
  rw [←mul_assoc] at hp
  have hhot : m.e^2*C c.α⁻¹ ≠0 := mul_ne_zero (pow_ne_zero 2 hne0) (C_ne_zero.mpr (inv_ne_zero c.p.nq))
  by_cases h:curve θ ξ y 0 s P=0
  · simp [h]
  rw [natDegree_mul hhot h] at hp
  omega
theorem Setup.vThree [Infinite k] [CharP k 2130706433]
    (h : Setup P Q H) (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha₀ : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (Λ : Finset k) (g : k → Polynomial k)
    (hg : Set.InjOn g ↑Λ) (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (he : ∀ z∈Λ, sample z (g z) Q * (g z).derivative.derivative = sample z (g z) P)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H) ≠ 0) :
    1800000000000000 < Λ.card → degreeOf 2 P ≤ 3 := by
  intro hl
  obtain ⟨ha,hb,hc⟩ := sensor_bounds (pderiv 2 P)
    ((down 1 2 _).trans h.py) ((down 2 2 _).trans h.pdeg) ((down 3 2 _).trans h.pz)
  have hsen : Shield (sensor (pderiv 2 P)) := ⟨ha,hc,hb⟩
  obtain ⟨Γ,_,hs,hg'⟩ := h.many hsen σ hσ ha₀ Λ g hg hfix he hn
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < Γ.card by omega)
  obtain ⟨c,hc'⟩ := hg' z hz
  refine up h.pdeg (sensor_grade hc' ?_)
  rw [curve_diff]
  exact (natDegree_derivative_le _).trans (Nat.sub_le_iff_le_add.mpr c.vThree)

end Fine

end Aster71.Plane.QuadTaylor.Singular
end
end
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open Polynomial
variable {K : Type} [Field K] [CharP K 2130706433]
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
private theorem signed_stable (τ : K →+* K) {δ a x : K} (hδ : δ≠0)
    (h : τ a=δ*a) (hx : x=a ∨ x= -a) : δ⁻¹*τ x=x := by
  rcases hx with rfl|rfl
  · rw [h,←mul_assoc,inv_mul_cancel₀ hδ,one_mul]
  · rw [map_neg,h,mul_neg,←mul_assoc,inv_mul_cancel₀ hδ,one_mul]

private theorem linear_root_stable (τ : K →+* K) {δ γ : K} {E : K[X]} (hδ : δ≠0)
    (hE : E.natDegree=1) (hγ : E.eval γ=0) (hs : E.map τ=C δ*E) : τ γ=γ := by
  have he := congrArg (eval (τ γ)) hs
  rw [eval_map,eval₂_hom,hγ,map_zero,eval_mul,eval_C] at he
  have hγ' := (mul_eq_zero.mp he.symm).resolve_left hδ
  have hn : E.coeff 1≠0 := by
    rw [←hE,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hE)
  have h₀ := eq_X_add_C_of_natDegree_le_one hE.le
  conv at hγ => lhs; rw [h₀]
  conv at hγ' => lhs; rw [h₀]
  simp only [eval_add,eval_mul,eval_C,eval_X] at hγ hγ'
  apply mul_left_cancel₀ hn
  linear_combination hγ'-hγ

theorem cubic_compare (τ : K →+* K) {δ x : K} {E T A C₂ d a b c R N «Y» «Z» : K[X]}
    (hδ : δ≠0) (hE : E.natDegree≤1) (hT : T.natDegree≤1) (hA : A.natDegree≤2)
    (hC₂ : C₂.natDegree≤3) (hb : b.natDegree≤6) (hc : c.natDegree≤8) (hN : N.natDegree≤2)
    (hdn : d≠0) (hd : d=(-4)*E*T) (ha : a=A^2-4*E*C₂)
    (hEs : E.map τ=C δ*E) (hAs : A.map τ=C δ*A)
    (hds : d.map τ=C δ^2*d) (has : a.map τ=C δ^2*a) (hbs : b.map τ=C δ^2*b)
    (hcs : c.map τ=C δ^2*c)
    (hr : d*R^3+a*R^2+b*R+c=0) (hr' : 3*d*R^2+2*a*R+b=0)
    (hY : «Y»=(N-R)*«Z») (hZ : «Z»^2=d*N+a+2*d*R) :
    let F := N-N.map τ
    let G := «Y»+C δ⁻¹*«Y».map τ
    F≠0 → F.eval x=0 → G.eval x≠0 → G.natDegree≤6 → RatioAt F G x := by
  let F := N-N.map τ
  let G := «Y»+C δ⁻¹*«Y».map τ
  change F≠0 → F.eval x=0 → G.eval x≠0 → G.natDegree≤6 → RatioAt F G x
  intro hf hfx hg hgcap
  let Z' := C δ⁻¹*«Z».map τ
  have hd₂ : d.natDegree≤2 := by
    rw [hd]
    have h₀ : ((-4:K[X])*E).natDegree≤E.natDegree := (natDegree_mul_le ..).trans (by simp)
    exact (natDegree_mul_le ..).trans (by omega)
  have ha₄ : a.natDegree≤4 := by
    rw [ha]
    have h₀ : ((4:K[X])*E).natDegree≤E.natDegree := (natDegree_mul_le ..).trans (by simp)
    exact (natDegree_sub_le ..).trans (max_le (by rw [natDegree_pow];omega)
      ((natDegree_mul_le ..).trans (by omega)))
  have hR := cubic_double_stable τ hδ hdn hds has hbs hcs hr hr'
  have hdR := cubic_second_root_width hd₂ ha₄ hb hc hr hr'
  have hZ₂ : «Z».natDegree≤2 :=
    cubic_root_factor_width (Q:=1) hd₂ ha₄ hdR hN (by simp) (by simpa only [one_pow,mul_one,add_assoc] using hZ)
  have hZ'₂ : Z'.natDegree≤2 := (natDegree_C_mul_le ..).trans (natDegree_map_le.trans hZ₂)
  have hδP : C δ≠0 := C_ne_zero.mpr hδ
  have hZs : C δ*Z'=«Z».map τ := by
    dsimp only [Z']
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ hδ,map_one,one_mul]
  have hZeq : Z'^2=d*N.map τ+a+2*d*R := by
    have hh := congrArg (mapRingHom τ) hZ
    simp only [coe_mapRingHom,map_mul,map_add,map_pow,map_ofNat,hds,has,hR] at hh
    apply mul_left_cancel₀ (pow_ne_zero 2 hδP)
    rw [←mul_pow,hZs]
    linear_combination hh
  have hYeq : C δ⁻¹*«Y».map τ=(N.map τ-R)*Z' := by
    dsimp only [Z']
    rw [hY,Polynomial.map_mul,Polynomial.map_sub,hR]
    ring
  have hfactors : d*F=(«Z»-Z')*(«Z»+Z') := by
    change d*(N-N.map τ)=_
    linear_combination -hZ+hZeq
  have htotal : G=(N-R)*(«Z»+Z')-F*Z' := by
    change «Y»+C δ⁻¹*«Y».map τ=_
    rw [hYeq,hY]
    dsimp only [F]
    ring
  by_cases hEc : E.natDegree=0
  · have hd₁ : d.natDegree≤1 := by
      rw [hd]
      have h₀ : ((-4:K[X])*E).natDegree≤0 := (natDegree_mul_le ..).trans (by simp [hEc])
      exact (natDegree_mul_le ..).trans (by omega)
    have hdr₃ := cubic_second_root_width_low hd₁ ha₄ hb hc hr hr'
    have ha₃ : (a-A^2).natDegree≤3 := by
      rw [show a-A^2= -(4*E*C₂) by rw [ha];ring,natDegree_neg]
      have h₀ : ((4:K[X])*E).natDegree≤0 := (natDegree_mul_le ..).trans (by simp [hEc])
      exact (natDegree_mul_le ..).trans (by omega)
    have hone : (1:K[X]).coeff 0=1 := by simp
    have hs : «Z».coeff 2=A.coeff 2 ∨ «Z».coeff 2= -A.coeff 2 := by
      simpa only [hone,mul_one] using
        cubic_sign_top (Q:=1) hd₁ hdr₃ hN (by simp) hZ₂ hA ha₃
          (by simpa only [one_pow,mul_one,add_assoc,mul_assoc] using hZ)
    have hAc : τ (A.coeff 2)=δ*A.coeff 2 := by
      have he := congrArg (fun U : K[X] => U.coeff 2) hAs
      simpa only [coeff_map,coeff_C_mul] using he
    have hm : Z'.coeff 2=«Z».coeff 2 := by
      dsimp only [Z']
      rw [coeff_C_mul,coeff_map]
      exact signed_stable τ hδ hAc hs
    have hdeg : («Z»-Z').natDegree≤1 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      by_cases h : i=2
      · rw [h,coeff_sub,hm,sub_self]
      · have hl : 2 < i := by omega
        simp only [coeff_sub,coeff_eq_zero_of_natDegree_lt (hZ₂.trans_lt hl),
          coeff_eq_zero_of_natDegree_lt (hZ'₂.trans_lt hl),sub_self]
    exact RatioAt.of_cubic_factor hf hfx hg hgcap hdn hfactors htotal (one_dvd _) (one_dvd _)
      (by simpa only [natDegree_one,zero_add] using hdeg)
  · have hE₁ : E.natDegree=1 := by omega
    obtain ⟨γ,hγ⟩ := exists_root_of_natDegree_eq_one hE₁
    have he : E.eval γ=0 := hγ
    have hdγ : d.eval γ=0 := by rw [hd,eval_mul,eval_mul,he,mul_zero,zero_mul]
    have haγ : a.eval γ=(A.eval γ)^2 := by rw [ha,eval_sub,eval_pow,eval_mul,eval_mul,he,mul_zero,zero_mul,sub_zero]
    have hs : «Z».eval γ=A.eval γ ∨ «Z».eval γ= -A.eval γ := by
      simpa only [eval_one,mul_one] using cubic_sign_at (Q:=1) hdγ haγ
        (by simpa only [one_pow,mul_one,add_assoc] using hZ)
    have hτγ := linear_root_stable τ hδ hE₁ he hEs
    have hAγ : τ (A.eval γ)=δ*A.eval γ := by
      have hh := congrArg (eval (τ γ)) hAs
      rw [eval_map,eval₂_hom,eval_mul,eval_C,hτγ] at hh
      exact hh
    have hz : Z'.eval γ=«Z».eval γ := by
      dsimp only [Z']
      rw [eval_mul,eval_C,eval_map,←hτγ,eval₂_hom,hτγ]
      exact signed_stable τ hδ hAγ hs
    have hdiv : («X»-C γ)∣(«Z»-Z') := dvd_iff_isRoot.mpr (show («Z»-Z').eval γ=0 by rw [eval_sub,hz,sub_self])
    exact RatioAt.of_cubic_factor hf hfx hg hgcap hdn hfactors htotal (dvd_iff_isRoot.mpr hdγ) hdiv
      (by rw [natDegree_X_sub_C]; exact (natDegree_sub_le ..).trans (max_le hZ₂ hZ'₂))

end
section
open Polynomial FormalFlow Vertical
open MvPolynomial (degreeOf eval₂Hom weightedTotalDegree)
variable {k K : Type} [Field k] [Field K] [CharP K 2130706433]
  {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
theorem cubic_chart_ratio (ι : k →+* K) (ξ y v s x : K) (u w : k)
    (h : FormalFlow P Q H) (hwt : weightedTotalDegree Fin.val H≤7)
    (hzero : part H 2 1=0) (hqd : degreeOf 2 Q=0) (hQ : Q≠0)
    (hpd : degreeOf 2 P≤2) (hpz : degreeOf 3 P≤359) (hqz : degreeOf 3 Q≤359)
    (hvar : eval₂Hom ι ![ξ,y,v,s]
      (Label.fixed u P*Label.fixed w Q-Label.fixed w P*Label.fixed u Q)≠0)
    (hE : curve ι ξ y 0 s (part H 0 2)≠0) (hT : curve ι ξ y 0 s (part H 3 0)≠0)
    (hq : curve ι ξ y 0 s Q≠0) (hj : curve ι ξ y 0 s (echo H P Q)≠0)
    (σ : k →+* k) (τ : K →+* K) (δ : k) (hδ₀ : δ≠0)
    (hτ : ∀ a, τ (ι a)=ι (σ a)) (hξ : τ ξ=ξ) (hy : τ y=y)
    (hδ : ∀ i j, MvPolynomial.map σ (part H i j)=MvPolynomial.C δ*part H i j) :
    let cv := curve ι ξ y 0 s
    let cv' := curve ι ξ y 0 (τ s)
    let P' := MvPolynomial.map σ P
    let Q' := MvPolynomial.map σ Q
    let F := cv P*cv' Q'-cv' P'*cv Q
    let G := cv (echo H P Q)*(cv' Q')^2+cv' (echo H P' Q')*(cv Q)^2
    F≠0 → F.eval x=0 → G.eval x≠0 → RatioAt F G x := by
  let cv := curve ι ξ y 0 s
  let cv' := curve ι ξ y 0 (τ s)
  let P' := MvPolynomial.map σ P
  let Q' := MvPolynomial.map σ Q
  let F := cv P*cv' Q'-cv' P'*cv Q
  let G := cv (echo H P Q)*(cv' Q')^2+cv' (echo H P' Q')*(cv Q)^2
  let L := doubleCurve ι ξ y
  let q := (cv Q).coeff 0
  let η := ι δ
  change F≠0 → F.eval x=0 → G.eval x≠0 → RatioAt F G x
  intro hf hx hg
  have hη : η≠0 := (map_ne_zero_iff ι ι.injective).mpr hδ₀
  have hQ₀ : cv Q=C q := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ((curve_width ..).trans hqd.le))
  have hq₀ : q≠0 := fun e => hq (hQ₀.trans (by rw [e,map_zero]))
  have hQ' : cv' Q'=C (τ q) := by
    rw [←curve_conjugate ι ξ y s σ τ hτ hξ hy,hQ₀,map_C]
  have hQlabel : onLabel s (L Q)=C q :=
    (doubleCurve_label ι ξ y s Q).trans hQ₀
  obtain ⟨R,W,hr,hr',hY,hZ⟩ :=
    cubic_chart_factor ι ξ y v s u w h hwt hzero hqd hQ hpz hqz hvar hE hT hq hj
  let N := layerQuotient s q (L P)
  let «Z» := layerQuotient s q W
  let «Y» := C (q^2)⁻¹*cv (echo H P Q)
  let d := cv (discLead H)
  let a := cv (discQuad H)
  let b := cv (discLin H)
  let c := cv (discConst H)
  let E := cv (part H 0 2)
  let T := cv (part H 3 0)
  let A := cv (part H 1 1)
  let B := cv (part H 2 0)
  obtain ⟨hYZ,hZZ⟩ := cubic_factor_specialize hq₀ hQlabel hY hZ
  change C (q^2)⁻¹ * onLabel s (L (echo H P Q))=(N-R)*«Z» at hYZ
  rw [show onLabel s (L (echo H P Q))=cv (echo H P Q) from doubleCurve_label ι ξ y s _] at hYZ
  have hYN : C q^2*«Y»=cv (echo H P Q) := by
    dsimp only [«Y»]
    rw [←map_pow,←mul_assoc,←map_mul,mul_inv_cancel₀ (pow_ne_zero _ hq₀),map_one,one_mul]
  have hPN : C q*N=cv P := (layerQuotient_num (s:=s) hq₀ (L P)).trans (doubleCurve_label ι ξ y s P)
  have hp' : C (τ q)*N.map τ=cv' P' := by
    rw [←map_C,←Polynomial.map_mul,hPN,curve_conjugate ι ξ y s σ τ hτ hξ hy]
  have hY' : C (τ q)^2*(C η⁻¹*«Y».map τ)=cv' (echo H P' Q') := by
    have hh := curve_conjugate ι ξ y s σ τ hτ hξ hy (echo H P Q)
    rw [echo_conjugate σ δ hδ,map_mul] at hh
    have hm : cv' (MvPolynomial.C δ)=C η := by simp [cv',curve,η]
    rw [hm,←hYN,Polynomial.map_mul,Polynomial.map_pow,map_C] at hh
    calc
      C (τ q)^2*(C η⁻¹*«Y».map τ) = C η⁻¹*(C (τ q)^2*«Y».map τ) := by ring
      _ = cv' (echo H P' Q') := by
        rw [hh,←mul_assoc,←map_mul,inv_mul_cancel₀ hη,map_one,one_mul]
  let α := q*τ q
  have hα : α≠0 := mul_ne_zero hq₀ ((map_ne_zero_iff τ τ.injective).mpr hq₀)
  have hF : F=C α*(N-N.map τ) := by
    dsimp only [F]
    rw [hQ₀,hQ',←hPN,←hp']
    simp only [α,map_mul]
    ring
  have hG : G=C α^2*(«Y»+C η⁻¹*«Y».map τ) := by
    dsimp only [G]
    rw [hQ₀,hQ',←hYN,←hY']
    simp only [α,map_mul]
    ring
  have hf' : N-N.map τ≠0 := fun e => hf (by rw [hF,e,mul_zero])
  have hx' : (N-N.map τ).eval x=0 := by
    rw [hF,eval_mul,eval_C] at hx
    exact (mul_eq_zero.mp hx).resolve_left hα
  have hg' : («Y»+C η⁻¹*«Y».map τ).eval x≠0 := fun e => hg (by rw [hG,eval_mul,e,mul_zero])
  have hN₂ := (layerQuotient_width s q (L P)).trans ((doubleCurve_width ..).trans hpd)
  have hY₅ : «Y».natDegree≤5 := (natDegree_C_mul_le ..).trans ((curve_width ..).trans (echo_width hwt hpd hqd))
  have hG₆ : («Y»+C η⁻¹*«Y».map τ).natDegree≤6 := (natDegree_add_le ..).trans
    (max_le (hY₅.trans Dp) ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans (hY₅.trans Dp))))
  have hwidth (i j n : ℕ) (h : 7≤n+2*i+3*j) : (cv (part H i j)).natDegree≤n :=
    (curve_width ..).trans (term_width hwt h)
  have hE₁ := hwidth 0 2 1 Dp
  have hT₁ := hwidth 3 0 1 Dp
  have hA₂ := hwidth 1 1 2 Dp
  have hB₃ := hwidth 2 0 3 Dp
  have hb₆ : b.natDegree≤6 := by
    simp only [b,discLin,map_sub,map_mul,map_ofNat]
    have h₀ : ((2:K[X])*cv (part H 1 1)).natDegree≤2 := (natDegree_mul_le ..).trans (by simpa using hA₂)
    have h₁ : ((4:K[X])*cv (part H 0 2)).natDegree≤1 := (natDegree_mul_le ..).trans (by simpa using hE₁)
    have h₂ := hwidth 0 1 4 Dp
    have h₃ := hwidth 1 0 5 Dp
    exact (natDegree_sub_le ..).trans (max_le ((natDegree_mul_le ..).trans (by omega))
      ((natDegree_mul_le ..).trans (by omega)))
  have hc₈ : c.natDegree≤8 := by
    simp only [c,discConst,map_sub,map_mul,map_pow,map_ofNat]
    have h₁ : ((4:K[X])*cv (part H 0 2)).natDegree≤1 := (natDegree_mul_le ..).trans (by simpa using hE₁)
    have h₂ := hwidth 0 1 4 Dp
    have h₃ := hwidth 0 0 7 Dp
    exact (natDegree_sub_le ..).trans (max_le (by rw [natDegree_pow];omega)
      ((natDegree_mul_le ..).trans (by omega)))
  have hd : d=(-4)*E*T := by simp only [d,E,T,discLead,map_mul,map_neg,map_ofNat]
  have ha : a=A^2-4*E*B := by simp only [a,A,E,B,discQuad,map_sub,map_mul,map_pow,map_ofNat]
  have hdₙ : d≠0 := by
    have h4 : (-4:K[X])≠0 := by
      rw [neg_ne_zero,show (4:K[X])=C (4:K) from (map_natCast C 4).symm]
      exact C_ne_zero.mpr (by simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 4).mp Dp))
    rw [hd]
    exact mul_ne_zero (mul_ne_zero h4 hE) hT
  obtain ⟨hds,has,hbs,hcs⟩ :=
    curve_disc_conjugate ι ξ y s σ τ δ hτ hξ hy hδ
  have hEs := curve_piece_conjugate ι ξ y s σ τ δ hτ hξ hy hδ 0 2
  have hAs := curve_piece_conjugate ι ξ y s σ τ δ hτ hξ hy hδ 1 1
  have hR := cubic_compare τ hη hE₁ hT₁ hA₂ hB₃ hb₆ hc₈ hN₂ hdₙ hd ha hEs hAs
    hds has hbs hcs hr hr' hYZ hZZ hf' hx' hg' hG₆
  exact hR.rescale hα one_ne_zero (pow_ne_zero 2 hα) one_ne_zero
    (by rw [map_one,one_mul,hF]) (by rw [map_pow,map_one,one_mul,hG])

end
end Aster71.Plane.QuadTaylor.Singular.Fine
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option Elab.async false
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open Polynomial Vertical FormalFlow Aster71.Plane.Quad
open MvPolynomial (degreeOf eval₂Hom weightedTotalDegree)
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
  {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem cubic_one_cut (h : FormalFlow P Q H) (hwt : weightedTotalDegree Fin.val H≤7)
    (hzero : part H 2 1=0) (hE : part H 0 2≠0) (hT : part H 3 0≠0)
    (hQ : Q≠0) (hqd : degreeOf 2 Q=0) (hpd : degreeOf 2 P≤2)
    (hpz : degreeOf 3 P≤359) (hqz : degreeOf 3 Q≤359) (hprep : Aster71.Plane.Quad.Dense.Prepared P Q)
    (σ : k →+* k) (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H)) :
    OneCut σ (physicalF σ P Q) (physicalG σ P Q H) := by
  intro K _ _ _ m hi τ hτ hξ hy ht x hF hFx hG
  let ι := m.comp c₀
  let ξ := m (y₀ 0)
  let y := m (y₀ 1)
  let s := m (y₀ 2)
  let v := m (y₀ 3)
  let cv := curve ι ξ y 0 s
  let cv' := curve ι ξ y 0 (τ s)
  obtain ⟨a,b,hv⟩ := Label.variation hprep
  obtain ⟨δ,hδ₀,hδ⟩ := associated_parts σ ha
  have hv' : eval₂Hom ι ![ξ,y,v,s] (Label.fixed a P*Label.fixed b Q-Label.fixed b P*Label.fixed a Q)≠0 :=
    independent m hi hv
  have hcv (A : Form k) (hA : A≠0) : cv A≠0 := by
    intro he
    apply independent m hi hA
    have hc : (cv A).eval v=0 := by rw [he,eval_zero]
    change (curve ι ξ y 0 s A).eval v=0 at hc
    simpa only [curve_eval,add_zero] using hc
  have hj : echo H P Q≠0 := by
    intro hJ
    have hmap := echo_conjugate (H:=H) (P:=P) (Q:=Q) σ δ hδ
    rw [hJ,map_zero,eq_comm,mul_eq_zero] at hmap
    have hδ' : MvPolynomial.C (σ:=Fin 4) δ≠0 := MvPolynomial.C_ne_zero.mpr hδ₀
    have hJ' := hmap.resolve_left hδ'
    apply hG
    simp only [physicalG,twin,hJ,hJ',map_zero,map_mul,zero_mul,zero_add,Polynomial.map_zero,eval_zero]
  have hpF : (physicalF σ P Q).map m =
      cv P * cv' (MvPolynomial.map σ Q)-cv' (MvPolynomial.map σ P)*cv Q := by
    simp only [cv,cv',physicalF,offset,Polynomial.map_sub,Polynomial.map_mul,generic_curve,ι,ξ,y,s,ht]
  have hpG : (physicalG σ P Q H).map m =
      cv (echo H P Q)*(cv' (MvPolynomial.map σ Q))^2+
        cv' (echo H (MvPolynomial.map σ P) (MvPolynomial.map σ Q))*(cv Q)^2 := by
    simp only [cv,cv',physicalG,twin,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      generic_curve,ι,ξ,y,s,ht]
  rw [hpF] at hF hFx
  rw [hpG] at hG
  rw [hpF,hpG]
  exact (cubic_chart_ratio ι ξ y v s x a b h hwt hzero hqd hQ hpd hpz hqz hv'
    (hcv _ hE) (hcv _ hT) (hcv _ hQ) (hcv _ hj) σ τ δ hδ₀ hτ hξ hy hδ hF hFx hG).divide


end
section
open Polynomial FormalFlow Vertical
open MvPolynomial (degreeOf pderiv weightedTotalDegree)
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
  {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 1650000
set_option maxRecDepth 15000
theorem shallow_carrier (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) (hQ : Q≠0)
    (hPy : degreeOf 1 P≤85) (hQy : degreeOf 1 Q≤85)
    (hPz : degreeOf 3 P≤359) (hQz : degreeOf 3 Q≤359) (hprep : Aster71.Plane.Quad.Dense.Prepared P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (Λ : Finset k) (g : k → Polynomial k) (hl : 66000000000000<Λ.card)
    (hg : Set.InjOn g ↑Λ) (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (he : ∀ z∈Λ, sample z (g z) Q * (g z).derivative.derivative = sample z (g z) P)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H) ≠ 0)
    (hcut : OneCut σ (physicalF σ P Q) (physicalG σ P Q H)) :
    ∃ Γ ⊆ Λ, Λ.card ≤ Γ.card+66000000000000 ∧
      ∃ L, Carrier (physicalF σ P Q) (physicalG σ P Q H) L ∧
        ∀ z∈Γ, Solves (g z) z (σ z) (pair L) := by
  obtain ⟨Γ,hΓ,hc,hpts⟩ :=
    shallow_regular h hw hp hq hQ hPy hQy hPz hQz hprep σ hσ ha Λ g hg hfix he hn
  obtain ⟨w,hw'⟩ := Finset.card_pos.mp (show 0<Γ.card by omega)
  obtain ⟨_,hwF,hwC,hwG,_⟩ := hpts w hw'
  obtain ⟨L,hL⟩ := hcut.light hwF hwC hwG
  refine ⟨Γ,hΓ,hc,L,hL,?_⟩
  intro z hz
  obtain ⟨_,hzF,hzC,hzG,_⟩ := hpts z hz
  let ι := algebraMap (Polynomial k) (RatFunc k)
  let φ := ι.comp (run (g z) z (σ z))
  obtain ⟨hN,hV⟩ := hL.screen φ (ι (g z).derivative) hzF hzC hzG
  constructor
  · intro hzero
    apply hN
    rw [RingHom.comp_apply,hzero,map_zero]
  · apply RatFunc.algebraMap_injective k
    rw [map_mul]
    exact hV

/-- On regular labels with vanishing squared-slope mixed term and a
nonzero cubic coefficient, one fixed linear relation suffices. -/
theorem cubic_carrier (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hH : degreeOf 3 H=2) (hzero : part H 2 1=0) (hT : part H 3 0≠0)
    (hp : degreeOf 2 P<2130706433) (hq : degreeOf 2 Q=0) (hQ : Q≠0)
    (hPy : degreeOf 1 P≤85) (hQy : degreeOf 1 Q≤85)
    (hPz : degreeOf 3 P≤359) (hQz : degreeOf 3 Q≤359) (hprep : Aster71.Plane.Quad.Dense.Prepared P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (Λ : Finset k) (g : k → Polynomial k) (hl : 66000000000000<Λ.card)
    (hg : Set.InjOn g ↑Λ) (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (he : ∀ z∈Λ, sample z (g z) Q * (g z).derivative.derivative = sample z (g z) P)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H) ≠ 0) :
    ∃ Γ ⊆ Λ, Λ.card ≤ Γ.card+66000000000000 ∧
      ∃ L, Carrier (physicalF σ P Q) (physicalG σ P Q H) L ∧
        ∀ z∈Γ, Solves (g z) z (σ z) (pair L) := by
  by_cases hP₂ : degreeOf 2 P≤2
  · exact shallow_carrier h hw hP₂ hq hQ hPy hQy hPz hQz hprep σ hσ ha Λ g hl hg hfix he hn
      (cubic_one_cut h hw hzero (part_ne hw hH) hT hQ hq hP₂ hPz hQz hprep σ ha)
  have hlow := FormalFlow.cubic_elimination h hw hH hzero (by omega) hp hq hQ
    hPy hQy hPz hQz hprep σ hσ ha Λ g hg hfix he hn
  exact (hl.not_ge hlow).elim

end
end
section
set_option linter.all false
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf)
variable {k : Type} [Field k] [Infinite k] {P Q : Form k} {G L : (Form k)[X]}
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
/-- The carrier width estimate only needs the widths of the input slopes. -/
theorem raw_across (σ : k →+* k) (py : degreeOf 1 P≤85) (qy : degreeOf 1 Q≤85)
    (pz : degreeOf 3 P≤359) (qz : degreeOf 3 Q≤359) (i : Fin 4) (hi : i≠0) :
    Across i (physicalF σ P Q) (if i=1 then 170 else 359) := by
  have hA := Across.packaged 2 i hi py pz
  have hB := Across.packaged 2 i hi qy qz
  have hD := Across.packaged 3 i hi (F:=MvPolynomial.map σ P) (a:=85) (b:=359)
    (by rw [mapped_width];exact py) (by rw [mapped_width];exact pz)
  have hT := Across.packaged 3 i hi (F:=MvPolynomial.map σ Q) (a:=85) (b:=359)
    (by rw [mapped_width];exact qy) (by rw [mapped_width];exact qz)
  unfold physicalF offset
  apply Across.sub
  · have hh := hA.mul hT
    fin_cases i <;> first | contradiction | simpa using hh
  · have hh := hD.mul hB
    fin_cases i <;> first | contradiction | simpa using hh

theorem raw_dimensions (σ : k →+* k) (py : degreeOf 1 P≤85) (qy : degreeOf 1 Q≤85)
    (pz : degreeOf 3 P≤359) (qz : degreeOf 3 Q≤359)
    (c : Carrier (physicalF σ P Q) G L) (hne : physicalF σ P Q ≠ 0) :
    First.Sized 170 359 359 (pair L).1 ∧ First.Sized 170 359 359 (pair L).2 := by
  obtain ⟨a,b⟩ := c.bound (raw_across σ py qy pz qz 1 Dp) hne
  obtain ⟨d,e⟩ := c.bound (raw_across σ py qy pz qz 2 Dp) hne
  obtain ⟨f,g⟩ := c.bound (raw_across σ py qy pz qz 3 Dp) hne
  exact ⟨⟨a,d,f⟩,⟨b,e,g⟩⟩

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cubic.Fuss
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Finset
section
variable {k K R ι κ : Type} [Field k] [Field K] [CommRing R] [Algebra k R]
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
def slope (f : Polynomial R) : Polynomial R := f + «X» * f.derivative

def term (a b c : ℕ) (f : Polynomial R) : Polynomial R :=
  «X»^(a+b-1) * (f^b * (slope f)^c)

def Law (γ : Finset κ) (a b c : κ → ℕ) (Q : κ → R) (f : Polynomial R) : Prop :=
  ∀ n : ℕ, 1≤n → n<132399 →
    (n:R)*f.coeff n = ∑ i∈γ, Q i * (term (a i) (b i) (c i) f).coeff n

structure Valid (γ : Finset κ) (a b c : κ → ℕ) (m : ℕ) (i₀ : κ) : Prop where
  bounds : 2 ≤ m ∧ m ≤ 170
  indices : ∀ i∈γ, 2≤a i+b i ∧ c i≤1
  main : i₀∈γ ∧ a i₀=0 ∧ b i₀=m ∧ c i₀=1
  less : ∀ i∈γ, i≠i₀ → a i=0 → c i=1 → m<b i

structure Closed (γ : Finset κ) (a b c : κ → ℕ) (Q : κ → R) (v : R)
    (W : ℕ → ℕ → Submodule k R) : Prop where
  one : (1:R) ∈ W 0 0
  init : v ∈ W 1 1
  product : ∀ {n r l s : ℕ} {x y : R}, x∈W n r → y∈W l s → x*y∈W (n+l) (r+s)
  pay : ∀ i∈γ, ∀ (n : ℕ) (x : R), x∈W (n+b i+c i) (b i+c i) →
    Q i*x∈W (a i+b i+n) 1

def Fits (Γ : Finset ι) (φ : ι → R →ₐ[k] k) (δ : ι → Polynomial k)
    (γ : Finset κ) (a b c : κ → ℕ) (Q : κ → R) (v : R) : Prop :=
  ∀ z∈Γ, φ z v = (δ z).coeff 1 ∧
    Law γ a b c (fun i => φ z (Q i)) (δ z).divX

def Output (Γ : Finset ι) (φ : ι → R →ₐ[k] k) (δ : ι → Polynomial k)
    (W : ℕ → ℕ → Submodule k R) : Prop :=
  (∀ n≤132162, ∃ x∈W n 1, ∀ z∈Γ, φ z x = (δ z).coeff n) ∧
  ∃ (n : ℕ) (x : R), 132163≤n ∧ n<132400 ∧ x≠0 ∧ x∈W n 1 ∧ ∀ z∈Γ, φ z x=0
end
section
variable {R K α : Type} [CommRing R] [CommRing K] {n : ℕ} {f g : Polynomial R}
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
theorem coeff_slope (f : Polynomial R) (i : ℕ) :
    (slope f).coeff i = f.coeff i * ((i:R)+1) := by
  cases i with
  | zero => simp [slope]
  | succ i =>
    rw [slope,coeff_add,coeff_X_mul,coeff_derivative,Nat.cast_succ]
    ring

def Agree (n : ℕ) (f g : Polynomial R) : Prop := ∀ i<n, f.coeff i = g.coeff i

theorem Agree.times {p q : Polynomial R} (h : Agree n f g) (hi : Agree n p q) :
    Agree n (f*p) (g*q) := by
  intro i hn
  rw [coeff_mul,coeff_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hx := Finset.mem_antidiagonal.mp hj
  rw [h _ (by omega : j.1<n),hi _ (by omega : j.2<n)]

theorem Agree.power (h : Agree n f g) (a : ℕ) : Agree n (f^a) (g^a) := by
  induction a with
  | zero => simp only [pow_zero]; exact fun _ _ => rfl
  | succ i ih => rw [pow_succ,pow_succ];exact ih.times h

theorem Agree.slope (h : Agree n f g) : Agree n (Fuss.slope f) (Fuss.slope g) := by
  intro i hi
  rw [coeff_slope,coeff_slope,h _ hi]

theorem Agree.at_term (h : Agree n f g) (a b c : ℕ) (hab : 2≤a+b) (i : ℕ) (hi : i≤n) :
    (term a b c f).coeff i = (term a b c g).coeff i := by
  rw [term,term,coeff_X_pow_mul',coeff_X_pow_mul']
  split
  · exact (h.power b).times (h.slope.power c) _ (by omega)
  rfl

theorem map_term (ψ : R →+* K) (a b c : ℕ) (f : Polynomial R) :
    (term a b c f).map ψ = term a b c (f.map ψ) := by
  simp only [term,slope,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_add,derivative_map]

theorem Law.map {γ : Finset α} {a b c : α → ℕ} {Q : α → R} (h : Law γ a b c Q f)
    (ψ : R →+* K) : Law γ a b c (ψ ∘ Q) (f.map ψ) := by
  intro i hn hi
  have e := congrArg ψ (h i hn hi)
  simp only [map_sum,map_mul,map_natCast] at e
  rw [Polynomial.coeff_map,e]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [←map_term,Polynomial.coeff_map]
  rfl

end
end Aster71.Plane.Cubic.Fuss
end
noncomputable section
namespace Aster71.Plane.Cubic.Angle.Pivot
set_option Elab.async false
set_option linter.all false
open scoped Classical
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] {m : ℕ}
set_option maxHeartbeats 1400000
private def Covers (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (m : ℕ) (v K «X» «Y» «Z» : R) : Prop :=
  ∃ (C : Coords R) (l : Lead), C.v=v ∧ Good (.sep m) l ∧ Relation k (.sep m) l C ∧
    «X» ∈ whole k C ∧ «Y» ∈ whole k C ∧ «Z» ∈ whole k C ∧
    K ∈ Submodule.span k {(1:R),C.x}

private theorem whole_x (C : Coords R) : C.x ∈ whole k C :=
  Submodule.subset_span (by simp)

private theorem whole_one (C : Coords R) : (1:R) ∈ whole k C :=
  Submodule.subset_span (by simp)

/-- Use the prescribed direction as x. Its nonzero X coefficient lets us
eliminate X and leaves a nonzero xy term in the transformed equation. -/
private theorem crossed (hm : 2 ≤ m) (v K «X» «Y» «Z» : R) (a b c d s p q r : k)
    (ha : a≠0) (hp : p≠0)
    (h : a • («X»*«Y») + b • («X»*«Z») + c • («Y»*«Z») + d • («Z»^2) = «Z»)
    (hK : K = s • (1:R) + (p • «X» + q • «Y» + r • «Z»)) :
    Covers k m v K «X» «Y» «Z» := by
  let x := p • «X» + q • «Y» + r • «Z»
  let t := b • (x*«Z») - p • «Z»
  have he : (-a*q) • («Y»^2) + ((p*c-a*r-b*q) • («Y»*«Z») +
      ((p*d-b*r) • («Z»^2) + (a • (x*«Y») + t))) = 0 := by
    simp only [t,x,Algebra.smul_def,map_neg,map_mul,map_sub] at h ⊢
    linear_combination (algebraMap k R p) * h
  obtain ⟨C,l,hv,hg,hr,hx,hy,hz⟩ := lead hm v x «Y» «Z» t _ _ _ _ he (Or.inr ha)
    (fun P _ _ hz _ hxz => P.sub_mem (P.smul_mem b hxz) (P.smul_mem p hz))
  refine ⟨C,l,hv,hg,hr,?_,hy,hz,?_⟩
  · apply ((whole k C).smul_mem_iff hp).mp
    have hx' := whole_x (k:=k) C
    rw [hx] at hx'
    have he' : p • «X» = x - r • «Z» - q • «Y» := by simp [x]
    rw [he']
    exact (whole k C).sub_mem ((whole k C).sub_mem hx' ((whole k C).smul_mem _ hz))
      ((whole k C).smul_mem _ hy)
  rw [hx,hK]
  exact Submodule.mem_span_pair.mpr ⟨s,1,by rw [one_smul]⟩

private theorem cover (hm : 2 ≤ m) (v K «X» «Y» «Z» : R) (a b c d : k)
    (ha : a≠0) (h : a • («X»*«Y») + b • («X»*«Z») + c • («Y»*«Z») + d • («Z»^2) = «Z»)
    (hK : K ∈ Submodule.span k {(1:R),«X»,«Y»,«Z»}) :
    Covers k m v K «X» «Y» «Z» := by
  obtain ⟨s,T,hT,hk⟩ := Submodule.mem_span_insert.mp hK
  obtain ⟨p,q,r,ht⟩ := Submodule.mem_span_triple.mp hT
  rw [←ht] at hk
  by_cases hp : p=0
  · by_cases hq : q=0
    · simp only [hp,hq,zero_smul,zero_add] at hk
      let tail := c • («Z»*«Y») + d • («Z»^2) - «Z»
      have he : (0:k) • («X»^2) + (a • («X»*«Y») +
          ((0:k) • («Y»^2) + (b • («Z»*«X») + tail))) = 0 := by
        simp only [zero_smul,zero_add,tail,mul_comm «Z» «X»,mul_comm «Z» «Y»]
        linear_combination h
      obtain ⟨C,l,hv,hg,hr,hx,hy,hz⟩ := lead hm v «Z» «X» «Y» tail _ _ _ _ he (Or.inl ha)
        (fun P hu _ _ huu huw => P.sub_mem
          (P.add_mem (P.smul_mem c huw) (P.smul_mem d huu)) hu)
      refine ⟨C,l,hv,hg,hr,hy,hz,hx ▸ whole_x C,?_⟩
      rw [hx]
      exact Submodule.mem_span_pair.mpr ⟨s,r,hk.symm⟩
    obtain ⟨C,l,hv,hg,hr,hy,hx,hz,hw⟩ := crossed hm v K «Y» «X» «Z» a c b d s q p r ha hq
      (by rw [mul_comm «Y» «X»];linear_combination h) (by rw [add_comm (q • «Y») (p • «X»)];exact hk)
    exact ⟨C,l,hv,hg,hr,hx,hy,hz,hw⟩
  exact crossed hm v K «X» «Y» «Z» a b c d s p q r ha hp h hk

private theorem hull {A «X» «Y» «Z» : R} {P : Submodule k R} (ha : A ∈ P) (hx : «X» ∈ P)
    (hy : «Y» ∈ P) (hz : «Z» ∈ P) : Submodule.span k {A,«X»,«Y»,«Z»} ≤ P := by
  apply Submodule.span_le.mpr
  rintro t (rfl|rfl|rfl|h)
  · exact ha
  · exact hx
  · exact hy
  rw [Set.mem_singleton_iff] at h
  exact h.symm ▸ hz

private theorem normalized (hm : 2 ≤ m) (v K A «X» «Y» «Z» : R) (a b c d : k)
    (ha : a≠0) (hs : A*«Z»=«X»*«Y»)
    (h : (1:R) = a • A + (b • «X» + c • «Y» + d • «Z»))
    (hK : K ∈ Submodule.span k {A,«X»,«Y»,«Z»}) :
    ∃ C : Coords R, ∃ l : Lead, C.v=v ∧ Good (.sep m) l ∧ Relation k (.sep m) l C ∧
      Submodule.span k {A,«X»,«Y»,«Z»} ≤ whole k C ∧ K ∈ Submodule.span k {(1:R),C.x} := by
  have he : a • («X»*«Y») + b • («X»*«Z») + c • («Y»*«Z») + d • («Z»^2) = «Z» := by
    have e := congrArg (· * «Z») h
    simp only [one_mul,add_mul,smul_mul_assoc,hs,←sq] at e
    linear_combination -e
  have hA (P : Submodule k R) (h₁ : (1:R)∈P) (hx : «X»∈P) (hy : «Y»∈P) (hz : «Z»∈P) : A∈P := by
    apply (P.smul_mem_iff ha).mp
    rw [eq_sub_of_add_eq h.symm]
    exact P.sub_mem h₁ (P.add_mem (P.add_mem (P.smul_mem _ hx) (P.smul_mem _ hy)) (P.smul_mem _ hz))
  let W := Submodule.span k {(1:R),«X»,«Y»,«Z»}
  have h₁ : (1:R)∈W := Submodule.subset_span (by simp)
  have hx : «X»∈W := Submodule.subset_span (by simp)
  have hy : «Y»∈W := Submodule.subset_span (by simp)
  have hz : «Z»∈W := Submodule.subset_span (by simp)
  obtain ⟨C,l,hv,hg,hr,hx',hy',hz',hk⟩ :=
    cover hm v K «X» «Y» «Z» a b c d ha he (hull (hA W h₁ hx hy hz) hx hy hz hK)
  exact ⟨C,l,hv,hg,hr,hull (hA _ (whole_one C) hx' hy' hz') hx' hy' hz',hk⟩


/-- Permuting the corners of the Segre square puts a nonzero coefficient
of the denominator at the first corner. -/
private theorem select (A «X» «Y» «Z» : R) (hs : A*«Z»=«X»*«Y»)
    (h₁ : (1:R) ∈ Submodule.span k {A,«X»,«Y»,«Z»}) :
    ∃ B P Q T : R, ∃ a b c d : k, a ≠ 0 ∧ B*T=P*Q ∧
      (1:R) = a • B + (b • P + c • Q + d • T) ∧
      ({A,«X»,«Y»,«Z»} : Set R) = {B,P,Q,T} := by
  obtain ⟨a,H,hH,ha⟩ := Submodule.mem_span_insert.mp h₁
  obtain ⟨b,c,d,hh⟩ := Submodule.mem_span_triple.mp hH
  rw [← hh] at ha
  by_cases h₀ : a ≠ 0
  · exact ⟨A,«X»,«Y»,«Z»,a,b,c,d,h₀,hs,ha,rfl⟩
  by_cases h₁ : b ≠ 0
  · refine ⟨«X»,A,«Z»,«Y»,b,a,d,c,h₁,hs.symm,?_,?_⟩
    · linear_combination ha
    ext t
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  by_cases h₂ : c ≠ 0
  · refine ⟨«Y»,A,«Z»,«X»,c,a,d,b,h₂,by rw [mul_comm «Y» «X»,hs],?_,?_⟩
    · linear_combination ha
    ext t
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  by_cases h₃ : d ≠ 0
  · refine ⟨«Z»,«X»,«Y»,A,d,b,c,a,h₃,by rw [mul_comm «Z» A,hs],?_,?_⟩
    · linear_combination ha
    ext t
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  have he : (1:R) = 0 := by
    simpa only [not_not.mp h₀,not_not.mp h₁,not_not.mp h₂,not_not.mp h₃,zero_smul,zero_add] using ha
  have hz : A = 0 := by rw [← one_mul A,he,zero_mul]
  exact ⟨A,«X»,«Y»,«Z»,1,0,0,0,one_ne_zero,hs,by simp [hz,he],rfl⟩

theorem frame (hm : 2 ≤ m) (v K A «X» «Y» «Z» : R) (hs : A*«Z»=«X»*«Y»)
    (h₁ : (1:R) ∈ Submodule.span k {A,«X»,«Y»,«Z»})
    (hK : K ∈ Submodule.span k {A,«X»,«Y»,«Z»}) :
    ∃ C : Coords R, ∃ l : Lead, C.v=v ∧ Good (.sep m) l ∧ Relation k (.sep m) l C ∧
      Submodule.span k {A,«X»,«Y»,«Z»} ≤ whole k C ∧ K ∈ Submodule.span k {(1:R),C.x} := by
  obtain ⟨B,P,Q,T,a,b,c,d,ha,he,hl,hw⟩ := select A «X» «Y» «Z» hs h₁
  rw [hw] at hK ⊢
  exact normalized hm v K B P Q T a b c d ha he hl hK

end Aster71.Plane.Cubic.Angle.Pivot
end
noncomputable section
namespace Aster71.Plane.Cubic.Angle
set_option Elab.async false
section
set_option linter.all false
open MvPolynomial
open scoped Classical
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
set_option maxHeartbeats 1000000
private theorem four_span (σ : MvPolynomial (Fin 2) k →ₗ[k] R)
    (P : MvPolynomial (Fin 2) k) (hp : ∀ i, degreeOf i P ≤ 1) :
    σ P ∈ Submodule.span k {σ 1,σ («X» 0),σ («X» 1),σ («X» 0 * «X» 1)} := by
  rw [P.as_sum,map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have h₀ := (monomial_le_degreeOf 0 hd).trans (hp 0)
  have h₁ := (monomial_le_degreeOf 1 hd).trans (hp 1)
  rw [monomial_eq,Finsupp.prod_pow,Fin.prod_univ_two,C_mul',map_smul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  rcases (show d 0=0 ∨ d 0=1 by omega) with e|e <;>
    rcases (show d 1=0 ∨ d 1=1 by omega) with f|f <;> simp [e,f]

/-- The distinguished coefficient occupies only the first direction.
The remaining two coordinates admit a reduction of the prescribed weight. -/
theorem separated (σ : MvPolynomial (Fin 2) k →ₗ[k] R)
    (hσ : ∀ p q, σ p * σ q = σ (p*q) * σ 1) (v : R)
    {L K : MvPolynomial (Fin 2) k} (hL : ∀ i, degreeOf i L ≤ 1)
    (hK : ∀ i, degreeOf i K ≤ 1) (h : σ L=1) {m : ℕ} (hm : 2 ≤ m) :
    ∃ (C : Coords R) (l : Lead), C.v=v ∧ Good (.sep m) l ∧ Relation k (.sep m) l C ∧
      (∀ p : MvPolynomial (Fin 2) k, (∀ i,degreeOf i p ≤ 1) →
        σ p ∈ Submodule.span k {(1:R),C.x,C.y,C.z}) ∧
      σ K ∈ Submodule.span k {(1:R),C.x} := by
  have hh := four_span σ L hL
  rw [h] at hh
  have he : σ 1 * σ («X» 0 * «X» 1) = σ («X» 0) * σ («X» 1) :=
    (mul_comm ..).trans (hσ («X» 0) («X» 1)).symm
  obtain ⟨C,l,hv,hg,hr,hw,hk⟩ :=
    Pivot.frame hm v (σ K) _ _ _ _ he hh (four_span σ K hK)
  exact ⟨C,l,hv,hg,hr,fun p hp => hw (four_span σ p hp),hk⟩

end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset Module MvPolynomial
open Grid (Tri Bi RingAt inv ρ incl inv_unit denom)
open scoped Classical
section
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {u : Mode} {l : Lead} {C : Coords R}
set_option maxHeartbeats 180000
set_option maxRecDepth 10000
theorem finite (hg : Good u l) (hr : Relation k u l C) (n : ℕ) :
    Module.Finite k (box k u C n 0) := by
  letI : Module.Finite k (Submodule.span k (Set.range (generated C u l n))) :=
    Module.Finite.span_of_finite k (Set.finite_range _)
  exact Module.Finite.of_injective (Submodule.inclusion (reduced hg hr n))
    (Submodule.inclusion_injective _)

theorem bound (hg : Good u l) (hr : Relation k u l C) (n : ℕ) :
    finrank k (box k u C n 0) ≤ (terms u l n).card := by
  letI : Module.Finite k (Submodule.span k (Set.range (generated C u l n))) :=
    Module.Finite.span_of_finite k (Set.finite_range _)
  refine (Submodule.finrank_mono (reduced hg hr n)).trans ?_
  simpa [Set.finrank] using (finrank_range_le_card (R:=k) (generated C u l n))

def ratio (L : Bi k) : Bi k →ₗ[k] RingAt (incl L) where
  toFun P := ρ (incl L) (incl P) * inv (incl L)
  map_add' := by intro x y; rw [map_add,map_add,add_mul]
  map_smul' := by
    intro a x
    change ρ (incl L) (incl (a • x)) * _ = a • _
    rw [Algebra.smul_def,map_mul,map_mul,Algebra.smul_def,mul_assoc]
    have ha : ρ (incl L) (incl (algebraMap k (Bi k) a)) =
        algebraMap k (RingAt (incl L)) a := by
      rw [IsScalarTower.algebraMap_apply k (Tri k) (RingAt (incl L))]
      change ρ (incl L) (rename Fin.castSucc (MvPolynomial.C a)) = _
      rw [rename_C];rfl
    rw [ha]

theorem ratio_self (L : Bi k) : ratio L L=1 := denom _
theorem ratio_mul (L P Q : Bi k) :
    ratio L P * ratio L Q = ratio L (P*Q)*ratio L 1 := by
  change (ρ (incl L) (incl P)*inv (incl L)) * (ρ (incl L) (incl Q)*inv (incl L)) =
    (ρ (incl L) (incl (P*Q))*inv (incl L)) * (ρ (incl L) (incl 1)*inv (incl L))
  rw [map_mul,map_mul,map_one,map_one];ring

def Axes {L : Bi k} (u : Mode) («Z» : Coords (RingAt (incl L))) : Prop :=
  «Z».v=ρ (incl L) («X» 2) ∧ ∀ P : Bi k, (∀i,degreeOf i P≤1) → ratio L P ∈ box k u «Z» 2 0

variable {L : Bi k} {«Z» : Coords (RingAt (incl L))}

theorem Axes.unit (h : Axes u «Z») : inv (incl L) ∈ box k u «Z» 2 0 := by
  have hi := h.2 1 (by intro i; simp)
  change ρ (incl L) (incl 1) * inv (incl L) ∈ box k u «Z» 2 0 at hi
  rw [map_one,map_one,one_mul] at hi; exact hi

theorem Axes.coord (h : Axes u «Z») (i : Fin 3) (hi : i≠2) :
    inv (incl L) * ρ (incl L) («X» i) ∈ box k u «Z» 2 0 := by
  obtain ⟨j,rfl⟩ : ∃ j:Fin 2, j.castSucc=i := by
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact (hi rfl).elim
  have hj := h.2 («X» j) (by intro r; simp [degreeOf_X]; split <;> decide)
  change ρ (incl L) (rename Fin.castSucc («X» j)) * inv (incl L) ∈ box k u «Z» 2 0 at hj
  rw [mul_comm];rwa [rename_X] at hj

theorem Axes.v (h : Axes u «Z») (hg : Good u l) :
    ρ (incl L) («X» 2) ∈ box k u «Z» 1 0 := by
  rw [←h.1]
  exact mono (k:=k) (C:=«Z») (u:=u) le_rfl (Nat.zero_le 1) (init hg)


theorem times {i j : ℕ} {x y : R}
    (hx : x∈box k u C i 0) (hy : y∈box k u C j 0) : x*y∈box k u C (i+j) 0 :=
  product (k:=k) (C:=C) (u:=u) (n:=i) (m:=j) (r:=0) (s:=0) hx hy

theorem Axes.numerator (h : Axes u «Z») (hg : Good u l) (F : Tri k) :
    ∃ n b, inv (incl L)^b * ρ (incl L) F ∈ box k u «Z» n 0 := by
  have hall (r : ℕ) : inv (incl L)^r ∈ box k u «Z» (r*2) 0 := by
    induction r with
    | zero => simpa using (one (C:=«Z») (k:=k) (u:=u))
    | succ r ih => rw [pow_succ,Nat.succ_mul]; exact times ih h.unit
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,0,?_⟩
    rw [pow_zero,one_mul]
    have H := Submodule.smul_mem (box k u «Z» 0 0) a one
    rw [Algebra.smul_def,mul_one,IsScalarTower.algebraMap_apply k (Tri k) (RingAt (incl L))] at H
    exact H
  | add P Q ih jh =>
    obtain ⟨n,b,hb⟩ := ih
    obtain ⟨m,c,hc⟩ := jh
    refine ⟨max (c*2+n) (b*2+m), b+c, ?_⟩
    rw [map_add,mul_add]
    apply Submodule.add_mem
    · rw [add_comm b c,pow_add,mul_assoc]
      exact mono (le_max_left ..) le_rfl (times (hall c) hb)
    · rw [pow_add,mul_assoc]
      exact mono (le_max_right ..) le_rfl (times (hall b) hc)
  | mul_X P i ih =>
    obtain ⟨n,b,hb⟩ := ih
    by_cases hi : i=2
    · subst i
      refine ⟨n+1,b,?_⟩
      rw [map_mul,←mul_assoc]; exact times hb (h.v hg)
    · refine ⟨n+2,b+1,?_⟩
      convert times hb (h.coord i hi) using 1
      rw [pow_succ,map_mul];ring

def grid (hg : Good u l) (hr : Relation k u l «Z») (h : Axes u «Z») :
    Filtered k (RingAt (incl L)) where
  W n := box k u «Z» n 0
  finite := finite hg hr
  mono := fun _ _ hnm => mono hnm le_rfl
  one := one
  mul := fun hx hy => times hx hy
  all := by
    intro F
    obtain ⟨r,A,e⟩ := IsLocalization.Away.surj (incl L) F
    obtain ⟨n,b,ha⟩ := h.numerator hg A
    let d := incl L
    refine ⟨n,inv d ^ b * ρ d d ^ r,((inv_unit d).pow _).mul ?_,?_⟩
    · exact (show IsUnit (ρ d d) from ⟨⟨_,_,denom d,by rw [mul_comm,denom]⟩,rfl⟩).pow _
    · rw [mul_assoc,mul_comm _ F]
      change inv d ^ b * (F * (algebraMap (Tri k) (RingAt d)) d ^ r) ∈ _
      rw [e];exact ha

theorem free {α : Type} {Λ : Finset α} {φ : α → RingAt (incl L) →ₐ[k] k}
    (hg : Good u l) (hr : Relation k u l «Z») (h : Axes u «Z») :
    Free (grid hg hr h) Λ φ := by
  apply Free.localized (incl L)
  intro z hz i
  by_cases hi : i=2
  · subst i
    refine ⟨1,isUnit_one,?_⟩
    rw [one_mul]
    refine Submodule.sub_mem (box k u «Z» 2 0) (mono (by decide : 1≤2) le_rfl (h.v hg)) ?_
    rw [←mul_one (algebraMap k _ _),←Algebra.smul_def]
    exact Submodule.smul_mem _ _ (mono (by decide : 0≤2) le_rfl one)
  · refine ⟨inv (incl L),inv_unit _,?_⟩
    rw [mul_sub]
    refine Submodule.sub_mem (box k u «Z» 2 0) (h.coord i hi) ?_
    rw [mul_comm,←Algebra.smul_def]
    exact Submodule.smul_mem _ _ h.unit

theorem growth (hg : Good u l) (hr : Relation k u l «Z») (h : Axes u «Z»)
    (hc : ∃ M:ℕ,∀ n,(terms u l n).card≤(n+M)^3) : Growth (grid hg hr h) 6 := by
  obtain ⟨M,hM⟩ := hc
  exact ⟨M,fun n => Nat.mul_le_mul_left 6 ((bound hg hr n).trans (hM n))⟩

end
section
variable {k R α κ : Type} [Field k] [CommRing R] [Algebra k R]
    {u : Mode} {l : Lead} {L : Bi k} {«Z» : Coords (RingAt (incl L))}
    {ι : Type*} {Γ : Finset α} {δ : α → Polynomial k} {I : Finset ι} {site value : ι → k}
set_option maxHeartbeats 280000
set_option maxRecDepth 10000
abbrev FieldOf (k : Type) [Field k] := FractionRing (Bi k)
abbrev inc : Bi k →+* FieldOf k := algebraMap _ _

theorem variable_map (hL : L≠0) :
    ∃ ψ : RingAt (incl L) →+* Polynomial (FieldOf k),
      ψ (ρ (incl L) («X» 2)) = Polynomial.X ∧
      ∀ A : Bi k, ψ (ratio L A) = Polynomial.C (inc A / inc L) := by
  let θ : Tri k →+* Polynomial (FieldOf k) :=
    (Polynomial.mapRingHom inc).comp Grid.back
  have hs (P : Bi k) : θ (incl P) = Polynomial.C (inc P) := by
    have hb := Grid.expand_back (Polynomial.C P)
    have he : Grid.expand (Polynomial.C P) = incl P := by
      change Polynomial.eval₂ incl («X» 2) (Polynomial.C P) = _
      rw [Polynomial.eval₂_C]
    rw [he] at hb
    rw [show θ (incl P)=Polynomial.map inc (Grid.back (incl P)) from rfl,hb,Polynomial.map_C]
  have hne : inc L ≠ 0 := fun he =>
    hL ((IsFractionRing.injective (Bi k) (FieldOf k)) (he.trans (map_zero inc).symm))
  have hu : IsUnit (θ (incl L)) := by
    rw [hs]
    exact (isUnit_iff_ne_zero.mpr hne).map Polynomial.C
  let ψ : RingAt (incl L) →+* Polynomial (FieldOf k) :=
    IsLocalization.Away.lift (incl L) hu
  have hψ (P : Tri k) : ψ (ρ (incl L) P) = θ P :=
    IsLocalization.Away.lift_eq (incl L) hu P
  refine ⟨ψ,?_,?_⟩
  · rw [hψ]
    simp [θ,Grid.back]
  · intro P
    have h := congrArg ψ (denom (incl L))
    rw [map_mul,hψ,hs,map_one] at h
    change ψ (ρ (incl L) (incl P)*inv (incl L)) = _
    rw [map_mul,hψ,hs]
    apply mul_left_cancel₀ (show Polynomial.C (inc L) ≠ (0 : Polynomial (FieldOf k)) by
      exact Polynomial.C_ne_zero.mpr hne)
    rw [mul_left_comm, h, mul_one, ←map_mul,mul_div_cancel₀ _ hne]

def Certificate (L : Bi k) (γ : Finset κ) (a b c : κ → ℕ) (A : κ → Bi k) : Prop :=
  ∃ (u : Mode) (l : Lead) («Z» : Coords (RingAt (incl L))), Good u l ∧ Relation k u l «Z» ∧
    Axes u «Z» ∧ ∀ i∈γ, ratio L (A i) ∈ charge k u «Z» (a i) (b i) (c i)

def Counted : Prop := ∀ {u : Mode} {l : Lead}, Good u l → ∃ M:ℕ,∀ n,(terms u l n).card≤(n+M)^3

def PacketRule (k R K α κ : Type) [Field k] [CommRing R] [Algebra k R] [Field K] : Prop :=
    ∀ {Γ : Finset α} {φ : α → R →ₐ[k] k} {δ : α → Polynomial k}
    {γ : Finset κ} {a b c : κ → ℕ} {Q : κ → R} {v : R}
    {W : ℕ → ℕ → Submodule k R} {m : ℕ} {i₀ : κ},
    Fuss.Valid γ a b c m i₀ → Fuss.Closed γ a b c Q v W →
    Fuss.Fits Γ φ δ γ a b c Q v → (∀ z∈Γ,(δ z).coeff 0=0) →
    (∀ z∈Γ,(δ z).natDegree≤132162) →
    ∀ ψ : R →+* Polynomial K, ψ v = Polynomial.X →
    (∀ i∈γ, ∃ q:K, ψ (Q i) = Polynomial.C q) → ψ (Q i₀) ≠ 0 →
    Fuss.Output Γ φ δ W

theorem bill (h : Grid.Chart Γ δ I site value)
    (hg : Good u l) (hr : Relation k u l «Z») (ha : Axes u «Z») (hc : Counted)
    (hd : incl L ≠ 0) (φ : α → RingAt (incl L) →ₐ[k] k)
    (hp : Fuss.Output Γ φ δ (box k u «Z»)) :
    Γ.card ≤ 6*132400*194310^2 := by
  letI : IsDomain (RingAt (incl L)) := IsLocalization.Away.isDomain _ hd
  have ht : Grid.Packet (grid hg hr ha) Γ φ δ := by
    intro n hn
    obtain ⟨P,hP,he⟩ := hp.1 n hn
    exact ⟨P,mono le_rfl (by decide : 0≤1) hP,he⟩
  obtain ⟨n,P,_,hn,hP,hm,hz⟩ := hp.2
  exact project_cut (grid hg hr ha) Γ I φ (fun i z => (δ z).eval (site i)=value i)
    h.hN h.hA h.overlap (ht.inj h.hd h.hi) (ht.tests h.hd I site value h.hs h.hz)
    (free hg hr ha) (growth hg hr ha (hc hg))
    P hP (a:=132400) (mono hn.le (by decide : 0≤1) hm) Dp hz

theorem Certificate.price {γ : Finset κ} {a b c : κ → ℕ} {A : κ → Bi k}
    {m : ℕ} {i₀ : κ} {S T : α → k}
    (cert : Certificate L γ a b c A) (h : Grid.Chart Γ δ I site value)
    (hc : Counted) (hp : PacketRule k (RingAt (incl L)) (FieldOf k) α κ)
    (hv : Fuss.Valid γ a b c m i₀) (hmain : A i₀≠0)
    (hz : ∀ z∈Γ,(δ z).coeff 0=0)
    (hL : ∀ z∈Γ, eval ![S z,T z] L ≠ 0)
    (he : ∀ z∈Γ,Fuss.Law γ a b c (fun i => eval ![S z,T z] (A i)/eval ![S z,T z] L) (δ z).divX) :
    Γ.card ≤ 6*132400*194310^2 := by
  rcases Γ.eq_empty_or_nonempty with rfl|hΓ
  · simp
  obtain ⟨u,l,«Z»,hg,hr,ha,hb⟩ := cert
  let x : α → Fin 3 → k := fun z => ![S z,T z,(δ z).coeff 1]
  have h₀ (z : α) (P : Bi k) : eval (x z) (incl P)=eval ![S z,T z] P := Grid.incl_eval _ _ _ _
  have hD : ∀ z∈Γ,eval (x z) (incl L)≠0 := by
    intro z hzz; rw [h₀];exact hL z hzz
  let φ := Grid.points (incl L) x hD hΓ
  have hd : incl L ≠ 0 := by
    intro hh
    exact hD _ hΓ.choose_spec (by rw [hh,map_zero])
  have hne : L ≠ 0 := fun e => hd (by rw [e,map_zero])
  have hw : Fuss.Closed γ a b c (fun i => ratio L (A i)) «Z».v (box k u «Z») :=
    ⟨one,init hg,fun hx hy => product hx hy,fun i hi _ _ hx => apply_charge (hb i hi) hx⟩
  have hf : Fuss.Fits Γ φ δ γ a b c (fun i => ratio L (A i)) «Z».v := by
    intro z hz'
    constructor
    · rw [ha.1]
      exact (Grid.on_point (x:=x) (h:=hD) (nz:=hΓ) hz' («X» 2)).trans (by rw [eval_X];rfl)
    · have hq (i : κ) : φ z (ratio L (A i)) = eval ![S z,T z] (A i)/eval ![S z,T z] L := by
        have hr := Grid.on_frac (h:=hD) (nz:=hΓ) hz' (incl (A i)) 1
          (eval ![S z,T z] (A i)/eval ![S z,T z] L) (by
            rw [h₀,h₀,pow_one,mul_div_cancel₀ _ (hL z hz')])
        rw [pow_one] at hr
        exact hr
      simp only [hq]
      exact he z hz'
  obtain ⟨ψ,hψ,hq⟩ := variable_map hne
  have hin : Function.Injective (inc (k:=k)) := IsFractionRing.injective _ _
  apply bill h hg hr ha hc hd φ
  apply hp hv hw hf hz h.hd ψ (by rw [ha.1,hψ])
  · exact fun i _ => ⟨_,hq _⟩
  · rw [hq]
    exact Polynomial.C_ne_zero.mpr <| div_ne_zero
      (fun e => hmain (hin (e.trans (map_zero inc).symm)))
      (fun e => hne (hin (e.trans (map_zero inc).symm)))

end
end
section
set_option linter.all false
open MvPolynomial
open scoped Classical
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
set_option maxHeartbeats 900000
theorem bi_form {p : MvPolynomial (Fin 2) k} (hp : ∀ i,degreeOf i p≤1) :
    ∃ a b c d : k,p=C a+C b*«X» 0+C c*«X» 1+C d*(«X» 0*«X» 1) := by
  rw [p.as_sum]
  apply Finset.sum_induction _
    (fun q : MvPolynomial (Fin 2) k => ∃ a b c d : k,q=C a+C b*«X» 0+C c*«X» 1+C d*(«X» 0*«X» 1))
  · rintro x y ⟨a,b,c,d,rfl⟩ ⟨u,v,w,t,rfl⟩
    refine ⟨a+u,b+v,c+w,d+t,?_⟩
    simp only [map_add]
    ring
  · exact ⟨0,0,0,0,by simp⟩
  intro m hm
  have h₀ := (monomial_le_degreeOf 0 hm).trans (hp 0)
  have h₁ := (monomial_le_degreeOf 1 hm).trans (hp 1)
  rw [monomial_eq,Finsupp.prod_pow,Fin.prod_univ_two]
  rcases (show m 0=0 ∨ m 0=1 by omega) with h|h <;>
    rcases (show m 1=0 ∨ m 1=1 by omega) with e|e
  · exact ⟨p.coeff m,0,0,0,by simp [h,e]⟩
  · exact ⟨0,0,p.coeff m,0,by simp [h,e]⟩
  · exact ⟨0,p.coeff m,0,0,by simp [h,e]⟩
  · exact ⟨0,0,0,p.coeff m,by simp [h,e]⟩

namespace Pencil
variable (σ : MvPolynomial (Fin 2) k →ₗ[k] R)
    (h : σ («X» 0-«X» 1)=1)

def Axes (x y z : R) : Prop :=
  (∀ p:MvPolynomial (Fin 2) k, (∀i,degreeOf i p≤1) →
    σ p∈Submodule.span k {(1:R),x,y,z}) ∧
  (∀ p:MvPolynomial (Fin 2) k, (∃ a b c:k,p=C a+C b*«X» 0+C c*«X» 1) →
    σ p∈Submodule.span k {(1:R),x,y})

theorem constant (a : k) : σ (C a) = a • σ 1 := by
  rw [←map_smul,smul_eq_C_mul,mul_one]

include h in
theorem axes {x y z : R}
    (hxy : ∀ W : Submodule k R,(1:R)∈W → x∈W → y∈W → σ 1∈W ∧ σ («X» 0)∈W)
    (hz : ∀ W : Submodule k R,σ 1∈W → σ («X» 0)∈W → σ («X» 1)∈W →
      z∈W → σ («X» 0*«X» 1)∈W) : Axes σ x y z := by
  have H (W : Submodule k R) (ho : (1:R)∈W) (hx : x∈W) (hy : y∈W) :
      σ 1∈W ∧ σ («X» 0)∈W ∧ σ («X» 1)∈W := by
    obtain ⟨u,v⟩ := hxy W ho hx hy
    rw [map_sub] at h
    exact ⟨u,v,(sub_sub_cancel (σ («X» 0)) (σ («X» 1))) ▸
      (show σ («X» 0) - (σ («X» 0)-σ («X» 1)) ∈ W by rw [h]; exact W.sub_mem v ho)⟩
  constructor
  · intro p hp
    let W := Submodule.span k {(1:R),x,y,z}
    obtain ⟨u,v,w⟩ := H W (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    have t := hz W u v w (Submodule.subset_span (by simp))
    obtain ⟨a,b,c,d,rfl⟩ := bi_form hp
    simp only [map_add,constant,C_mul',map_smul]
    exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ u) (W.smul_mem _ v))
      (W.smul_mem _ w)) (W.smul_mem _ t)
  · rintro p ⟨a,b,c,rfl⟩
    let W := Submodule.span k {(1:R),x,y}
    obtain ⟨u,v,w⟩ := H W (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    simp only [map_add,constant,C_mul',map_smul]
    exact W.add_mem (W.add_mem (W.smul_mem _ u) (W.smul_mem _ v)) (W.smul_mem _ w)

theorem mn {u : Mode} {x y z v : R} (hu : u=.one ∨ u=.three ∨ ∃ m,u=.two m)
    (he : y*z = x^2-x) : Relation k u .mn ⟨x,y,z,v⟩ := by
  let «Z» : Coords R := ⟨x,y,z,v⟩
  have h₁ : Smaller u .mn 2 0 0 := by
    rcases hu with rfl | rfl | ⟨m,rfl⟩ <;>
      norm_num [Smaller,Cheaper,weight,left,mid,last]
  have h₂ : Smaller u .mn 1 0 0 := by
    rcases hu with rfl | rfl | ⟨m,rfl⟩ <;>
      norm_num [Smaller,Cheaper,weight,left,mid,last]
  right
  rw [show Coords.term (⟨x,y,z,v⟩:Coords R) (left .mn) (mid .mn) (last .mn) 0 =
      «Z».term 2 0 0 0 - «Z».term 1 0 0 0 by simp [Coords.term,«Z»,left,mid,last,he]]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨_,_,_,h₁,rfl⟩)
    (Submodule.subset_span ⟨_,_,_,h₂,rfl⟩)

theorem kn {m : ℕ} {x y z v : R} (he : x*z = y^2-y) :
    Relation k (.two m) .kn ⟨x,y,z,v⟩ := by
  let «Z» : Coords R := ⟨x,y,z,v⟩
  have h₁ : Smaller (.two m) .kn 0 2 0 := by norm_num [Smaller,Cheaper,weight,left,mid,last]
  have h₂ : Smaller (.two m) .kn 0 1 0 := by norm_num [Smaller,Cheaper,weight,left,mid,last]
  right
  rw [show Coords.term (⟨x,y,z,v⟩:Coords R) (left .kn) (mid .kn) (last .kn) 0 =
      «Z».term 0 2 0 0 - «Z».term 0 1 0 0 by simp [Coords.term,«Z»,left,mid,last,he]]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨_,_,_,h₁,rfl⟩)
    (Submodule.subset_span ⟨_,_,_,h₂,rfl⟩)
end Pencil
end
end Aster71.Plane.Cubic.Angle
end
namespace Aster71.Plane.Cubic.Angle
set_option Elab.async false
open Finset
open scoped BigOperators
set_option maxHeartbeats 6000000
private abbrev Pair := Σ _ : ℕ, ℕ
private abbrev Point := Σ _ : Pair, ℕ

private def triangle (n : ℕ) : Finset Pair :=
  (range (n + 1)).sigma fun a => range (n + 1 - a)

private theorem mem_triangle {n : ℕ} {p : Pair} :
    p ∈ triangle n ↔ p.1 + p.2 ≤ n := by
  simp only [triangle, mem_sigma, mem_range]
  omega

private def column (n : ℕ) (h : Pair → ℕ) : Finset Point :=
  (triangle n).sigma fun p => range (h p)

private theorem mem_column {n : ℕ} {h : Pair → ℕ} {p : Point} :
    p ∈ column n h ↔ p.1.1 + p.1.2 ≤ n ∧ p.2 < h p.1 := by
  simp [column, mem_triangle]

private theorem card_column (n : ℕ) (h : Pair → ℕ) :
    (column n h).card = ∑ p ∈ triangle n, h p := by
  simp [column]

private theorem sum_triangle_const (n c : ℕ) :
    (∑ _p ∈ triangle n, c) = (triangle n).card * c :=
  sum_const_nat fun _ _ => rfl

private theorem card_triangle (n : ℕ) :
    2 * (triangle n).card = (n + 1) * (n + 2) := by
  have hswap : (∑ a ∈ range (n + 1), (n + 1 - a)) = ∑ a ∈ range (n + 1), (a + 1) := by
    rw [← sum_range_reflect (fun a : ℕ => a + 1) (n + 1)]
    apply sum_congr rfl
    intro a ha
    have := mem_range.mp ha
    omega
  simp only [triangle, card_sigma, card_range]
  rw [two_mul]
  calc
    _ = (∑ a ∈ range (n + 1), (a + 1)) + (∑ a ∈ range (n + 1), (n + 1 - a)) := by
      exact congrArg (· + _) hswap
    _ = (∑ a ∈ range (n + 1), (a + 1 + (n + 1 - a))) := sum_add_distrib.symm
    _ =
        ∑ _a ∈ range (n + 1), (n + 2) := by
      apply sum_congr rfl
      intro a ha
      have := mem_range.mp ha
      omega
    _ = (n + 1) * (n + 2) := by simp

private def leftTotal (n : ℕ) : ℕ := ∑ p ∈ triangle n, p.1

private theorem sum_right (n : ℕ) : (∑ p ∈ triangle n, p.2) = leftTotal n := by
  let swap (p : Pair) : Pair := ⟨p.2, p.1⟩
  unfold leftTotal
  refine sum_bij' (fun p _ => swap p) (fun p _ => swap p) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_triangle.mpr ((add_comm p.2 p.1) ▸ mem_triangle.mp hp)
  · intro p hp
    exact mem_triangle.mpr ((add_comm p.2 p.1) ▸ mem_triangle.mp hp)
  · rintro ⟨a,b⟩ hp
    rfl
  · rintro ⟨a,b⟩ hp
    rfl
  · intro p hp
    rfl

private theorem sum_remainder (n : ℕ) :
    (∑ p ∈ triangle n, (n - p.1 - p.2)) = leftTotal n := by
  let flip (p : Pair) : Pair := ⟨n - p.1 - p.2, p.2⟩
  unfold leftTotal
  refine sum_bij' (fun p _ => flip p) (fun p _ => flip p) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ hp
    have := mem_triangle.mp hp
    apply mem_triangle.mpr
    dsimp [flip] at *
    omega
  · rintro ⟨a,b⟩ hp
    have := mem_triangle.mp hp
    apply mem_triangle.mpr
    dsimp [flip] at *
    omega
  · rintro ⟨a,b⟩ hp
    have := mem_triangle.mp hp
    change (⟨n - (n - a - b) - b, b⟩ : Pair) = ⟨a,b⟩
    congr 1
    dsimp at this
    omega
  · rintro ⟨a,b⟩ hp
    have := mem_triangle.mp hp
    change (⟨n - (n - a - b) - b, b⟩ : Pair) = ⟨a,b⟩
    congr 1
    dsimp at this
    omega
  · intro p hp
    rfl

private theorem leftTotal_mul (n : ℕ) :
    3 * leftTotal n = n * (triangle n).card := by
  have h : (∑ p ∈ triangle n, (p.1 + p.2 + (n - p.1 - p.2))) =
      ∑ _p ∈ triangle n, n := by
    apply sum_congr rfl
    intro p hp
    have := mem_triangle.mp hp
    omega
  rw [sum_add_distrib, sum_add_distrib, sum_right, sum_remainder] at h
  simp only [sum_const, nsmul_eq_mul] at h
  change leftTotal n + leftTotal n + leftTotal n = (triangle n).card * n at h
  rw [Nat.mul_comm n]
  omega

private def tetrahedron (n : ℕ) : Finset (Σ _ : ℕ, Pair) :=
  (range n).sigma triangle

private theorem card_tetrahedron (n : ℕ) :
    6 * (tetrahedron n).card = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp [tetrahedron]
  | succ n ih =>
    have hc : (tetrahedron (n + 1)).card = (tetrahedron n).card + (triangle n).card := by
      simp only [tetrahedron, card_sigma, sum_range_succ]
    rw [hc, mul_add, ih]
    have h3 : 6 * (triangle n).card = 3 * ((n + 1) * (n + 2)) := by
      rw [← card_triangle n]
      ring
    rw [h3]
    ring

private def positivePart (n : ℕ) (p : Pair) : ℕ := p.1 - (n - p.1 - p.2)

private theorem positivePart_sum (n : ℕ) :
    leftTotal n ≤ 2 * (∑ p ∈ triangle n, positivePart n p) := by
  let embed (x : Σ _ : ℕ, Pair) : ℕ × Point :=
    let d := x.2.1 + x.2.2 + 1
    let t := n - 1 - x.1
    let r := t / 2
    (t % 2, ⟨⟨r + d, n - 2 * r - d⟩, x.2.1⟩)
  have hinj : (tetrahedron n).card ≤
      ((range 2) ×ˢ column n (positivePart n)).card := by
    refine card_le_card_of_injOn embed ?_ ?_
    · rintro ⟨j,a,b⟩ hx
      change (⟨j,⟨a,b⟩⟩ : Σ _ : ℕ, Pair) ∈ tetrahedron n at hx
      change embed ⟨j,⟨a,b⟩⟩ ∈ (range 2) ×ˢ column n (positivePart n)
      simp only [tetrahedron, mem_sigma, mem_range, mem_triangle] at hx
      simp only [mem_product, mem_range, mem_column, embed, positivePart]
      omega
    · rintro ⟨j,a,b⟩ hx ⟨j',a',b'⟩ hy he
      change (⟨j,⟨a,b⟩⟩ : Σ _ : ℕ, Pair) ∈ tetrahedron n at hx
      change (⟨j',⟨a',b'⟩⟩ : Σ _ : ℕ, Pair) ∈ tetrahedron n at hy
      simp only [tetrahedron, mem_sigma, mem_range, mem_triangle] at hx hy
      have he₁ := congrArg (fun q : ℕ × Point => q.1) he
      have he₂ := congrArg (fun q : ℕ × Point => q.2.1.1) he
      have he₃ := congrArg (fun q : ℕ × Point => q.2.1.2) he
      have he₄ := congrArg (fun q : ℕ × Point => q.2.2) he
      dsimp [embed] at he₁ he₂ he₃ he₄
      have hj : j = j' := by omega
      have hb : b = b' := by omega
      subst j'
      subst a'
      subst b'
      rfl
  rw [card_product, card_range, card_column] at hinj
  have he : 6 * (tetrahedron n).card = 6 * leftTotal n := by
    rw [card_tetrahedron, show 6 * leftTotal n = 2 * (3 * leftTotal n) by ring, leftTotal_mul]
    rw [show 2 * (n * (triangle n).card) = n * (2 * (triangle n).card) by ring, card_triangle]
    ring
  omega

private def sepHeight (m n : ℕ) (p : Pair) : ℕ :=
  (m * n - (p.1 + 2 * p.2)) / (m - 1) + 1

private theorem sep_column (m n : ℕ) (hm : 2 ≤ m) :
    (column n (sepHeight m n)).card ≤ (n + 1) * (triangle n).card := by
  have hm₀ : m = m - 1 + 1 := by omega
  have hmn : m * n = (m - 1) * n + n := calc
    m * n = (m - 1 + 1) * n := congrArg (· * n) hm₀
    _ = _ := by ring
  have h := sum_le_sum (s := triangle n) (g := fun _ => (m - 1) * (n + 1) + n)
    (f := fun p => (m - 1) * sepHeight m n p + p.1 + 2 * p.2) (by
      intro p hp
      have hs := mem_triangle.mp hp
      have hd := Nat.div_mul_le_self (m * n - (p.1 + 2 * p.2)) (m - 1)
      have hp₂ : 2 * n ≤ m * n := Nat.mul_le_mul_right n hm
      rw [Nat.mul_comm _ (m - 1)] at hd
      rw [sepHeight, mul_add, Nat.mul_one, mul_add, Nat.mul_one]
      omega)
  rw [sum_triangle_const] at h
  simp only [sum_add_distrib, ← mul_sum, sum_right] at h
  rw [← card_column] at h
  change (m - 1) * (column n (sepHeight m n)).card + leftTotal n + 2 * leftTotal n ≤ _ at h
  rw [show (m - 1) * (column n (sepHeight m n)).card + leftTotal n + 2 * leftTotal n =
    (m - 1) * (column n (sepHeight m n)).card + 3 * leftTotal n by ring, leftTotal_mul] at h
  rw [mul_add, Nat.mul_comm (triangle n).card n,
    show (triangle n).card * ((m - 1) * (n + 1)) =
      (m - 1) * ((n + 1) * (triangle n).card) by ring] at h
  exact Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < m - 1)

private def oneHeight (n : ℕ) (p : Pair) : ℕ := 2 * n - (p.1 + p.2) + 1

private theorem one_column (n : ℕ) :
    3 * (column n (oneHeight n)).card ≤ (4 * n + 3) * (triangle n).card := by
  have h := sum_le_sum (s := triangle n) (g := fun _ => 2 * n + 1)
    (f := fun p => oneHeight n p + p.1 + p.2) (by
      intro p hp
      have := mem_triangle.mp hp
      simp only [oneHeight]
      omega)
  rw [sum_triangle_const] at h
  simp only [sum_add_distrib, sum_right] at h
  rw [← card_column] at h
  change (column n (oneHeight n)).card + leftTotal n + leftTotal n ≤ _ at h
  have h₃ := Nat.mul_le_mul_left 3 h
  rw [show 3 * ((column n (oneHeight n)).card + leftTotal n + leftTotal n) =
    3 * (column n (oneHeight n)).card + 2 * (3 * leftTotal n) by ring, leftTotal_mul,
    show 3 * ((triangle n).card * (2 * n + 1)) =
      (4 * n + 3) * (triangle n).card + 2 * (n * (triangle n).card) by ring] at h₃
  omega

private def twoHeight (n : ℕ) (p : Pair) : ℕ := (3 * n - p.2) / 2 + 1

private theorem two_column (n : ℕ) :
    6 * (column n (twoHeight n)).card ≤ (8 * n + 6) * (triangle n).card := by
  have h := sum_le_sum (s := triangle n) (g := fun _ => 3 * n + 2)
    (f := fun p => 2 * twoHeight n p + p.2) (by
      intro p hp
      have := mem_triangle.mp hp
      simp only [twoHeight]
      omega)
  rw [sum_triangle_const] at h
  simp only [sum_add_distrib, ← mul_sum, sum_right] at h
  rw [← card_column] at h
  have h₃ := Nat.mul_le_mul_left 3 h
  rw [show 3 * (2 * (column n (twoHeight n)).card + leftTotal n) =
    6 * (column n (twoHeight n)).card + 3 * leftTotal n by ring, leftTotal_mul,
    show 3 * ((triangle n).card * (3 * n + 2)) =
      (8 * n + 6) * (triangle n).card + n * (triangle n).card by ring] at h₃
  omega

private def threeHeight (q n : ℕ) (p : Pair) : ℕ :=
  (4 * n - (2 * p.1 + q * p.2 + 2 * positivePart n p)) / 2 + 1

private theorem three_column (q n : ℕ) (hq : q ≤ 3) :
    2 * (column n (threeHeight q n)).card + (3 + q) * leftTotal n ≤
      (triangle n).card * (4 * n + 2) := by
  have h := sum_le_sum (s := triangle n) (g := fun _ => 4 * n + 2)
    (f := fun p => 2 * threeHeight q n p + 2 * p.1 + q * p.2 + 2 * positivePart n p) (by
      intro p hp
      have hs := mem_triangle.mp hp
      have hb := Nat.mul_le_mul_right p.2 hq
      simp only [threeHeight, positivePart]
      omega)
  rw [sum_triangle_const] at h
  simp only [sum_add_distrib, ← mul_sum, sum_right] at h
  rw [← card_column] at h
  change 2 * (column n (threeHeight q n)).card + 2 * leftTotal n + q * leftTotal n +
    2 * (∑ p ∈ triangle n, positivePart n p) ≤ _ at h
  calc
    _ = 2 * (column n (threeHeight q n)).card + 2 * leftTotal n + q * leftTotal n + leftTotal n := by ring
    _ ≤ _ := by have := positivePart_sum n; omega

private theorem three_zero_column (n : ℕ) :
    2 * (column n (threeHeight 0 n)).card ≤ (3 * n + 2) * (triangle n).card := by
  have h := three_column 0 n Dp
  rw [Nat.add_zero, leftTotal_mul,
    show (triangle n).card * (4 * n + 2) = (3 * n + 2) * (triangle n).card + n * (triangle n).card by ring] at h
  omega

private theorem three_side_column (n : ℕ) :
    2 * (column n (threeHeight 3 n)).card ≤ (2 * n + 2) * (triangle n).card := by
  have h := three_column 3 n Dp
  rw [show (3 + 3) * leftTotal n = 2 * (3 * leftTotal n) by ring, leftTotal_mul,
    show (triangle n).card * (4 * n + 2) = (2 * n + 2) * (triangle n).card + 2 * (n * (triangle n).card) by ring] at h
  omega

private theorem cube_scale (n a b : ℕ) (ha : a ≤ b * (n + 2)) :
    a * ((n + 1) * (n + 2)) ≤ b * (n + 2)^3 := by
  calc
    a * ((n + 1) * (n + 2)) ≤ (b * (n + 2)) * ((n + 2) * (n + 2)) :=
      Nat.mul_le_mul ha (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

private theorem one_volume (n : ℕ) :
    3 * (column n (oneHeight n)).card ≤ 2 * (n + 2)^3 := by
  have h := Nat.mul_le_mul_left 2 (one_column n)
  rw [show 2 * ((4 * n + 3) * (triangle n).card) =
    (4 * n + 3) * (2 * (triangle n).card) by ring, card_triangle] at h
  have := h.trans (cube_scale n (4 * n + 3) 4 (by omega))
  omega

private theorem two_volume (n : ℕ) :
    3 * (column n (twoHeight n)).card ≤ 2 * (n + 2)^3 := by
  have h := Nat.mul_le_mul_left 2 (two_column n)
  rw [show 2 * ((8 * n + 6) * (triangle n).card) =
    (8 * n + 6) * (2 * (triangle n).card) by ring, card_triangle] at h
  have := h.trans (cube_scale n (8 * n + 6) 8 (by omega))
  omega

private theorem three_zero_volume (n : ℕ) :
    4 * (column n (threeHeight 0 n)).card ≤ 3 * (n + 2)^3 := by
  have h := Nat.mul_le_mul_left 2 (three_zero_column n)
  rw [show 2 * ((3 * n + 2) * (triangle n).card) =
    (3 * n + 2) * (2 * (triangle n).card) by ring, card_triangle] at h
  have := h.trans (cube_scale n (3 * n + 2) 3 (by omega))
  omega

private theorem three_side_volume (n : ℕ) :
    2 * (column n (threeHeight 3 n)).card ≤ (n + 2)^3 := by
  have h := Nat.mul_le_mul_left 2 (three_side_column n)
  rw [show 2 * ((2 * n + 2) * (triangle n).card) =
    (2 * n + 2) * (2 * (triangle n).card) by ring, card_triangle] at h
  have := h.trans (cube_scale n (2 * n + 2) 2 (by omega))
  omega

private abbrev Term := ℕ × ℕ × ℕ × ℕ

private def chooseFace (dropLeft : Bool) (a b : ℕ) : ℕ :=
  if dropLeft then b else a

-- Pair each point on the weighted face with both parities of the second
-- coordinate. The enlarged unweighted triangle contains both images.
private theorem count_faces (s : Finset Term) (n : ℕ) (dropLeft : Bool)
    (cap0 cap1 : Pair → ℕ)
    (base : ∀ a b c k, (a,b,c,k) ∈ s → c = 0 → (⟨⟨a,b⟩,k⟩ : Point) ∈ column n cap0)
    (side : ∀ a b c k, (a,b,c,k) ∈ s → c ≠ 0 → ∀ i < 2,
      (⟨⟨chooseFace dropLeft a b, 2 * c + i⟩,k⟩ : Point) ∈ column (n + 1) cap1)
    (face : ∀ a b c k, (a,b,c,k) ∈ s → c ≠ 0 → if dropLeft then a = 0 else b = 0) :
    2 * s.card ≤ 2 * (column n cap0).card + (column (n + 1) cap1).card := by
  let s0 := s.filter fun x => x.2.2.1 = 0
  let s1 := s.filter fun x => x.2.2.1 ≠ 0
  have hsum : s0.card + s1.card = s.card := card_filter_add_card_filter_not (s := s) _
  have h0 : s0.card ≤ (column n cap0).card := by
    let f (x : Term) : Point := ⟨⟨x.1,x.2.1⟩,x.2.2.2⟩
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨a,b,c,k⟩ hx
      change (a,b,c,k) ∈ s0 at hx
      have h := mem_filter.mp hx
      exact base a b c k h.1 h.2
    · rintro ⟨a,b,c,k⟩ hx ⟨a',b',c',k'⟩ hy he
      change (a,b,c,k) ∈ s0 at hx
      change (a',b',c',k') ∈ s0 at hy
      have hc : c = 0 := (mem_filter.mp hx).2
      have hc' : c' = 0 := (mem_filter.mp hy).2
      have ha := congrArg (fun q : Point => q.1.1) he
      have hb := congrArg (fun q : Point => q.1.2) he
      have hk := congrArg (fun q : Point => q.2) he
      dsimp [f] at ha hb hk
      subst a'
      subst b'
      subst k'
      rw [hc, hc']
  have h1 : 2 * s1.card ≤ (column (n + 1) cap1).card := by
    let f (x : ℕ × Term) : Point :=
      ⟨⟨chooseFace dropLeft x.2.1 x.2.2.1, 2 * x.2.2.2.1 + x.1⟩,x.2.2.2.2⟩
    rw [← card_range 2, ← card_product]
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨i,a,b,c,k⟩ hx
      change (i,(a,b,c,k)) ∈ range 2 ×ˢ s1 at hx
      have h := mem_product.mp hx
      have hh := mem_filter.mp h.2
      exact side a b c k hh.1 hh.2 i (mem_range.mp h.1)
    · rintro ⟨i,a,b,c,k⟩ hx ⟨j,a',b',c',k'⟩ hy he
      change (i,(a,b,c,k)) ∈ range 2 ×ˢ s1 at hx
      change (j,(a',b',c',k')) ∈ range 2 ×ˢ s1 at hy
      have h := mem_product.mp hx
      have hh := mem_filter.mp h.2
      have h' := mem_product.mp hy
      have hh' := mem_filter.mp h'.2
      have hi := mem_range.mp h.1
      have hj := mem_range.mp h'.1
      have hf := face a b c k hh.1 hh.2
      have hf' := face a' b' c' k' hh'.1 hh'.2
      have ha := congrArg (fun q : Point => q.1.1) he
      have hb := congrArg (fun q : Point => q.1.2) he
      have hk := congrArg (fun q : Point => q.2) he
      dsimp [f] at ha hb hk
      have hcc : c = c' := by omega
      have hij : i = j := by omega
      subst c'
      subst j
      subst k'
      cases dropLeft <;> simp [chooseFace] at hf hf' ha
      · rw [hf, hf', ha]
      · rw [hf, hf', ha]
  omega

private theorem count_one (n : ℕ) : (terms .one .mn n).card ≤ (n + 3)^3 := by
  have good : Good .one .mn := rfl
  have h := count_faces (terms .one .mn n) n false (oneHeight n) (oneHeight (n + 1))
    (by
      intro a b c k hs hc
      have hf := ((mem_terms good).mp hs).1
      simp only [Fits] at hf
      simp only [mem_column, oneHeight]
      omega)
    (by
      intro a b c k hs hc i hi
      have hf := ((mem_terms good).mp hs).1
      simp only [Fits] at hf
      simp only [chooseFace, Bool.false_eq_true, ite_false, mem_column, oneHeight]
      omega)
    (by
      intro a b c k hs hc
      exact (((mem_terms good).mp hs).2).resolve_right hc)
  have h0 := one_volume n
  have h1 := one_volume (n + 1)
  rw [show n + 1 + 2 = n + 3 by omega] at h1
  have hm : (n + 2)^3 ≤ (n + 3)^3 := by gcongr; omega
  omega

private theorem two_slope {m n k r : ℕ} (hm : 3 ≤ m) (hr : r ≤ n)
    (h : (m - 1) * k + r ≤ m * n) : 2 * k + r ≤ 3 * n := by
  by_cases hk : k ≤ n
  · omega
  have hkn : k = n + (k - n) := by omega
  have hmk : (m - 1) * k = (m - 1) * n + (m - 1) * (k - n) := calc
    (m - 1) * k = (m - 1) * (n + (k - n)) := congrArg ((m - 1) * ·) hkn
    _ = _ := Nat.mul_add ..
  have hmn : m * n = (m - 1) * n + n := calc
    m * n = (m - 1 + 1) * n := congrArg (· * n) (by omega)
    _ = _ := by ring
  have hdiff : 2 * (k - n) ≤ (m - 1) * (k - n) := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem count_two (m n : ℕ) (l : Lead) (good : Good (.two m) l)
    (dropLeft : Bool)
    (face : ∀ a b c, Normal l a b c → c ≠ 0 → if dropLeft then a = 0 else b = 0) :
    (terms (.two m) l n).card ≤ (n + 3)^3 := by
  have hm : 3 ≤ m := good.1
  have h := count_faces (terms (.two m) l n) n dropLeft (twoHeight n) (twoHeight (n + 1))
    (by
      intro a b c k hs hc
      have hf := ((mem_terms good).mp hs).1
      simp only [Fits] at hf
      have h' := two_slope hm (by omega : b + 2 * c ≤ n) (by omega : (m - 1) * k + (b + 2 * c) ≤ m * n)
      simp only [mem_column, twoHeight]
      omega)
    (by
      intro a b c k hs hc i hi
      have hf := ((mem_terms good).mp hs).1
      simp only [Fits] at hf
      have h' := two_slope hm (by omega : b + 2 * c ≤ n) (by omega : (m - 1) * k + (b + 2 * c) ≤ m * n)
      cases dropLeft <;> simp [chooseFace, mem_column, twoHeight] <;> omega)
    (fun a b c k hs hc => face a b c ((mem_terms good).mp hs).2 hc)
  have h0 := two_volume n
  have h1 := two_volume (n + 1)
  rw [show n + 1 + 2 = n + 3 by omega] at h1
  have hh : (n + 2)^3 ≤ (n + 3)^3 := by gcongr; omega
  omega

private theorem three_mem {q n a b k : ℕ} (ht : a + b ≤ n)
    (h₀ : 2 * k + 2 * a + q * b ≤ 4 * n)
    (h₁ : 2 * k + 6 * a + (q + 2) * b ≤ 6 * n) :
    (⟨⟨a,b⟩,k⟩ : Point) ∈ column n (threeHeight q n) := by
  rw [Nat.add_mul] at h₁
  simp only [mem_column, threeHeight, positivePart]
  omega

private theorem count_three (n : ℕ) : (terms .three .mn n).card ≤ (n + 3)^3 := by
  have good : Good .three .mn := rfl
  have h := count_faces (terms .three .mn n) n false (threeHeight 0 n) (threeHeight 3 (n + 1))
    (by
      intro a b c k hs hc
      have hf := ((mem_terms good).mp hs).1
      simp only [Fits] at hf
      apply three_mem <;> omega)
    (by
      intro a b c k hs hc i hi
      have hf := ((mem_terms good).mp hs).1
      simp only [Fits] at hf
      simp only [chooseFace, Bool.false_eq_true, ite_false]
      apply three_mem <;> omega)
    (by
      intro a b c k hs hc
      exact (((mem_terms good).mp hs).2).resolve_right hc)
  have h0 := three_zero_volume n
  have h1 := three_side_volume (n + 1)
  rw [show n + 1 + 2 = n + 3 by omega] at h1
  have hh : (n + 2)^3 ≤ (n + 3)^3 := by gcongr; omega
  omega

private theorem sep_mem {m n a b k : ℕ} (hm : 2 ≤ m) (hdeg : a + b ≤ n)
    (hcost : (m - 1) * k + a + 2 * b ≤ m * n) :
    (⟨⟨a,b⟩,k⟩ : Point) ∈ column n (sepHeight m n) := by
  refine mem_column.mpr ⟨hdeg, ?_⟩
  simp only [sepHeight]
  have h : k ≤ (m * n - (a + 2 * b)) / (m - 1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm k]
    omega
  omega

private theorem sep_volume (m n : ℕ) (hm : 2 ≤ m) :
    ((range 2) ×ˢ column n (sepHeight m n)).card ≤ (n + 2)^3 := by
  rw [card_product, card_range]
  calc
    _ ≤ 2 * ((n + 1) * (triangle n).card) := Nat.mul_le_mul_left 2 (sep_column m n hm)
    _ = (n + 1) * ((n + 1) * (n + 2)) := by
      rw [show 2 * ((n + 1) * (triangle n).card) = (n + 1) * (2 * (triangle n).card) by ring,
        card_triangle]
    _ ≤ _ := by simpa using cube_scale n (n + 1) 1 (by omega)

private theorem count_sep_join (m n : ℕ) (l : Lead) (good : Good (.sep m) l)
    (square : Bool) (hface : ∀ a b c, Normal l a b c → b = 0 ∨ b = if square then 1 else b + c) :
    (terms (.sep m) l n).card ≤ (n + 2)^3 := by
  let f (x : Term) : ℕ × Point := (if x.2.1 = 0 then 0 else 1, ⟨⟨x.1,x.2.1 + x.2.2.1⟩,x.2.2.2⟩)
  refine le_trans (b := ((range 2) ×ˢ column n (sepHeight m n)).card) ?_ (sep_volume m n good.1)
  refine card_le_card_of_injOn f ?_ ?_
  · rintro ⟨a,b,c,k⟩ hx
    change (a,b,c,k) ∈ terms (.sep m) l n at hx
    change f (a,b,c,k) ∈ (range 2) ×ˢ column n (sepHeight m n)
    have hf := ((mem_terms good).mp hx).1
    simp only [Fits] at hf
    refine mem_product.mpr ⟨mem_range.mpr ?_, sep_mem (a := a) (b := b + c) (k := k) good.1 (by omega) (by omega)⟩
    change (if b = 0 then 0 else 1) < 2
    split <;> decide
  · rintro ⟨a,b,c,k⟩ hx ⟨a',b',c',k'⟩ hy he
    change (a,b,c,k) ∈ terms (.sep m) l n at hx
    change (a',b',c',k') ∈ terms (.sep m) l n at hy
    have h := hface a b c ((mem_terms good).mp hx).2
    have h' := hface a' b' c' ((mem_terms good).mp hy).2
    have ht := congrArg (fun q : ℕ × Point => q.1) he
    have ha := congrArg (fun q : ℕ × Point => q.2.1.1) he
    have hs := congrArg (fun q : ℕ × Point => q.2.1.2) he
    have hk := congrArg (fun q : ℕ × Point => q.2.2) he
    dsimp [f] at ht ha hs hk
    have hb : b = b' := by
      by_cases h0 : b = 0 <;> by_cases h1 : b' = 0
      · omega
      · simp [h0, h1] at ht
      · simp [h0, h1] at ht
      · have hb := h.resolve_left h0
        have hb' := h'.resolve_left h1
        cases square <;> simp at hb hb' <;> omega
    have hc : c = c' := by omega
    subst a'
    subst b'
    subst c'
    subst k'
    rfl

private theorem count_sep_cross (m n : ℕ) (good : Good (.sep m) .km) :
    (terms (.sep m) .km n).card ≤ (n + 2)^3 := by
  let f (x : Term) : ℕ × Point :=
    if x.1 = 0 then (0, ⟨⟨x.2.1,x.2.2.1⟩,x.2.2.2⟩) else (1, ⟨⟨x.1,x.2.2.1⟩,x.2.2.2⟩)
  refine le_trans (b := ((range 2) ×ˢ column n (sepHeight m n)).card) ?_ (sep_volume m n good.1)
  refine card_le_card_of_injOn f ?_ ?_
  · rintro ⟨a,b,c,k⟩ hx
    change (a,b,c,k) ∈ terms (.sep m) .km n at hx
    change f (a,b,c,k) ∈ (range 2) ×ˢ column n (sepHeight m n)
    have hf := ((mem_terms good).mp hx).1
    simp only [Fits] at hf
    by_cases ha : a = 0
    · rw [show f (a,b,c,k) = (0, (⟨⟨b,c⟩,k⟩ : Point)) by simp [f,ha]]
      exact mem_product.mpr ⟨show 0 ∈ range 2 by decide, sep_mem good.1 (by omega) (by omega)⟩
    · rw [show f (a,b,c,k) = (1, (⟨⟨a,c⟩,k⟩ : Point)) by simp [f,ha]]
      exact mem_product.mpr ⟨show 1 ∈ range 2 by decide, sep_mem good.1 (by omega) (by omega)⟩
  · rintro ⟨a,b,c,k⟩ hx ⟨a',b',c',k'⟩ hy he
    change (a,b,c,k) ∈ terms (.sep m) .km n at hx
    change (a',b',c',k') ∈ terms (.sep m) .km n at hy
    have h : a = 0 ∨ b = 0 := ((mem_terms good).mp hx).2
    have h' : a' = 0 ∨ b' = 0 := ((mem_terms good).mp hy).2
    have ht := congrArg (fun q : ℕ × Point => q.1) he
    have hu := congrArg (fun q : ℕ × Point => q.2.1.1) he
    have hc := congrArg (fun q : ℕ × Point => q.2.1.2) he
    have hk := congrArg (fun q : ℕ × Point => q.2.2) he
    by_cases h0 : a = 0 <;> by_cases h1 : a' = 0 <;> simp [f,h0,h1] at ht hu hc hk
    all_goals
      have ha : a = a' := by omega
      have hb : b = b' := by omega
      simp only [ha,hb,hc,hk]

private theorem count_flat (n : ℕ) : (terms .flat .none n).card ≤ (n + 2)^3 := by
  have good : Good .flat .none := rfl
  let f (x : Term) : Point := ⟨⟨x.1,x.2.1⟩,x.2.2.2⟩
  let H (_ : Pair) : ℕ := 2 * n + 1
  have h : (terms .flat .none n).card ≤ (column n H).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨a,b,c,k⟩ hx
      change (a,b,c,k) ∈ terms .flat .none n at hx
      change f (a,b,c,k) ∈ column n H
      have hf := ((mem_terms good).mp hx).1
      simp only [Fits] at hf
      simp only [f, mem_column, H]
      omega
    · rintro ⟨a,b,c,k⟩ hx ⟨a',b',c',k'⟩ hy he
      change (a,b,c,k) ∈ terms .flat .none n at hx
      change (a',b',c',k') ∈ terms .flat .none n at hy
      have hf := ((mem_terms good).mp hx).1
      have hf' := ((mem_terms good).mp hy).1
      have ha := congrArg (fun q : Point => q.1.1) he
      have hb := congrArg (fun q : Point => q.1.2) he
      have hk := congrArg (fun q : Point => q.2) he
      simp only [Fits] at hf hf'
      dsimp [f] at ha hb hk
      have hc : c = c' := by omega
      subst a'
      subst b'
      subst c'
      subst k'
      rfl
  have hsum : (column n H).card = (2 * n + 1) * (triangle n).card := by
    rw [card_column]
    simp [H, Nat.mul_comm]
  have h₂ := Nat.mul_le_mul_left 2 h
  rw [hsum, show 2 * ((2 * n + 1) * (triangle n).card) =
    (2 * n + 1) * (2 * (triangle n).card) by ring, card_triangle] at h₂
  have := h₂.trans (cube_scale n (2 * n + 1) 2 (by omega))
  omega

theorem budget (u : Mode) (l : Lead) (h : Good u l) (n : ℕ) :
    (terms u l n).card ≤ (n + 3)^3 := by
  have hs : (n + 2)^3 ≤ (n + 3)^3 := by gcongr; omega
  cases u with
  | sep m =>
    rcases h.2 with rfl | rfl | rfl
    · exact (count_sep_join m n .mm h true (by intro a b c hc; change b ≤ 1 at hc; simp; omega)).trans hs
    · exact (count_sep_join m n .mn h false (by intro a b c hc; change b = 0 ∨ c = 0 at hc; simp; omega)).trans hs
    · exact (count_sep_cross m n h).trans hs
  | flat =>
    change l = .none at h
    subst l
    exact (count_flat n).trans hs
  | one =>
    change l = .mn at h
    subst l
    exact count_one n
  | two m =>
    rcases h.2 with rfl | rfl
    · exact count_two m n .mn h false (by intro a b c hf hc; exact hf.resolve_right hc)
    · exact count_two m n .kn h true (by intro a b c hf hc; exact hf.resolve_right hc)
  | three =>
    change l = .mn at h
    subst l
    exact count_three n

end Aster71.Plane.Cubic.Angle
noncomputable section
namespace Aster71.Plane.Cubic.Angle
set_option Elab.async false
set_option linter.all false
open Finset Module
open scoped Classical
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {u : Mode} {«Z» : Coords R} {a b c m n : ℕ} {f : R}
set_option maxHeartbeats 900000
private theorem term_zero (h : Layer u (a+b) 1 0 0 0 (b+c)) :
    (1:R) ∈ charge k u «Z» a b c := by
  simpa [Coords.term] using (pay (k:=k) (C:=«Z») h)

private theorem term_x (h : Layer u (a+b) 1 1 0 0 (b+c)) :
    «Z».x ∈ charge k u «Z» a b c := by
  simpa [Coords.term] using (pay (k:=k) (C:=«Z») h)

private theorem term_y (h : Layer u (a+b) 1 0 1 0 (b+c)) :
    «Z».y ∈ charge k u «Z» a b c := by
  simpa [Coords.term] using (pay (k:=k) (C:=«Z») h)

private theorem term_z (h : Layer u (a+b) 1 0 0 1 (b+c)) :
    «Z».z ∈ charge k u «Z» a b c := by
  simpa [Coords.term] using (pay (k:=k) (C:=«Z») h)

private theorem span_pay {s : Set R} (h : s ⊆ charge k u «Z» a b c)
    (hf : f ∈ Submodule.span k s) : f ∈ charge k u «Z» a b c :=
  Submodule.span_le.mpr h hf

theorem pay_sep (hm : 2≤m) (hab : 2≤a+b) (hc : c≤1)
    (hfull : f∈Submodule.span k {(1:R),«Z».x,«Z».y,«Z».z})
    (hp : a=0 → c=1 → m≤b)
    (he : a=0 → c=1 → ∃r:k, f=r • (1:R))
    (he' : a=1 → c=1 → b<m → ∃r:k, f=r • (1:R))
    (hf : a=0 → b=2 → c=0 → f∈Submodule.span k {(1:R),«Z».x}) :
    f∈charge k (.sep m) «Z» a b c := by
  have hb : (m-1)*b+b=m*b := by rw [←Nat.succ_mul, show (m-1).succ=m by omega]
  have hmn : (m-1)*c+1≤m*a+b := by
    rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
    · have := Nat.mul_le_mul_right a hm
      rw [Nat.mul_zero];omega
    · rw [Nat.mul_one]
      by_cases ha : a=0
      · have := hp ha rfl;omega
      have := Nat.mul_le_mul_left m (show 1≤a by omega)
      rw [Nat.mul_one] at this;omega
  have h₀ : (1:R) ∈ charge k (.sep m) «Z» a b c := by
    apply term_zero
    simp only [Layer,Nat.mul_add];omega
  by_cases hsp : (a=0 ∧ c=1) ∨ (a=1 ∧ c=1 ∧ b<m)
  · obtain ⟨r,rfl⟩ : ∃r:k, f=r • (1:R) :=
      hsp.elim (fun h => he h.1 h.2) (fun h => he' h.1 h.2.1 h.2.2)
    exact Submodule.smul_mem _ _ h₀
  by_cases hx : a=0 ∧ b=2 ∧ c=0
  · obtain ⟨rfl,rfl,rfl⟩ := hx
    refine span_pay ?_ (hf rfl rfl rfl)
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl
    · exact h₀
    · apply term_x; simp only [Layer,Nat.mul_add];omega
  have hsl : (m-1)*c+3≤m*a+b := by
    rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
    · have := Nat.mul_le_mul_right a hm
      rw [Nat.mul_zero];omega
    · rw [Nat.mul_one]
      by_cases ha : a=1
      · rw [ha,Nat.mul_one];omega
      have := Nat.mul_le_mul_left m (show 2≤a by omega)
      omega
  refine span_pay ?_ hfull
  intro y hy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl|rfl|rfl
  · exact h₀
  · apply term_x; simp only [Layer,Nat.mul_add];omega
  · apply term_y; simp only [Layer,Nat.mul_add];omega
  · apply term_z; simp only [Layer,Nat.mul_add];omega

theorem pay_one (hab : 2≤a+b) (hc : c≤1)
    (hfull : f∈Submodule.span k {(1:R),«Z».x,«Z».y,«Z».z})
    (he : a=0 → b=2 → c=1 → ∃r:k, f=r • (1:R))
    (ha : a+b=2 ∨ a=0 ∧ c=1 → f∈Submodule.span k {(1:R),«Z».x,«Z».y}) :
    f∈charge k .one «Z» a b c := by
  by_cases hx : a=0 ∧ b=2 ∧ c=1
  · obtain ⟨r,rfl⟩ := he hx.1 hx.2.1 hx.2.2
    exact Submodule.smul_mem _ _ (term_zero (by simp only [Layer];omega))
  by_cases hy : a+b=2 ∨ a=0 ∧ c=1
  · refine span_pay ?_ (ha hy)
    intro y hy'
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy'
    rcases hy' with rfl|rfl|rfl
    · apply term_zero;simp only [Layer];omega
    · apply term_x;simp only [Layer];omega
    · apply term_y;simp only [Layer];omega
  refine span_pay ?_ hfull
  intro y hy'
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy'
  rcases hy' with rfl|rfl|rfl|rfl
  · apply term_zero;simp only [Layer];omega
  · apply term_x;simp only [Layer];omega
  · apply term_y;simp only [Layer];omega
  · apply term_z;simp only [Layer];omega

theorem pay_two (hm : 3≤m) (hab : 2≤a+b) (hc : c≤1)
    (hfull : f∈Submodule.span k {(1:R),«Z».x,«Z».y,«Z».z})
    (hp : a=0 → c=1 → m≤b)
    (he : a=0 → b=m → c=1 → f∈Submodule.span k {(1:R),«Z».x})
    (ha : a+b=2 ∨ a=0 ∧ c=1 → f∈Submodule.span k {(1:R),«Z».x,«Z».y}) :
    f∈charge k (.two m) «Z» a b c := by
  have hb : (m-1)*b+b=m*b := by rw [←Nat.succ_mul, show (m-1).succ=m by omega]
  by_cases hx : a=0 ∧ b=m ∧ c=1
  · obtain ⟨rfl,rfl,rfl⟩ := hx
    refine span_pay ?_ (he rfl rfl rfl)
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl
    · apply term_zero;simp only [Layer,Nat.mul_add,Nat.mul_one,Nat.mul_zero];omega
    · apply term_x;simp only [Layer,Nat.mul_add,Nat.mul_one,Nat.mul_zero];omega
  have hsl : (m-1)*c+2≤m*a+b := by
    rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
    · have := Nat.mul_le_mul_right a hm
      rw [Nat.mul_zero];omega
    · rw [Nat.mul_one]
      by_cases ha' : a=0
      · have := hp ha' rfl;omega
      by_cases hb' : a=1
      · rw [hb',Nat.mul_one];omega
      have := Nat.mul_le_mul_left m (show 2≤a by omega)
      omega
  by_cases hy : a+b=2 ∨ a=0 ∧ c=1
  · refine span_pay ?_ (ha hy)
    intro y hy'
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy'
    rcases hy' with rfl|rfl|rfl
    · apply term_zero;simp only [Layer,Nat.mul_add];omega
    · apply term_x;simp only [Layer,Nat.mul_add];omega
    · apply term_y;simp only [Layer,Nat.mul_add];omega
  have hz : (m-1)*c+3≤m*a+b := by
    rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
    · have := Nat.mul_le_mul_right a hm
      rw [Nat.mul_zero];omega
    · rw [Nat.mul_one]
      by_cases hb' : a=1
      · rw [hb',Nat.mul_one];omega
      have := Nat.mul_le_mul_left m (show 2≤a by omega)
      omega
  refine span_pay ?_ hfull
  intro y hy'
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy'
  rcases hy' with rfl|rfl|rfl|rfl
  · apply term_zero;simp only [Layer,Nat.mul_add];omega
  · apply term_x;simp only [Layer,Nat.mul_add];omega
  · apply term_y;simp only [Layer,Nat.mul_add];omega
  · apply term_z;simp only [Layer,Nat.mul_add];omega

theorem pay_three (hab : 2≤a+b) (hc : c≤1)
    (hfull : f∈Submodule.span k {(1:R),«Z».x,«Z».y,«Z».z})
    (he : a+b=2 → 2≤b+c → f∈Submodule.span k {(1:R),«Z».y})
    (ha : a+b=2 ∨ a=0 ∧ c=1 ∨ (a+b=3 ∧ 3≤b+c) → f∈Submodule.span k {(1:R),«Z».x,«Z».y}) :
    f∈charge k .three «Z» a b c := by
  by_cases hx : a+b=2 ∧ 2≤b+c
  · refine span_pay ?_ (he hx.1 hx.2)
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl
    · apply term_zero;simp only [Layer];omega
    · apply term_y;simp only [Layer];omega
  by_cases hy : a+b=2 ∨ a=0 ∧ c=1 ∨ (a+b=3 ∧ 3≤b+c)
  · refine span_pay ?_ (ha hy)
    intro y hy'
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy'
    rcases hy' with rfl|rfl|rfl
    · apply term_zero;simp only [Layer];omega
    · apply term_x;simp only [Layer];omega
    · apply term_y;simp only [Layer];omega
  refine span_pay ?_ hfull
  intro y hy'
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy'
  rcases hy' with rfl|rfl|rfl|rfl
  · apply term_zero;simp only [Layer];omega
  · apply term_x;simp only [Layer];omega
  · apply term_y;simp only [Layer];omega
  · apply term_z;simp only [Layer];omega

end Aster71.Plane.Cubic.Angle
end
noncomputable section
namespace Aster71.Plane.Cubic.Fuss
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Finset
section
variable {κ K : Type} [Field K]
    {γ : Finset κ} {a b c : κ → ℕ} {m n r s : ℕ} {i₀ : κ}
    {f g : Polynomial (Polynomial K)}
set_option maxHeartbeats 1600000
set_option maxRecDepth 11000
theorem Valid.slack (h : Valid γ a b c m i₀) {i : κ} (hi : i∈γ) (he : i≠i₀) :
    (m-1)*(b i+c i) < m*(a i+b i-1)+(m-1) := by
  obtain ⟨ha,hc⟩ := h.indices i hi
  have hm := h.bounds.1
  have h₁ : m*(a i+b i-1)+m = m*a i+m*b i := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1≤a i+b i by omega),Nat.mul_add]
  have h₂ : (m-1)*b i + b i = m*b i := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1≤m by omega)]
  have hx : a i ≤ m*a i := by
    exact Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_add]
  rcases hc.eq_or_lt with hc|hc
  · rw [hc,mul_one]
    by_cases hz : a i = 0
    · have hq := h.less i hi he hz hc
      have hz₁ : m*a i=0 := by rw [hz,mul_zero]
      omega
    by_cases hb : a i = 1
    · have hb₁ : m*a i=m := by rw [hb,mul_one]
      omega
    have hl := Nat.mul_le_mul_left m (show 2≤a i by omega)
    omega
  rw [show c i=0 by omega,mul_zero]
  omega

theorem Valid.room (h : Valid γ a b c m i₀) {i : κ} (hi : i∈γ) :
    (m-1)*(b i+c i) ≤ m*(a i+b i-1)+(m-1) := by
  by_cases he : i=i₀
  · subst i
    obtain ⟨_,ha,hb,hc⟩ := h.main
    rw [ha,hb,hc,zero_add]
    exact le_of_eq (by ring)
  exact (h.slack hi he).le

def Weight (m n r : ℕ) (f : Polynomial (Polynomial K)) : Prop :=
  ∀ i<n,(m-1)*(f.coeff i).natDegree ≤ m*i+(m-1)*r

theorem sum_weight (hm : 2≤m) (S : Finset κ) (u : κ → Polynomial K)
    (h : ∀ i∈S,(m-1)*(u i).natDegree ≤ n) :
    (m-1)*(∑i∈S,u i).natDegree ≤ n := by
  have hd : 0<m-1 := by omega
  rw [mul_comm,←Nat.le_div_iff_mul_le hd]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [Nat.le_div_iff_mul_le hd,mul_comm]
  exact h i hi

theorem Weight.mul (hf : Weight m n r f) (hg : Weight m n s g) (hm : 2≤m) :
    Weight m n (r+s) (f*g) := by
  intro i hi
  rw [coeff_mul]
  refine sum_weight hm _ _ fun p hp => ?_
  have hj := mem_antidiagonal.mp hp
  apply (Nat.mul_le_mul_left (m-1) (natDegree_mul_le ..)).trans
  rw [Nat.mul_add]
  have h₀ := hf p.1 (by omega)
  have h₁ := hg p.2 (by omega)
  rw [←hj,Nat.mul_add,Nat.mul_add]
  omega

theorem Weight.pow (hf : Weight m n 1 f) (hm : 2≤m) (r : ℕ) :
    Weight m n r (f^r) := by
  induction r with
  | zero =>
    intro i hi
    rw [pow_zero,coeff_one]
    split <;> simp
  | succ r ih =>
    rw [pow_succ]
    exact ih.mul hf hm

theorem Weight.slope (hf : Weight m n 1 f) : Weight m n 1 (Fuss.slope f) := by
  intro i hi
  rw [coeff_slope]
  apply (Nat.mul_le_mul_left _ (natDegree_mul_le ..)).trans
  have e : ((i:Polynomial K)+1)=C ((i:K)+1) := by simp
  rw [e,natDegree_C,add_zero]
  exact hf i hi

theorem Weight.product (hf : Weight m n 1 f) (hm : 2≤m) (b c : ℕ) :
    Weight m n (b+c) (f^b*(Fuss.slope f)^c) :=
  (hf.pow hm b).mul (hf.slope.pow hm c) hm

theorem term_weight (hf : Weight m n 1 f) (h : Valid γ a b c m i₀)
    {i : κ} (hi : i∈γ) :
    (m-1)*((term (a i) (b i) (c i) f).coeff n).natDegree ≤ m*n+(m-1) := by
  have ha := (h.indices i hi).1
  rw [term,coeff_X_pow_mul']
  split
  next ht =>
    have hx := hf.product h.bounds.1 (b i) (c i) (n-(a i+b i-1)) (by omega)
    have he : m*(n-(a i+b i-1)) + m*(a i+b i-1)=m*n := by
      rw [←Nat.mul_add,Nat.sub_add_cancel ht]
    have hh := h.room hi
    omega
  simp

theorem lower_weight (hf : Weight m (n+1) 1 f) (h : Valid γ a b c m i₀)
    {i : κ} (hi : i∈γ) (he : i≠i₀) (s : ℕ) :
    (m-1)*((f^s * term (a i) (b i) (c i) f).coeff n).natDegree < m*n+(m-1)*(s+1) := by
  have hm := h.bounds.1
  have ha := (h.indices i hi).1
  rw [term,mul_left_comm,coeff_X_pow_mul']
  split
  next ht =>
    have hx := ((hf.pow hm s).mul (hf.product hm (b i) (c i)) hm)
      (n-(a i+b i-1)) (by omega)
    have h₂ : m*(n-(a i+b i-1)) + m*(a i+b i-1)=m*n := by
      rw [←Nat.mul_add,Nat.sub_add_cancel ht]
    have hh := h.slack hi he
    rw [Nat.mul_add (m-1)] at hx
    rw [Nat.mul_succ]
    omega
  rw [natDegree_zero,mul_zero]
  have := Nat.mul_pos (show 0<m-1 by omega) (show 0<s+1 by omega)
  omega

end
section
variable {k K R ι κ : Type} [Field k] [CommRing R] [Algebra k R]
    {γ : Finset κ} {a b c : κ → ℕ} {Q : κ → R} {v : R}
    {W : ℕ → ℕ → Submodule k R} {m : ℕ} {i₀ : κ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
def Bounded (W : ℕ → ℕ → Submodule k R) (n r : ℕ) (f : Polynomial R) : Prop :=
  ∀ i<n, f.coeff i ∈ W (i+r) r

namespace Closed
variable {n r s : ℕ} {f g : Polynomial R}
theorem bound_mul (h : Closed γ a b c Q v W) (hf : Bounded W n r f)
    (hg : Bounded W n s g) : Bounded W n (r+s) (f*g) := by
  intro i hi
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hx := Finset.mem_antidiagonal.mp hj
  have h₁ := h.product (hf j.1 (by omega)) (hg j.2 (by omega))
  rw [show j.1+r+(j.2+s)=i+(r+s) by omega] at h₁
  exact h₁

theorem bound_pow (h : Closed γ a b c Q v W) (hf : Bounded W n 1 f) (j : ℕ) :
    Bounded W n j (f^j) := by
  induction j with
  | zero =>
    intro i hi
    rw [pow_zero,coeff_one]
    split
    · subst i
      exact h.one
    exact Submodule.zero_mem _
  | succ j ih =>
    rw [pow_succ]
    exact h.bound_mul ih hf

theorem bound_slope (hf : Bounded W n 1 f) : Bounded W n 1 (slope f) := by
  intro i hi
  rw [coeff_slope,←Nat.cast_succ,mul_comm,←nsmul_eq_mul]
  exact Submodule.smul_of_tower_mem _ _ (hf _ hi)

theorem bound_term (h : Closed γ a b c Q v W) (hf : Bounded W n 1 f)
    (i : κ) (hi : i∈γ) (ha : 2 ≤ a i + b i) :
    Q i * (term (a i) (b i) (c i) f).coeff n ∈ W (n+1) 1 := by
  rw [term,coeff_X_pow_mul']
  split
  · have h₁ := h.bound_mul (h.bound_pow hf (b i)) (h.bound_pow (bound_slope hf) (c i))
    have h₂ := h₁ (n - (a i+b i-1)) (by omega)
    rw [←add_assoc] at h₂
    have h₃ := h.pay i hi _ _ h₂
    rwa [show a i+b i+(n-(a i+b i-1))=n+1 by omega] at h₃
  simp
end Closed

theorem small_nonzero (k : Type) [Field k] [CharP k 2130706433]
    {n : ℕ} (hn : 0<n) (hu : n<2130706433) : (n:k)≠0 := by
  rw [Ne,CharP.cast_eq_zero_iff k 2130706433]
  exact Nat.not_dvd_of_pos_of_lt hn hu

def Prefix (γ : Finset κ) (a b c : κ → ℕ) (Q : κ → R) (f : Polynomial R) (r : ℕ) : Prop :=
  ∀ n:ℕ,1≤n → n<r → (n:R)*f.coeff n =
    ∑ i∈γ,Q i * (term (a i) (b i) (c i) f).coeff n

theorem solve_at [CharP k 2130706433] (h : Valid γ a b c m i₀)
    (hw : Closed γ a b c Q v W) (r : ℕ) (hl : 0<r) (hr : r≤132399) :
    ∃ f : Polynomial R,f.coeff 0=v ∧ Bounded W r 1 f ∧ Prefix γ a b c Q f r := by
  induction r with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n
      refine ⟨C v,by simp,?_,?_⟩
      · intro i hi
        rw [show i=0 by omega,coeff_C_zero]
        exact hw.init
      intro i hi hh
      omega
    obtain ⟨f,hf,hb,hp⟩ := ih (by omega) (by omega)
    let s := ∑ i∈γ,Q i * (term (a i) (b i) (c i) f).coeff n
    let y := (n:k)⁻¹ • s
    let g := f + monomial n (y - f.coeff n)
    have he : g.coeff n = y := by simp [g,coeff_monomial]
    have h₁ : Agree n g f := by
      intro i hi
      simp [g,coeff_monomial,show n≠i by omega,show i≠n by omega]
    refine ⟨g,(h₁ 0 (by omega)).trans hf,?_,?_⟩
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|h'
      · rw [he]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _
          (fun j hj => hw.bound_term hb j hj (h.indices j hj).1))
      rw [h₁ i h']
      exact hb i h'
    intro i hi hu
    have ht : (∑ j∈γ, Q j * (term (a j) (b j) (c j) g).coeff i) =
        ∑ j∈γ,Q j * (term (a j) (b j) (c j) f).coeff i := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [h₁.at_term _ _ _ (h.indices j hj).1 i (by omega)]
    rw [ht]
    rcases (Nat.le_of_lt_succ hu).eq_or_lt with h'|h'
    · subst i
      rw [he,←map_natCast (algebraMap k R),←Algebra.smul_def]
      exact smul_inv_smul₀ (small_nonzero k (by omega) (by omega)) s
    rw [h₁ i h']
    exact hp i hi h'

theorem unique [CharP k 2130706433] {P : κ → k} {f g : Polynomial k}
    (h : Valid γ a b c m i₀) (hf : Law γ a b c P f) (hg : Law γ a b c P g)
    (hz : f.coeff 0=g.coeff 0) : Agree 132399 f g := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl|h₁
    · exact hz
    have h₂ : Agree n f g := fun i hi => ih i hi (by omega)
    apply mul_left_cancel₀ (small_nonzero k h₁ (by omega))
    rw [hf n h₁ hn,hg n h₁ hn]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h₂.at_term _ _ _ (h.indices i hi).1 n le_rfl]

theorem solve [CharP k 2130706433] {Γ : Finset ι} {φ : ι → R →ₐ[k] k}
    {δ : ι → Polynomial k} (h : Valid γ a b c m i₀)
    (hw : Closed γ a b c Q v W) (he : Fits Γ φ δ γ a b c Q v) :
    ∃ f : Polynomial R,f.coeff 0=v ∧ Bounded W 132399 1 f ∧ Law γ a b c Q f ∧
      ∀ z∈Γ,∀ i<132399,φ z (f.coeff i)=(δ z).coeff (i+1) := by
  obtain ⟨f,h₀,hb,hp⟩ := solve_at h hw 132399 Dp le_rfl
  refine ⟨f,h₀,hb,hp,?_⟩
  intro z hz i hi
  have he' := he z hz
  have eq : Agree 132399 (f.map (φ z).toRingHom) (δ z).divX := by
    refine unique h (Law.map hp _) he'.2 ?_
    rw [coeff_map,h₀,coeff_divX]
    exact he'.1
  have e := eq i hi
  rw [coeff_map,coeff_divX] at e
  exact e

end
section
variable {R κ : Type} [CommRing R]
    {γ : Finset κ} {a b c : κ → ℕ} {Q : κ → R} {m n : ℕ} {i₀ : κ}
    {f : Polynomial R}
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
theorem coeff_theta (f : Polynomial R) (n : ℕ) :
    («X» * f.derivative).coeff n = (n:R) * f.coeff n := by
  cases n with
  | zero => simp
  | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

theorem coeff_step (f : Polynomial R) (s n : ℕ) :
    ((s:R)+1)*(f^s*(«X»*f.derivative)).coeff n = (n:R)*(f^(s+1)).coeff n := by
  rw [←coeff_theta,derivative_pow_succ,
    show «X» * (C ((s:R)+1) * f^s * f.derivative) = C ((s:R)+1) * (f^s*(«X»*f.derivative)) by ring,
    coeff_C_mul]

theorem coeff_up (f : Polynomial R) (s n : ℕ) :
    (((s+1:ℕ):R))*(f^s*slope f).coeff n = (((s+1+n:ℕ):R))*(f^(s+1)).coeff n := by
  rw [slope,mul_add,coeff_add,←pow_succ,Nat.cast_succ,mul_add,coeff_step,
    Nat.cast_add,Nat.cast_succ]
  ring

theorem Law.coeff (h : Law γ a b c Q f) (ha : Valid γ a b c m i₀) (n : ℕ)
    (hn : n<132399) :
    («X»*f.derivative).coeff n = ∑ i∈γ,Q i*(term (a i) (b i) (c i) f).coeff n := by
  rw [coeff_theta]
  rcases n.eq_zero_or_pos with rfl|hn'
  · rw [Nat.cast_zero,zero_mul]
    symm
    exact Finset.sum_eq_zero (fun i hi => by
      rw [term,coeff_X_pow_mul',if_neg (by have := (ha.indices i hi).1;omega),mul_zero])
  exact h n hn' hn

theorem Law.power (h : Law γ a b c Q f) (ha : Valid γ a b c m i₀)
    (s n : ℕ) (hn : n<132399) :
    (n:R)*(f^(s+1)).coeff n = ((s+1:ℕ):R)*
       ∑ i∈γ,Q i*(f^s * term (a i) (b i) (c i) f).coeff n := by
  let e := ∑ i∈γ,C (Q i) * term (a i) (b i) (c i) f
  have he : Agree 132399 («X»*f.derivative) e := by
    intro u hu
    rw [h.coeff ha u hu]
    simp only [e,finsetSum_coeff,coeff_C_mul]
  have hh : Agree 132399 (f^s) (f^s) := fun _ _ => rfl
  rw [←coeff_step,(hh.times he) n hn,Nat.cast_succ]
  congr 1
  simp only [e,mul_sum,finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_left_comm,coeff_C_mul]

end
section
variable {κ K : Type} [Field K] [CharP K 2130706433]
    {γ : Finset κ} {a b c : κ → ℕ} {m n : ℕ} {i₀ : κ} {q : κ → K}
    {f : Polynomial (Polynomial K)}
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
theorem weight_all (ha : Valid γ a b c m i₀) (hf : f.coeff 0 = «X»)
    (h : Law γ a b c (fun i => C (q i)) f) : Weight m 132399 1 f := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl|hl
    · simp [hf]
    have h₁ : Weight m n 1 f := fun i hi => ih i hi (by omega)
    have he := h n hl hn
    have hx : (n:Polynomial K) = C (n:K) := by simp
    rw [hx] at he
    rw [mul_one,←natDegree_C_mul (small_nonzero K (n:=n) hl (by omega)),he]
    refine sum_weight ha.bounds.1 _ _ fun i hi => ?_
    exact (Nat.mul_le_mul_left _ (natDegree_C_mul_le ..)).trans (term_weight h₁ ha hi)

private theorem move (ha : Valid γ a b c m i₀)
    (h : Law γ a b c (fun i => C (q i)) f) (hw : Weight m 132399 1 f)
    (s l : ℕ) (hn : (m-1)*(l+1)<132399) :
    ((m-1)*(l+1):ℕ) * (((f^(s+1)).coeff ((m-1)*(l+1))).coeff (s+1+m*(l+1))) =
      ((s+1:ℕ):K) * (q i₀ *
        (((f^(s+m) * slope f).coeff ((m-1)*l)).coeff (s+m+1+m*l))) := by
  let n := (m-1)*(l+1)
  let e := s+1+m*(l+1)
  have h₁ := congrArg (fun P : Polynomial K => P.coeff e) (h.power ha s n hn)
  simp only [coeff_natCast_mul,finsetSum_coeff,coeff_C_mul] at h₁
  rw [h₁,Finset.sum_eq_single_of_mem i₀ ha.main.1]
  · obtain ⟨_,h₀,hb,hc⟩ := ha.main
    have hx : f^s * term 0 m 1 f = «X»^(m-1) * (f^(s+m) * slope f) := by
      rw [term,pow_one,zero_add,pow_add]
      ring
    have he : e = s+m+1+m*l := by unfold e;ring
    rw [h₀,hb,hc,hx,show n=(m-1)*l+(m-1) by unfold n;ring,coeff_X_pow_mul,he]
  · intro i hi hne
    have hx := lower_weight (n:=n) (fun j hj => hw j (by unfold n at hj;omega) :
      Weight m (n+1) 1 f) ha hi hne s
    rw [show m*n + (m-1)*(s+1)=(m-1)*e by unfold n e;ring] at hx
    rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_mul_lt_mul_left hx),mul_zero]

theorem extreme (ha : Valid γ a b c m i₀) (hf : f.coeff 0 = «X»)
    (h : Law γ a b c (fun i => C (q i)) f) (hq : q i₀ ≠ 0)
    (s l : ℕ) (hn : (m-1)*l<132399) (hu : s+1+m*l<2130706433) :
    ((f^(s+1)).coeff ((m-1)*l)).coeff (s+1+m*l) ≠ 0 := by
  have hw := weight_all ha hf h
  induction l generalizing s with
  | zero =>
    rw [mul_zero,mul_zero,add_zero]
    change (constantCoeff (f^(s+1))).coeff (s+1) ≠ 0
    rw [map_pow,show constantCoeff f=«X» from hf,coeff_X_pow_self]
    exact one_ne_zero
  | succ l ih =>
    have hm := ha.bounds.1
    have hmn : (m-1)*l ≤ m*l := Nat.mul_le_mul_right _ (Nat.sub_le ..)
    have h₁ : s+m+1+m*l < 2130706433 := by rw [Nat.mul_succ] at hu;omega
    have h₂ := ih (s+m) (by rw [Nat.mul_succ] at hn;omega) h₁
    have h₃ : ((f^(s+m)*slope f).coeff ((m-1)*l)).coeff (s+m+1+m*l) ≠ 0 := by
      have hx := congrArg (fun P : Polynomial K => P.coeff (s+m+1+m*l))
        (coeff_up f (s+m) ((m-1)*l))
      simp only [coeff_natCast_mul] at hx
      intro he
      rw [he,mul_zero,eq_comm] at hx
      exact mul_ne_zero (small_nonzero K (by omega) (by omega)) h₂ hx
    have he := move ha h hw s l hn
    intro hx
    rw [hx,mul_zero,eq_comm] at he
    exact mul_ne_zero (small_nonzero K (by omega) (by omega)) (mul_ne_zero hq h₃) he

theorem beyond (ha : Valid γ a b c m i₀) (hf : f.coeff 0 = «X»)
    (h : Law γ a b c (fun i => C (q i)) f) (hq : q i₀ ≠ 0) :
    ∃ n : ℕ,132162≤n ∧ n<132399 ∧ f.coeff n ≠ 0 := by
  obtain ⟨hm,hu⟩ := ha.bounds
  let l := 132162/(m-1) + 1
  have ht : 132162 < (m-1)*l := by
    unfold l
    exact Nat.lt_mul_div_succ _ (by omega)
  have h₁ : (m-1)*l<132399 := by
    unfold l
    rw [Nat.mul_succ]
    have := Nat.mul_div_le 132162 (m-1)
    omega
  have h₂ : m*l ≤ 2*((m-1)*l) := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right l (by omega)
  have h₃ := extreme ha hf h hq 0 l h₁ (by omega)
  refine ⟨(m-1)*l,ht.le,h₁,fun e => h₃ ?_⟩
  rw [zero_add,pow_one,e,coeff_zero]
end
section
variable {k K R ι κ : Type} [Field k] [Field K] [CommRing R] [Algebra k R]
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
theorem packet [CharP k 2130706433] [CharP K 2130706433]
    {Γ : Finset ι} {φ : ι → R →ₐ[k] k} {δ : ι → Polynomial k}
    {γ : Finset κ} {a b c : κ → ℕ} {Q : κ → R} {v : R}
    {W : ℕ → ℕ → Submodule k R} {m : ℕ} {i₀ : κ}
    (h : Valid γ a b c m i₀) (hw : Closed γ a b c Q v W)
    (he : Fits Γ φ δ γ a b c Q v) (hz : ∀ z∈Γ,(δ z).coeff 0=0)
    (hd : ∀ z∈Γ,(δ z).natDegree≤132162)
    (ψ : R →+* Polynomial K) (hψ : ψ v = «X»)
    (hQ : ∀ i∈γ, ∃ q:K, ψ (Q i) = C q) (hne : ψ (Q i₀) ≠ 0) :
    Output Γ φ δ W
    := by
  obtain ⟨f,h₀,hb,hl,heq⟩ := solve h hw he
  let q : κ → K := fun i => (ψ (Q i)).coeff 0
  have hc (i : κ) (hi : i∈γ) : ψ (Q i) = C (q i) := by
    obtain ⟨a,ha⟩ := hQ i hi
    simp [q,ha]
  have hq : q i₀≠0 := by
    intro h'
    exact hne ((hc i₀ h.main.1).trans (by rw [h',map_zero]))
  have hx : Law γ a b c (fun i => C (q i)) (f.map ψ) := by
    intro n hn hu
    rw [hl.map ψ n hn hu]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.comp_apply,hc _ hi]
  have hv : (f.map ψ).coeff 0 = «X» := by rw [coeff_map,h₀,hψ]
  obtain ⟨n,hn,hu,hn'⟩ := beyond h hv hx hq
  constructor
  · intro i hi
    cases i with
    | zero => exact ⟨0,Submodule.zero_mem _,fun z hz' => by rw [map_zero,hz _ hz']⟩
    | succ i => exact ⟨f.coeff i,hb i (by omega),fun z hz' => heq z hz' i (by omega)⟩
  refine ⟨n+1,f.coeff n,by omega,by omega,?_,hb n hu,?_⟩
  · exact fun h => hn' (by rw [coeff_map,h,map_zero])
  intro z hΓ
  rw [heq _ hΓ n hu]
  exact coeff_eq_zero_of_natDegree_lt ((hd z hΓ).trans_lt (by omega))
end
end Aster71.Plane.Cubic.Fuss
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option Elab.async false
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) k[X]}
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
def wind (A B : Form k) :=
  ((pderiv 0 A)*B-A*(pderiv 0 B))*B+((pderiv 1 A)*B-A*(pderiv 1 B))*A

end
section
open Polynomial
open Euler.Simple
open MvPolynomial (degreeOf)
local notation "x₄" => MvPolynomial.X
local notation "c₄" => MvPolynomial.C
variable {k : Type} [Field k]
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
def drift (ξ r : k) : Form k →+* Form k :=
  MvPolynomial.eval₂Hom c₄ ![x₄ 0 + c₄ ξ, x₄ 1 + c₄ r, x₄ 2, x₄ 3]

theorem drift_degree (ξ r : k) (P : Form k) (i : Fin 4) :
    degreeOf i (drift ξ r P) ≤ degreeOf i P := by
  have hx (j : Fin 4) :
      degreeOf i (![x₄ 0 + c₄ ξ, x₄ 1 + c₄ r, x₄ 2, x₄ 3] j : Form k) ≤
        if i = j then 1 else 0 := by
    fin_cases j
    · apply (MvPolynomial.degreeOf_add_le ..).trans
      simp [MvPolynomial.degreeOf_X]
    · apply (MvPolynomial.degreeOf_add_le ..).trans
      simp [MvPolynomial.degreeOf_X]
    · simp [MvPolynomial.degreeOf_X]
    · simp [MvPolynomial.degreeOf_X]
  conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
  refine (MvPolynomial.degreeOf_sum_le ..).trans (Finset.sup_le fun m hm => ?_)
  rw [drift, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_pow]
  refine (MvPolynomial.degreeOf_C_mul_le ..).trans ((MvPolynomial.degreeOf_prod_le ..).trans ?_)
  apply le_trans (b := ∑ j, m j * (if i = j then 1 else 0))
  · exact Finset.sum_le_sum fun j _ =>
      (MvPolynomial.degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (hx j))
  simpa using MvPolynomial.monomial_le_degreeOf i hm

theorem drift_sized {P : Form k} (ξ r : k) (hp : First.Sized 170 1 1 P) :
    First.Sized 170 1 1 (drift ξ r P) :=
  ⟨(drift_degree ..).trans hp.1, (drift_degree ..).trans hp.2.1, (drift_degree ..).trans hp.2.2⟩

theorem drift_sample (ξ r s t : k) (g : k[X]) (P : Form k) :
    applyTo (taylor ξ g - C r) s t (drift ξ r P) = taylor ξ (First.sample s t g P) := by
  suffices (applyTo (taylor ξ g - C r) s t).comp (drift ξ r) =
      (taylorAlgHom ξ).toRingHom.comp (First.sample s t g) from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [applyTo,drift,First.sample,taylor_C]
  · intro j
    fin_cases j <;> simp [applyTo,drift,First.sample,taylor_C,taylor_X]

theorem physical_prune (Γ : Finset k) {f : k → k} (hf : Function.Injective f)
    {U : k[X]} (hu : U ≠ 0) :
    ∃ Δ ⊆ Γ, Γ.card ≤ Δ.card + U.natDegree ∧ ∀ z ∈ Δ, U.eval (f z) ≠ 0 := by
  classical
  let T := Γ.filter fun z => U.eval (f z) = 0
  have ht : T.card ≤ U.natDegree := by
    rw [← Finset.card_image_of_injective T hf]
    apply card_le_degree_of_subset_roots
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (show y ∈ T.image f from hy)
    exact (mem_roots hu).mpr (Finset.mem_filter.mp hz).2
  have h := Finset.card_sdiff_add_card_eq_card (show T ⊆ Γ from Finset.filter_subset ..)
  refine ⟨Γ \ T, Finset.sdiff_subset, by omega, ?_⟩
  intro z hz he
  exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1, he⟩)

variable {A B A₀ B₀ : Form k} {U V R S : k[X]} {ξ r : k}

private theorem drift_dvd {p q v : k[X]} {n : ℕ} (h : («X»-C ξ)^n ∣ p*q-v) :
    «X»^n ∣ taylor ξ p * taylor ξ q - taylor ξ v := by
  obtain ⟨a,ha⟩ := h
  refine ⟨taylor ξ a, ?_⟩
  rw [← taylor_mul, ← map_sub, ha, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C,
    add_sub_cancel_right]

private theorem drift_solves (ha : BilinearAt ξ U V R S A A₀)
    (hb : BilinearAt ξ U V R S B B₀) {g : k[X]} {z w : k}
    (he : Solves g z w (A,B)) (hu : U.eval z ≠ 0) (hr : R.eval w ≠ 0) (r : k) :
    «X»^132400 ∣
      applyTo (taylor ξ g - C r) (V.eval z / U.eval z) (S.eval w / R.eval w) (drift ξ r B₀) *
        (taylor ξ g - C r).derivative -
      applyTo (taylor ξ g - C r) (V.eval z / U.eval z) (S.eval w / R.eval w) (drift ξ r A₀) := by
  let s := V.eval z / U.eval z
  let t := S.eval w / R.eval w
  let c := U.eval z * R.eval w
  have hc : c ≠ 0 := mul_ne_zero hu hr
  have he' : First.sample z w g A = First.sample z w g B * g.derivative := he.2
  have h : («X»-C ξ)^132400 ∣ C c *
      (First.sample s t g B₀ * g.derivative - First.sample s t g A₀) := by
    have h' := dvd_sub (ha z w g hu hr) (dvd_mul_of_dvd_left (hb z w g hu hr) g.derivative)
    rw [he'] at h'
    convert h' using 1
    unfold c s t
    ring
  have h' := dvd_mul_of_dvd_right h (C c⁻¹)
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h'
  rw [drift_sample, drift_sample, map_sub, derivative_C, sub_zero, ← taylor_derivative]
  exact drift_dvd h'

theorem physical {Γ : Finset k} {g : k → k[X]} {σ : k →+* k}
    (hUV : BasisPair U V) (hRS : BasisPair R S)
    (hA : First.Sized 170 1 1 A₀) (hB : First.Sized 170 1 1 B₀)
    (ha : BilinearAt ξ U V R S A A₀) (hb : BilinearAt ξ U V R S B B₀)
    (he : ∀ z ∈ Γ, Solves (g z) z (σ z) (A,B)) (hr : ∀ z ∈ Γ, (g z).eval ξ = r) :
    ∃ Γ' ⊆ Γ, Γ.card ≤ Γ'.card + 718 ∧
      First.Sized 170 1 1 (drift ξ r B₀) ∧ First.Sized 170 1 1 (drift ξ r A₀) ∧
      ∀ z ∈ Γ', U.eval z ≠ 0 ∧ R.eval (σ z) ≠ 0 ∧ (taylor ξ (g z) - C r).coeff 0 = 0 ∧
      «X»^132400 ∣
        applyTo (taylor ξ (g z) - C r) (V.eval z / U.eval z) (S.eval (σ z) / R.eval (σ z))
          (drift ξ r B₀) * (taylor ξ (g z) - C r).derivative -
        applyTo (taylor ξ (g z) - C r) (V.eval z / U.eval z) (S.eval (σ z) / R.eval (σ z))
          (drift ξ r A₀) := by
  obtain ⟨Δ,hΔ,h₁,hU⟩ := physical_prune Γ Function.injective_id hUV.1
  obtain ⟨Γ',hΓ',h₂,hR⟩ := physical_prune Δ σ.injective hRS.1
  have h₃ := hUV.2.1
  have h₄ := hRS.2.1
  refine ⟨Γ',hΓ'.trans hΔ,by omega,drift_sized _ _ hB,drift_sized _ _ hA,?_⟩
  intro z hz
  have hu := hU z (hΓ' hz)
  have hw := hR z hz
  have hz' := hΔ (hΓ' hz)
  exact ⟨hu,hw,by rw [coeff_sub, taylor_coeff_zero, coeff_C_zero, hr z hz', sub_self],
    drift_solves ha hb (he z hz') hu hw r⟩

private theorem boundary_zero {P : Form k} (hp : ∀ b, Euler.Simple.pick P 0 b = 0) (s t : k) (f : k[X]) :
    (applyTo f s t P).eval 0 = 0 := by
  rw [Euler.Simple.collect P s t f (L := bounds P) (fun _ h => h), eval_finsetSum]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h : x.1 = 0
  · simp [h,hp]
  simp [zero_pow h]

private theorem sample_eval (ξ y z w : k) (A : Form k) :
    (First.sample z w (C y) A).eval ξ = MvPolynomial.eval ![ξ,y,z,w] A := by
  suffices (evalRingHom ξ).comp (First.sample z w (C y)) = MvPolynomial.eval ![ξ,y,z,w]
    from DFunLike.congr_fun this A
  apply MvPolynomial.ringHom_ext
  · intro a; simp [First.sample]
  · intro i; fin_cases i <;> simp [First.sample]

private theorem slice_zero (ha : BilinearAt ξ U V R S A A₀)
    (hp : ∀ b, Euler.Simple.pick (drift ξ r A₀) 0 b = 0)
    (y z w : k) (hu : U.eval z ≠ 0) (hr : R.eval w ≠ 0) :
    MvPolynomial.eval ![ξ,y,z,w] A = 0 := by
  have he := boundary_zero hp (V.eval z / U.eval z) (S.eval w / R.eval w)
    (taylor ξ (C y) - C r)
  rw [drift_sample, ← coeff_zero_eq_eval_zero, taylor_coeff_zero] at he
  have h := dvd_iff_isRoot.mp ((dvd_pow_self _ (show 132400 ≠ 0 by decide)).trans
    (ha z w (C y) hu hr))
  rw [Polynomial.IsRoot, eval_sub, eval_mul, he, mul_zero, sub_zero, sample_eval] at h
  exact h



theorem drift_prime {L : (Form k)[X]} (hL : Irreducible L) (hd : L.natDegree = 1) (ξ : k) :
    ¬(x₄ 0 - c₄ ξ ∣ -(L.coeff 0) ∧ x₄ 0 - c₄ ξ ∣ L.coeff 1) := by
  rintro ⟨ha,hb⟩
  have hu : IsUnit (x₄ (0 : Fin 4) - c₄ ξ) := by
    apply hL.isPrimitive (by omega)
    rw [C_dvd_iff_dvd_coeff]
    intro n
    rcases n with _ | (_ | n)
    · exact dvd_neg.mp ha
    · exact hb
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact dvd_zero _
  have h := hu.map (MvPolynomial.eval fun _ => ξ)
  simp at h

end
section
open MvPolynomial
open scoped Polynomial
variable {k : Type} [Field k]
variable {A B Q T H : Form k}
set_option maxHeartbeats 1800000
def Separated (B : Form k) : Prop :=
  ∃ G J : Form k, B = G * J ∧ degreeOf 2 G = 0 ∧ degreeOf 3 G = 0 ∧ degreeOf 1 J = 0

theorem pair_relPrime {L : Polynomial (Form k)} (hL : Irreducible L) (hd : L.natDegree = 1) :
    IsRelPrime (-(L.coeff 0)) (L.coeff 1) := by
  intro d ha hb
  apply hL.isPrimitive (by omega)
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  rcases i with _ | (_ | i)
  · exact dvd_neg.mp ha
  · exact hb
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact dvd_zero _

private theorem factor_bound {F G : Form k} (hG : G ≠ 0) (hf : F ∣ G) (i : Fin 4) :
    degreeOf i F ≤ degreeOf i G := by
  obtain ⟨H,rfl⟩ := hf
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hG) (right_ne_zero_of_mul hG)]
  exact Nat.le_add_right ..

private theorem derivative_drop [CharP k 2130706433] (hd : degreeOf 1 B ≤ 170)
    (h : B ∣ pderiv 1 B) : degreeOf 1 B = 0 := by
  by_contra hn
  have hp := Nat.pos_of_ne_zero hn
  have hlt : degreeOf 1 (pderiv 1 B) < degreeOf 1 B := by
    apply (degreeOf_lt_iff hp).mpr
    intro m hm
    have hx := mem_support_iff.mp hm
    rw [coeff_pderiv] at hx
    have hm' := mem_support_iff.mpr (left_ne_zero_of_mul hx)
    have hle := monomial_le_degreeOf 1 hm'
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
    exact hle
  have he : pderiv 1 B = 0 := by
    by_contra hh
    exact hlt.not_ge (factor_bound hh h 1)
  apply hn
  refine Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun m hm => ?_)
  by_contra! hpos
  let n := m - Finsupp.single 1 1
  have hm' : n + Finsupp.single 1 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)
  have hk : n 1 + 1 = m 1 := by
    simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using
      congrArg (fun t : Fin 4 →₀ ℕ => t 1) hm'
  have hcast : (m 1 : k) ≠ 0 := by
    intro hh
    have hh' := Nat.le_of_dvd hpos ((CharP.cast_eq_zero_iff k 2130706433 (m 1)).mp hh)
    have hu := (monomial_le_degreeOf 1 hm).trans hd
    omega
  have hz : (pderiv 1 B).coeff n = 0 := by simp [he]
  rw [coeff_pderiv, hm', ← Nat.cast_succ, show (n 1).succ = m 1 from hk] at hz
  exact mul_ne_zero (mem_support_iff.mp hm) hcast hz

private theorem common_pull [CharP k 2130706433] (hH : H ≠ 0) (h₂ : degreeOf 2 H = 0)
    (h₃ : degreeOf 3 H = 0) (hB : B ≠ 0) (hd : degreeOf 1 B ≤ 170)
    (h : B ∣ pderiv 1 B * H) : Separated B := by
  revert hB hd h
  refine (wellFounded_dvdNotUnit (α := Form k)).induction
    (C := fun P => P ≠ 0 → degreeOf 1 P ≤ 170 → P ∣ pderiv 1 P * H → Separated P) B ?_
  intro B ih hB hd h
  by_cases hc : IsRelPrime B H
  · exact ⟨1,B,(one_mul _).symm,degreeOf_one _,degreeOf_one _,
      derivative_drop hd (hc.dvd_of_dvd_mul_right h)⟩
  unfold IsRelPrime at hc
  push Not at hc
  obtain ⟨q,⟨W,hW⟩,hq,hu⟩ := hc
  have hw : W ≠ 0 := fun e => hB (by simp [hW,e])
  have hq' := ne_zero_of_dvd_ne_zero hH hq
  have h' : W ∣ pderiv 1 W * H := by
    rw [hW, pderiv_mul, add_mul, mul_assoc q] at h
    refine (mul_dvd_mul_iff_left hq').mp ((dvd_add_right ?_).mp h)
    rw [mul_right_comm, mul_comm _ H]
    exact mul_dvd_mul (dvd_mul_of_dvd_left hq _) dvd_rfl
  have hw' := factor_bound hB (show W ∣ B by rw [hW]; exact dvd_mul_left ..) 1
  obtain ⟨G,J,he,hg₂,hg₃,hj⟩ :=
    ih W ⟨hw,q,hu,hW.trans (mul_comm ..)⟩ hw (hw'.trans hd) h'
  refine ⟨q*G,J,by rw [hW, he, mul_assoc],?_,?_,hj⟩
  · exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans
      ((Nat.add_le_add (factor_bound hH hq 2) le_rfl).trans (by rw [h₂,hg₂])))
  · exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans
      ((Nat.add_le_add (factor_bound hH hq 3) le_rfl).trans (by rw [h₃,hg₃])))

private theorem wind_entry {u : ℕ → Form k} (hc : IsRelPrime A B)
    (hu : u 3 = 0)
    (he : wind A B * Q = ∑ i ∈ Finset.range 4, u i * A^i * B^(3-i)) :
    B ∣ pderiv 1 B * Q := by
  have hh : B ∣ wind A B * Q := by
    rw [he]
    apply Finset.dvd_sum
    intro i hi
    have him := Finset.mem_range.mp hi
    rcases (show i < 3 ∨ i = 3 by omega) with h|h
    · exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    · simp [h,hu]
  apply hc.symm.dvd_of_dvd_mul_left
  apply hc.symm.dvd_of_dvd_mul_left
  let T := (pderiv 0 A * B - A * pderiv 0 B + pderiv 1 A * A) * Q
  rw [show A * (A * (pderiv 1 B * Q)) = T * B - wind A B * Q by unfold wind T; ring]
  exact dvd_sub (dvd_mul_left ..) hh

theorem separate [CharP k 2130706433] {u v : ℕ → Form k}
    (hc : IsRelPrime A B) (hB : B ≠ 0) (hd : degreeOf 1 B ≤ 170)
    (hQ : Q ≠ 0) (hT : T ≠ 0) (h₃ : degreeOf 3 Q = 0) (h₂ : degreeOf 2 T = 0)
    (hu : u 3 = 0) (hv : v 3 = 0)
    (he : wind A B * Q = ∑ i ∈ Finset.range 4, u i * A^i * B^(3-i))
    (hf : wind A B * T = ∑ i ∈ Finset.range 4, v i * A^i * B^(3-i)) : Separated B := by
  let _ : NormalizedGCDMonoid (Form k) := Classical.choice inferInstance
  have h := dvd_gcd (wind_entry hc hu he) (wind_entry hc hv hf)
  have hn := ne_zero_of_dvd_ne_zero hQ (gcd_dvd_left Q T)
  exact common_pull hn (Nat.eq_zero_of_le_zero ((factor_bound hT (gcd_dvd_right Q T) 2).trans h₂.le))
    (Nat.eq_zero_of_le_zero ((factor_bound hQ (gcd_dvd_left Q T) 3).trans h₃.le)) hB hd
    (h.trans (gcd_mul_left' (pderiv 1 B) Q T).dvd)

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cubic.Fuss
set_option Elab.async false
set_option linter.all false
open MvPolynomial Finset
open QuadTaylor.Euler.Simple
open scoped Classical
section
variable {k : Type} [Field k] {D N : Four k} {m : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
def support (D N : Four k) : Finset Idx :=
  (allSet D N).filter fun u => 2 ≤ ar u + br u ∧ coeffR D N u ≠ 0

theorem support_bound (hd : narrow D) (hn : narrow N) :
    ∀ u∈Fuss.support D N,∀ i, degreeOf i (coeffR D N u) ≤ 1 := by
  intro u _ i
  unfold coeffR
  split
  · exact pick_bound hn _ _ _
  rw [degreeOf_neg]
  exact pick_bound hd _ _ _

theorem source (u : Idx) (hu : u∈Fuss.support D N) :
    2 ≤ ar u + br u ∧ coeffR D N u ≠ 0 ∧
    ((cr u=0 ∧ coeffR D N u = pick N (ar u) (br u)) ∨
     (cr u=1 ∧ coeffR D N u = -pick D (ar u) (br u))) := by
  obtain ⟨h,h₁,h₂⟩ := mem_filter.mp hu
  refine ⟨h₁,h₂,?_⟩
  have hc := (mem_product.mp h).2
  simp only [mem_insert,mem_singleton] at hc
  rcases (show cr u=0 ∨ cr u=1 from hc) with e|e
  · exact Or.inl ⟨e,by simp [coeffR,e]⟩
  · exact Or.inr ⟨e,by simp [coeffR,e]⟩

theorem pick_support {a b : ℕ} (h : pick D a b ≠ 0) : (a,b) ∈ bounds D := by
  by_contra hh
  apply h
  apply sum_eq_zero
  intro q hq
  refine if_neg (fun he => hh ?_)
  exact mem_image.mpr ⟨q,hq,Prod.ext he.1 he.2⟩

theorem le_width {a b : ℕ} (h : pick D a b ≠ 0) : b ≤ degreeOf 1 D := by
  obtain ⟨q,hq,hq'⟩ := mem_image.mp (pick_support h)
  have hb : q 1=b := congrArg Prod.snd hq'
  exact hb ▸ monomial_le_degreeOf 1 hq

theorem main_coeff (D N : Four k) (m : ℕ) :
    coeffR D N ((0,m),1) = -pick D 0 m := by simp [coeffR,ar,br,cr]

theorem valid {N : Four k} (hd : degreeOf 1 D ≤ 170) (hlo : 2≤m)
    (hm : pick D 0 m ≠ 0) (hl : ∀ b<m, pick D 0 b=0) :
    Valid (Fuss.support D N) ar br cr m ((0,m),1) := by
  refine ⟨⟨hlo,(le_width hm).trans hd⟩,?_,⟨?_,rfl,rfl,rfl⟩,?_⟩
  · intro u hu
    obtain ⟨ha,_,hc⟩ := source _ hu
    exact ⟨ha,hc.elim (fun e => e.1.trans_le Dp) (fun e => e.1.le)⟩
  · refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,by simp⟩,?_,?_⟩
    · simp [plane,pick_support hm]
    · simpa [ar,br] using hlo
    · simpa only [main_coeff,neg_ne_zero] using hm
  · intro u hu hu₀ ha hc
    have hn := (source _ hu).2.1
    by_contra! hh
    rcases hh.eq_or_lt with he|he
    · exact hu₀ (Prod.ext (Prod.ext ha he) hc)
    simp [coeffR,hc,ha,hl _ he] at hn

theorem find_main (hd : degreeOf 1 D ≤ 170) (h₀ : pick D 0 0=0)
    (h₁ : pick D 0 1=0) (hne : ∃ b, pick D 0 b ≠ 0) :
    ∃ m : ℕ, 2≤m ∧ m≤170 ∧ pick D 0 m ≠ 0 ∧ ∀ b<m,pick D 0 b=0 := by
  let m := Nat.find hne
  have hm : pick D 0 m ≠ 0 := Nat.find_spec hne
  refine ⟨m,?_,(le_width hm).trans hd,hm,fun b hb => ?_⟩
  · by_contra! hl
    rcases (show m=0 ∨ m=1 by omega) with h|h
    · exact hm (by rw [h,h₀])
    exact hm (by rw [h,h₁])
  exact not_not.mp (Nat.find_min hne hb)

end
section
variable {k : Type} [Field k] {D : Four k}
set_option maxHeartbeats 1500000
def attach (k : Type) [Field k] : Grid.Bi k →+* Four k :=
  eval₂Hom C ![«X» 2,«X» 3]

theorem reassemble (D : Four k) :
    D = ∑ p∈bounds D,Fuss.attach k (pick D p.1 p.2) * «X» 0^p.1 * «X» 1^p.2 := by
  conv_lhs => rw [D.as_sum]
  simp only [pick,map_sum,sum_mul]
  rw [sum_comm (s:=bounds D)]
  refine sum_congr rfl fun q hq => ?_
  have hm : (q 0,q 1) ∈ bounds D := mem_image.mpr ⟨q,hq,rfl⟩
  rw [sum_eq_single_of_mem (q 0,q 1) hm]
  · rw [if_pos (by simp),monomial_eq,Finsupp.prod_pow,Fin.prod_univ_four]
    simp [Fuss.attach]
    ring
  intro p _ hp
  rw [if_neg (fun h => hp (Prod.ext h.1.symm h.2.symm)),map_zero,zero_mul,zero_mul]

theorem pick_mul_X (D : Four k) (a b : ℕ) :
    pick («X» 0 * D) (a+1) b = pick D a b := by
  rw [pick,pick,support_X_mul,sum_map]
  refine sum_congr rfl fun q _ => ?_
  change (if (Finsupp.single (0:Fin 4) (1:ℕ) + q) 0 = a+1 ∧
      (Finsupp.single (0:Fin 4) (1:ℕ) + q) 1 = b then
    (C ((«X» 0 * D).coeff (Finsupp.single (0:Fin 4) (1:ℕ) + q)) : Grid.Bi k) * «X» 0^(Finsupp.single (0:Fin 4) (1:ℕ) + q) 2 *
      «X» 1^(Finsupp.single (0:Fin 4) (1:ℕ) + q) 3 else 0) = _
  simp [Finsupp.single_apply,Nat.add_comm 1]

theorem remove_t (hd : narrow D) (h : ∀ b,pick D 0 b=0) :
    ∃ D' : Four k, D = «X» 0 * D' ∧ narrow D' ∧
      (∀ i, degreeOf i D' ≤ degreeOf i D) ∧ ∀ i b, pick D' i b = pick D (i+1) b := by
  have hh : «X» 0 ∣ D := by
    rw [reassemble D]
    refine Finset.dvd_sum fun p _ => ?_
    by_cases he : p.1=0
    · simp [he,h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ he) _) _
  obtain ⟨D',hD⟩ := hh
  have hw (i : Fin 4) : degreeOf i D' ≤ degreeOf i D := by
    by_cases h' : D'=0
    · simp [h']
    rw [hD,degreeOf_mul_eq (X_ne_zero _) h']
    exact Nat.le_add_left _ _
  exact ⟨D',hD,⟨(hw 2).trans hd.1,(hw 3).trans hd.2⟩,hw,fun i b => by
    rw [hD,pick_mul_X]⟩

end
end Aster71.Plane.Cubic.Fuss
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) k[X]}
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
local notation "R₁" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* R₁)
local notation "ip" => (algebraMap K[X] R₁)
variable {m : Form k →+* K} {i j : Fin 4} {L : (Form k)[X]} {R S : Form k}
local notation "ι₁" => (m.comp c₀)
local notation "ξ₁" => (m (y₀ 0))
local notation "γ₁" => (m (y₀ 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
theorem inspect [Infinite k] (ι : k →+* K) {A B : K[X]}
    (h : ∃ i j : ℕ, A.coeff i * B.coeff j ≠ A.coeff j * B.coeff i) :
    ∃ v w : k, A.eval (ι v)*B.eval (ι w)≠ A.eval (ι w)*B.eval (ι v) := by
  by_contra! he
  have aux (a : k) : A*C (B.eval (ι a))=C (A.eval (ι a))*B := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective ι.injective).mono
    rintro _ ⟨x,rfl⟩
    simp only [Set.mem_setOf_eq,eval_mul,eval_C]
    exact he x a
  obtain ⟨n,q,h⟩ := h
  have hp : C (A.coeff n)*B=A*C (B.coeff n) := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective ι.injective).mono
    rintro _ ⟨x,rfl⟩
    simp only [Set.mem_setOf_eq,eval_mul,eval_C]
    simpa only [coeff_mul_C,coeff_C_mul] using congrArg (fun p : K[X] => p.coeff n) (aux x)
  apply h
  simpa only [coeff_mul_C,coeff_C_mul] using congrArg (fun p : K[X] => p.coeff q) hp

theorem loom_line (i : Fin 4) (hi : i=2 ∨ i=3)
    (v : k) (P : Form k) :
    row m i (loom i v P) = Label.strand ι₁ ξ₁ γ₁ (ι₁ v) P := by
  suffices (row m i).comp (loom i v)=Label.strand ι₁ ξ₁ γ₁ (ι₁ v) from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro c;simp [row,loom,Label.strand]
  intro j
  rcases hi with rfl|rfl <;> fin_cases j <;> simp [row,loom,Label.strand]

theorem lift_mem (U a b : K[X]) : lift_line U a b ∈ Submodule.span K {a,b} := by
  rw [lift_line,C_mul',C_mul']
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem scale_gold {ι : k →+* K} {ξ y : K} {l : RatFunc K} {D A B : K[X]}
    {e : K} (he : (coef H (curve ι ξ y 0 0)).e=C e)
    (he' : e≠0) (hn : ip (Label.strand ι ξ y 0 Q)≠0)
    (ht : goldN ι ξ y P Q H = D.map cc+A.map cc*C l+B.map cc*C l⁻¹) (v : K) :
    ip (Label.strand ι ξ y v P) = ip (Label.strand ι ξ y 0 Q) *
      (cc (D.eval v/e^2)+cc (A.eval v/e^2)*l+cc (B.eval v/e^2)*l⁻¹) := by
  have hv := congrArg (eval (cc v)) ht
  rw [goldN,he,map_C,eval_mul,eval_pow,eval_C,eval_mul,eval_C,gen_eval] at hv
  simp only [eval_mul,eval_add,eval_map_apply,eval_C] at hv
  have hne := (map_ne_zero_iff cc (cc).injective).mpr he'
  rw [map_div₀,map_div₀,map_div₀,map_pow]
  have hdiv (b c d w : R₁) (hw : w≠0) :
      b/w+c/w*l+d/w*l⁻¹ = (b+c*l+d*l⁻¹)/w := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,←add_div]
  rw [hdiv _ _ _ _ (pow_ne_zero 2 hne),←hv,mul_div_cancel_left₀ _ (pow_ne_zero 2 hne),
    mul_inv_cancel_left₀ hn]

end
section
open Polynomial
open Submodule (span)
variable {K : Type} [Field K] {l : RatFunc K}
local notation "ip" => algebraMap (Polynomial K) (RatFunc K)
local notation "cc" => RatFunc.C (K:=K)
set_option maxHeartbeats 750000
private theorem laurent (hl : ¬IsAlgebraic K l) (hn : l≠0)
    (D A B : K) (he : cc D + cc A*l + cc B*l⁻¹ = 0) : D=0 ∧ A=0 ∧ B=0 := by
  let P : Polynomial K := Polynomial.C A * Polynomial.X^2 +
    Polynomial.C D * Polynomial.X + Polynomial.C B
  have hz : P = 0 := by
    apply transcendental_iff.mp hl
    simp only [P, map_add, map_mul, map_pow, aeval_X, aeval_C, RatFunc.algebraMap_eq_C]
    have hb : cc B*l⁻¹*l = cc B := by rw [mul_assoc,inv_mul_cancel₀ hn,mul_one]
    linear_combination l * he - hb
  have h (i : ℕ) := congrArg (fun Q : Polynomial K => Q.coeff i) hz
  refine ⟨?_,?_,?_⟩
  · simpa only [P,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero,
      ↓reduceIte,zero_add,add_zero,Nat.one_ne_zero,show (1:ℕ)≠2 by decide] using h 1
  · simpa only [P,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero,
      ↓reduceIte,zero_add,add_zero,show (2:ℕ)≠1 by decide,show (2:ℕ)≠0 by decide] using h 2
  · simpa only [P,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero,
      ↓reduceIte,zero_add,add_zero,Nat.zero_ne_one,show (0:ℕ)≠2 by decide] using h 0

variable {D₁ A₁ B₁ D₂ A₂ B₂ : K}

private theorem independent_rows (hl : ¬IsAlgebraic K l) (hn : l≠0)
    {q p₁ p₂ : RatFunc K} (hq : q≠0)
    (h₁ : p₁=q*(cc D₁+cc A₁*l+cc B₁*l⁻¹))
    (h₂ : p₂=q*(cc D₂+cc A₂*l+cc B₂*l⁻¹))
    (hd : A₁*B₂≠A₂*B₁) :
    LinearIndependent K ![q,p₁,p₂] := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  rw [Fin.sum_univ_three] at hf
  change f 0 • q + f 1 • p₁ + f 2 • p₂ = 0 at hf
  simp only [RatFunc.smul_eq_C_mul, h₁, h₂] at hf
  have hc : cc (f 0+f 1*D₁+f 2*D₂) +
      cc (f 1*A₁+f 2*A₂)*l + cc (f 1*B₁+f 2*B₂)*l⁻¹ = 0 := by
    apply mul_left_cancel₀ hq
    simp only [mul_zero,map_add,map_mul]
    linear_combination hf
  obtain ⟨h₀,ha,hb⟩ := laurent hl hn _ _ _ hc
  have h₁' : f 1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
    linear_combination B₂ * ha - A₂ * hb
  have h₂' : f 2=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
    linear_combination A₁ * hb - B₁ * ha
  have h₀' : f 0=0 := by simpa [h₁',h₂'] using h₀
  fin_cases i
  · exact h₀'
  · exact h₁'
  · exact h₂'

private theorem triple_range {M : Type} (x y z : M) : Set.range ![x,y,z] = {x,y,z} := by
  rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union]

private theorem triple_bound (x y z : Polynomial K) :
    Module.finrank K (span K {x,y,z}) ≤ 3 := by
  have hh := finrank_range_le_card (R:=K) ![x,y,z]
  rw [triple_range, Fintype.card_fin] at hh
  exact hh

variable {a b u v q p₁ p₂ : Polynomial K}

private theorem pair_product (hu : u ∈ span K ({a,b} : Set (Polynomial K)))
    (hv : v ∈ span K ({a,b} : Set (Polynomial K))) :
    u*v ∈ span K ({a^2,a*b,b^2} : Set (Polynomial K)) := by
  obtain ⟨s,t,he⟩ := Submodule.mem_span_pair.mp hu
  obtain ⟨x,y,hf⟩ := Submodule.mem_span_pair.mp hv
  refine Submodule.mem_span_triple.mpr ⟨s*x,s*y+t*x,t*y,?_⟩
  rw [← he, ← hf]
  simp only [Polynomial.smul_eq_C_mul,map_add,map_mul]
  ring

private theorem three_span {r : RatFunc K} (hl : l ≠ 0)
    (hlv : l*ip u = ip v) (hqr : r*(ip u*ip v) = ip q)
    (hu : u ∈ span K ({a,b} : Set (Polynomial K)))
    (hv : v ∈ span K ({a,b} : Set (Polynomial K)))
    (D A B : K) :
    ∃ t ∈ span K ({a^2,a*b,b^2} : Set (Polynomial K)),
      r * ip t = ip q * (cc D+cc A*l+cc B*l⁻¹) := by
  let T := span K ({a^2,a*b,b^2} : Set (Polynomial K))
  refine ⟨D • (u*v) + A • (v*v) + B • (u*u),
    T.add_mem (T.add_mem (T.smul_mem _ (pair_product hu hv)) (T.smul_mem _ (pair_product hv hv)))
      (T.smul_mem _ (pair_product hu hu)), ?_⟩
  simp only [Polynomial.smul_eq_C_mul,map_add,map_mul,RatFunc.algebraMap_C]
  rw [← hqr, ← hlv]
  have ha : l*l⁻¹=1 := mul_inv_cancel₀ hl
  linear_combination - (r * ip u ^ 2 * cc B) * ha


theorem row_basis (hl : ¬IsAlgebraic K l) (hu : ip u ≠ 0) (hlv : l * ip u = ip v)
    (hua : u ∈ span K ({a,b} : Set (Polynomial K)))
    (hvb : v ∈ span K ({a,b} : Set (Polynomial K))) (hq : ip q ≠ 0)
    (h₁ : ip p₁ = ip q * (cc D₁+cc A₁*l+cc B₁*l⁻¹))
    (h₂ : ip p₂ = ip q * (cc D₂+cc A₂*l+cc B₂*l⁻¹))
    (hd : A₁*B₂ ≠ A₂*B₁) :
    Module.finrank K (span K ({q,p₁,p₂} : Set (Polynomial K))) = 3 ∧
    ∃ r : RatFunc K, r ≠ 0 ∧
      (∀ s ∈ span K ({q,p₁,p₂} : Set (Polynomial K)),
        ∃ t ∈ span K ({a^2,a*b,b^2} : Set (Polynomial K)), ip s = r * ip t) ∧
      (∀ t ∈ span K ({a^2,a*b,b^2} : Set (Polynomial K)),
        ∃ s ∈ span K ({q,p₁,p₂} : Set (Polynomial K)), ip s = r * ip t) := by
  classical
  have hn : l ≠ 0 := by
    intro h
    apply hl
    rw [h]
    exact isAlgebraic_zero
  have hv : ip v ≠ 0 := hlv ▸ mul_ne_zero hn hu
  let r := ip q / (ip u*ip v)
  have hr : r ≠ 0 := div_ne_zero hq (mul_ne_zero hu hv)
  have hqr : r*(ip u*ip v) = ip q := div_mul_cancel₀ _ (mul_ne_zero hu hv)
  let W := span K ({q,p₁,p₂} : Set (Polynomial K))
  let T := span K ({a^2,a*b,b^2} : Set (Polynomial K))
  let f : Polynomial K →ₗ[K] RatFunc K :=
    (IsScalarTower.toAlgHom K (Polynomial K) (RatFunc K)).toLinearMap
  let g : Polynomial K →ₗ[K] RatFunc K := (LinearMap.mulLeft K r).comp f
  have : Module.Finite K W := Module.Finite.span_of_finite K (Set.toFinite _)
  have : Module.Finite K T := Module.Finite.span_of_finite K (Set.toFinite _)
  have hm : Module.finrank K (W.map f) = 3 := by
    have hh := finrank_span_eq_card (independent_rows hl hn hq h₁ h₂ hd)
    rw [triple_range,Fintype.card_fin] at hh
    unfold W
    rw [Submodule.map_span, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_singleton]
    exact hh
  have hw : Module.finrank K W = 3 :=
    le_antisymm (triple_bound q p₁ p₂) (hm ▸ Submodule.finrank_map_le f W)
  have hle : W.map f ≤ T.map g := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    intro w hw'
    rcases Set.mem_insert_iff.mp hw' with rfl|hw'
    · exact ⟨u*v,pair_product hua hvb,(by change r*ip (u*v) = ip w; rw [map_mul,hqr])⟩
    rcases Set.mem_insert_iff.mp hw' with rfl|hw'
    · obtain ⟨t,ht,he⟩ := three_span hn hlv hqr hua hvb D₁ A₁ B₁
      exact ⟨t,ht,he.trans h₁.symm⟩
    obtain rfl := Set.mem_singleton_iff.mp hw'
    obtain ⟨t,ht,he⟩ := three_span hn hlv hqr hua hvb D₂ A₂ B₂
    exact ⟨t,ht,he.trans h₂.symm⟩
  have heq : W.map f = T.map g := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [hm]
    exact (Submodule.finrank_map_le g T).trans (triple_bound _ _ _)
  refine ⟨hw,r,hr,?_,?_⟩
  · intro s hs
    obtain ⟨t,ht,hst⟩ := hle (show f s ∈ W.map f from ⟨s,hs,rfl⟩)
    exact ⟨t,ht,hst.symm⟩
  · intro t ht
    have h : g t ∈ T.map g := ⟨t,ht,rfl⟩
    rw [← heq] at h
    exact h

end
section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) k[X]}
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
section
local notation "R₁" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* R₁)
local notation "ip" => (algebraMap K[X] R₁)
variable {m : Form k →+* K} {i j : Fin 4} {L : (Form k)[X]} {R S : Form k}
local notation "ι₁" => (m.comp c₀)
local notation "ξ₁" => (m (y₀ 0))
local notation "γ₁" => (m (y₀ 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
section
def three_space (m : Form k →+* K) (i : Fin 4) (P Q : Form k) : Prop :=
  ∃ W : Submodule K K[X], Module.Finite K W ∧ Module.finrank K W ≤ 3 ∧
    ∀ R ∈ ({P,Q} : Set (Form k)), ∀ v : k, row m i (loom i v R) ∈ W ∧
      ∀ j, j≠i → row m i (pderiv j (loom i v R)) ∈ W

theorem row_project {q u v A B : Form k} {l : RatFunc K} {r s : K[X]}
    {d₁ a₁ b₁ d₂ a₂ b₂ : K}
    (hm : Function.Injective m) (hc : IsCoprime (row m i A) (row m i B))
    (hl : ¬IsAlgebraic K l) (hr : ip r≠0) (hrs : l*ip r=ip s)
    (hra : r ∈ Submodule.span K {row m i A,row m i B})
    (hsa : s ∈ Submodule.span K {row m i A,row m i B})
    (hq : ip (row m i q)≠0)
    (h₁ : ip (row m i u)=ip (row m i q)*(cc d₁+cc a₁*l+cc b₁*l⁻¹))
    (h₂ : ip (row m i v)=ip (row m i q)*(cc d₂+cc a₂*l+cc b₂*l⁻¹))
    (hd : a₁*b₂≠a₂*b₁) {W : Submodule K K[X]}
    [Module.Finite K W] (hw : Module.finrank K W ≤ 3)
    (hQ : row m i q ∈ W ∧ ∀ j,j≠i → row m i (pderiv j q) ∈ W)
    (hU : row m i u ∈ W ∧ ∀ j,j≠i → row m i (pderiv j u) ∈ W)
    (hV : row m i v ∈ W ∧ ∀ j,j≠i → row m i (pderiv j v) ∈ W) :
    RowStable m i A B := by
  obtain ⟨hf,t,hn,he,ht⟩ := row_basis hl hr hrs hra hsa hq h₁ h₂ hd
  have hh : Submodule.span K {row m i q,row m i u,row m i v}=W := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) (by rw [hf];exact hw)
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl
    · exact hQ.1
    · exact hU.1
    · exact hV.1
  intro j hj
  rw [hh] at he ht
  exact stream hm hj hc hn hh.symm (hQ.2 _ hj) (hU.2 _ hj) (hV.2 _ hj) he ht

theorem row_square [Infinite k]
    (hm : Function.Injective m) (hi : i=2 ∨ i=3)
    (hpr : Irreducible L) (hL : L.natDegree=1)
    (hw : three_space m i P Q)
    {D A B : K[X]} {e : K} {l : RatFunc K}
    (he : (c₁).e=C e) (he' : e≠0)
    (hq : ip (Label.strand ι₁ ξ₁ γ₁ 0 Q)≠0)
    (hp : goldN ι₁ ξ₁ γ₁ P Q H=D.map cc+A.map cc*C l+B.map cc*C l⁻¹)
    (hd : ∃ a b : ℕ,A.coeff a*B.coeff b ≠ A.coeff b*B.coeff a)
    (hl : ¬IsAlgebraic K l)
    {r s : K[X]} (hr : ip r≠0) (hrs : l*ip r=ip s)
    (hra : r ∈ Submodule.span K {row m i (pair L).1,row m i (pair L).2})
    (hsa : s ∈ Submodule.span K {row m i (pair L).1,row m i (pair L).2}) :
    RowStable m i (pair L).1 (pair L).2 := by
  obtain ⟨v,w,hvw⟩ := inspect ι₁ hd
  obtain ⟨W,hf,hk,hs⟩ := hw
  have hq' : ip (row m i (loom i 0 Q))≠0 := by rw [loom_line i hi,map_zero];exact hq
  have hv (z : k) :
      ip (row m i (loom i z P)) = ip (row m i (loom i 0 Q)) *
        (cc (D.eval (ι₁ z)/e^2)+cc (A.eval (ι₁ z)/e^2)*l+cc (B.eval (ι₁ z)/e^2)*l⁻¹) := by
    rw [loom_line i hi,loom_line i hi,map_zero]
    exact scale_gold he he' hq hp _
  have hd' : A.eval (ι₁ v)/e^2*(B.eval (ι₁ w)/e^2) ≠ A.eval (ι₁ w)/e^2*(B.eval (ι₁ v)/e^2) := by
    rw [div_mul_div_comm,div_mul_div_comm]
    exact fun h => hvw ((div_left_inj' (mul_ne_zero (pow_ne_zero 2 he') (pow_ne_zero 2 he'))).mp h)
  exact row_project hm (row_coprime hpr hL m hm i).symm hl hr hrs hra hsa hq' (hv v)
    (hv w) hd' hk (hs Q (by simp) 0) (hs P (by simp) v) (hs P (by simp) w)

end
section
theorem arc [Infinite k] (hm : Function.Injective m)
    (hi : i=2 ∨ i=3) (hj : j≠i)
    (hpr : Irreducible L) (hL : L.natDegree=1)
    (hw : three_space m i P Q)
    {x e : K} {l : RatFunc K} {A B A' B' D U V : K[X]}
    (he : (c₁).e=C e) (he' : e≠0)
    (hq : ip (Label.strand ι₁ ξ₁ γ₁ 0 Q)≠0)
    (hp : goldN ι₁ ξ₁ γ₁ P Q H=D.map cc+A.map cc*C l+B.map cc*C l⁻¹)
    (hd : ∃ a b : ℕ,A.coeff a*B.coeff b ≠ A.coeff b*B.coeff a)
    (hl : ¬IsAlgebraic K l) (hs : Landing (m (y₀ i)) l 1)
    (ht : Landing (m (y₀ i)) (rootAt m i L) x)
    (hb : retrace m i (pair L).2≠0)
    (hu : U.natDegree=1) (hv : V.natDegree=1)
    (h₁ : A*V=A'*U) (h₂ : B*U=B'*V) (h₃ : U.eval x=V.eval x)
    (h₄ : U.eval x≠0) (h₅ : A.eval x≠B.eval x)
    (hval : (goldN ι₁ ξ₁ γ₁ P Q H).eval (rootAt m i L) =
        ((D+A'+B').map cc).eval (rootAt m i L)) :
    RowStable m i (pair L).1 (pair L).2 := by
  let a := row m i (pair L).1
  let b := row m i (pair L).2
  have hb' : ip b≠0 := hb
  rw [hp] at hval
  have hy := select_cross ht hs h₁ h₂ h₃ h₄ h₅ hval
  have hj := scale_lift (a:=a) hb' hu hv hy
  have hr : ip (lift_line U a b)≠0 := by
    rw [←eval_lift hb' hu]
    exact mul_ne_zero ((ht.val U).nz h₄) hb'
  exact row_square hm hi hpr hL hw he he' hq hp hd hl hr hj (lift_mem U a b) (lift_mem V a b)

theorem flight [Infinite k] (hm : Function.Injective m) (hi : i=2 ∨ i=3) (hj : j≠i)
    (hpr : Irreducible L) (hL : L.natDegree=1)
    (hw : three_space m i P Q)
    {x s t α β : K} (hs : s=m (y₀ i)) (ht : t=m (y₀ j))
    (p : Ticket ι₁ ξ₁ γ₁ s α P Q H) (q : Ticket ι₁ ξ₁ γ₁ t β R S H)
    (hQ : degreeOf 2 Q=0) (hz : degreeOf 3 Q≤359) {v : K} {a b : k}
    (he : eval₂Hom ι₁ ![ξ₁,γ₁,v,s] (part H 2 1)≠0)
    (hvar : eval₂Hom ι₁ ![ξ₁,γ₁,v,s] (wedge P Q a b)≠0)
    (r : Roots c₁) {A B A' B' U V : K[X]} {l : RatFunc K}
    (hp : Realizes (p.orbit hQ hz v a b he hvar) r A B l)
    (hq : q.point.N=r.D+A'+B')
    (hd : ∃ a b : ℕ,A.coeff a*B.coeff b ≠ A.coeff b*B.coeff a)
    (hn : m (pair L).2≠0) (ha : m (pair L).1=m (pair L).2*x)
    (hdiv : L ∣ pack i P * pack j S - pack j R * pack i Q)
    (hu : U.natDegree=1) (hv : V.natDegree=1)
    (h₁ : A*V=A'*U) (h₂ : B*U=B'*V) (h₃ : U.eval x=V.eval x)
    (h₄ : U.eval x≠0) (h₅ : A.eval x≠B.eval x) :
    RowStable m i (pair L).1 (pair L).2 := by
  subst s t
  obtain ⟨hy,hb⟩ := follow hn ha i
  have hval := link_ratio (rootAt m i L) p q hQ (link_here hi hj hL hb hdiv)
  rw [hq] at hval
  have hc : (c₁).e=C ((c₁).e.coeff 0) :=
    eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (small_curve ι₁ ξ₁ γ₁ 0 0 p.weight).he)
  have hc' : (c₁).e.coeff 0≠0 := by
    have h : (curve ι₁ ξ₁ γ₁ 0 (m (y₀ i)) (part H 2 1)).eval v≠0 := by
      rw [curve_eval,add_zero];exact he
    rw [curve_part ι₁ ξ₁ γ₁ 0 (m (y₀ i)) 0] at h
    change (c₁).e.eval v≠0 at h
    rwa [hc,eval_C] at h
  have hd₀ := (Landing.poly (m (y₀ i)) (Label.strand ι₁ ξ₁ γ₁ 0 Q)).nz
    (by rw [const_ratio p hQ];exact p.nq)
  have hl : Landing (m (y₀ i)) l 1 := by
    obtain ⟨u,w,-,-,h₀,h₆,h₇⟩ := hp.2.2.2.2
    rw [h₇]
    exact Landing.frac (h₆ ▸ h₀) (h₆.trans (mul_one _).symm)
  exact arc hm hi hj hpr hL hw hc hc' hd₀ hp.1.1 hd hp.2.2.2.1 hl hy hb hu hv h₁ h₂ h₃ h₄ h₅ hval

end
end
section
variable {ι : k →+* K} {ξ y s x : K} {σ : k →+* k} {τ : K →+* K}
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
theorem signal (c : Contest ι ξ y s x σ τ P Q H) :
    eval₂Hom ι ![ξ,y,τ c.v,τ s] (part H 2 1) ≠ 0 ∧
    eval₂Hom ι ![ξ,y,τ c.v,τ s] (wedge (MvPolynomial.map σ P)
      (MvPolynomial.map σ Q) (σ c.a) (σ c.b)) ≠ 0 := by
  have hm (a : k) (F : Form k) :
      eval₂Hom ι ![ξ,y,τ c.v,ι (σ a)] (MvPolynomial.map σ F) =
        τ (eval₂Hom ι ![ξ,y,c.v,ι a] F) := by
    have hh := project_curve ι ξ y 0 (ι a) σ τ c.hτ c.hξ c.hy F
    rw [map_zero,c.hτ] at hh
    have hu := congrArg (eval (τ c.v)) hh
    rwa [curve_eval,add_zero,eval_map_apply,curve_eval,add_zero] at hu
  constructor
  · have h : (curve ι ξ y 0 s (part H 2 1)).eval c.v≠0 := by
      rw [curve_eval,add_zero];exact c.he
    rw [curve_part ι ξ y 0 s 0] at h
    have he : (curve ι ξ y 0 0 (part H 2 1)).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (small_curve ι ξ y 0 0 c.p.weight).he
    have hf : (curve ι ξ y 0 (τ s) (part H 2 1)).eval (τ c.v) ≠ 0 := by
      rw [curve_part ι ξ y 0 (τ s) 0,eq_C_of_natDegree_eq_zero he,eval_C]
      rwa [eq_C_of_natDegree_eq_zero he,eval_C] at h
    rwa [curve_eval,add_zero] at hf
  have hh := (map_ne_zero_iff τ τ.injective).mpr c.hv
  simp only [wedge,map_sub,map_mul,Label.eval_fixed,hm] at hh ⊢
  exact hh

theorem alternate [Infinite K] [CharP K 2130706433] (c : Contest ι ξ y s x σ τ P Q H)
    (hQ : degreeOf 2 (MvPolynomial.map σ Q)=0)
    (hz : degreeOf 3 (MvPolynomial.map σ Q) ≤ 359) :
    ∃ l, Realizes (c.q.orbit hQ hz (τ c.v) (σ c.a) (σ c.b)
      (signal c).1 (signal c).2) c.r c.f.A' c.f.B' l := by
  refine realize _ c.r c.f.right ?_
  have hh : c.p.point.Y.eval x=c.q.point.Y.eval x := by
    rw [c.f.left.2.2,c.f.right.2.2,c.f.left.2.1,c.f.right.2.1]
    simp only [eval_mul,eval_sub,eval_add,c.f.meetA,c.f.meetB]
  intro h
  apply c.hyx
  rw [hh,h,eval_zero]

theorem opposite (c : Contest ι ξ y s x σ τ P Q H) :
    ∃ a b : ℕ,c.f.A'.coeff a*c.f.B'.coeff b ≠ c.f.A'.coeff b*c.f.B'.coeff a := by
  obtain ⟨a,b,h⟩ := c.f.distinct
  refine ⟨a,b,fun he => h (τ.injective ?_)⟩
  have hu (n : ℕ) : τ (c.f.A.coeff n)=c.d^2*c.f.A'.coeff n := by
    rw [←coeff_map,c.f.shiftA,coeff_C_mul]
  have hv (n : ℕ) : τ (c.f.B.coeff n)=c.d^2*c.f.B'.coeff n := by
    rw [←coeff_map,c.f.shiftB,coeff_C_mul]
  rw [map_mul,map_mul,hu,hu,hv,hv]
  linear_combination c.d^4*he

end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.LocalRow
set_option Elab.async false
set_option linter.all false
open Polynomial
open MvPolynomial (pderiv pderiv_mul pderiv_C degreeOf)
local notation "R₄" => MvPolynomial (Fin 4)
local notation "x₄" => MvPolynomial.X
local notation "c₄" => MvPolynomial.C
variable {k K : Type} [Field k] [Field K] {i j : Fin 4} {A B D : R₄ k} {m : R₄ k →+* K}
set_option maxHeartbeats 1500000
def pin (i : Fin 4) (z : k) : R₄ k →+* R₄ k :=
  MvPolynomial.eval₂Hom c₄ (fun l => if l=i then c₄ z else x₄ l)

theorem dpin (h : j ≠ i) (z : k) (D : R₄ k) :
    pderiv j (pin i z D) = pin i z (pderiv j D) := by
  have hx (l : Fin 4) : pderiv j (pin i z (x₄ l)) = pin i z (pderiv j (x₄ l)) := by
    by_cases hl : l=i
    · subst l
      simp [pin,h,Ne.symm h]
    by_cases hj : l=j
    · subst l
      simp [pin,h]
    simp [pin,hl,hj]
  induction D using MvPolynomial.induction_on with
  | C a => simp [pin]
  | add _ _ hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | mul_X _ l hf => rw [map_mul,pderiv_mul,hf,hx,pderiv_mul,map_add,map_mul,map_mul]

theorem pin_row (m : R₄ k →+* K) (i : Fin 4) (z : k) (D : R₄ k) :
    (row m i D).eval (m (c₄ z)) = m (pin i z D) := by
  suffices (evalRingHom (m (c₄ z))).comp (row m i) = m.comp (pin i z) from
    DFunLike.congr_fun this D
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [pin,row]
  · intro l
    by_cases h : l=i <;> simp [pin,row,h]

def InPlane (m : R₄ k →+* K) (i : Fin 4) (A B D : R₄ k) : Prop :=
  ∃ a b : K, ∀ z : k, m (pin i z D) = a*m (pin i z A) + b*m (pin i z B)

theorem inPlane_of_span (h : row m i D ∈ Submodule.span K {row m i A,row m i B}) :
    InPlane m i A B D := by
  obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp h
  refine ⟨a,b,fun z => ?_⟩
  have h' := congrArg (eval (m (c₄ z))) he.symm
  simpa only [eval_add,eval_smul,smul_eq_mul,pin_row] using h'

private theorem descend {ι R : Type} [CommRing R] [Nontrivial R]
    (f : R →+* K) (hf : Function.Injective f) (u v w : ι → R)
    (a b : K) (h : ∀ z, f (w z) = a*f (u z) + b*f (v z)) :
    ∃ H P Q : R, H ≠ 0 ∧ ∀ z, H*w z = P*u z + Q*v z := by
  by_cases hr : ∃ c d, u c*v d-u d*v c ≠ 0
  · obtain ⟨c,d,hd⟩ := hr
    refine ⟨_,w c*v d-w d*v c,u c*w d-u d*w c,hd,fun z => hf ?_⟩
    simp only [map_sub,map_add,map_mul,h]
    ring
  push Not at hr
  by_cases hu : ∃ c, u c ≠ 0
  · obtain ⟨c,hc⟩ := hu
    refine ⟨_,w c,0,hc,fun z => hf ?_⟩
    have he := congrArg f (hr c z)
    simp only [map_sub,map_mul,map_zero] at he
    simp only [map_add,map_mul,map_zero,h]
    linear_combination b * he
  push Not at hu
  by_cases hv : ∃ d, v d ≠ 0
  · obtain ⟨d,hd⟩ := hv
    refine ⟨_,0,w d,hd,fun z => hf ?_⟩
    simp only [map_add,map_mul,map_zero,h,hu]
    ring
  push Not at hv
  exact ⟨1,0,0,one_ne_zero,fun z => hf (by simp [h,hu,hv])⟩

theorem InPlane.pd (hm : Function.Injective m) (h : j ≠ i)
    (ha : InPlane m i A B (pderiv j A))
    (hb : InPlane m i A B (pderiv j B))
    (hd : InPlane m i A B D) : InPlane m i A B (pderiv j D) := by
  obtain ⟨a,b,hD⟩ := hd
  obtain ⟨a₁,a₂,hA⟩ := ha
  obtain ⟨b₁,b₂,hB⟩ := hb
  obtain ⟨H,P,Q,hH,he⟩ := descend m hm (fun z => pin i z A)
    (fun z => pin i z B) (fun z => pin i z D) a b hD
  have hn : m H ≠ 0 := (map_ne_zero_iff m hm).mpr hH
  refine ⟨(m (pderiv j P) + m P*a₁ + m Q*b₁ - m (pderiv j H)*a) / m H,
    (m (pderiv j Q) + m P*a₂ + m Q*b₂ - m (pderiv j H)*b) / m H,fun z => ?_⟩
  have e := congrArg m (congrArg (pderiv j) (he z))
  simp only [map_add,pderiv_mul,dpin h,map_mul,hA,hB,hD] at e
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,eq_div_iff hn]
  linear_combination e

theorem minor (hm : Function.Injective m) {E F : R₄ k}
    (hd : InPlane m i A B D) (he : InPlane m i A B E) (hf : InPlane m i A B F)
    (c d z : k) :
    (pin i c D * pin i d E - pin i d D * pin i c E) * pin i z F =
    (pin i z D * pin i d E - pin i d D * pin i z E) * pin i c F +
    (pin i c D * pin i z E - pin i z D * pin i c E) * pin i d F := by
  obtain ⟨a,b,hD⟩ := hd
  obtain ⟨a',b',hE⟩ := he
  obtain ⟨a'',b'',hF⟩ := hf
  apply hm
  simp only [map_add,map_mul,map_sub,hD,hE,hF]
  ring

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.LocalRow
end
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial
variable {k K : Type} [Field k] [Field K]
local notation "R₄" => MvPolynomial (Fin 4)
local notation "c₄" => MvPolynomial.C
namespace LocalRow
open MvPolynomial (pderiv degreeOf)
variable {i j : Fin 4} {A B D : R₄ k} {m : R₄ k →+* K}

theorem row_width (m : R₄ k →+* K) (i : Fin 4) (D : R₄ k) :
    (row m i D).natDegree ≤ D.degreeOf i := by
  conv_lhs => rw [D.as_sum,map_sum]
  refine (natDegree_sum_le ..).trans (Finset.sup_le fun e he => ?_)
  dsimp only [Function.comp_apply]
  rw [row,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow,RingHom.comp_apply]
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_prod_le ..).trans
  refine le_trans (Finset.sum_le_sum (fun j _ => natDegree_pow_le)) ?_
  rw [Finset.sum_eq_single i]
  · simpa using MvPolynomial.monomial_le_degreeOf i he
  · intro j _ hj; simp [hj]
  · simp

theorem pd_width (D : R₄ k) (i j : Fin 4) :
    (pderiv j D).degreeOf i ≤ D.degreeOf i := by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro e he
  have hc := MvPolynomial.mem_support_iff.mp he
  rw [MvPolynomial.coeff_pderiv] at hc
  have hm := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc)
  exact (Nat.le_add_right _ _).trans (by
    simpa only [Finsupp.add_apply] using MvPolynomial.monomial_le_degreeOf i hm)

private theorem pivot {ι : Type} (x : ι → k[X]) (hx : ∀ r, (x r).natDegree ≤ 359)
    (hm : ∀ r s t c d z, ((x r).eval c * (x s).eval d - (x r).eval d * (x s).eval c) *
        (x t).eval z = ((x r).eval z * (x s).eval d - (x r).eval d * (x s).eval z) *
        (x t).eval c + ((x r).eval c * (x s).eval z - (x r).eval z * (x s).eval c) *
        (x t).eval d) :
    ∃ (U V : k[X]) (c d : k), BasisPair U V ∧
      ∀ r z, (x r).eval z = U.eval z * (x r).eval c + V.eval z * (x r).eval d := by
  by_cases h : ∃ (r s : ι) (c d : k),
      (x r).eval c * (x s).eval d - (x r).eval d * (x s).eval c ≠ 0
  · obtain ⟨r,s,c,d,ht⟩ := h
    let t := (x r).eval c * (x s).eval d - (x r).eval d * (x s).eval c
    let U := C t⁻¹ * (C ((x s).eval d) * x r - C ((x r).eval d) * x s)
    let V := C t⁻¹ * (C ((x r).eval c) * x s - C ((x s).eval c) * x r)
    have hu : U.eval c = 1 := by
      simp only [U,eval_mul,eval_C,eval_sub]
      rw [mul_comm ((x s).eval d)]
      exact inv_mul_cancel₀ ht
    have hd (a b : k) (i j : ι) :
        (C t⁻¹ * (C a * x i - C b * x j)).natDegree ≤ 359 :=
      (natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans
        (max_le ((natDegree_C_mul_le ..).trans (hx i)) ((natDegree_C_mul_le ..).trans (hx j))))
    refine ⟨U,V,c,d,⟨?_,hd _ _ _ _,hd _ _ _ _,Or.inr ⟨c,d,hu,?_,?_,?_⟩⟩,?_⟩
    · intro he
      simp [he] at hu
    · simp only [V,eval_mul,eval_C,eval_sub]
      ring
    · simp only [U,eval_mul,eval_C,eval_sub]
      ring
    · simp only [V,eval_mul,eval_C,eval_sub]
      rw [mul_comm ((x s).eval c)]
      exact inv_mul_cancel₀ ht
    · intro l z
      have hh : t ≠ 0 := ht
      apply mul_left_cancel₀ hh
      change t * (x l).eval z = _
      rw [show t * (x l).eval z = _ from hm r s l c d z]
      simp only [U,V,eval_mul,eval_C,eval_sub]
      field_simp
  push Not at h
  by_cases h' : ∃ (r : ι) (c : k), (x r).eval c ≠ 0
  · obtain ⟨r,c,hr⟩ := h'
    let U := C ((x r).eval c)⁻¹ * x r
    refine ⟨U,0,c,c,⟨?_,(natDegree_C_mul_le ..).trans (hx r),by simp,Or.inl rfl⟩,?_⟩
    · have hu : U.eval c = 1 := by simpa [U] using inv_mul_cancel₀ hr
      intro he
      simp [he] at hu
    · intro l z
      simp only [U,eval_mul,eval_C,eval_zero,zero_mul,add_zero]
      field_simp
      linear_combination h r l c z
  push Not at h'
  exact ⟨1,0,0,0,⟨one_ne_zero,by simp,by simp,Or.inl rfl⟩,fun r z => by simp [h']⟩

theorem choose_pair (m : R₄ k →+* K) (hm : Function.Injective m)
    (i : Fin 4) (A B : R₄ k) (f : Fin 4 → k) :
    ∃ (U V : k[X]) (c d : k), BasisPair U V ∧
      ∀ D : R₄ k, InPlane m i A B D → D.degreeOf i ≤ 359 → ∀ z : k,
        MvPolynomial.eval f (pin i z D) =
        U.eval z * MvPolynomial.eval f (pin i c D) +
        V.eval z * MvPolynomial.eval f (pin i d D) := by
  let ι := {D : R₄ k // InPlane m i A B D ∧ D.degreeOf i ≤ 359}
  let x (D : ι) := row (MvPolynomial.eval f) i D.1
  have hx (D : ι) : (x D).natDegree ≤ 359 := (row_width ..).trans D.2.2
  have he (D : ι) (z : k) : (x D).eval z = MvPolynomial.eval f (pin i z D.1) := by
    simpa only [x,MvPolynomial.eval_C] using pin_row (MvPolynomial.eval f) i z D.1
  have hn := pivot x hx (by
    intro r s t c d z
    simp only [he]
    simpa only [map_sub,map_mul,map_add] using congrArg (MvPolynomial.eval f)
      (minor hm r.2.1 s.2.1 t.2.1 c d z))
  obtain ⟨U,V,c,d,hUV,hh⟩ := hn
  exact ⟨U,V,c,d,hUV,fun D hp hd z => by simpa only [he] using hh ⟨D,hp,hd⟩ z⟩

end LocalRow
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
end
