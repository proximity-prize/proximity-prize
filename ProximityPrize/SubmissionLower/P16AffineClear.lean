import ProximityPrize.SubmissionLower.P16AffineRadical
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
noncomputable section
namespace Pine71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}



variable {G A₀ P₀ Q₀ Δ W : MvPolynomial Coord E}

open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁ : MvPolynomial Coord E}

variable {D₁ L L' : Derivation ℤ Φ Φ}

variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀ : Φ}

set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv

variable {R : MvPolynomial Coord E}

variable {U₂ V₂ J₂ : MvPolynomial Coord E}

namespace ClearRate

variable {F G₀ X₀ Y₀ : MvPolynomial Coord E}

theorem square_cut (hf : Prime F) (h : F^i ∣ P^2) : F^((i+1)/2) ∣ P := by
  by_cases hp : P=0
  · rw [hp];exact dvd_zero _
  have hu := (FiniteMultiplicity.of_prime_left hf (pow_ne_zero 2 hp)).pow_dvd_iff_le_multiplicity.mp h
  rw [multiplicity_pow hf] at hu
  exact pow_dvd_of_le_multiplicity (by omega)

theorem product (h : F^i ∣ P) (h' : F^j ∣ Q) (hl : k ≤ i+j) : F^k ∣ P*Q := by
  apply dvd_trans (pow_dvd_pow F hl)
  rw [pow_add]
  exact mul_dvd_mul h h'

theorem drop (h : F^i ∣ P) (D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)) :
    F^(i-1) ∣ D P := by
  obtain ⟨Q,rfl⟩ := h
  rw [D.leibniz,smul_eq_mul,smul_eq_mul,D.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
  exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right ..) _) _)

theorem keep (h : F^i ∣ P) (he : pd 2 F=0) : F^i ∣ pd 2 P := by
  obtain ⟨Q,rfl⟩ := h
  rw [pderiv_mul,Derivation.leibniz_pow,he]
  simp

theorem clear (ha : A₀ ≠ 0) (ha' : active A₀ 0) (hΔ : Δ ≠ 0)
    (he : Δ=B₁^2-A₀*C₁) (hs : A₀ ∣ (pd 2 B₁)^2)
    (hrel : Δ*Y₀ = pd 2 Δ*X₀)
    (hc : X₀=pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁) - 2*Δ*headRise d₀ A₀ B₁) :
    A₀ ∣ Y₀ := by
  by_cases hy : Y₀=0
  · rw [hy];exact dvd_zero _
  apply (UniqueFactorizationMonoid.dvd_iff_multiplicity_le ha hy).mpr
  intro F hf
  let a := multiplicity F A₀
  let m := multiplicity F Δ
  have ha₀ : F^a ∣ A₀ := pow_dvd_of_le_multiplicity le_rfl
  have hm₀ : F^m ∣ Δ := pow_dvd_of_le_multiplicity le_rfl
  by_cases hz : 0 < a
  case neg => change a ≤ _;omega
  have hfa : F ∣ A₀ := (dvd_pow_self _ (by omega : a≠0)).trans ha₀
  have hf₂ : pd 2 F=0 := by
    obtain ⟨V,hV⟩ := hfa
    have hh := low_two (ha'.weaken (by decide))
    rw [hV,degreeOf_mul_eq hf.ne_zero (right_ne_zero_of_mul (by rwa [←hV] : F*V ≠ 0))] at hh
    exact pderiv_eq_zero_of_degreeOf_eq_zero (by omega)
  have heA := ha'.silent (show (0:Coord)<2 by decide)
  have he' : pd 2 Δ=2*B₁*pd 2 B₁ - A₀*pd 2 C₁ := by
    rw [he,map_sub,pderiv_mul,Derivation.leibniz_pow,heA]
    simp [smul_eq_mul,mul_assoc]
  have hp := square_cut hf (ha₀.trans hs)
  have hB : F^((min m a+1)/2) ∣ B₁ := by
    apply square_cut hf
    rw [show B₁^2=Δ+A₀*C₁ by rw [he];ring]
    exact dvd_add ((pow_dvd_pow _ (min_le_left ..)).trans hm₀)
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ (min_le_right ..)).trans ha₀) _)
  have hv : F^(m+a) ∣ pd 2 Δ*X₀ := by
    by_cases h : a≤m
    · have h₀ : F^a ∣ Δ := (pow_dvd_pow _ h).trans hm₀
      have h₁ : F^1 ∣ A₀*TT+B₁ :=
        dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow _ hz).trans ha₀) _)
          ((pow_dvd_pow _ (by omega)).trans hB)
      have hd : F^a ∣ X₀ := by
        rw [hc]
        exact dvd_sub (dvd_sub (product (drop h₀ _) h₁ (by omega))
          (dvd_mul_of_dvd_left (keep h₀ hf₂) _))
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₀ _) _)
      exact product (keep hm₀ hf₂) hd le_rfl
    have hd : F^((m+a+1)/2) ∣ pd 2 Δ := by
      rw [he']
      exact dvd_sub (product (dvd_mul_of_dvd_right hB _) hp (by omega))
        (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans ha₀) _)
    have hX : X₀ = A₀*(2*pathD d₀ B₁*(B₁*TT+C₁) - pathD d₀ C₁*(A₀*TT+B₁)
        + pd 2 C₁*(B₁*TT+C₁) + (pathD d₀ A₀ + 2*pd 2 B₁)*(C₁*TT)) -
        (pathD d₀ A₀ + 2*pd 2 B₁)*B₁*(C₁+2*B₁*TT) := by
      rw [hc,he',he,map_sub,Derivation.leibniz_pow,Derivation.leibniz]
      simp only [smul_eq_mul,nsmul_eq_mul,headRise]
      ring
    have hl : F^((m+a)/2) ∣ X₀ := by
      rw [hX]
      have hL : F^(a/2) ∣ pathD d₀ A₀ + 2*pd 2 B₁ :=
        dvd_add ((pow_dvd_pow _ (by omega)).trans (drop ha₀ _))
          (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans hp) _)
      refine dvd_sub (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans ha₀) _)
        (dvd_mul_of_dvd_left (product hL hB ?_) _)
      omega
    exact product hd hl (by omega)
  rw [←hrel] at hv
  have hm := FiniteMultiplicity.of_prime_left hf (mul_ne_zero hΔ hy)
  have heq := hm.pow_dvd_iff_le_multiplicity.mp hv
  rw [multiplicity_mul hf hm] at heq
  change multiplicity F Δ + a ≤ multiplicity F Δ + _ at heq
  exact Nat.le_of_add_le_add_left heq

end ClearRate
namespace ClearRate
variable [CharP E 2130706433]

theorem low_dvd (ha : active A₀ 0) (hn : A₀ ≠ 0) (hr : R ∣ A₀) (i : Coord) (hi : 0 < i) :
    R.degreeOf i = 0 := by
  obtain ⟨V,hV⟩ := hr
  have hc : A₀.degreeOf i=0 := by
    by_contra he
    exact ha i (mem_vars_iff_degreeOf_ne_zero.mpr he) |>.not_gt hi
  rw [hV] at hn hc
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hc
  omega

theorem lead_square (ha : active A₀ 0) (hB : B₁.weightedTotalDegree Fin.val ≤ 3)
    (he : Δ=B₁^2-A₀*C₁) (hl : Δ.degreeOf 2=1) :
    A₀ ∣ (pd 2 B₁)^2 := by
  have hA := ha.silent (show (0:Coord)<2 by decide)
  have hc : pd 2 (pd 2 Δ)=0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (by have := degreeOf_pderiv_le_sub_one 2 Δ;omega)
  have hb : pd 2 (pd 2 B₁)=0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (by
      have := degreeOf_pderiv_le_sub_one 2 B₁; have := val_bound B₁;omega)
  have h : (2:E) ≠ 0 := by
    rw [show (2:E)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff E 2130706433];decide
  have hi : IsUnit (2 : MvPolynomial Coord E) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h).map (C (σ:=Coord))
  apply hi.dvd_mul_left.mp
  rw [he,sq,map_sub,pderiv_mul,pderiv_mul,hA,zero_mul,zero_add,map_sub,
    map_add,pderiv_mul,pderiv_mul,pderiv_mul,hA,hb] at hc
  exact ⟨pd 2 (pd 2 C₁),by linear_combination hc⟩

theorem large_companion [CharP E 2130706433] (hP : Squarefree P)
    (hn : P*Q ≠ 0) (hu : (P*Q).degreeOf 1 ≤ 4)
    (hd : P*Q ∣ (pderiv 1 (P*Q))^10) : P.degreeOf 1 ≤ Q.degreeOf 1 := by
  have hp := left_ne_zero_of_mul hn
  have hq := right_ne_zero_of_mul hn
  have hh : P ∣ pderiv 1 (P*Q) :=
    (hP.dvd_pow_iff_dvd (by decide : 10 ≠ 0)).mp ((dvd_mul_right ..).trans hd)
  rw [pderiv_mul] at hh
  have h : P ∣ Q * pderiv 1 P := by
    simpa [mul_comm] using ((dvd_add_left (dvd_mul_right P (pderiv 1 Q))).mp
      (show P ∣ Q * pderiv 1 P + P * pderiv 1 Q by simpa [add_comm,mul_comm] using hh))
  rw [degreeOf_mul_eq hp hq] at hu
  obtain ⟨j,hj,hj'⟩ := final_term hp (ι:=1) (by omega)
  let d := (pderiv (R:=E) (σ:=Coord) 1).restrictScalars ℤ
  have he : P ∣ Q * (pderiv 1)^[j] P := iterated_pole (D:=d) hP h j
  obtain ⟨U,hU⟩ := he
  have hv : P*U ≠ 0 := hU ▸ mul_ne_zero hq hj
  have hm := congrArg (degreeOf (1:Coord)) hU
  rw [degreeOf_mul_eq hq hj,hj',degreeOf_mul_eq hp (right_ne_zero_of_mul hv)] at hm
  omega


theorem shorten (ha : active A₀ 0) (hn : A₀≠0)
    (hB : B₁.weightedTotalDegree Fin.val ≤ 3) (he : Δ=B₁^2-A₀*C₁)
    (hr : R ∣ A₀) (hrel : Δ=P*(R*Q)) (hΔ : Δ ≠ 0) (hact : active Δ 2) (hw : Δ.weightedTotalDegree Fin.val ≤ 6)
    (hP : Squarefree P) (hQ : 0<Q.degreeOf 2)
    (hu : U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
    (hv : Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁)
    (hl : Δ.degreeOf 2=1) (hh : pd 2 Δ ∣ (pd 1 (pd 2 Δ))^10)
    (hL : 2≤P.weightedTotalDegree Fin.val) :
    ∃ J K U : MvPolynomial Coord E, A₀=K*J ∧
      numerator d₀ A₀ B₁ R P U₂ V₂ = K*U ∧ J.totalDegree + 3 ≤ Q.totalDegree ∧
      J.totalDegree + 2 ≤ (pd 2 Q).totalDegree ∧ pd 2 Δ = P * (R*pd 2 Q) := by
  have hPQ : P*(R*Q) ≠ 0 := by rwa [←hrel]
  have hRQ := right_ne_zero_of_mul hPQ
  have hR := left_ne_zero_of_mul hRQ
  have h₂ : R.degreeOf 2=0 := low_dvd ha hn hr _ (by decide)
  have h₂' : P.degreeOf 2=0 := by
    rw [hrel,degreeOf_mul_eq (left_ne_zero_of_mul hPQ) hRQ,
      degreeOf_mul_eq hR (right_ne_zero_of_mul hRQ)] at hl
    omega
  have hp := low_shorten (low_factor (by rwa [←hrel] : active (P*(R*Q)) 2) hPQ).1 h₂'
  have hlead : pd 2 Δ = P * (R*pd 2 Q) := by
    rw [hrel,pderiv_mul,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero h₂',
      pderiv_eq_zero_of_degreeOf_eq_zero h₂,zero_mul,zero_add,zero_mul,zero_add]
  have hsize : (pd 2 Δ).degreeOf 1 ≤ 4 := by
    have hh₀ : WeightCap Fin.val 6 Δ := Finset.sup_le_iff.mp hw
    have hh₁ : WeightCap Fin.val 4 (pd 2 Δ) := hh₀.pd 2
    simpa using (val_axis (pd 2 Δ) 1).trans
      (show (pd 2 Δ).weightedTotalDegree Fin.val ≤ 4 from Finset.sup_le_iff.mpr hh₁)
  have hne : pd 2 Δ≠0 := partial_drop (by omega) (by omega)
  let N := numerator d₀ A₀ B₁ R P U₂ V₂
  have hadd : A₀ ∣ pd 2 Q*N := by
    apply clear hn ha hΔ he (lead_square ha hB he hl) _ (numerator_formula hrel hu hv)
    rw [hlead,hrel];unfold N;ring
  obtain ⟨J,K,V,hA,hJ,hco⟩ := peel A₀ (pd 2 Q)
  have hk : K ∣ N := by
    rw [hA,hJ,mul_assoc] at hadd
    rw [hA] at hn
    exact hco.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (left_ne_zero_of_mul hn)).mp hadd)
  obtain ⟨U,hU⟩ := hk
  refine ⟨J,K,U,(hA.trans (mul_comm ..)),hU,?_⟩
  rw [hlead] at hne hsize hh
  have hlarge := large_companion hP hne hsize hh
  have hlead' := right_ne_zero_of_mul hne
  have hnot := right_ne_zero_of_mul hlead'
  have hnot' : J*V≠0 := by rwa [←hJ]
  have hsmall : J.degreeOf 1=0 := low_dvd ha hn ⟨K,hA⟩ _ (by decide)
  have hsmall' : R.degreeOf 1=0 := low_dvd ha hn hr _ (by decide)
  have hval := affine_weight hp
  rw [degreeOf_mul_eq hR hnot,hsmall',hJ,degreeOf_mul_eq (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot'),hsmall] at hlarge
  have hV := degreeOf_le_totalDegree V 1
  have hstep : (pd 2 Q).totalDegree + 1 ≤ Q.totalDegree := by
    obtain ⟨x,hx,he⟩ := (pd 2 Q).support.exists_mem_eq_sup (support_nonempty.mpr hnot) Finsupp.degree
    have hy := mem_support_iff.mp hx
    rw [coeff_pderiv] at hy
    have hz := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hy))
    change Finsupp.degree (x + Finsupp.single (2:Coord) 1) ≤ Q.totalDegree at hz
    rw [map_add Finsupp.degree,Finsupp.degree_single] at hz
    exact (Nat.add_le_add_right he.le 1).trans hz
  have hQ' : 0 < Q.totalDegree := hQ.trans_le (degreeOf_le_totalDegree Q 2)
  rw [hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')] at hstep
  refine ⟨by omega,?_,hlead⟩
  rw [hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')];omega
end ClearRate

theorem Flow.priced_quotients [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (hg : G.degreeOf 3 = 1) (hg' : φ G ≠ 0)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (ha : active A₀ 0) (ha' : φ A₀ ≠ 0)
    (hb : active B₁ 2) (hb' : B₁.weightedTotalDegree Fin.val ≤ 3)
    (hΔ : active Δ 2) (hw : Δ.weightedTotalDegree Fin.val ≤ 6)
    (h₁ : (φ G)^2 = φ Δ) (h₂ : G = A₀*TT + B₁)
    (h₃ : Δ=B₁^2-A₀*C₁) :
    ∃ R P Q U V : MvPolynomial Coord E, R ∣ A₀ ∧ Δ=P*(R*Q) ∧
      0<Q.degreeOf 2 ∧ P.weightedTotalDegree Fin.val ≤ 2 ∧ Squarefree P ∧
      P.degreeOf 2 < (R*Q).degreeOf 2 ∧
      U*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ ∧ Q*V=pathD d₀ Δ*B₁-pd 2 Δ*C₁ := by
  obtain ⟨W,hW,hnW,hsq⟩ := hf.clear_transport hp hφ hH hz ht hs ha hb hΔ hg' h₁ h₂
  have h₀ : A₀ ≠ 0 := fun h => ha' (by rw [h,map_zero])
  have hn : Δ ≠ 0 := fun h => pow_ne_zero 2 hg' (h₁.trans (by rw [h,map_zero]))
  obtain ⟨R,P,Q,U,V,hr,hrel,he,hdiv,hu,hv⟩ :=
    common_sheet (B₁:=B₁) (C₁:=C₁) (W:=W) (F₁:=pd 2 Δ) (L₁:=pathD d₀ Δ) h₀
      (by rwa [←h₃]) (by rwa [←h₃])
  rw [←h₃] at he
  have htop : P.degreeOf 2 < (R*Q).degreeOf 2 := hf.half hp hφ hH hz ht hs hg'
    (by rwa [he]) hW hnW (h₁.trans (congrArg φ he.symm)) (quadratic_out hp hd hg) hdiv
  have hn' : P*(R*Q) ≠ 0 := he.symm ▸ hn
  have hrq := right_ne_zero_of_mul hn'
  have hu' : U*(R*Q) = transportD d₀ A₀ B₁ (P*(R*Q)) := by rw [he,transportD_apply,hu]
  have hs' := radical_velocity (left_ne_zero_of_mul hn') hrq hrel hu'
  have hw' := hf.slope_price hp hφ hH hd hg hz ht hs ha ha' hb hb' hΔ hw h₁ h₂ he.symm hn htop hs'
  refine ⟨R,P,Q,U,V,hr,he.symm,?_,hw',hs',htop,hu,hv⟩
  have hz' : R.degreeOf 2=0 := by
    obtain ⟨T,hT⟩ := hr
    have hh := low_two (ha.weaken (by decide))
    rw [hT] at hh h₀
    rw [degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at hh
    omega
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hrq) (right_ne_zero_of_mul hrq),hz'] at htop
  omega


end Pine71.Plane
end
end
