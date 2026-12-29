import ProximityPrize.SubmissionLower.BevelUpper
import ProximityPrize.SubmissionLower.DoubleSieve
import ProximityPrize.SubmissionLower.AffineQuadratic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane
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
variable {F K₁ N₁ J : MvPolynomial Coord E}

local notation "cap" => WeightCap (fun _ : Coord => 1)
theorem two [CharP E 2130706433] : (2:MvPolynomial Coord E)≠0 := by
  have h : (2:E) ≠ 0 := by
    rw [show (2:E)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff E 2130706433];decide
  simpa only [map_ofNat] using (map_ne_zero_iff (C (σ:=Coord)) (C_injective _ _)).mpr h

theorem two_cap : cap 0 (2:MvPolynomial Coord E) := by
  simpa only [map_ofNat] using WeightCap.const (w:=fun _ : Coord => 1) (2:E)

theorem path {n} (d : Derivation ℤ E E) (h : cap n F) : cap n (pathD d F) :=
  dr_cap d _ _ (WeightCap.one.mono (Nat.zero_le _)) (after_one 2) h

theorem first_bounds [CharP E 2130706433]
    (ha : active A₀ 0) (hB : B₁.weightedTotalDegree Fin.val ≤ 3)
    (he : Δ=B₁^2-A₀*C₁) (hl : Δ.degreeOf 2=1)
    (hC : cap b C₁) (hb : 8 ≤ b) :
    2*(pd 2 B₁).totalDegree ≤ A₀.totalDegree+b-2 ∧
    (pd 2 Δ).totalDegree ≤ max (B₁.totalDegree+(pd 2 B₁).totalDegree) (A₀.totalDegree+b-1) ∧
    2*B₁.totalDegree ≤ max Δ.totalDegree (A₀.totalDegree+b) := by
  have h₀ := ha.silent (show (0:Coord)<2 by decide)
  have hc : pd 2 (pd 2 Δ)=0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (by have := degreeOf_pderiv_le_sub_one 2 Δ;omega)
  have hb' : pd 2 (pd 2 B₁)=0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (by
      have := degreeOf_pderiv_le_sub_one 2 B₁; have := val_bound B₁;omega)
  have hh : pd 2 Δ=2*B₁*pd 2 B₁-A₀*pd 2 C₁ := by
    rw [he,sq,map_sub,pderiv_mul,pderiv_mul,h₀];ring
  have ha₁ := WeightCap.of_total (le_rfl : A₀.totalDegree ≤ _)
  have hb₁ := WeightCap.of_total (le_rfl : B₁.totalDegree ≤ _)
  refine ⟨?_,?_,?_⟩
  · have eq : 2*(pd 2 B₁*pd 2 B₁)=A₀*pd 2 (pd 2 C₁) := by
      rw [he,sq,map_sub,pderiv_mul,pderiv_mul,h₀,zero_mul,zero_add,map_sub,
        map_add,pderiv_mul,pderiv_mul,pderiv_mul,h₀,hb'] at hc
      linear_combination hc
    by_cases hz : pd 2 B₁=0
    · simp [hz]
    have hv : cap (A₀.totalDegree+b-2) (2*(pd 2 B₁*pd 2 B₁)) := by
      rw [eq]
      exact (ha₁.mul ((hC.pd 2).pd 2)).mono (by change _+(b-1-1)≤_;omega)
    have hdeg := total_of_cap hv
    rw [totalDegree_mul_of_isDomain two (mul_ne_zero hz hz),totalDegree_mul_of_isDomain hz hz] at hdeg
    omega
  · apply total_of_cap
    rw [hh]
    have ht := WeightCap.of_total (le_rfl : (pd 2 B₁).totalDegree ≤ _)
    exact (((two_cap.mul hb₁).mul ht).mono (by omega)).sub
      ((ha₁.mul (hC.pd 2)).mono (by change A₀.totalDegree + (b-1) ≤ _;omega))
  by_cases hn : B₁=0
  · simp [hn]
  have hv : cap (max Δ.totalDegree (A₀.totalDegree+b)) (B₁*B₁) := by
    rw [←sq,sub_eq_iff_eq_add'.mp he.symm]
    exact ((ha₁.mul hC).mono (le_max_right ..)).add
      ((WeightCap.of_total (le_rfl : Δ.totalDegree ≤ _)).mono (le_max_left ..))
  have hd := total_of_cap hv
  rw [totalDegree_mul_of_isDomain hn hn] at hd
  omega


theorem lower_rate [CharP E 2130706433]
    (ha : active A₀ 0) (hB : B₁.weightedTotalDegree Fin.val ≤ 3)
    (he : Δ=B₁^2-A₀*C₁) (hl : Δ.degreeOf 2=1)
    (hA : A₀.totalDegree≤b-2) (hb₁ : B₁.totalDegree≤b-1)
    (hC : cap b C₁) (hb : 8 ≤ b)
    (hn : K₁≠0) (hq : Q≠0)
    (h₁ : A₀.totalDegree+3 ≤ Q.totalDegree+K₁.totalDegree)
    (h₂ : A₀.totalDegree+Δ.totalDegree+2 ≤ Q.totalDegree+K₁.totalDegree+(pd 2 Δ).totalDegree)
    (hc : Q*(K₁*N₁)=pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁) - 2*Δ*headRise d₀ A₀ B₁) :
    cap (1+(2*b-5)) N₁ := by
  obtain ⟨hl₁,hl₂,hl₃⟩ := first_bounds ha hB he hl hC hb
  let k := max A₀.totalDegree (pd 2 B₁).totalDegree
  have hk : k ≤ b-2 := by unfold k;omega
  have hs : k+B₁.totalDegree+b ≤ Q.totalDegree+K₁.totalDegree+(1+(2*b-5)) := by
    unfold k
    omega
  have hv : pd 2 Δ=2*B₁*pd 2 B₁-A₀*pd 2 C₁ := by
    rw [he,sq,map_sub,pderiv_mul,pderiv_mul,ha.silent (show (0:Coord)<2 by decide)];ring
  have hX : Q*(K₁*N₁) = A₀*(2*pathD d₀ B₁*(B₁*TT+C₁) - pathD d₀ C₁*(A₀*TT+B₁)
      + pd 2 C₁*(B₁*TT+C₁) + (pathD d₀ A₀ + 2*pd 2 B₁)*(C₁*TT)) -
      (pathD d₀ A₀ + 2*pd 2 B₁)*B₁*(C₁+2*B₁*TT) := by
    rw [hc,hv,he,map_sub,Derivation.leibniz_pow,Derivation.leibniz]
    simp only [smul_eq_mul,nsmul_eq_mul,headRise]
    ring
  have ha₁ := WeightCap.of_total (le_rfl : A₀.totalDegree ≤ _)
  have ht := WeightCap.of_total (le_rfl : B₁.totalDegree ≤ _)
  have htk : cap k (pathD d₀ A₀+2*pd 2 B₁) :=
    ((path d₀ ha₁).mono (le_max_left ..)).add
      ((two_cap.mul (WeightCap.of_total (le_rfl : (pd 2 B₁).totalDegree ≤ _))).mono
        (by rw [zero_add];exact le_max_right ..))
  have htc : cap 1 TT := WeightCap.var 3
  have hbt : cap b (B₁*TT+C₁) := ((ht.mul htc).mono (by omega)).add hC
  have hat : cap (b-1) (A₀*TT+B₁) := ((ha₁.mul htc).mono (by omega)).add (ht.mono hb₁)
  apply weight_cancel hn
  apply weight_cancel hq
  rw [hX,weighed_singleton,weighed_singleton]
  let m := b+(b-1)
  have hi : cap m (2*pathD d₀ B₁*(B₁*TT+C₁) - pathD d₀ C₁*(A₀*TT+B₁)
        + pd 2 C₁*(B₁*TT+C₁) + (pathD d₀ A₀ + 2*pd 2 B₁)*(C₁*TT)) := by
    unfold m
    exact (((((two_cap.mul (path d₀ ht)).mul hbt).mono (by omega)).sub
      ((path d₀ hC).mul hat)).add (((hC.pd 2).mul hbt).mono
        (by change b-1+b≤_;omega))).add ((htk.mul (hC.mul htc)).mono (by omega))
  exact ((ha₁.mul hi).mono (by unfold m;omega)).sub (((htk.mul ht).mul
    (hC.add (((two_cap.mul ht).mul htc).mono (by omega)))).mono (by omega))


theorem cut_small [CharP E 2130706433]
    (ha : active A₀ 0) (hB : B₁.weightedTotalDegree Fin.val ≤ 3)
    (he : Δ=B₁^2-A₀*C₁) (hl : Δ.degreeOf 2=1)
    (hA : A₀.totalDegree≤b-2) (hb₁ : B₁.totalDegree≤b-1)
    (hC : cap b C₁) (hb : 8 ≤ b) (hn : A₀≠0) (hΔ : Δ≠0)
    (h₀ : A₀=K₁*J) (h₁ : J.totalDegree+3 ≤ Q.totalDegree)
    (h₂ : J.totalDegree+2 ≤ (pd 2 Q).totalDegree)
    (h₃ : Δ=P*(R*Q)) (h₄ : pd 2 Δ=P*(R*pd 2 Q))
    (hc : Q*(K₁*N₁)=pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁) - 2*Δ*headRise d₀ A₀ B₁)
    (ha₀ : WeightCap Fin.val 0 A₀) (hpr : WeightCap Fin.val 2 (P*R))
    (hf : (swift d₀ (2*A₀*(P*R)) (K₁*N₁)).Small Fin.val 3) :
    (swift d₀ (2*J*(P*R)) N₁).Small (fun _ => 1) (2*b-5) ∧
    (swift d₀ (2*J*(P*R)) N₁).Small Fin.val 3 := by
  have hn' : K₁*J≠0 := by rwa [←h₀]
  have hk := left_ne_zero_of_mul hn'
  have hj := right_ne_zero_of_mul hn'
  have h₅ : A₀.totalDegree=K₁.totalDegree+J.totalDegree := by rw [h₀,totalDegree_mul_of_isDomain hk hj]
  rw [←mul_assoc] at h₃ h₄
  have hh : P*R*Q ≠ 0 := by rwa [←h₃]
  have hq := right_ne_zero_of_mul hh
  have hp := left_ne_zero_of_mul hh
  have hh' : P*R*pd 2 Q ≠ 0 := by
    rw [←h₄]; exact partial_drop (by omega) (by omega)
  have he₁ : Δ.totalDegree=(P*R).totalDegree+Q.totalDegree := by
    rw [h₃,totalDegree_mul_of_isDomain hp hq]
  have he₂ : (pd 2 Δ).totalDegree=(P*R).totalDegree+(pd 2 Q).totalDegree := by
    rw [h₄,totalDegree_mul_of_isDomain hp (right_ne_zero_of_mul hh')]
  have hval : Δ.totalDegree ≤ 2*b-2 := by
    apply total_of_cap
    rw [he,sq]
    exact (((WeightCap.of_total hb₁).mul (WeightCap.of_total hb₁)).mono (by omega)).sub
      (((WeightCap.of_total hA).mul hC).mono (by omega))
  constructor
  · have hJ := WeightCap.of_total (le_rfl : J.totalDegree ≤ _)
    have hP := WeightCap.of_total (le_rfl : (P*R).totalDegree ≤ _)
    exact swift_small d₀ ((two_cap.mul hJ).mul hP)
      (lower_rate ha hB he hl hA hb₁ hC hb hk hq (by omega) (by omega) hc)
      (by omega) (by change 1≤_;omega) (after_one 3)
  have hJ : WeightCap Fin.val 0 J := by
    rw [h₀] at ha₀
    exact weight_cancel hk (ha₀.mono (Nat.zero_le _))
  have hV : WeightCap Fin.val (Fin.val (3:Coord)+3) (K₁*N₁) := by
    simpa only [swift,ite_true] using hf.velocity 3
  have htwo : WeightCap Fin.val 0 (2 : MvPolynomial Coord E) := by
    simpa only [map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
  exact swift_small d₀ ((htwo.mul hJ).mul hpr)
    (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) (by decide) (by decide) (after_index 3)


end ClearRate

structure Quick (d : Derivation ℤ E E) (H : MvPolynomial Coord E)
    (R V : MvPolynomial Coord E) (s t : ℕ) : Prop where
  lower : active R 2
  first : (swift d R V).Small (fun _ => 1) s
  second : (swift d R V).Small Fin.val t
  regular : ∀ x : Coord → E, eval x H=0 → eval x (pd 3 H)≠0 → eval x (pd 3 (pd 3 H))≠0 → eval x R≠0
  contact : H ∣ pd 3 H * V + R * dr d 1 (after 3) H

set_option maxHeartbeats 3200000 in
theorem Flow.quick [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (ha₀ : pd 3 (pd 3 H) ≠ 0)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (hw : WeightCap Fin.val 6 H) (hb : H.totalDegree ≤ b) (hbl : 8 ≤ b) (hbh : b ≤ 17)
    (hsmall : (middle H^2-pd 3 (pd 3 H)*rootPart H).degreeOf 2 ≤ 2) :
    ∃ R V s t, Quick d₀ H R V s t ∧ ((s=3*b-5 ∧ t=2) ∨ (s=2*b-5 ∧ t=3)) := by
  let G := pd 3 H
  let A := pd 3 G
  let B := middle H
  let C₀ := rootPart H
  let Δ := B^2-A*C₀
  have he : Δ=G^2-A*(H+H) := by
    unfold Δ B A G C₀ rootPart middle
    ring
  have hh : φ H=0 := (hp _).mpr dvd_rfl
  have he' : φ G^2=φ Δ := by rw [he,map_sub,map_pow,map_mul,map_add,hh];ring
  have hg : G.degreeOf 3 = 1 := by
    have hl := degree_if_partial ha₀
    have hu := degreeOf_pderiv_le_sub_one 3 H
    unfold G;omega
  have hh' : G=A*TT+B := by unfold B A G middle;ring
  obtain ⟨hA,hB,hC⟩ := quad_active hw (hb.trans (by omega))
  have hAn : φ A≠0 := low_ne hp hH (hA.weaken (by decide)) ha₀
  have hΔ : active Δ 2 := by
    rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
      (kept_iff.mpr (mult_active (hA.weaken (by decide)) hC)))
  have hn : Δ≠0 := fun h => pow_ne_zero 2 hH (he'.trans (by rw [h,map_zero]))
  obtain ⟨ha,hb',hc⟩ := quad_ranges hw (by decide)
  have hc' : WeightCap Fin.val 6 Δ := by
    rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact (hb'.mul hb').sub (ha.mul hc)
  obtain ⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hsq,htop,hu,hv⟩ := hf.priced_quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
    (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
  let L := 2*A*(P*R)
  let F := numerator d₀ A B R P U V
  have hΔ₀ : Δ=P*R*Q := by rw [hf₁,mul_assoc]
  have hn' : P*R*Q≠0 := hΔ₀ ▸ hn
  have hn₁ := left_ne_zero_of_mul hn'
  have hn₂ := right_ne_zero_of_mul hn'
  have hl : active (P*R) 2 := (low_factor (by rwa [←hΔ₀]) hn').1
  have hL : active L 2 := mult_active (mult_active
    (kept_iff.mp (by simpa only [map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
    (hA.weaken (by decide))) hl
  have hdeg : 1 ≤ Δ.degreeOf 2 := by rw [hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
  have hV : φ F=φ L*D₀ (φ TT) := hf.velocity hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
  obtain ⟨ha₁,hb₁,hc₁⟩ := quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
  have hwr : R.weightedTotalDegree Fin.val=0 := by
    obtain ⟨D,hD⟩ := hr
    have hh := univariate_degree hA
    change A.weightedTotalDegree _ = 0 at hh
    have hnA : A≠0 := ha₀
    change A=R*D at hD
    rw [hD] at hh hnA
    rw [weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
    omega
  by_cases hw₁ : P.weightedTotalDegree Fin.val≤1
  · have hpr : WeightCap Fin.val 1 (P*R) :=
      (show WeightCap Fin.val 1 P from Finset.sup_le_iff.mp hw₁).mul
        (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
    refine ⟨L,F,3*b-5,2,⟨hL,?_,?_,rapid_nonzero hf₁ he,rapid_contact hp hH hf hV⟩,Or.inl ⟨rfl,rfl⟩⟩
    · have h₀ : Δ.totalDegree ≤ 2*b-2 := by
        apply total_of_cap
        rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
        exact ((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;omega)).sub
          ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;omega))
      have hpr : (P*R).totalDegree ≤ 2*b-3 := by
        rw [hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at h₀
        have hh := degreeOf_le_totalDegree Q 2
        omega
      exact fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total hpr)
        (by change 2*1≤b;omega) (by decide : 1+0=1)
        (by change 2*b-3+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
        (by rw [weighed_singleton]; exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
    exact fast_size hf₁ hn hu hv ha hb' hc hpr (by decide) (by decide : (2:Coord).val+1=(3:Coord).val)
      (by decide) (by decide) (by have := val_bound Δ;change 2≤_;omega) (after_index 3)
  have hd₁ : Δ.degreeOf 2=1 := by
    change Δ.degreeOf 2≤2 at hsmall
    by_contra he₂
    exact hw₁ (Conic.quadratic_price hp hφ hH hd hg hf hz ht hs hA hAn hB
      (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' hf₁ hn htop hsq (by omega))
  have hpd := hf.linear_case hp hφ hH hd hg hz ht hs hA hAn hB
    (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' hd₁
  obtain ⟨J,K,N,hK,hN,hj,hj',hl'⟩ :=
    ClearRate.shorten hA (show A≠0 from ha₀) (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl)
    hr hf₁ hn hΔ (Finset.sup_le_iff.mpr hc') hsq hdq hu hv hd₁ hpd (by omega)
  have hpr : WeightCap Fin.val 2 (P*R) :=
    (show WeightCap Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
      (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
  have hfast : (swift d₀ L F).Small Fin.val 3 :=
    fast_size hf₁ hn hu hv ha hb' hc hpr (by decide) (by decide : (2:Coord).val+1=(3:Coord).val)
    (by decide) (by decide) (by have := val_bound Δ;change 2≤_;omega) (after_index 3)
  let L' := 2*J*(P*R)
  change A=K*J at hK
  have heL : L=K*L' := by unfold L L';rw [hK];ring
  have hnL : φ L≠0 := by
    have hhφ : φ (P*R)≠0 := low_ne hp hH hl hn₁
    have htwo : (2:Φ)≠0 := by
      rw [show (2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
    unfold L;rw [map_mul,map_mul,map_ofNat]
    exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
  rw [heL,map_mul] at hnL
  have hv' : φ N=φ L'*D₀ (φ TT) := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
    change F=K*N at hN
    rw [heL,hN,map_mul,map_mul,mul_assoc] at hV
    exact hV
  have hhL : active L' 2 := (low_factor (by rwa [←heL])
    (show K*L' ≠ 0 from fun h => hnL (by rw [←map_mul,h,map_zero]))).2
  have hx := numerator_formula hf₁ hu hv
  rw [hN] at hx
  unfold F at hfast
  rw [hN] at hfast
  obtain ⟨h₁,h₂⟩ := ClearRate.cut_small hA (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl) hd₁
    (total_of_cap ha₁) (total_of_cap hb₁) hc₁ hbl ha₀ hn hK hj hj' hf₁ hl' hx ha hpr hfast
  refine ⟨L',N,2*b-5,3,⟨hhL,h₁,h₂,?_,rapid_contact hp hH hf hv'⟩,Or.inr ⟨rfl,rfl⟩⟩
  intro x hx₁ hx₂ hx₃
  have h : eval x L≠0 := rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
  rw [heL,map_mul] at h
  exact right_ne_zero_of_mul h



end Aster71.Plane
end
end


set_option autoImplicit false
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane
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

theorem Flow.factored_quotients [CharP Φ 2130706433] [CharP E 2130706433]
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
      (∃ W : MvPolynomial Coord E, active W 1 ∧ W≠0 ∧ P ∣ R*Q*W) ∧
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
  refine ⟨R,P,Q,U,V,hr,he.symm,?_,hw',hs',htop,⟨W,hW,hnW,hdiv⟩,hu,hv⟩
  have hz' : R.degreeOf 2=0 := by
    obtain ⟨T,hT⟩ := hr
    have hh := low_two (ha.weaken (by decide))
    rw [hT] at hh h₀
    rw [degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at hh
    omega
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hrq) (right_ne_zero_of_mul hrq),hz'] at htop
  omega


namespace ClearRate

variable {F J K₁ N₁ L₂ C₀ Y₀ Z₀ : MvPolynomial Coord E}
local notation "cap" => WeightCap (fun _ : Coord => 1)
local notation "dd" => MvPolynomial.pderiv (2 : Coord)

theorem short_square (ha : active A₀ 0)
    (he : Δ=B₁^2-A₀*C₁)
    (hs : A₀ ∣ Δ*L₂^2)
    (hc : Q*N₁=pathD d₀ Δ*(A₀*TT+B₁)-dd Δ*(B₁*TT+C₁) - 2*Δ*headRise d₀ A₀ B₁) :
    A₀ ∣ (Q*N₁*L₂)^2 := by
  have hs' : A₀ ∣ (B₁*L₂)^2 := by
    rw [mul_pow,show B₁^2=Δ+A₀*C₁ by rw [he];ring,add_mul]
    exact dvd_add hs (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  have hd' : dd Δ=2*B₁*dd B₁-A₀*dd C₁ := by
    rw [he,map_sub,pderiv_mul,Derivation.leibniz_pow,ha.silent (show (0:Coord)<2 by decide)]
    simp [smul_eq_mul,mul_assoc]
  let x := pathD d₀ Δ-2*dd B₁*(B₁*TT+C₁)-2*B₁*headRise d₀ A₀ B₁
  let y := pathD d₀ Δ*TT + dd C₁*(B₁*TT+C₁)+2*C₁*headRise d₀ A₀ B₁
  have hf : Q*N₁=B₁*x+A₀*y := by
    rw [hc,hd']
    unfold x y
    generalize pathD d₀ Δ = T
    rw [he]
    ring
  rw [hf,show (B₁*x+A₀*y)*L₂=B₁*L₂*x+A₀*(y*L₂) by ring,add_sq,mul_pow (B₁*L₂)]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left hs' _)
    (dvd_mul_of_dvd_right (dvd_mul_right ..) _)) (dvd_pow (dvd_mul_right ..) (by decide))

theorem clear_square (ha : A₀ ≠ 0)
    (hA : A₀=U₂*J) (hQ : Q=U₂*Q₀) (hg : IsRelPrime J Q₀)
    (hs : A₀ ∣ (Q*N₁*L₂)^2) :
    A₀ ∣ (N₁*(U₂*L₂))^2 := by
  have hu := left_ne_zero_of_mul (hA ▸ ha : U₂*J≠0)
  rw [hA,hQ,show (U₂*Q₀*N₁*L₂)^2=U₂*(Q₀*(Q₀*(U₂*(N₁*L₂)^2))) by ring] at hs
  have hh := hg.dvd_of_dvd_mul_left (hg.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hu).mp hs))
  rw [hA,show (N₁*(U₂*L₂))^2=U₂*(U₂*(N₁*L₂)^2) by ring]
  exact mul_dvd_mul_left _ hh

theorem extract_square (ha : A₀ ≠ 0) (hl : L₂≠0)
    (hs : A₀ ∣ (N₁*L₂)^2) :
    ∃ K J V, A₀=K*J ∧ N₁=K*V ∧ A₀.totalDegree ≤ 2*K.totalDegree+2*L₂.totalDegree := by
  obtain ⟨K,J,V,hK,hV,hr⟩ := peel A₀ N₁
  rw [hK,hV,show (K*V*L₂)^2=K*(V*(V*(K*(L₂*L₂)))) by ring] at hs
  rw [hK] at ha
  have hk := left_ne_zero_of_mul ha
  have hh := hr.dvd_of_dvd_mul_left (hr.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hk).mp hs))
  have hh' : J.totalDegree ≤ (K*(L₂*L₂)).totalDegree := by
    obtain ⟨T,hT⟩ := hh
    have hn : J*T≠0 := by rw [←hT];exact mul_ne_zero hk (mul_ne_zero hl hl)
    rw [hT,totalDegree_mul_of_isDomain (right_ne_zero_of_mul ha) (right_ne_zero_of_mul hn)]
    omega
  rw [totalDegree_mul_of_isDomain hk (mul_ne_zero hl hl),totalDegree_mul_of_isDomain hl hl] at hh'
  exact ⟨K,J,V,hK,hV,by rw [hK,totalDegree_mul_of_isDomain hk (right_ne_zero_of_mul ha)];omega⟩

theorem axis_drop [CharP E 2130706433] (hn : F≠0) (ht : 0<F.degreeOf 2)
    (hc : F.degreeOf 2<2130706433) : (dd F).degreeOf 2+1 = F.degreeOf 2 := by
  have hu := degreeOf_pderiv_le_sub_one 2 F
  obtain ⟨m,hm,he⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun x => x 2)
  have hi : F.degreeOf 2=m 2 := (degreeOf_eq_sup ..).trans he
  have hj : Finsupp.single 2 1 ≤ m := Finsupp.single_le_iff.mpr (by omega)
  obtain ⟨ν,rfl⟩ := exists_add_of_le hj
  rw [add_comm] at hm
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at hi
  have hν : ν ∈ (dd F).support := by
    rw [MvPolynomial.mem_support_iff,coeff_pderiv]
    refine mul_ne_zero (mem_support_iff.mp hm) ?_
    rw [←Nat.cast_add_one,Ne,CharP.cast_eq_zero_iff E 2130706433]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h₁ := le_degreeOf_of_mem_support 2 hν
  omega

theorem pair_cubic [CharP E 2130706433] (hp : DoubleCut.topPair H=3)
    (hw : WeightCap Fin.val 6 H) (ha : pd 3 (pd 3 H)≠0) :
    dd (dd (dd (rootPart H)))≠0 := by
  have hd : H.degreeOf 2=3 := by
    have hn : H≠0 := fun h => ha (by rw [h,map_zero,map_zero])
    obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight DoubleCut.tag y)
    have hm : Finsupp.weight DoubleCut.tag x=3 := he.symm.trans hp
    rw [DoubleCut.tag_eq] at hm
    have hq := hw x hx
    change Contact.ord x ≤ 6 at hq
    rw [Contact.ord_eq] at hq
    have := le_degreeOf_of_mem_support 2 hx
    have h₁ := (val_bound H).trans (Finset.sup_le_iff.mpr hw)
    omega
  have hn : H≠0 := fun h => ha (by rw [h,map_zero,map_zero])
  have h₁ := axis_drop hn (by omega) (by omega)
  have hn₁ : dd H≠0 := partial_drop (by omega) (by omega)
  have h₂ := axis_drop hn₁ (by omega) (by omega)
  have hn₂ : dd (dd H)≠0 := partial_drop (by omega) (by omega)
  have hn₃ : dd (dd (dd H))≠0 := partial_drop (by omega) (by omega)
  obtain ⟨hA,hB,_⟩ := quad_ranges hw (by decide)
  have hz : dd (pd 3 (pd 3 H)) = 0 := pderiv_eq_zero_of_degreeOf_eq_zero
    (by have hv : 2*(pd 3 (pd 3 H)).degreeOf 2≤0 := (val_bound _).trans (Finset.sup_le_iff.mpr hA);omega)
  have hm : dd (dd (middle H))=0 := by
    have hv : 2*(middle H).degreeOf 2≤3 := (val_bound _).trans (Finset.sup_le_iff.mpr hB)
    exact pderiv_eq_zero_of_degreeOf_eq_zero (by have := degreeOf_pderiv_le_sub_one 2 (middle H);omega)
  have ht : dd TT=0 := by simp
  simp only [rootPart,map_sub,map_add,pderiv_mul,hz,hm,ht,map_zero,mul_zero,zero_mul,
    zero_add,add_zero,sub_zero]
  rw [←two_mul]
  exact mul_ne_zero two hn₃

theorem tip_product (hu : dd U₂=0) (h₁ : dd (dd Y₀)=0) (h₂ : dd (dd Z₀)=0) :
    dd (dd (dd (U₂*(Y₀*Y₀*Z₀)))) = 6*U₂*dd Y₀*dd Y₀*dd Z₀ := by
  simp only [pderiv_mul,map_add,hu,h₁,h₂,map_zero,zero_mul,mul_zero,zero_add,add_zero]
  ring

theorem tip_silent (hu : dd U₂=0) :
    dd (dd (dd (U₂*F)))=U₂*dd (dd (dd F)) := by
  simp only [pderiv_mul,map_add,hu,map_zero,zero_mul,zero_add]

theorem third_disc (ha : active A₀ 0) (hb : B₁.weightedTotalDegree Fin.val≤3)
    (he : Δ=B₁^2-A₀*C₁) :
    dd (dd (dd Δ)) = -(A₀*dd (dd (dd C₁))) := by
  have hB : dd (dd B₁)=0 := pderiv_eq_zero_of_degreeOf_eq_zero
    (by have := val_bound B₁; have := degreeOf_pderiv_le_sub_one 2 B₁;omega)
  have hA := ha.silent (show (0:Coord)<2 by decide)
  rw [he,sq,map_sub,map_sub,map_sub,tip_silent hA]
  simp only [pderiv_mul,map_add,hB,map_zero,zero_mul,mul_zero,zero_add,add_zero,zero_sub]

theorem step_down (hn : dd F≠0) : (dd F).totalDegree+1≤F.totalDegree := by
  obtain ⟨x,hx,he⟩ := (dd F).support.exists_mem_eq_sup (support_nonempty.mpr hn) Finsupp.degree
  have hy := mem_support_iff.mp hx
  rw [coeff_pderiv] at hy
  have hz := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hy))
  change Finsupp.degree (x + Finsupp.single (2:Coord) 1) ≤ F.totalDegree at hz
  rw [map_add Finsupp.degree,Finsupp.degree_single] at hz
  exact (Nat.add_le_add_right he.le 1).trans hz

theorem third_pack [CharP E 2130706433] (ha : A₀ ≠ 0) (ha' : active A₀ 0)
    (hu : U₂ ∣ A₀) (hr : R ∣ A₀) (he : Δ=P*(R*Q)) (hn : Δ≠0)
    (hQ : Q=U₂*Q₀) (hP : P.degreeOf 2 < (R*Q).degreeOf 2)
    (hδ : Δ.degreeOf 2≤3) (ht : dd (dd (dd Δ))≠0)
    (hv : A₀ ∣ dd (dd (dd Δ))) (hw : active W 1) (hw' : W≠0) (hd : P∣R*Q*W) :
    ∃ L₂, L₂≠0 ∧ A₀ ∣ Δ*L₂^2 ∧ (U₂*L₂).totalDegree+2≤Q.totalDegree ∧
      (P*R).totalDegree+(U₂*L₂).totalDegree+1 ≤ (dd (dd (dd Δ))).totalDegree+Q.totalDegree := by
  have hh : P*(R*Q)≠0 := by rwa [←he]
  have hp := left_ne_zero_of_mul hh
  have hrq := right_ne_zero_of_mul hh
  have hr' := left_ne_zero_of_mul hrq
  have hq := right_ne_zero_of_mul hrq
  have hq' : U₂*Q₀≠0 := by rwa [←hQ]
  have hu' := left_ne_zero_of_mul hq'
  have hq₀ := right_ne_zero_of_mul hq'
  have h₀ : R.degreeOf 2=0 := low_dvd ha' ha hr _ (by decide)
  have h₁ : U₂.degreeOf 2=0 := low_dvd ha' ha hu _ (by decide)
  rw [he,degreeOf_mul_eq hp hrq,degreeOf_mul_eq hr' hq,h₀] at hδ
  rw [degreeOf_mul_eq hr' hq,h₀] at hP
  have hU := pderiv_eq_zero_of_degreeOf_eq_zero h₁
  have hR := pderiv_eq_zero_of_degreeOf_eq_zero h₀
  have hqt : Q.totalDegree=U₂.totalDegree+Q₀.totalDegree := by
    rw [hQ,totalDegree_mul_of_isDomain hu' hq₀]
  by_cases h : P.degreeOf 2=0
  · have hx := pderiv_eq_zero_of_degreeOf_eq_zero h
    have hs : dd (dd (dd Δ)) = P*R*(U₂*dd (dd (dd Q₀))) := by
      rw [he,hQ,tip_silent hx,tip_silent hR,tip_silent hU,mul_assoc]
    rw [hs] at ht
    have hq₃ := right_ne_zero_of_mul ht
    have h₃ := right_ne_zero_of_mul hq₃
    have h₂ : dd (dd Q₀) ≠ 0 := fun hz => h₃ (by rw [hz,map_zero])
    have h₁' : dd Q₀ ≠ 0 := fun hz => h₂ (by rw [hz,map_zero])
    refine ⟨dd (dd (dd Q₀)),h₃,hv.trans ⟨Q₀*dd (dd (dd Q₀)),?_⟩,?_,?_⟩
    · rw [hs,he,hQ];ring
    · rw [totalDegree_mul_of_isDomain hu' h₃]
      have := step_down h₃
      have := step_down h₂
      have := step_down h₁'
      omega
    rw [hs,totalDegree_mul_of_isDomain (left_ne_zero_of_mul ht) hq₃]
    have := degreeOf_le_totalDegree Q 2
    omega
  obtain ⟨Y₀,C₀,Z₀,hy,hz,hco⟩ := peel P Q₀
  have hpy : Y₀*C₀≠0 := by rwa [←hy]
  have hqz : Y₀*Z₀≠0 := by rwa [←hz]
  have hy' := left_ne_zero_of_mul hpy
  have hc' := right_ne_zero_of_mul hpy
  have hz' := right_ne_zero_of_mul hqz
  have hdiv : C₀ ∣ R*U₂*W := by
    rw [hy,hQ,hz,show R*(U₂*(Y₀*Z₀))*W=Y₀*(Z₀*(R*U₂*W)) by ring] at hd
    exact hco.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hy').mp hd)
  have hc : C₀.degreeOf 2=0 := by
    obtain ⟨T,hT⟩ := hdiv
    have hmul := mul_ne_zero (mul_ne_zero hr' hu') hw'
    rw [hT] at hmul
    have hs : (R*U₂*W).degreeOf 2=0 := by
      rw [degreeOf_mul_eq (mul_ne_zero hr' hu') hw',degreeOf_mul_eq hr' hu',h₀,h₁,low_two hw]
    rw [hT,degreeOf_mul_eq hc' (right_ne_zero_of_mul hmul)] at hs
    omega
  have hyp : P.degreeOf 2=Y₀.degreeOf 2 := by rw [hy,degreeOf_mul_eq hy' hc',hc,add_zero]
  have hzq : Q.degreeOf 2=Y₀.degreeOf 2+Z₀.degreeOf 2 := by
    rw [hQ,degreeOf_mul_eq hu' hq₀,h₁,zero_add,hz,degreeOf_mul_eq hy' hz']
  have hY : dd (dd Y₀)=0 := pderiv_eq_zero_of_degreeOf_eq_zero
    (by have := degreeOf_pderiv_le_sub_one 2 Y₀;omega)
  have hZ : dd (dd Z₀)=0 := pderiv_eq_zero_of_degreeOf_eq_zero
    (by have := degreeOf_pderiv_le_sub_one 2 Z₀;omega)
  have hx : dd (C₀*R*U₂)=0 := by
    rw [pderiv_mul,pderiv_mul,hR,hU,pderiv_eq_zero_of_degreeOf_eq_zero hc]
    ring
  have hs : dd (dd (dd Δ))=6*(C₀*R*U₂)*dd Y₀*dd Y₀*dd Z₀ := by
    rw [show Δ=C₀*R*U₂*(Y₀*Y₀*Z₀) by rw [he,hy,hQ,hz];ring,tip_product hx hY hZ]
  let L₂ := 6*dd Y₀*dd Z₀
  have hmul : (P*R)*(U₂*L₂)*dd Y₀=dd (dd (dd Δ))*Y₀ := by
    rw [hy,hs];unfold L₂;ring
  have hne : (P*R)*(U₂*L₂)*dd Y₀≠0 := by rw [hmul]; exact mul_ne_zero ht hy'
  have hl := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hnL := right_ne_zero_of_mul hl
  refine ⟨L₂,hnL,hv.trans ⟨6*Y₀*Y₀*Z₀*dd Z₀,?_⟩,?_,?_⟩
  · rw [hs,he,hQ,hy,hz];unfold L₂;ring
  · have hsix : (6 : MvPolynomial Coord E).totalDegree≤0 :=
      total_of_cap (by simpa only [map_ofNat] using WeightCap.const (w:=fun _ : Coord => 1) (6:E))
    have hL := totalDegree_mul (6*dd Y₀) (dd Z₀)
    have hL' := totalDegree_mul (6:MvPolynomial Coord E) (dd Y₀)
    have := step_down (right_ne_zero_of_mul hne)
    have := step_down (right_ne_zero_of_mul (show 6*dd Y₀*dd Z₀≠0 from hnL))
    rw [totalDegree_mul_of_isDomain hu' hnL,hqt,hz,totalDegree_mul_of_isDomain hy' hz']
    unfold L₂
    omega
  have hdeg := congrArg MvPolynomial.totalDegree hmul
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
    totalDegree_mul_of_isDomain (mul_ne_zero hp hr') hl,totalDegree_mul_of_isDomain ht hy'] at hdeg
  rw [hz,totalDegree_mul_of_isDomain hy' hz'] at hqt
  have := degreeOf_le_totalDegree Z₀ 2
  omega

end ClearRate
set_option maxHeartbeats 4400000 in
theorem Flow.cubic [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (ha₀ : pd 3 (pd 3 H) ≠ 0)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (hw : WeightCap Fin.val 6 H) (hb : H.totalDegree ≤ b) (hbl : 8 ≤ b) (hbh : b ≤ 17)
    (h12 : 12≤b) (hpair : DoubleCut.topPair H=3) :
    ∃ R V, Quick d₀ H R V (3*b-10) 3 := by
  let G := pd 3 H
  let A := pd 3 G
  let B := middle H
  let C₀ := rootPart H
  let Δ := B^2-A*C₀
  have he : Δ=G^2-A*(H+H) := by
    unfold Δ B A G C₀ rootPart middle
    ring
  have hh : φ H=0 := (hp _).mpr dvd_rfl
  have he' : φ G^2=φ Δ := by rw [he,map_sub,map_pow,map_mul,map_add,hh];ring
  have hg : G.degreeOf 3 = 1 := by
    have hl := degree_if_partial ha₀
    have hu := degreeOf_pderiv_le_sub_one 3 H
    unfold G;omega
  have hh' : G=A*TT+B := by unfold B A G middle;ring
  obtain ⟨hA,hB,hC⟩ := quad_active hw (hb.trans (by omega))
  have hAn : φ A≠0 := low_ne hp hH (hA.weaken (by decide)) ha₀
  have hΔ : active Δ 2 := by
    rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
      (kept_iff.mpr (mult_active (hA.weaken (by decide)) hC)))
  have hn : Δ≠0 := fun h => pow_ne_zero 2 hH (he'.trans (by rw [h,map_zero]))
  obtain ⟨ha,hb',hc⟩ := quad_ranges hw (by decide)
  have hc' : WeightCap Fin.val 6 Δ := by
    rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact (hb'.mul hb').sub (ha.mul hc)
  obtain ⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hsq,htop,hwitness,hu,hv⟩ := hf.factored_quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
    (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
  let L := 2*A*(P*R)
  let F := numerator d₀ A B R P U V
  have hΔ₀ : Δ=P*R*Q := by rw [hf₁,mul_assoc]
  have hn' : P*R*Q≠0 := hΔ₀ ▸ hn
  have hn₁ := left_ne_zero_of_mul hn'
  have hn₂ := right_ne_zero_of_mul hn'
  have hl : active (P*R) 2 := (low_factor (by rwa [←hΔ₀]) hn').1
  have hL : active L 2 := mult_active (mult_active
    (kept_iff.mp (by simpa only [map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
    (hA.weaken (by decide))) hl
  have hdeg : 1 ≤ Δ.degreeOf 2 := by rw [hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
  have hV : φ F=φ L*D₀ (φ TT) := hf.velocity hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
  obtain ⟨ha₁,hb₁,hc₁⟩ := quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
  have hwr : R.weightedTotalDegree Fin.val=0 := by
    obtain ⟨D,hD⟩ := hr
    have hh := univariate_degree hA
    change A.weightedTotalDegree _ = 0 at hh
    have hnA : A≠0 := ha₀
    change A=R*D at hD
    rw [hD] at hh hnA
    rw [weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
    omega
  have hpr : WeightCap Fin.val 2 (P*R) :=
    (show WeightCap Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
      (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
  have hfast : (swift d₀ L F).Small Fin.val 3 :=
    fast_size hf₁ hn hu hv ha hb' hc hpr (by decide) (by decide : (2:Coord).val+1=(3:Coord).val)
    (by decide) (by decide) (by have := val_bound Δ;change 2≤_;omega) (after_index 3)
  have hnA : A≠0 := ha₀
  have hx := numerator_formula hf₁ hu hv
  have hd₀ : Δ.totalDegree≤2*b-2 := by
    apply total_of_cap
    rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact ((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;omega)).sub
      ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;omega))
  have hd₁ : A.totalDegree≤b-2 := total_of_cap ha₁
  have ht := ClearRate.third_disc hA (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl)
  have htip : pd 2 (pd 2 (pd 2 C₀))≠0 := ClearRate.pair_cubic hpair hw ha₀
  have ht' : pd 2 (pd 2 (pd 2 Δ))≠0 := by rw [ht];exact neg_ne_zero.mpr (mul_ne_zero hnA htip)
  have hv' : A ∣ pd 2 (pd 2 (pd 2 Δ)) := by rw [ht]; exact dvd_neg.mpr (dvd_mul_right ..)
  have htd : (pd 2 (pd 2 (pd 2 Δ))).totalDegree≤A.totalDegree+(b-3) := by
    rw [ht,totalDegree_neg,totalDegree_mul_of_isDomain hnA htip]
    have hx : (pd 2 (pd 2 (pd 2 C₀))).totalDegree≤b-3 :=
      total_of_cap (by simpa only [Nat.sub_sub] using (((hc₁.pd 2).pd 2).pd 2))
    omega
  obtain ⟨U₀,A',Q',hx₀,hq₀,hrel⟩ := peel A Q
  obtain ⟨W,hw₀,hw₁,hw₂⟩ := hwitness
  obtain ⟨L₂,hL₂,hdiv,hdeg₂,hbound⟩ := ClearRate.third_pack hnA hA ⟨A',hx₀⟩ hr hf₁ hn
    hq₀ htop (by have := (val_bound Δ).trans (show Δ.weightedTotalDegree Fin.val≤6 from Finset.sup_le_iff.mpr hc');omega)
    ht' hv' hw₀ hw₁ hw₂
  have hs₀ := ClearRate.short_square hA (show Δ=B^2-A*C₀ from rfl) hdiv hx
  have hs₁ := ClearRate.clear_square hnA hx₀ hq₀ hrel hs₀
  obtain ⟨K,J,N,hK,hN,hcut⟩ := ClearRate.extract_square hnA
    (mul_ne_zero (left_ne_zero_of_mul (show U₀*A'≠0 by rwa [←hx₀])) hL₂) hs₁
  have hnK : K*J≠0 := by rwa [←hK]
  have hk := left_ne_zero_of_mul hnK
  have hj := right_ne_zero_of_mul hnK
  have htotal : A.totalDegree=K.totalDegree+J.totalDegree := by rw [hK,totalDegree_mul_of_isDomain hk hj]
  have hal : (P*R).totalDegree+Q.totalDegree≤2*b-2 := by
    rwa [hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at hd₀
  have htarget : (P*R).totalDegree+(b-2)≤K.totalDegree+(3*b-10) := by omega
  have hspeed : (swift d₀ L F).Small (fun _ => 1) (K.totalDegree+(3*b-10)) :=
    fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total le_rfl)
      (by change 2*1≤b;omega) (by decide : 1+0=1)
      (by change (P*R).totalDegree+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
      (by rw [weighed_singleton]; exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
  let L' := 2*J*(P*R)
  change A=K*J at hK
  have heL : L=K*L' := by unfold L L';rw [hK];ring
  have hnL : φ L≠0 := by
    have hhφ : φ (P*R)≠0 := low_ne hp hH hl hn₁
    have htwo : (2:Φ)≠0 := by
      rw [show (2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
    unfold L;rw [map_mul,map_mul,map_ofNat]
    exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
  rw [heL,map_mul] at hnL
  have hvel : φ N=φ L'*D₀ (φ TT) := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
    change F=K*N at hN
    rw [heL,hN,map_mul,map_mul,mul_assoc] at hV
    exact hV
  have hhL : active L' 2 := (low_factor (by rwa [←heL])
    (show K*L' ≠ 0 from fun h => hnL (by rw [←map_mul,h,map_zero]))).2
  change F=K*N at hN
  rw [hN] at hspeed hfast
  refine ⟨L',N,hhL,?_,?_,?_,rapid_contact hp hH hf hvel⟩
  · have hh : WeightCap (fun _ : Coord => 1) (1+(K.totalDegree+(3*b-10))) (K*N) := by
      simpa only [swift,ite_true] using hspeed.velocity 3
    apply swift_small d₀ ((ClearRate.two_cap.mul (WeightCap.of_total (le_refl J.totalDegree))).mul
      (WeightCap.of_total (le_refl (P*R).totalDegree))) _ _ _ (after_one 3)
    · apply weight_cancel hk
      rw [weighed_singleton]
      exact hh.mono (by change 1+(K.totalDegree+(3*b-10))≤K.totalDegree+(1+(3*b-10));omega)
    · omega
    change 1≤_
    omega
  · have hJ : WeightCap Fin.val 0 J := by
      change WeightCap Fin.val 0 A at ha
      rw [hK] at ha
      exact weight_cancel hk (ha.mono (Nat.zero_le _))
    have hV : WeightCap Fin.val (Fin.val (3:Coord)+3) (K*N) := by
      simpa only [swift,ite_true] using hfast.velocity 3
    have htwo : WeightCap Fin.val 0 (2 : MvPolynomial Coord E) := by
      simpa only [map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
    exact swift_small d₀ ((htwo.mul hJ).mul hpr)
      (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) (by decide) (by decide) (after_index 3)
  intro x hx₁ hx₂ hx₃
  have h : eval x L≠0 := rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
  rw [heL,map_mul] at h
  exact right_ne_zero_of_mul h




theorem Flow.cubicLow [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (ha₀ : pd 3 (pd 3 H) ≠ 0)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (hw : WeightCap Fin.val 6 H) (hb : H.totalDegree ≤ b) (hbl : 8 ≤ b) (hbh : b ≤ 17)
    (h12 : 9≤b) (hpair : DoubleCut.topPair H=3) :
    ∃ R V, Quick d₀ H R V (3*b-9) 3 := by
  let G := pd 3 H
  let A := pd 3 G
  let B := middle H
  let C₀ := rootPart H
  let Δ := B^2-A*C₀
  have he : Δ=G^2-A*(H+H) := by
    unfold Δ B A G C₀ rootPart middle
    ring
  have hh : φ H=0 := (hp _).mpr dvd_rfl
  have he' : φ G^2=φ Δ := by rw [he,map_sub,map_pow,map_mul,map_add,hh];ring
  have hg : G.degreeOf 3 = 1 := by
    have hl := degree_if_partial ha₀
    have hu := degreeOf_pderiv_le_sub_one 3 H
    unfold G;omega
  have hh' : G=A*TT+B := by unfold B A G middle;ring
  obtain ⟨hA,hB,hC⟩ := quad_active hw (hb.trans (by omega))
  have hAn : φ A≠0 := low_ne hp hH (hA.weaken (by decide)) ha₀
  have hΔ : active Δ 2 := by
    rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
      (kept_iff.mpr (mult_active (hA.weaken (by decide)) hC)))
  have hn : Δ≠0 := fun h => pow_ne_zero 2 hH (he'.trans (by rw [h,map_zero]))
  obtain ⟨ha,hb',hc⟩ := quad_ranges hw (by decide)
  have hc' : WeightCap Fin.val 6 Δ := by
    rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact (hb'.mul hb').sub (ha.mul hc)
  obtain ⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hsq,htop,hwitness,hu,hv⟩ := hf.factored_quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
    (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
  let L := 2*A*(P*R)
  let F := numerator d₀ A B R P U V
  have hΔ₀ : Δ=P*R*Q := by rw [hf₁,mul_assoc]
  have hn' : P*R*Q≠0 := hΔ₀ ▸ hn
  have hn₁ := left_ne_zero_of_mul hn'
  have hn₂ := right_ne_zero_of_mul hn'
  have hl : active (P*R) 2 := (low_factor (by rwa [←hΔ₀]) hn').1
  have hL : active L 2 := mult_active (mult_active
    (kept_iff.mp (by simpa only [map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
    (hA.weaken (by decide))) hl
  have hdeg : 1 ≤ Δ.degreeOf 2 := by rw [hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
  have hV : φ F=φ L*D₀ (φ TT) := hf.velocity hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
  obtain ⟨ha₁,hb₁,hc₁⟩ := quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
  have hwr : R.weightedTotalDegree Fin.val=0 := by
    obtain ⟨D,hD⟩ := hr
    have hh := univariate_degree hA
    change A.weightedTotalDegree _ = 0 at hh
    have hnA : A≠0 := ha₀
    change A=R*D at hD
    rw [hD] at hh hnA
    rw [weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
    omega
  have hpr : WeightCap Fin.val 2 (P*R) :=
    (show WeightCap Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
      (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
  have hfast : (swift d₀ L F).Small Fin.val 3 :=
    fast_size hf₁ hn hu hv ha hb' hc hpr (by decide) (by decide : (2:Coord).val+1=(3:Coord).val)
    (by decide) (by decide) (by have := val_bound Δ;change 2≤_;omega) (after_index 3)
  have hnA : A≠0 := ha₀
  have hx := numerator_formula hf₁ hu hv
  have hd₀ : Δ.totalDegree≤2*b-2 := by
    apply total_of_cap
    rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact ((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;omega)).sub
      ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;omega))
  have hd₁ : A.totalDegree≤b-2 := total_of_cap ha₁
  have ht := ClearRate.third_disc hA (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl)
  have htip : pd 2 (pd 2 (pd 2 C₀))≠0 := ClearRate.pair_cubic hpair hw ha₀
  have ht' : pd 2 (pd 2 (pd 2 Δ))≠0 := by rw [ht];exact neg_ne_zero.mpr (mul_ne_zero hnA htip)
  have hv' : A ∣ pd 2 (pd 2 (pd 2 Δ)) := by rw [ht]; exact dvd_neg.mpr (dvd_mul_right ..)
  have htd : (pd 2 (pd 2 (pd 2 Δ))).totalDegree≤A.totalDegree+(b-3) := by
    rw [ht,totalDegree_neg,totalDegree_mul_of_isDomain hnA htip]
    have hx : (pd 2 (pd 2 (pd 2 C₀))).totalDegree≤b-3 :=
      total_of_cap (by simpa only [Nat.sub_sub] using (((hc₁.pd 2).pd 2).pd 2))
    omega
  obtain ⟨U₀,A',Q',hx₀,hq₀,hrel⟩ := peel A Q
  obtain ⟨W,hw₀,hw₁,hw₂⟩ := hwitness
  obtain ⟨L₂,hL₂,hdiv,hdeg₂,hbound⟩ := ClearRate.third_pack hnA hA ⟨A',hx₀⟩ hr hf₁ hn
    hq₀ htop (by have := (val_bound Δ).trans (show Δ.weightedTotalDegree Fin.val≤6 from Finset.sup_le_iff.mpr hc');omega)
    ht' hv' hw₀ hw₁ hw₂
  have hs₀ := ClearRate.short_square hA (show Δ=B^2-A*C₀ from rfl) hdiv hx
  have hs₁ := ClearRate.clear_square hnA hx₀ hq₀ hrel hs₀
  obtain ⟨K,J,N,hK,hN,hcut⟩ := ClearRate.extract_square hnA
    (mul_ne_zero (left_ne_zero_of_mul (show U₀*A'≠0 by rwa [←hx₀])) hL₂) hs₁
  have hnK : K*J≠0 := by rwa [←hK]
  have hk := left_ne_zero_of_mul hnK
  have hj := right_ne_zero_of_mul hnK
  have htotal : A.totalDegree=K.totalDegree+J.totalDegree := by rw [hK,totalDegree_mul_of_isDomain hk hj]
  have hal : (P*R).totalDegree+Q.totalDegree≤2*b-2 := by
    rwa [hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at hd₀
  have htarget : (P*R).totalDegree+(b-2)≤K.totalDegree+(3*b-9) := by omega
  have hspeed : (swift d₀ L F).Small (fun _ => 1) (K.totalDegree+(3*b-9)) :=
    fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total le_rfl)
      (by change 2*1≤b;omega) (by decide : 1+0=1)
      (by change (P*R).totalDegree+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
      (by rw [weighed_singleton]; exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
  let L' := 2*J*(P*R)
  change A=K*J at hK
  have heL : L=K*L' := by unfold L L';rw [hK];ring
  have hnL : φ L≠0 := by
    have hhφ : φ (P*R)≠0 := low_ne hp hH hl hn₁
    have htwo : (2:Φ)≠0 := by
      rw [show (2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
    unfold L;rw [map_mul,map_mul,map_ofNat]
    exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
  rw [heL,map_mul] at hnL
  have hvel : φ N=φ L'*D₀ (φ TT) := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
    change F=K*N at hN
    rw [heL,hN,map_mul,map_mul,mul_assoc] at hV
    exact hV
  have hhL : active L' 2 := (low_factor (by rwa [←heL])
    (show K*L' ≠ 0 from fun h => hnL (by rw [←map_mul,h,map_zero]))).2
  change F=K*N at hN
  rw [hN] at hspeed hfast
  refine ⟨L',N,hhL,?_,?_,?_,rapid_contact hp hH hf hvel⟩
  · have hh : WeightCap (fun _ : Coord => 1) (1+(K.totalDegree+(3*b-9))) (K*N) := by
      simpa only [swift,ite_true] using hspeed.velocity 3
    apply swift_small d₀ ((ClearRate.two_cap.mul (WeightCap.of_total (le_refl J.totalDegree))).mul
      (WeightCap.of_total (le_refl (P*R).totalDegree))) _ _ _ (after_one 3)
    · apply weight_cancel hk
      rw [weighed_singleton]
      exact hh.mono (by change 1+(K.totalDegree+(3*b-9))≤K.totalDegree+(1+(3*b-9));omega)
    · omega
    change 1≤_
    omega
  · have hJ : WeightCap Fin.val 0 J := by
      change WeightCap Fin.val 0 A at ha
      rw [hK] at ha
      exact weight_cancel hk (ha.mono (Nat.zero_le _))
    have hV : WeightCap Fin.val (Fin.val (3:Coord)+3) (K*N) := by
      simpa only [swift,ite_true] using hfast.velocity 3
    have htwo : WeightCap Fin.val 0 (2 : MvPolynomial Coord E) := by
      simpa only [map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
    exact swift_small d₀ ((htwo.mul hJ).mul hpr)
      (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) (by decide) (by decide) (after_index 3)
  intro x hx₁ hx₂ hx₃
  have h : eval x L≠0 := rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
  rw [heL,map_mul] at h
  exact right_ne_zero_of_mul h




end Aster71.Plane
end
end

set_option autoImplicit false
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane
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
variable {F K₁ N₁ J : MvPolynomial Coord E}
local notation "cap" => WeightCap (fun _ : Coord => 1)
local notation "sl" => Bevel.slope
local notation "cost" => weightedTotalDegree Bevel.slope

theorem tilt_bounds (F : MvPolynomial Coord E) :
    F.totalDegree ≤ cost F ∧ cost F ≤ F.totalDegree + F.weightedTotalDegree Fin.val := by
  constructor
  · refine Finset.sup_le fun ν hν => ?_
    apply le_trans _ (Finset.le_sup (f:=Finsupp.weight sl) hν)
    rw [Bevel.slope_eq]
    exact Nat.le_add_right ..
  refine Finset.sup_le fun ν hν => ?_
  have hh : ν.degree ≤ F.totalDegree := le_totalDegree hν
  have hv : Finsupp.weight Fin.val ν ≤ F.weightedTotalDegree Fin.val :=
    Finset.le_sup (f:=Finsupp.weight Fin.val) hν
  rw [Bevel.slope_eq]
  rw [Finsupp.weight_eq_sum] at hv
  simp [Fin.sum_univ_succ,smul_eq_mul] at hv
  omega

theorem tilt_zero (hf : F.weightedTotalDegree Fin.val=0) : cost F=F.totalDegree := by
  obtain ⟨h,h'⟩ := tilt_bounds F
  omega

theorem tilt_quad (hn : F≠0) (hf : 2≤F.degreeOf 1) : 4≤cost F := by
  obtain ⟨ν,hν,hv⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun u => u (1:Coord))
  rw [degreeOf_eq_sup,hv] at hf
  apply le_trans _ (Finset.le_sup (f:=Finsupp.weight sl) hν)
  rw [Bevel.slope_eq,Contact.deg_eq]
  omega

theorem tilt_product (hp : P≠0) (hq : Q≠0) (h : P.weightedTotalDegree Fin.val=0)
    (hh : Q.totalDegree+2 ≤ cost Q) :
    (P*Q).totalDegree+2 ≤ cost (P*Q) := by
  rw [weightedTotalDegree_mul _ _ _ hp hq,totalDegree_mul_of_isDomain hp hq,tilt_zero h]
  omega

theorem tilt_chain (hp : active P 1) (i : ℕ) : active ((pd 1)^[i] P) 1 := by
  induction i with
  | zero => exact hp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    intro a ha
    apply ih a
    exact mem_vars_iff_degreeOf_ne_zero.mpr fun he =>
      (mem_vars_iff_degreeOf_ne_zero.mp ha)
        (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 1 a _).trans_eq he))
theorem tilt_full [CharP E 2130706433] (hP : Squarefree P)
    (hn : P*Q ≠ 0) (hu : (P*Q).degreeOf 1 ≤ 4)
    (hd : P*Q ∣ (pderiv 1 (P*Q))^10) (hh₀ : active P 1)
    (hw : (P*Q).weightedTotalDegree Fin.val ≤ 4) (hw₀ : 2 ≤ P.weightedTotalDegree Fin.val)
    (ht : Q.totalDegree+2≤cost Q) : (P*Q).totalDegree+4 ≤ cost (P*Q) := by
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
  have hnU := right_ne_zero_of_mul hv
  have hz := affine_weight (tilt_chain hh₀ j)
  rw [hj'] at hz
  rw [weightedTotalDegree_mul _ _ _ hp hq] at hw
  have hd := congrArg (weightedTotalDegree Fin.val) hU
  rw [weightedTotalDegree_mul _ _ _ hq hj,weightedTotalDegree_mul _ _ _ hp hnU] at hd
  have hu₀ := tilt_zero (show U.weightedTotalDegree Fin.val=0 by omega)
  have he := congrArg (weightedTotalDegree sl) hU
  rw [weightedTotalDegree_mul _ _ _ hq hj,weightedTotalDegree_mul _ _ _ hp hnU,hu₀] at he
  have h₁ := congrArg totalDegree hU
  rw [totalDegree_mul_of_isDomain hq hj,totalDegree_mul_of_isDomain hp hnU] at h₁
  have h₂ := (tilt_bounds ((pd 1)^[j] P)).1
  rw [weightedTotalDegree_mul _ _ _ hp hq,totalDegree_mul_of_isDomain hp hq]
  omega

theorem shorten_edge [CharP E 2130706433] (ha : active A₀ 0) (hn : A₀≠0)
    (hB : B₁.weightedTotalDegree Fin.val ≤ 3) (he : Δ=B₁^2-A₀*C₁)
    (hr : R ∣ A₀) (hrel : Δ=P*(R*Q)) (hΔ : Δ ≠ 0) (hact : active Δ 2) (hw : Δ.weightedTotalDegree Fin.val ≤ 6)
    (hP : Squarefree P) (hQ : 0<Q.degreeOf 2)
    (hu : U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
    (hv : Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁)
    (hl : Δ.degreeOf 2=1) (hh : pd 2 Δ ∣ (pd 1 (pd 2 Δ))^10)
    (hL : 2≤P.weightedTotalDegree Fin.val) :
    ∃ J K U : MvPolynomial Coord E, A₀=K*J ∧
      numerator d₀ A₀ B₁ R P U₂ V₂ = K*U ∧ J.totalDegree + 3 ≤ Q.totalDegree ∧
      J.totalDegree + 2 ≤ (pd 2 Q).totalDegree ∧ pd 2 Δ = P * (R*pd 2 Q) ∧
      ((J.totalDegree+3 ≤ (pd 2 Q).totalDegree ∧ J.totalDegree+4 ≤ Q.totalDegree) ∨
        (pd 2 Δ).totalDegree+4 ≤ cost (pd 2 Δ)) := by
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
  refine ⟨by omega,?_,hlead,?_⟩
  · rw [hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')];omega
  by_cases hvv : 3 ≤ V.totalDegree
  · left
    rw [hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')]
    constructor <;> omega
  right
  have hw₀ : WeightCap Fin.val 6 Δ := Finset.sup_le_iff.mp hw
  have hw₁ : WeightCap Fin.val 4 (pd 2 Δ) := hw₀.pd 2
  rw [hlead] at hw₁ ⊢
  apply tilt_full hP hne hsize hh hp (Finset.sup_le_iff.mpr hw₁) hL
  have hwA := univariate_degree ha
  have hwJ : J.weightedTotalDegree Fin.val=0 := by
    have hneA : J*K≠0 := by rwa [← hA]
    rw [hA,weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hneA) (right_ne_zero_of_mul hneA)] at hwA
    omega
  have hwR : R.weightedTotalDegree Fin.val=0 := by
    obtain ⟨W,hW⟩ := hr
    rw [hW] at hn hwA
    rw [weightedTotalDegree_mul _ _ _ hR (right_ne_zero_of_mul hn)] at hwA
    omega
  apply tilt_product hR hnot hwR
  rw [hJ]
  apply tilt_product (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot') hwJ
  have hcost := tilt_quad (right_ne_zero_of_mul hnot') (by omega)
  omega
theorem tilt_top [CharP E 2130706433]
    (ha : active A₀ 0) (hB : B₁.weightedTotalDegree Fin.val ≤ 3)
    (he : Δ=B₁^2-A₀*C₁) (hl : Δ.degreeOf 2=1)
    (hC : WeightCap sl 15 C₁) :
    2*cost (pd 2 B₁) ≤ A₀.totalDegree+11 ∧
    cost (pd 2 Δ) ≤ max (cost B₁ + cost (pd 2 B₁)) (A₀.totalDegree+13) := by
  have h₀ := ha.silent (show (0:Coord)<2 by decide)
  have hc : pd 2 (pd 2 Δ)=0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (by have := degreeOf_pderiv_le_sub_one 2 Δ;omega)
  have hb' : pd 2 (pd 2 B₁)=0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (by
      have := degreeOf_pderiv_le_sub_one 2 B₁; have := val_bound B₁;omega)
  have hh : pd 2 Δ=2*B₁*pd 2 B₁-A₀*pd 2 C₁ := by
    rw [he,sq,map_sub,pderiv_mul,pderiv_mul,h₀];ring
  have ha₁ : WeightCap sl A₀.totalDegree A₀ := Finset.sup_le_iff.mp (tilt_zero (univariate_degree ha)).le
  have ht : WeightCap sl 0 (2:MvPolynomial Coord E) := by
    simpa only [map_ofNat] using WeightCap.const (w:=sl) (2:E)
  have hb₁ : WeightCap sl (cost B₁) B₁ := Finset.sup_le_iff.mp le_rfl
  constructor
  · have eq : 2*(pd 2 B₁*pd 2 B₁)=A₀*pd 2 (pd 2 C₁) := by
      rw [he,sq,map_sub,pderiv_mul,pderiv_mul,h₀,zero_mul,zero_add,map_sub,
        map_add,pderiv_mul,pderiv_mul,pderiv_mul,h₀,hb'] at hc
      linear_combination hc
    by_cases hz : pd 2 B₁=0
    · simp [hz,weightedTotalDegree]
    have hv : WeightCap sl (A₀.totalDegree+11) (2*(pd 2 B₁*pd 2 B₁)) := by
      rw [eq]
      exact (ha₁.mul ((hC.pd 2).pd 2)).mono (by change _+(15-2-2)≤_;omega)
    have hdeg : cost (2*(pd 2 B₁*pd 2 B₁)) ≤ _ := Finset.sup_le_iff.mpr hv
    rw [weightedTotalDegree_mul _ _ _ two (mul_ne_zero hz hz),weightedTotalDegree_mul _ _ _ hz hz] at hdeg
    omega
  · apply Finset.sup_le_iff.mpr
    rw [hh]
    have hv : WeightCap sl (cost (pd 2 B₁)) (pd 2 B₁) := Finset.sup_le_iff.mp le_rfl
    exact (((ht.mul hb₁).mul hv).mono (by omega)).sub
      ((ha₁.mul (hC.pd 2)).mono (by change A₀.totalDegree + (15-2) ≤ _;omega))
theorem lower_edge [CharP E 2130706433]
    (ha : active A₀ 0) (hB : B₁.weightedTotalDegree Fin.val ≤ 3)
    (he : Δ=B₁^2-A₀*C₁) (hl : Δ.degreeOf 2=1)
    (hA : A₀.totalDegree≤b-2) (hb₁ : B₁.totalDegree≤b-1)
    (hC : cap b C₁) (hb : 8 ≤ b)
    (hn : K₁≠0) (hq : Q≠0)
    (h₁ : A₀.totalDegree+4 ≤ Q.totalDegree+K₁.totalDegree)
    (h₂ : max A₀.totalDegree (pd 2 B₁).totalDegree+B₁.totalDegree+b ≤ Q.totalDegree+K₁.totalDegree+(1+(2*b-6)))
    (hc : Q*(K₁*N₁)=pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁) - 2*Δ*headRise d₀ A₀ B₁) :
    cap (1+(2*b-6)) N₁ := by
  obtain ⟨hl₁,hl₂,hl₃⟩ := first_bounds ha hB he hl hC hb
  let k := max A₀.totalDegree (pd 2 B₁).totalDegree
  have hk : k ≤ b-2 := by unfold k;omega
  have hs : k+B₁.totalDegree+b ≤ Q.totalDegree+K₁.totalDegree+(1+(2*b-6)) := by
    exact h₂
  have hv : pd 2 Δ=2*B₁*pd 2 B₁-A₀*pd 2 C₁ := by
    rw [he,sq,map_sub,pderiv_mul,pderiv_mul,ha.silent (show (0:Coord)<2 by decide)];ring
  have hX : Q*(K₁*N₁) = A₀*(2*pathD d₀ B₁*(B₁*TT+C₁) - pathD d₀ C₁*(A₀*TT+B₁)
      + pd 2 C₁*(B₁*TT+C₁) + (pathD d₀ A₀ + 2*pd 2 B₁)*(C₁*TT)) -
      (pathD d₀ A₀ + 2*pd 2 B₁)*B₁*(C₁+2*B₁*TT) := by
    rw [hc,hv,he,map_sub,Derivation.leibniz_pow,Derivation.leibniz]
    simp only [smul_eq_mul,nsmul_eq_mul,headRise]
    ring
  have ha₁ := WeightCap.of_total (le_rfl : A₀.totalDegree ≤ _)
  have ht := WeightCap.of_total (le_rfl : B₁.totalDegree ≤ _)
  have htk : cap k (pathD d₀ A₀+2*pd 2 B₁) :=
    ((path d₀ ha₁).mono (le_max_left ..)).add
      ((two_cap.mul (WeightCap.of_total (le_rfl : (pd 2 B₁).totalDegree ≤ _))).mono
        (by rw [zero_add];exact le_max_right ..))
  have htc : cap 1 TT := WeightCap.var 3
  have hbt : cap b (B₁*TT+C₁) := ((ht.mul htc).mono (by omega)).add hC
  have hat : cap (b-1) (A₀*TT+B₁) := ((ha₁.mul htc).mono (by omega)).add (ht.mono hb₁)
  apply weight_cancel hn
  apply weight_cancel hq
  rw [hX,weighed_singleton,weighed_singleton]
  let m := b+(b-1)
  have hi : cap m (2*pathD d₀ B₁*(B₁*TT+C₁) - pathD d₀ C₁*(A₀*TT+B₁)
        + pd 2 C₁*(B₁*TT+C₁) + (pathD d₀ A₀ + 2*pd 2 B₁)*(C₁*TT)) := by
    unfold m
    exact (((((two_cap.mul (path d₀ ht)).mul hbt).mono (by omega)).sub
      ((path d₀ hC).mul hat)).add (((hC.pd 2).mul hbt).mono
        (by change b-1+b≤_;omega))).add ((htk.mul (hC.mul htc)).mono (by omega))
  exact ((ha₁.mul hi).mono (by unfold m;omega)).sub (((htk.mul ht).mul
    (hC.add (((two_cap.mul ht).mul htc).mono (by omega)))).mono (by omega))


theorem cut_edge [CharP E 2130706433]
    (ha : active A₀ 0) (hB : B₁.weightedTotalDegree Fin.val ≤ 3)
    (he : Δ=B₁^2-A₀*C₁) (hl : Δ.degreeOf 2=1)
    (hA : A₀.totalDegree≤b-2) (hb₁ : B₁.totalDegree≤b-1)
    (hC : cap b C₁) (hb : 8 ≤ b) (hn : A₀≠0) (hΔ : Δ≠0)
    (h₀ : A₀=K₁*J) (h₁ : J.totalDegree+3 ≤ Q.totalDegree)
    (h₂ : J.totalDegree+2 ≤ (pd 2 Q).totalDegree)
    (h₃ : Δ=P*(R*Q)) (h₄ : pd 2 Δ=P*(R*pd 2 Q))
    (hc : Q*(K₁*N₁)=pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁) - 2*Δ*headRise d₀ A₀ B₁)
    (h12 : b=12) (hsC : WeightCap sl 15 C₁)
    (hT : (J.totalDegree+3 ≤ (pd 2 Q).totalDegree ∧ J.totalDegree+4 ≤ Q.totalDegree) ∨
      (pd 2 Δ).totalDegree+4 ≤ cost (pd 2 Δ))
    (hN : (P*R).totalDegree+10≤K₁.totalDegree+18 → cap (1+(K₁.totalDegree+18)) (K₁*N₁))
    (ha₀ : WeightCap Fin.val 0 A₀) (hpr : WeightCap Fin.val 2 (P*R))
    (hf : (swift d₀ (2*A₀*(P*R)) (K₁*N₁)).Small Fin.val 3) :
    (swift d₀ (2*J*(P*R)) N₁).Small (fun _ => 1) (2*b-6) ∧
    (swift d₀ (2*J*(P*R)) N₁).Small Fin.val 3 := by
  have hn' : K₁*J≠0 := by rwa [←h₀]
  have hk := left_ne_zero_of_mul hn'
  have hj := right_ne_zero_of_mul hn'
  have h₅ : A₀.totalDegree=K₁.totalDegree+J.totalDegree := by rw [h₀,totalDegree_mul_of_isDomain hk hj]
  rw [←mul_assoc] at h₃ h₄
  have hh : P*R*Q ≠ 0 := by rwa [←h₃]
  have hq := right_ne_zero_of_mul hh
  have hp := left_ne_zero_of_mul hh
  have hh' : P*R*pd 2 Q ≠ 0 := by
    rw [←h₄]; exact partial_drop (by omega) (by omega)
  have he₁ : Δ.totalDegree=(P*R).totalDegree+Q.totalDegree := by
    rw [h₃,totalDegree_mul_of_isDomain hp hq]
  have he₂ : (pd 2 Δ).totalDegree=(P*R).totalDegree+(pd 2 Q).totalDegree := by
    rw [h₄,totalDegree_mul_of_isDomain hp (right_ne_zero_of_mul hh')]
  have hval : Δ.totalDegree ≤ 2*b-2 := by
    apply total_of_cap
    rw [he,sq]
    exact (((WeightCap.of_total hb₁).mul (WeightCap.of_total hb₁)).mono (by omega)).sub
      (((WeightCap.of_total hA).mul hC).mono (by omega))
  have hnum : cap (1+(2*b-6)) N₁ ∧ J.totalDegree+(P*R).totalDegree ≤ 2*b-6 := by
    by_cases hh' : (P*R).totalDegree+10≤K₁.totalDegree+18
    · refine ⟨?_,by omega⟩
      apply weight_cancel hk
      rw [weighed_singleton]
      exact (hN hh').mono (by omega)
    obtain ⟨ht,hu,hv⟩ := first_bounds ha hB he hl hC hb
    obtain ⟨hz₀,hz₁⟩ := tilt_top ha hB he hl hsC
    have hz₂ := (tilt_bounds B₁).2
    have hₐ : A₀.totalDegree+4 ≤ Q.totalDegree+K₁.totalDegree := by omega
    have hᵦ : max A₀.totalDegree (pd 2 B₁).totalDegree + B₁.totalDegree + b ≤
        Q.totalDegree+K₁.totalDegree+(1+(2*b-6)) := by omega
    exact ⟨lower_edge ha hB he hl hA hb₁ hC hb hk hq hₐ hᵦ hc,by omega⟩
  constructor
  · have hJ := WeightCap.of_total (le_rfl : J.totalDegree ≤ _)
    have hP := WeightCap.of_total (le_rfl : (P*R).totalDegree ≤ _)
    exact swift_small d₀ ((two_cap.mul hJ).mul hP)
      hnum.1
      (by omega) (by change 1≤_;omega) (after_one 3)
  have hJ : WeightCap Fin.val 0 J := by
    rw [h₀] at ha₀
    exact weight_cancel hk (ha₀.mono (Nat.zero_le _))
  have hV : WeightCap Fin.val (Fin.val (3:Coord)+3) (K₁*N₁) := by
    simpa only [swift,ite_true] using hf.velocity 3
  have htwo : WeightCap Fin.val 0 (2 : MvPolynomial Coord E) := by
    simpa only [map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
  exact swift_small d₀ ((htwo.mul hJ).mul hpr)
    (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) (by decide) (by decide) (after_index 3)


theorem cut_long [CharP E 2130706433] (ha : active A₀ 0) (hn : A₀≠0)
    (hB : B₁.weightedTotalDegree Fin.val ≤ 3) (he : Δ=B₁^2-A₀*C₁)
    (hr : R ∣ A₀) (hrel : Δ=P*(R*Q)) (hΔ : Δ ≠ 0) (hact : active Δ 2) (hw : Δ.weightedTotalDegree Fin.val ≤ 6)
    (hQ : 0<Q.degreeOf 2) (hwP : P.weightedTotalDegree Fin.val≤1)
    (hu : U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
    (hv : Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁)
    (hB₁ : B₁.totalDegree ≤ 11) (hC : cap 12 C₁) (hD : Δ.totalDegree ≤ 22) :
    ∃ J K U : MvPolynomial Coord E, A₀=K*J ∧
      numerator d₀ A₀ B₁ R P U₂ V₂ = K*U ∧ (P*R).totalDegree≤K.totalDegree+20 := by
  have hΔ' : Δ=P*R*Q := by rw [hrel,mul_assoc]
  have hpn : P*R*Q ≠ 0 := by rwa [←hΔ']
  rw [hΔ',totalDegree_mul_of_isDomain (left_ne_zero_of_mul hpn) (right_ne_zero_of_mul hpn)] at hD
  by_cases hq : 2 ≤ Q.totalDegree
  · exact ⟨A₀,1,_,(one_mul _).symm,(one_mul _).symm,by omega⟩
  have hqv := degreeOf_le_totalDegree Q 2
  have hpd := val_bound P
  have hPQ : P*(R*Q) ≠ 0 := by rwa [←hrel]
  have hRQ := right_ne_zero_of_mul hPQ
  have hR := left_ne_zero_of_mul hRQ
  have h₂ : R.degreeOf 2=0 := low_dvd ha hn hr _ (by decide)
  have hl : Δ.degreeOf 2=1 := by
    rw [hrel,degreeOf_mul_eq (left_ne_zero_of_mul hPQ) hRQ,
      degreeOf_mul_eq hR (right_ne_zero_of_mul hRQ)]
    omega
  have h₂' : P.degreeOf 2=0 := by omega
  have hlead : pd 2 Δ = P * (R*pd 2 Q) := by
    rw [hrel,pderiv_mul,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero h₂',
      pderiv_eq_zero_of_degreeOf_eq_zero h₂,zero_mul,zero_add,zero_mul,zero_add]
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
  rw [hlead] at hne
  have hlead' := right_ne_zero_of_mul hne
  have hnot := right_ne_zero_of_mul hlead'
  have hnot' : J*V≠0 := by rwa [←hJ]
  have hstep : (pd 2 Q).totalDegree + 1 ≤ Q.totalDegree := by
    obtain ⟨x,hx,he⟩ := (pd 2 Q).support.exists_mem_eq_sup (support_nonempty.mpr hnot) Finsupp.degree
    have hy := mem_support_iff.mp hx
    rw [coeff_pderiv] at hy
    have hz := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hy))
    change Finsupp.degree (x + Finsupp.single (2:Coord) 1) ≤ Q.totalDegree at hz
    rw [map_add Finsupp.degree,Finsupp.degree_single] at hz
    exact (Nat.add_le_add_right he.le 1).trans hz
  have hj : J.totalDegree=0 := by
    rw [hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')] at hstep
    omega
  have hAK : A₀.totalDegree=K.totalDegree := by
    rw [hA] at hn ⊢
    rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),hj,zero_add]
  by_cases hka : 1≤K.totalDegree
  · omega
  obtain ⟨ht,hu₀,_⟩ := first_bounds ha hB he hl hC (by decide)
  rw [hlead,←mul_assoc,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hpn) hnot] at hu₀
  omega

end ClearRate

set_option maxHeartbeats 3200000 in
theorem Flow.edge [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (ha₀ : pd 3 (pd 3 H) ≠ 0)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (hw : WeightCap Fin.val 6 H) (hb : H.totalDegree ≤ b) (hbl : 8 ≤ b) (hbh : b ≤ 17)
    (h12 : b=12) (hslope : WeightCap Bevel.slope 15 H)
    (hsmall : (middle H^2-pd 3 (pd 3 H)*rootPart H).degreeOf 2 ≤ 2) :
    ∃ R V s t, Quick d₀ H R V s t ∧ ((s=3*b-6 ∧ t=2) ∨ (s=2*b-6 ∧ t=3)) := by
  let G := pd 3 H
  let A := pd 3 G
  let B := middle H
  let C₀ := rootPart H
  let Δ := B^2-A*C₀
  have he : Δ=G^2-A*(H+H) := by
    unfold Δ B A G C₀ rootPart middle
    ring
  have hh : φ H=0 := (hp _).mpr dvd_rfl
  have he' : φ G^2=φ Δ := by rw [he,map_sub,map_pow,map_mul,map_add,hh];ring
  have hg : G.degreeOf 3 = 1 := by
    have hl := degree_if_partial ha₀
    have hu := degreeOf_pderiv_le_sub_one 3 H
    unfold G;omega
  have hh' : G=A*TT+B := by unfold B A G middle;ring
  obtain ⟨hA,hB,hC⟩ := quad_active hw (hb.trans (by omega))
  have hAn : φ A≠0 := low_ne hp hH (hA.weaken (by decide)) ha₀
  have hΔ : active Δ 2 := by
    rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
      (kept_iff.mpr (mult_active (hA.weaken (by decide)) hC)))
  have hn : Δ≠0 := fun h => pow_ne_zero 2 hH (he'.trans (by rw [h,map_zero]))
  obtain ⟨ha,hb',hc⟩ := quad_ranges hw (by decide)
  have hc' : WeightCap Fin.val 6 Δ := by
    rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact (hb'.mul hb').sub (ha.mul hc)
  obtain ⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hsq,htop,hu,hv⟩ := hf.priced_quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
    (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
  let L := 2*A*(P*R)
  let F := numerator d₀ A B R P U V
  have hΔ₀ : Δ=P*R*Q := by rw [hf₁,mul_assoc]
  have hn' : P*R*Q≠0 := hΔ₀ ▸ hn
  have hn₁ := left_ne_zero_of_mul hn'
  have hn₂ := right_ne_zero_of_mul hn'
  have hl : active (P*R) 2 := (low_factor (by rwa [←hΔ₀]) hn').1
  have hL : active L 2 := mult_active (mult_active
    (kept_iff.mp (by simpa only [map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
    (hA.weaken (by decide))) hl
  have hdeg : 1 ≤ Δ.degreeOf 2 := by rw [hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
  have hV : φ F=φ L*D₀ (φ TT) := hf.velocity hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
  obtain ⟨ha₁,hb₁,hc₁⟩ := quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
  have hwr : R.weightedTotalDegree Fin.val=0 := by
    obtain ⟨D,hD⟩ := hr
    have hh := univariate_degree hA
    change A.weightedTotalDegree _ = 0 at hh
    have hnA : A≠0 := ha₀
    change A=R*D at hD
    rw [hD] at hh hnA
    rw [weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
    omega
  by_cases hw₁ : P.weightedTotalDegree Fin.val≤1
  · have hpr : WeightCap Fin.val 1 (P*R) :=
      (show WeightCap Fin.val 1 P from Finset.sup_le_iff.mp hw₁).mul
        (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
    have hfast : (swift d₀ L F).Small Fin.val 2 :=
      fast_size hf₁ hn hu hv ha hb' hc hpr (by decide) (by decide : (2:Coord).val+1=(3:Coord).val)
      (by decide) (by decide) (by have := val_bound Δ;change 2≤_;omega) (after_index 3)
    have hnA : A≠0 := ha₀
    have hx := numerator_formula hf₁ hu hv
    have hd₀ : Δ.totalDegree≤2*b-2 := by
      apply total_of_cap
      rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
      exact ((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;omega)).sub
        ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;omega))
    have hd₁ : A.totalDegree≤b-2 := total_of_cap ha₁
    obtain ⟨J,K,N,hK,hN,hbound⟩ := ClearRate.cut_long hA hnA (Finset.sup_le_iff.mpr hb')
      (show Δ=B^2-A*C₀ from rfl) hr hf₁ hn hΔ (Finset.sup_le_iff.mpr hc') hdq hw₁ hu hv
      ((total_of_cap hb₁).trans (by change b-1≤11;omega)) (hc₁.mono (by omega)) (by omega)
    change A=K*J at hK
    have hnK : K*J≠0 := by rwa [←hK]
    have hk := left_ne_zero_of_mul hnK
    have hj := right_ne_zero_of_mul hnK
    have htotal : A.totalDegree=K.totalDegree+J.totalDegree := by rw [hK,totalDegree_mul_of_isDomain hk hj]
    have hal : (P*R).totalDegree+Q.totalDegree≤2*b-2 := by
      rwa [hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at hd₀
    have htarget : (P*R).totalDegree+(b-2)≤K.totalDegree+(3*b-6) := by omega
    have hspeed : (swift d₀ L F).Small (fun _ => 1) (K.totalDegree+(3*b-6)) :=
      fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total le_rfl)
        (by change 2*1≤b;omega) (by decide : 1+0=1)
        (by change (P*R).totalDegree+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
        (by rw [weighed_singleton]; exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
    let L' := 2*J*(P*R)
    change A=K*J at hK
    have heL : L=K*L' := by unfold L L';rw [hK];ring
    have hnL : φ L≠0 := by
      have hhφ : φ (P*R)≠0 := low_ne hp hH hl hn₁
      have htwo : (2:Φ)≠0 := by
        rw [show (2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
      unfold L;rw [map_mul,map_mul,map_ofNat]
      exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
    rw [heL,map_mul] at hnL
    have hvel : φ N=φ L'*D₀ (φ TT) := by
      apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
      change F=K*N at hN
      rw [heL,hN,map_mul,map_mul,mul_assoc] at hV
      exact hV
    have hhL : active L' 2 := (low_factor (by rwa [←heL])
      (show K*L' ≠ 0 from fun h => hnL (by rw [←map_mul,h,map_zero]))).2
    change F=K*N at hN
    rw [hN] at hspeed hfast
    refine ⟨L',N,3*b-6,2,⟨hhL,?_,?_,?_,rapid_contact hp hH hf hvel⟩,Or.inl ⟨rfl,rfl⟩⟩
    · have hh : WeightCap (fun _ : Coord => 1) (1+(K.totalDegree+(3*b-6))) (K*N) := by
        simpa only [swift,ite_true] using hspeed.velocity 3
      apply swift_small d₀ ((ClearRate.two_cap.mul (WeightCap.of_total (le_refl J.totalDegree))).mul
        (WeightCap.of_total (le_refl (P*R).totalDegree))) _ _ _ (after_one 3)
      · apply weight_cancel hk
        rw [weighed_singleton]
        exact hh.mono (by change 1+(K.totalDegree+(3*b-6))≤K.totalDegree+(1+(3*b-6));omega)
      · omega
      change 1≤_
      omega
    · have hJ : WeightCap Fin.val 0 J := by
        change WeightCap Fin.val 0 A at ha
        rw [hK] at ha
        exact weight_cancel hk (ha.mono (Nat.zero_le _))
      have hV : WeightCap Fin.val (Fin.val (3:Coord)+2) (K*N) := by
        simpa only [swift,ite_true] using hfast.velocity 3
      have htwo : WeightCap Fin.val 0 (2 : MvPolynomial Coord E) := by
        simpa only [map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
      exact swift_small d₀ ((htwo.mul hJ).mul hpr)
        (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) (by decide) (by decide) (after_index 3)
    intro x hx₁ hx₂ hx₃
    have h : eval x L≠0 := rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
    rw [heL,map_mul] at h
    exact right_ne_zero_of_mul h



  have hd₁ : Δ.degreeOf 2=1 := by
    change Δ.degreeOf 2≤2 at hsmall
    by_contra he₂
    exact hw₁ (Conic.quadratic_price hp hφ hH hd hg hf hz ht hs hA hAn hB
      (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' hf₁ hn htop hsq (by omega))
  have hpd := hf.linear_case hp hφ hH hd hg hz ht hs hA hAn hB
    (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' hd₁
  obtain ⟨J,K,N,hK,hN,hj,hj',hl',hTilt⟩ :=
    ClearRate.shorten_edge hA (show A≠0 from ha₀) (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl)
    hr hf₁ hn hΔ (Finset.sup_le_iff.mpr hc') hsq hdq hu hv hd₁ hpd (by omega)
  have hpr : WeightCap Fin.val 2 (P*R) :=
    (show WeightCap Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
      (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
  have hfast : (swift d₀ L F).Small Fin.val 3 :=
    fast_size hf₁ hn hu hv ha hb' hc hpr (by decide) (by decide : (2:Coord).val+1=(3:Coord).val)
    (by decide) (by decide) (by have := val_bound Δ;change 2≤_;omega) (after_index 3)
  let L' := 2*J*(P*R)
  change A=K*J at hK
  have heL : L=K*L' := by unfold L L';rw [hK];ring
  have hnL : φ L≠0 := by
    have hhφ : φ (P*R)≠0 := low_ne hp hH hl hn₁
    have htwo : (2:Φ)≠0 := by
      rw [show (2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
    unfold L;rw [map_mul,map_mul,map_ofNat]
    exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
  rw [heL,map_mul] at hnL
  have hv' : φ N=φ L'*D₀ (φ TT) := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
    change F=K*N at hN
    rw [heL,hN,map_mul,map_mul,mul_assoc] at hV
    exact hV
  have hhL : active L' 2 := (low_factor (by rwa [←heL])
    (show K*L' ≠ 0 from fun h => hnL (by rw [←map_mul,h,map_zero]))).2
  have hx := numerator_formula hf₁ hu hv
  rw [hN] at hx
  unfold F at hfast
  rw [hN] at hfast
  have hwide : (P*R).totalDegree+10≤K.totalDegree+18 →
      WeightCap (fun _ : Coord => 1) (1+(K.totalDegree+18)) (K*N) := by
    intro hq
    have hspeed : (swift d₀ L F).Small (fun _ => 1) (K.totalDegree+18) :=
      fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total le_rfl)
        (by change 2*1≤b;omega) (by decide : 1+0=1)
        (by change (P*R).totalDegree+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
        (by rw [weighed_singleton]; exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
    change F=K*N at hN
    rw [hN] at hspeed
    simpa only [swift,ite_true] using hspeed.velocity 3
  obtain ⟨_,_,hCt⟩ := quad_ranges hslope (by decide)
  obtain ⟨h₁,h₂⟩ := ClearRate.cut_edge hA (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl) hd₁
    (total_of_cap ha₁) (total_of_cap hb₁) hc₁ hbl ha₀ hn hK hj hj' hf₁ hl' hx h12 hCt hTilt hwide ha hpr hfast
  refine ⟨L',N,2*b-6,3,⟨hhL,h₁,h₂,?_,rapid_contact hp hH hf hv'⟩,Or.inr ⟨rfl,rfl⟩⟩
  intro x hx₁ hx₂ hx₃
  have h : eval x L≠0 := rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
  rw [heL,map_mul] at h
  exact right_ne_zero_of_mul h




end Aster71.Plane
end
end

section
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane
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

variable {U₂ V₂ : MvPolynomial Coord E}

theorem quad_active7 [CharP E 2130706433] (hw : WeightCap Fin.val 7 H) (hb : H.totalDegree ≤ 17) :
    active (pd 3 (pd 3 H)) 1 ∧ active (middle H) 2 ∧ active (rootPart H) 2 := by
  obtain ⟨h₁,h₂,h₃⟩ := quad_ranges hw (by decide)
  obtain ⟨h₄,h₅,h₆⟩ := quad_ranges (WeightCap.of_total hb) (by decide)
  have ha : active (pd 3 (pd 3 H)) 1 := active_of_cap h₁
  have hb' : active (middle H) 2 := by
    apply derivative_axis (lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₅)) (by decide))
    rw [middle,map_sub,pderiv_mul,ha.silent (show (1:Coord)<3 by decide)]
    simp
  refine ⟨ha,hb',derivative_axis (lt_of_le_of_lt
    ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₆)) (by decide)) ?_⟩
  simp only [rootPart,map_sub,map_add,pderiv_mul,hb'.silent (show (2:Coord)<3 by decide),
    ha.silent (show (1:Coord)<3 by decide),pderiv_X_self]
  unfold middle
  ring

theorem Flow.clear_transport7 (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hH : φ (pd 3 H) ≠ 0) (hf : Flow φ d₀ D₀) (hz : D₀ z=0)
    (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (ha : active A₀ 1) (hb : active B₁ 2) (hΔ : active Δ 2)
    (hg : φ G ≠ 0) (h₁ : (φ G)^2 = φ Δ) (h₂ : G = A₀*TT + B₁) :
    ∃ Q : MvPolynomial Coord E, active Q 1 ∧ Q ≠ 0 ∧ Δ ∣ (A₀*pathD d₀ Δ-B₁*pd 2 Δ)^2 * Q := by
  have hw : active (A₀*pathD d₀ Δ - B₁*pd 2 Δ) 2 := kept_iff.mp
    ((kept_iff.mpr (mult_active (ha.weaken (by decide)) hΔ.shifted)).sub
      (kept_iff.mpr (mult_active hb (active_pd hΔ))))
  have hb' : active (A₀+A₀) 2 :=
    kept_iff.mp ((kept_iff.mpr (ha.weaken (by decide))).add (kept_iff.mpr (ha.weaken (by decide))))
  have hc' : active (-(pd 2 Δ)) 2 :=
    kept_iff.mp ((kept_iff.mpr (active_pd hΔ)).neg)
  apply hf.clear_square hp hφ hH hz ht hs hg hΔ hw (floor_active φ hb') (floor_active φ hc') h₁
  have hv := congrArg D₀ h₁
  rw [sq,D₀.leibniz,smul_eq_mul,hf.short_chain hΔ] at hv
  rw [map_sub,map_mul,map_mul,map_add,map_neg]
  have hg' := congrArg φ h₂
  rw [map_add,map_mul] at hg'
  linear_combination -φ A₀ * hv + φ (pd 2 Δ) * hg'

theorem Flow.velocity7 (hf : Flow φ d₀ D₀)
    (ha : active A₀ 1) (hA : φ A₀ ≠ 0) (hb : active B₁ 2) (hΔ : active Δ 2)
    (h₁ : φ G ^ 2 = φ Δ) (h₂ : G=A₀*TT+B₁)
    (hg : φ G ≠ 0) (h₃ : Δ=B₁^2-A₀*C₁)
    (he : Δ=P*(R*Q))
    (hu : U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
    (hv : Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁) :
    φ (numerator d₀ A₀ B₁ R P U₂ V₂) = φ (2*A₀*(P*R))*D₀ (φ TT) := by
  have hn : φ Δ ≠ 0 := h₁ ▸ pow_ne_zero 2 hg
  have hnQ : φ Q ≠ 0 := fun h => hn (by rw [he,map_mul,map_mul,h,mul_zero,mul_zero])
  have hr : φ (headRise d₀ A₀ B₁) = D₀ (φ G) - φ A₀*D₀ (φ TT) := by
    rw [h₂,map_add,map_mul,map_add,D₀.leibniz,smul_eq_mul,smul_eq_mul,
      hf.short_chain (ha.weaken (by decide)),hf.short_chain hb,ha.silent (show (1:Coord)<2 by decide)]
    simp only [headRise,map_add,map_mul,map_zero]
    ring
  have h₅ := congrArg D₀ h₁
  rw [sq,D₀.leibniz,smul_eq_mul,hf.short_chain hΔ] at h₅
  apply mul_left_cancel₀ hnQ
  rw [←map_mul,numerator_formula he hu hv,←h₂,map_sub,map_sub,map_mul,map_mul,
    map_mul,map_mul,hr]
  have h₆ : Q*(2*A₀*(P*R))=2*A₀*Δ := by rw [he];ring
  rw [←mul_assoc (φ Q),←map_mul φ Q,h₆,map_mul,map_mul]
  have h₂' := congrArg φ h₂
  rw [map_add,map_mul] at h₂'
  have h₃' := congrArg φ h₃
  rw [map_sub,map_pow,map_mul] at h₃'
  have h₇ : φ (B₁*TT+C₁) = -φ G*φ TT := by
    apply mul_left_cancel₀ hA
    rw [map_add,map_mul]
    linear_combination h₁ + h₃' - (φ G+φ B₁)*h₂'
  rw [h₇,show φ 2 = 2 by rw [map_ofNat]]
  linear_combination -φ G * h₅ + 2*D₀ (φ G)*h₁

theorem width_seven_degree [CharP E 2130706433] (hn : H≠0)
    (hw : Banner.width H=7) (ha : active (pd 3 (pd 3 H)) 1)
    (hy : WeightCap Fin.val 7 (rootPart H)) :
    4 ≤ (middle H^2-pd 3 (pd 3 H)*rootPart H).degreeOf 2 := by
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight Banner.scale y)
  have htail : Banner.tail x = 7 := he.symm.trans hw
  rw [Banner.tail_eq] at htail
  have hhead : Finsupp.single 3 1 ≤ x := Finsupp.single_le_iff.mpr (by omega)
  obtain ⟨ν,rfl⟩ := exists_add_of_le hhead
  rw [add_comm] at hx
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (2:Coord)≠3)] at htail
  have hv : ν ∈ (pd 3 H).support := by
    rw [MvPolynomial.mem_support_iff,coeff_pderiv]
    refine mul_ne_zero (mem_support_iff.mp hx) ?_
    rw [←Nat.cast_add_one,Ne,CharP.cast_eq_zero_iff E 2130706433]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hb : 2 ≤ (middle H).degreeOf 2 := by
    have h₁ := le_degreeOf_of_mem_support 2 hv
    have h₂ := degreeOf_add_le 2 (middle H) (pd 3 (pd 3 H)*TT)
    rw [middle,sub_add_cancel] at h₂
    have h₃ : (pd 3 (pd 3 H)*TT).degreeOf 2 ≤ 0 :=
      (degreeOf_mul_le ..).trans (by rw [low_two ha,degreeOf_X_of_ne (by decide)])
    unfold middle
    omega
  have hnb : middle H≠0 := by intro he;rw [he,degreeOf_zero] at hb;omega
  have hsq : (middle H*middle H).degreeOf 2=(middle H).degreeOf 2+(middle H).degreeOf 2 := degreeOf_mul_eq hnb hnb
  have hy' : (rootPart H).weightedTotalDegree Fin.val ≤ 7 := Finset.sup_le_iff.mpr hy
  have hl : (pd 3 (pd 3 H)*rootPart H).degreeOf 2 ≤ 3 := by
    have hx := val_axis (rootPart H) 2
    change 2*(rootPart H).degreeOf 2≤_ at hx
    exact (degreeOf_mul_le ..).trans (by rw [low_two ha];omega)
  let R := pd 3 (pd 3 H)*rootPart H
  have h₄ := degreeOf_add_le 2 (middle H^2-R) R
  rw [sub_add_cancel,sq] at h₄
  rw [sq]
  unfold R at h₄
  omega

theorem Flow.quotients7 [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (hg : G.degreeOf 3 = 1) (hg' : φ G ≠ 0)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (ha : active A₀ 1) (ha' : φ A₀ ≠ 0)
    (hb : active B₁ 2)
    (hΔ : active Δ 2) (hw : Δ.weightedTotalDegree Fin.val ≤ 8) (hdeg : 4≤Δ.degreeOf 2)
    (h₁ : (φ G)^2 = φ Δ) (h₂ : G = A₀*TT + B₁)
    (h₃ : Δ=B₁^2-A₀*C₁) :
    ∃ R P Q U V : MvPolynomial Coord E, R ∣ A₀ ∧ Δ=P*(R*Q) ∧
      0<Q.degreeOf 2 ∧ (P*R).weightedTotalDegree Fin.val ≤ 2 ∧
      U*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ ∧ Q*V=pathD d₀ Δ*B₁-pd 2 Δ*C₁ := by
  obtain ⟨W,hW,hnW,hsq⟩ := hf.clear_transport7 hp hφ hH hz ht hs ha hb hΔ hg' h₁ h₂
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
  have hz' : R.degreeOf 2=0 := by
    obtain ⟨T,hT⟩ := hr
    have hh := low_two ha
    rw [hT] at hh h₀
    rw [degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at hh
    omega
  rw [←he,degreeOf_mul_eq (left_ne_zero_of_mul hn') hrq] at hdeg
  have hQ : 3 ≤ Q.degreeOf 2 := by
    rw [degreeOf_mul_eq (left_ne_zero_of_mul hrq) (right_ne_zero_of_mul hrq),hz'] at htop hdeg
    omega
  refine ⟨R,P,Q,U,V,hr,he.symm,by omega,?_,hu,hv⟩
  have h' := val_axis Q 2
  change 2*Q.degreeOf 2≤_ at h'
  rw [←he,←mul_assoc] at hw
  rw [←mul_assoc] at hn'
  rw [weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')] at hw
  omega

theorem Flow.rapid7 [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (ha₀ : pd 3 (pd 3 H) ≠ 0)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (hw : WeightCap Fin.val 7 H) (hb : H.totalDegree ≤ b) (hw7 : Banner.width H=7) (hbl : 8 ≤ b) (hbh : b ≤ 17) :
    ∃ R V, Quick d₀ H R V (3*b-5) 4 := by
  let G := pd 3 H
  let A := pd 3 G
  let B := middle H
  let C₀ := rootPart H
  let Δ := B^2-A*C₀
  have he : Δ=G^2-A*(H+H) := by
    unfold Δ B A G C₀ rootPart middle
    ring
  have hh : φ H=0 := (hp _).mpr dvd_rfl
  have he' : φ G^2=φ Δ := by rw [he,map_sub,map_pow,map_mul,map_add,hh];ring
  have hg : G.degreeOf 3 = 1 := by
    have hl := degree_if_partial ha₀
    have hu := degreeOf_pderiv_le_sub_one 3 H
    unfold G;omega
  have hh' : G=A*TT+B := by unfold B A G middle;ring
  obtain ⟨hA,hB,hC⟩ := quad_active7 hw (hb.trans (by omega))
  have hAn : φ A≠0 := low_ne hp hH (hA.weaken (by decide)) ha₀
  have hΔ : active Δ 2 := by
    rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
      (kept_iff.mpr (mult_active (hA.weaken (by decide)) hC)))
  have hn : Δ≠0 := fun h => pow_ne_zero 2 hH (he'.trans (by rw [h,map_zero]))
  obtain ⟨ha,hb',hc⟩ := quad_ranges hw (by decide)
  have hc' : WeightCap Fin.val 8 Δ := by
    rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact (hb'.mul hb').sub (ha.mul hc)
  obtain ⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hu,hv⟩ := hf.quotients7 hp hφ hH hd hg hH hz ht hs hA hAn hB
    hΔ (Finset.sup_le_iff.mpr hc') (width_seven_degree (fun h => ha₀ (by rw [h,map_zero,map_zero])) hw7 hA hc) he' hh' rfl
  let L := 2*A*(P*R)
  let F := numerator d₀ A B R P U V
  have hΔ₀ : Δ=P*R*Q := by rw [hf₁,mul_assoc]
  have hn' : P*R*Q≠0 := hΔ₀ ▸ hn
  have hn₁ := left_ne_zero_of_mul hn'
  have hn₂ := right_ne_zero_of_mul hn'
  have hl : active (P*R) 2 := (low_factor (by rwa [←hΔ₀]) hn').1
  have hL : active L 2 := mult_active (mult_active
    (kept_iff.mp (by simpa only [map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
    (hA.weaken (by decide))) hl
  have hdeg : 1 ≤ Δ.degreeOf 2 := by rw [hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
  have hV : φ F=φ L*D₀ (φ TT) := hf.velocity7 hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
  refine ⟨L,F,hL,?_,?_,rapid_nonzero hf₁ he,rapid_contact hp hH hf hV⟩
  · obtain ⟨ha₁,hb₁,hc₁⟩ := quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
    have h₀ : Δ.totalDegree ≤ 2*b-2 := by
      apply total_of_cap
      rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
      exact ((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;omega)).sub
        ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;omega))
    have hpr : (P*R).totalDegree ≤ 2*b-3 := by
      rw [hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at h₀
      have hh := degreeOf_le_totalDegree Q 2
      omega
    exact fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total hpr)
      (by change 2*1≤b;omega) (by decide : 1+0=1)
      (by change 2*b-3+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
      (by rw [weighed_singleton]; exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
  have hpr : WeightCap Fin.val 2 (P*R) := Finset.sup_le_iff.mp hwp
  exact fast_size hf₁ hn hu hv ha hb' hc hpr (by decide) (by decide : (2:Coord).val+1=(3:Coord).val)
    (by decide) (by decide) (by have := val_bound Δ;change 2≤_;omega) (after_index 3)

end Aster71.Plane
end
end

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane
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
variable {F K₁ N₁ J : MvPolynomial Coord E}
local notation "cap" => WeightCap (fun _ : Coord => 1)
local notation "sl" => Bevel.slope
local notation "cost" => weightedTotalDegree Bevel.slope

theorem tilt_top13 [CharP E 2130706433]
    (ha : active A₀ 0) (hB : B₁.weightedTotalDegree Fin.val ≤ 3)
    (he : Δ=B₁^2-A₀*C₁) (hl : Δ.degreeOf 2=1)
    (hC : WeightCap sl 16 C₁) :
    2*cost (pd 2 B₁) ≤ A₀.totalDegree+12 ∧
    cost (pd 2 Δ) ≤ max (cost B₁ + cost (pd 2 B₁)) (A₀.totalDegree+14) := by
  have h₀ := ha.silent (show (0:Coord)<2 by decide)
  have hc : pd 2 (pd 2 Δ)=0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (by have := degreeOf_pderiv_le_sub_one 2 Δ;omega)
  have hb' : pd 2 (pd 2 B₁)=0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (by
      have := degreeOf_pderiv_le_sub_one 2 B₁; have := val_bound B₁;omega)
  have hh : pd 2 Δ=2*B₁*pd 2 B₁-A₀*pd 2 C₁ := by
    rw [he,sq,map_sub,pderiv_mul,pderiv_mul,h₀];ring
  have ha₁ : WeightCap sl A₀.totalDegree A₀ := Finset.sup_le_iff.mp (tilt_zero (univariate_degree ha)).le
  have ht : WeightCap sl 0 (2:MvPolynomial Coord E) := by
    simpa only [map_ofNat] using WeightCap.const (w:=sl) (2:E)
  have hb₁ : WeightCap sl (cost B₁) B₁ := Finset.sup_le_iff.mp le_rfl
  constructor
  · have eq : 2*(pd 2 B₁*pd 2 B₁)=A₀*pd 2 (pd 2 C₁) := by
      rw [he,sq,map_sub,pderiv_mul,pderiv_mul,h₀,zero_mul,zero_add,map_sub,
        map_add,pderiv_mul,pderiv_mul,pderiv_mul,h₀,hb'] at hc
      linear_combination hc
    by_cases hz : pd 2 B₁=0
    · simp [hz,weightedTotalDegree]
    have hv : WeightCap sl (A₀.totalDegree+12) (2*(pd 2 B₁*pd 2 B₁)) := by
      rw [eq]
      exact (ha₁.mul ((hC.pd 2).pd 2)).mono (by change _+(16-2-2)≤_;omega)
    have hdeg : cost (2*(pd 2 B₁*pd 2 B₁)) ≤ _ := Finset.sup_le_iff.mpr hv
    rw [weightedTotalDegree_mul _ _ _ two (mul_ne_zero hz hz),weightedTotalDegree_mul _ _ _ hz hz] at hdeg
    omega
  · apply Finset.sup_le_iff.mpr
    rw [hh]
    have hv : WeightCap sl (cost (pd 2 B₁)) (pd 2 B₁) := Finset.sup_le_iff.mp le_rfl
    exact (((ht.mul hb₁).mul hv).mono (by omega)).sub
      ((ha₁.mul (hC.pd 2)).mono (by change A₀.totalDegree + (16-2) ≤ _;omega))
theorem cut_edge13 [CharP E 2130706433]
    (ha : active A₀ 0) (hB : B₁.weightedTotalDegree Fin.val ≤ 3)
    (he : Δ=B₁^2-A₀*C₁) (hl : Δ.degreeOf 2=1)
    (hA : A₀.totalDegree≤b-2) (hb₁ : B₁.totalDegree≤b-1)
    (hC : cap b C₁) (hb : 8 ≤ b) (hn : A₀≠0) (hΔ : Δ≠0)
    (h₀ : A₀=K₁*J) (h₁ : J.totalDegree+3 ≤ Q.totalDegree)
    (h₂ : J.totalDegree+2 ≤ (pd 2 Q).totalDegree)
    (h₃ : Δ=P*(R*Q)) (h₄ : pd 2 Δ=P*(R*pd 2 Q))
    (hc : Q*(K₁*N₁)=pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁) - 2*Δ*headRise d₀ A₀ B₁)
    (h13 : b=13) (hsC : WeightCap sl 16 C₁)
    (hT : (J.totalDegree+3 ≤ (pd 2 Q).totalDegree ∧ J.totalDegree+4 ≤ Q.totalDegree) ∨
      (pd 2 Δ).totalDegree+4 ≤ cost (pd 2 Δ))
    (hN : (P*R).totalDegree+11≤K₁.totalDegree+20 → cap (1+(K₁.totalDegree+20)) (K₁*N₁))
    (ha₀ : WeightCap Fin.val 0 A₀) (hpr : WeightCap Fin.val 2 (P*R))
    (hf : (swift d₀ (2*A₀*(P*R)) (K₁*N₁)).Small Fin.val 3) :
    (swift d₀ (2*J*(P*R)) N₁).Small (fun _ => 1) (2*b-6) ∧
    (swift d₀ (2*J*(P*R)) N₁).Small Fin.val 3 := by
  have hn' : K₁*J≠0 := by rwa [←h₀]
  have hk := left_ne_zero_of_mul hn'
  have hj := right_ne_zero_of_mul hn'
  have h₅ : A₀.totalDegree=K₁.totalDegree+J.totalDegree := by rw [h₀,totalDegree_mul_of_isDomain hk hj]
  rw [←mul_assoc] at h₃ h₄
  have hh : P*R*Q ≠ 0 := by rwa [←h₃]
  have hq := right_ne_zero_of_mul hh
  have hp := left_ne_zero_of_mul hh
  have hh' : P*R*pd 2 Q ≠ 0 := by
    rw [←h₄]; exact partial_drop (by omega) (by omega)
  have he₁ : Δ.totalDegree=(P*R).totalDegree+Q.totalDegree := by
    rw [h₃,totalDegree_mul_of_isDomain hp hq]
  have he₂ : (pd 2 Δ).totalDegree=(P*R).totalDegree+(pd 2 Q).totalDegree := by
    rw [h₄,totalDegree_mul_of_isDomain hp (right_ne_zero_of_mul hh')]
  have hval : Δ.totalDegree ≤ 2*b-2 := by
    apply total_of_cap
    rw [he,sq]
    exact (((WeightCap.of_total hb₁).mul (WeightCap.of_total hb₁)).mono (by omega)).sub
      (((WeightCap.of_total hA).mul hC).mono (by omega))
  have hnum : cap (1+(2*b-6)) N₁ ∧ J.totalDegree+(P*R).totalDegree ≤ 2*b-6 := by
    by_cases hh' : (P*R).totalDegree+11≤K₁.totalDegree+20
    · refine ⟨?_,by omega⟩
      apply weight_cancel hk
      rw [weighed_singleton]
      exact (hN hh').mono (by omega)
    obtain ⟨ht,hu,hv⟩ := first_bounds ha hB he hl hC hb
    obtain ⟨hz₀,hz₁⟩ := tilt_top13 ha hB he hl hsC
    have hz₂ := (tilt_bounds B₁).2
    have hₐ : A₀.totalDegree+4 ≤ Q.totalDegree+K₁.totalDegree := by omega
    have hᵦ : max A₀.totalDegree (pd 2 B₁).totalDegree + B₁.totalDegree + b ≤
        Q.totalDegree+K₁.totalDegree+(1+(2*b-6)) := by omega
    exact ⟨lower_edge ha hB he hl hA hb₁ hC hb hk hq hₐ hᵦ hc,by omega⟩
  constructor
  · have hJ := WeightCap.of_total (le_rfl : J.totalDegree ≤ _)
    have hP := WeightCap.of_total (le_rfl : (P*R).totalDegree ≤ _)
    exact swift_small d₀ ((two_cap.mul hJ).mul hP)
      hnum.1
      (by omega) (by change 1≤_;omega) (after_one 3)
  have hJ : WeightCap Fin.val 0 J := by
    rw [h₀] at ha₀
    exact weight_cancel hk (ha₀.mono (Nat.zero_le _))
  have hV : WeightCap Fin.val (Fin.val (3:Coord)+3) (K₁*N₁) := by
    simpa only [swift,ite_true] using hf.velocity 3
  have htwo : WeightCap Fin.val 0 (2 : MvPolynomial Coord E) := by
    simpa only [map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
  exact swift_small d₀ ((htwo.mul hJ).mul hpr)
    (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) (by decide) (by decide) (after_index 3)


theorem cut_long13 [CharP E 2130706433] (ha : active A₀ 0) (hn : A₀≠0)
    (hB : B₁.weightedTotalDegree Fin.val ≤ 3) (he : Δ=B₁^2-A₀*C₁)
    (hr : R ∣ A₀) (hrel : Δ=P*(R*Q)) (hΔ : Δ ≠ 0) (hact : active Δ 2) (hw : Δ.weightedTotalDegree Fin.val ≤ 6)
    (hQ : 0<Q.degreeOf 2) (hwP : P.weightedTotalDegree Fin.val≤1)
    (hu : U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
    (hv : Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁)
    (hB₁ : B₁.totalDegree ≤ 12) (hC : cap 13 C₁) (hD : Δ.totalDegree ≤ 24) :
    ∃ J K U : MvPolynomial Coord E, A₀=K*J ∧
      numerator d₀ A₀ B₁ R P U₂ V₂ = K*U ∧ (P*R).totalDegree≤K.totalDegree+22 := by
  have hΔ' : Δ=P*R*Q := by rw [hrel,mul_assoc]
  have hpn : P*R*Q ≠ 0 := by rwa [←hΔ']
  rw [hΔ',totalDegree_mul_of_isDomain (left_ne_zero_of_mul hpn) (right_ne_zero_of_mul hpn)] at hD
  by_cases hq : 2 ≤ Q.totalDegree
  · exact ⟨A₀,1,_,(one_mul _).symm,(one_mul _).symm,by omega⟩
  have hqv := degreeOf_le_totalDegree Q 2
  have hpd := val_bound P
  have hPQ : P*(R*Q) ≠ 0 := by rwa [←hrel]
  have hRQ := right_ne_zero_of_mul hPQ
  have hR := left_ne_zero_of_mul hRQ
  have h₂ : R.degreeOf 2=0 := low_dvd ha hn hr _ (by decide)
  have hl : Δ.degreeOf 2=1 := by
    rw [hrel,degreeOf_mul_eq (left_ne_zero_of_mul hPQ) hRQ,
      degreeOf_mul_eq hR (right_ne_zero_of_mul hRQ)]
    omega
  have h₂' : P.degreeOf 2=0 := by omega
  have hlead : pd 2 Δ = P * (R*pd 2 Q) := by
    rw [hrel,pderiv_mul,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero h₂',
      pderiv_eq_zero_of_degreeOf_eq_zero h₂,zero_mul,zero_add,zero_mul,zero_add]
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
  rw [hlead] at hne
  have hlead' := right_ne_zero_of_mul hne
  have hnot := right_ne_zero_of_mul hlead'
  have hnot' : J*V≠0 := by rwa [←hJ]
  have hstep : (pd 2 Q).totalDegree + 1 ≤ Q.totalDegree := by
    obtain ⟨x,hx,he⟩ := (pd 2 Q).support.exists_mem_eq_sup (support_nonempty.mpr hnot) Finsupp.degree
    have hy := mem_support_iff.mp hx
    rw [coeff_pderiv] at hy
    have hz := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hy))
    change Finsupp.degree (x + Finsupp.single (2:Coord) 1) ≤ Q.totalDegree at hz
    rw [map_add Finsupp.degree,Finsupp.degree_single] at hz
    exact (Nat.add_le_add_right he.le 1).trans hz
  have hj : J.totalDegree=0 := by
    rw [hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')] at hstep
    omega
  have hAK : A₀.totalDegree=K.totalDegree := by
    rw [hA] at hn ⊢
    rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),hj,zero_add]
  by_cases hka : 1≤K.totalDegree
  · omega
  obtain ⟨ht,hu₀,_⟩ := first_bounds ha hB he hl hC (by decide)
  rw [hlead,←mul_assoc,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hpn) hnot] at hu₀
  omega

end ClearRate

set_option maxHeartbeats 3200000 in
theorem Flow.edge13 [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (ha₀ : pd 3 (pd 3 H) ≠ 0)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (hw : WeightCap Fin.val 6 H) (hb : H.totalDegree ≤ b) (hbl : 8 ≤ b) (hbh : b ≤ 17)
    (h13 : b=13) (hslope : WeightCap Bevel.slope 16 H)
    (hsmall : (middle H^2-pd 3 (pd 3 H)*rootPart H).degreeOf 2 ≤ 2) :
    ∃ R V s t, Quick d₀ H R V s t ∧ ((s=3*b-6 ∧ t=2) ∨ (s=2*b-6 ∧ t=3)) := by
  let G := pd 3 H
  let A := pd 3 G
  let B := middle H
  let C₀ := rootPart H
  let Δ := B^2-A*C₀
  have he : Δ=G^2-A*(H+H) := by
    unfold Δ B A G C₀ rootPart middle
    ring
  have hh : φ H=0 := (hp _).mpr dvd_rfl
  have he' : φ G^2=φ Δ := by rw [he,map_sub,map_pow,map_mul,map_add,hh];ring
  have hg : G.degreeOf 3 = 1 := by
    have hl := degree_if_partial ha₀
    have hu := degreeOf_pderiv_le_sub_one 3 H
    unfold G;omega
  have hh' : G=A*TT+B := by unfold B A G middle;ring
  obtain ⟨hA,hB,hC⟩ := quad_active hw (hb.trans (by omega))
  have hAn : φ A≠0 := low_ne hp hH (hA.weaken (by decide)) ha₀
  have hΔ : active Δ 2 := by
    rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
      (kept_iff.mpr (mult_active (hA.weaken (by decide)) hC)))
  have hn : Δ≠0 := fun h => pow_ne_zero 2 hH (he'.trans (by rw [h,map_zero]))
  obtain ⟨ha,hb',hc⟩ := quad_ranges hw (by decide)
  have hc' : WeightCap Fin.val 6 Δ := by
    rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact (hb'.mul hb').sub (ha.mul hc)
  obtain ⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hsq,htop,hu,hv⟩ := hf.priced_quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
    (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
  let L := 2*A*(P*R)
  let F := numerator d₀ A B R P U V
  have hΔ₀ : Δ=P*R*Q := by rw [hf₁,mul_assoc]
  have hn' : P*R*Q≠0 := hΔ₀ ▸ hn
  have hn₁ := left_ne_zero_of_mul hn'
  have hn₂ := right_ne_zero_of_mul hn'
  have hl : active (P*R) 2 := (low_factor (by rwa [←hΔ₀]) hn').1
  have hL : active L 2 := mult_active (mult_active
    (kept_iff.mp (by simpa only [map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
    (hA.weaken (by decide))) hl
  have hdeg : 1 ≤ Δ.degreeOf 2 := by rw [hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
  have hV : φ F=φ L*D₀ (φ TT) := hf.velocity hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
  obtain ⟨ha₁,hb₁,hc₁⟩ := quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
  have hwr : R.weightedTotalDegree Fin.val=0 := by
    obtain ⟨D,hD⟩ := hr
    have hh := univariate_degree hA
    change A.weightedTotalDegree _ = 0 at hh
    have hnA : A≠0 := ha₀
    change A=R*D at hD
    rw [hD] at hh hnA
    rw [weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
    omega
  by_cases hw₁ : P.weightedTotalDegree Fin.val≤1
  · have hpr : WeightCap Fin.val 1 (P*R) :=
      (show WeightCap Fin.val 1 P from Finset.sup_le_iff.mp hw₁).mul
        (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
    have hfast : (swift d₀ L F).Small Fin.val 2 :=
      fast_size hf₁ hn hu hv ha hb' hc hpr (by decide) (by decide : (2:Coord).val+1=(3:Coord).val)
      (by decide) (by decide) (by have := val_bound Δ;change 2≤_;omega) (after_index 3)
    have hnA : A≠0 := ha₀
    have hx := numerator_formula hf₁ hu hv
    have hd₀ : Δ.totalDegree≤2*b-2 := by
      apply total_of_cap
      rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
      exact ((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;omega)).sub
        ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;omega))
    have hd₁ : A.totalDegree≤b-2 := total_of_cap ha₁
    obtain ⟨J,K,N,hK,hN,hbound⟩ := ClearRate.cut_long13 hA hnA (Finset.sup_le_iff.mpr hb')
      (show Δ=B^2-A*C₀ from rfl) hr hf₁ hn hΔ (Finset.sup_le_iff.mpr hc') hdq hw₁ hu hv
      ((total_of_cap hb₁).trans (by change b-1≤12;omega)) (hc₁.mono (by omega)) (by omega)
    change A=K*J at hK
    have hnK : K*J≠0 := by rwa [←hK]
    have hk := left_ne_zero_of_mul hnK
    have hj := right_ne_zero_of_mul hnK
    have htotal : A.totalDegree=K.totalDegree+J.totalDegree := by rw [hK,totalDegree_mul_of_isDomain hk hj]
    have hal : (P*R).totalDegree+Q.totalDegree≤2*b-2 := by
      rwa [hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at hd₀
    have htarget : (P*R).totalDegree+(b-2)≤K.totalDegree+(3*b-6) := by omega
    have hspeed : (swift d₀ L F).Small (fun _ => 1) (K.totalDegree+(3*b-6)) :=
      fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total le_rfl)
        (by change 2*1≤b;omega) (by decide : 1+0=1)
        (by change (P*R).totalDegree+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
        (by rw [weighed_singleton]; exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
    let L' := 2*J*(P*R)
    change A=K*J at hK
    have heL : L=K*L' := by unfold L L';rw [hK];ring
    have hnL : φ L≠0 := by
      have hhφ : φ (P*R)≠0 := low_ne hp hH hl hn₁
      have htwo : (2:Φ)≠0 := by
        rw [show (2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
      unfold L;rw [map_mul,map_mul,map_ofNat]
      exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
    rw [heL,map_mul] at hnL
    have hvel : φ N=φ L'*D₀ (φ TT) := by
      apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
      change F=K*N at hN
      rw [heL,hN,map_mul,map_mul,mul_assoc] at hV
      exact hV
    have hhL : active L' 2 := (low_factor (by rwa [←heL])
      (show K*L' ≠ 0 from fun h => hnL (by rw [←map_mul,h,map_zero]))).2
    change F=K*N at hN
    rw [hN] at hspeed hfast
    refine ⟨L',N,3*b-6,2,⟨hhL,?_,?_,?_,rapid_contact hp hH hf hvel⟩,Or.inl ⟨rfl,rfl⟩⟩
    · have hh : WeightCap (fun _ : Coord => 1) (1+(K.totalDegree+(3*b-6))) (K*N) := by
        simpa only [swift,ite_true] using hspeed.velocity 3
      apply swift_small d₀ ((ClearRate.two_cap.mul (WeightCap.of_total (le_refl J.totalDegree))).mul
        (WeightCap.of_total (le_refl (P*R).totalDegree))) _ _ _ (after_one 3)
      · apply weight_cancel hk
        rw [weighed_singleton]
        exact hh.mono (by change 1+(K.totalDegree+(3*b-6))≤K.totalDegree+(1+(3*b-6));omega)
      · omega
      change 1≤_
      omega
    · have hJ : WeightCap Fin.val 0 J := by
        change WeightCap Fin.val 0 A at ha
        rw [hK] at ha
        exact weight_cancel hk (ha.mono (Nat.zero_le _))
      have hV : WeightCap Fin.val (Fin.val (3:Coord)+2) (K*N) := by
        simpa only [swift,ite_true] using hfast.velocity 3
      have htwo : WeightCap Fin.val 0 (2 : MvPolynomial Coord E) := by
        simpa only [map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
      exact swift_small d₀ ((htwo.mul hJ).mul hpr)
        (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) (by decide) (by decide) (after_index 3)
    intro x hx₁ hx₂ hx₃
    have h : eval x L≠0 := rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
    rw [heL,map_mul] at h
    exact right_ne_zero_of_mul h



  have hd₁ : Δ.degreeOf 2=1 := by
    change Δ.degreeOf 2≤2 at hsmall
    by_contra he₂
    exact hw₁ (Conic.quadratic_price hp hφ hH hd hg hf hz ht hs hA hAn hB
      (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' hf₁ hn htop hsq (by omega))
  have hpd := hf.linear_case hp hφ hH hd hg hz ht hs hA hAn hB
    (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' hd₁
  obtain ⟨J,K,N,hK,hN,hj,hj',hl',hTilt⟩ :=
    ClearRate.shorten_edge hA (show A≠0 from ha₀) (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl)
    hr hf₁ hn hΔ (Finset.sup_le_iff.mpr hc') hsq hdq hu hv hd₁ hpd (by omega)
  have hpr : WeightCap Fin.val 2 (P*R) :=
    (show WeightCap Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
      (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
  have hfast : (swift d₀ L F).Small Fin.val 3 :=
    fast_size hf₁ hn hu hv ha hb' hc hpr (by decide) (by decide : (2:Coord).val+1=(3:Coord).val)
    (by decide) (by decide) (by have := val_bound Δ;change 2≤_;omega) (after_index 3)
  let L' := 2*J*(P*R)
  change A=K*J at hK
  have heL : L=K*L' := by unfold L L';rw [hK];ring
  have hnL : φ L≠0 := by
    have hhφ : φ (P*R)≠0 := low_ne hp hH hl hn₁
    have htwo : (2:Φ)≠0 := by
      rw [show (2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
    unfold L;rw [map_mul,map_mul,map_ofNat]
    exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
  rw [heL,map_mul] at hnL
  have hv' : φ N=φ L'*D₀ (φ TT) := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
    change F=K*N at hN
    rw [heL,hN,map_mul,map_mul,mul_assoc] at hV
    exact hV
  have hhL : active L' 2 := (low_factor (by rwa [←heL])
    (show K*L' ≠ 0 from fun h => hnL (by rw [←map_mul,h,map_zero]))).2
  have hx := numerator_formula hf₁ hu hv
  rw [hN] at hx
  unfold F at hfast
  rw [hN] at hfast
  have hwide : (P*R).totalDegree+11≤K.totalDegree+20 →
      WeightCap (fun _ : Coord => 1) (1+(K.totalDegree+20)) (K*N) := by
    intro hq
    have hspeed : (swift d₀ L F).Small (fun _ => 1) (K.totalDegree+20) :=
      fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total le_rfl)
        (by change 2*1≤b;omega) (by decide : 1+0=1)
        (by change (P*R).totalDegree+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
        (by rw [weighed_singleton]; exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
    change F=K*N at hN
    rw [hN] at hspeed
    simpa only [swift,ite_true] using hspeed.velocity 3
  obtain ⟨_,_,hCt⟩ := quad_ranges hslope (by decide)
  obtain ⟨h₁,h₂⟩ := ClearRate.cut_edge13 hA (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl) hd₁
    (total_of_cap ha₁) (total_of_cap hb₁) hc₁ hbl ha₀ hn hK hj hj' hf₁ hl' hx h13 hCt hTilt hwide ha hpr hfast
  refine ⟨L',N,2*b-6,3,⟨hhL,h₁,h₂,?_,rapid_contact hp hH hf hv'⟩,Or.inr ⟨rfl,rfl⟩⟩
  intro x hx₁ hx₂ hx₃
  have h : eval x L≠0 := rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
  rw [heL,map_mul] at h
  exact right_ne_zero_of_mul h





end Aster71.Plane
end
end
