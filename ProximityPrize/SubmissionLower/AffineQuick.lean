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
    (hw : WeightCap Fin.val 6 H) (hb : H.totalDegree ≤ b) (hbl : 8 ≤ b) (hbh : b ≤ 15)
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

