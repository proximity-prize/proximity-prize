import ProximityPrize.SubmissionLower.LabelGuard
import ProximityPrize.SubmissionLower.P16AffineQuadratic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import ProximityPrize.SubmissionLower.P16LinearGraph

set_option linter.all false
set_option Elab.async false

section UnitAffineQuick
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



end Pine71.Plane
end
end


set_option autoImplicit false
section
set_option maxHeartbeats 2500000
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




end Pine71.Plane
end
end

set_option autoImplicit false
section
set_option maxHeartbeats 4000000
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
    (hC : WeightCap sl 14 C₁) :
    2*cost (pd 2 B₁) ≤ A₀.totalDegree+10 ∧
    cost (pd 2 Δ) ≤ max (cost B₁ + cost (pd 2 B₁)) (A₀.totalDegree+12) := by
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
    have hv : WeightCap sl (A₀.totalDegree+10) (2*(pd 2 B₁*pd 2 B₁)) := by
      rw [eq]
      exact (ha₁.mul ((hC.pd 2).pd 2)).mono (by change _+(14-2-2)≤_;omega)
    have hdeg : cost (2*(pd 2 B₁*pd 2 B₁)) ≤ _ := Finset.sup_le_iff.mpr hv
    rw [weightedTotalDegree_mul _ _ _ two (mul_ne_zero hz hz),weightedTotalDegree_mul _ _ _ hz hz] at hdeg
    omega
  · apply Finset.sup_le_iff.mpr
    rw [hh]
    have hv : WeightCap sl (cost (pd 2 B₁)) (pd 2 B₁) := Finset.sup_le_iff.mp le_rfl
    exact (((ht.mul hb₁).mul hv).mono (by omega)).sub
      ((ha₁.mul (hC.pd 2)).mono (by change A₀.totalDegree + (14-2) ≤ _;omega))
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
    (h12 : b=12) (hsC : WeightCap sl 14 C₁)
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
    (h12 : b=12) (hslope : WeightCap Bevel.slope 14 H)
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




end Pine71.Plane
end
end
end UnitAffineQuick

section UnitAffineSurface
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

open MvPolynomial
variable {b₀ w₀ : ℕ}

open Coast


variable {F₀ G₀ : MvPolynomial Coord E}

open Plane

theorem swift_formula (d : Derivation ℤ E E) (F G P : MvPolynomial Coord E) :
    (swift d F G).differential d P = F * dr d 1 (after 3) P + G * pderiv 3 P := by
  simp only [swift,Motion.differential,dr_apply,one_mul,mul_add,mul_sum]
  have he (i : Coord) : (if i=3 then G else F*after 3 i) * pderiv i P =
      F * (after 3 i * pderiv i P) + if i=3 then G*pderiv 3 P else 0 := by
    by_cases h : i=3
    · subst i;simp [after]
    simp [h,mul_assoc]
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  ring

theorem Plane.Quick.normal (h : Quick d R F₀ G₀ s v₀) : Normal d (swift d F₀ G₀) := by
  rw [Normal,swift_formula]
  change _+G₀*pderiv 3 F₀ = _
  rw [h.lower.silent (by decide),mul_zero,add_zero]
  rfl

theorem Plane.Quick.invariant (h : Quick d R F₀ G₀ s v₀) :
    Tangent ((swift d F₀ G₀).differential d) (Ideal.span {R}) := by
  apply Tangent.principal
  rw [swift_formula,Ideal.mem_span_singleton]
  simpa only [add_comm,mul_comm] using h.contact

theorem Plane.Quick.parallel (h : Quick d R F₀ G₀ s v₀) :
    Parallel d (Ideal.span {R}) (swift d F₀ G₀) (scalarMotion d R) := by
  intro P
  have he : (scalarMotion d R).differential d P =
      pderiv 3 R * Implicit.delta d (after 3) R 3 P := by
    simp only [scalarMotion,Implicit.motion,Implicit.delta,Motion.differential,dr_apply,mul_sum,mul_add,mul_assoc]
  rw [he,Implicit.delta_formula,swift_formula,Ideal.mem_span_singleton]
  apply dvd_trans h.contact
  refine ⟨pderiv 3 R*pderiv 3 P,?_⟩
  change pderiv 3 R*pderiv 3 R*_ - F₀*_ = _
  ring

theorem Plane.Quick.samples (h : Quick d R F₀ G₀ s v₀) {x : Coord → E}
    (ha : Aligned d x 3) (he : eval x R=0) (hn : eval x (pderiv 3 R)≠0)
    (hu : eval x (pderiv 3 (pderiv 3 R))≠0) : (swift d F₀ G₀).Regular d x := by
  have hv : eval x G₀ = eval x F₀ * d (x 3) := by
    have hh := (ha.full_regular he hn).velocity 3
    change eval x (pderiv 3 R * Implicit.W d (after 3) R 3 3) =
      eval x (pderiv 3 R*pderiv 3 R)*d (x 3) at hh
    rw [eval_mul,eval_mul,mul_assoc] at hh
    replace hh := mul_left_cancel₀ hn hh
    rw [Implicit.W,if_pos rfl,show (after 3 3 : MvPolynomial Coord E)=0 by simp [after],
      mul_zero,zero_sub,map_neg] at hh
    have hc := h.contact
    obtain ⟨P,hP⟩ := hc
    have hy := congrArg (eval x) hP
    rw [eval_add,eval_mul,eval_mul,eval_mul,he,zero_mul] at hy
    apply mul_left_cancel₀ hn
    linear_combination hy + eval x F₀ * hh
  have hw (i : Coord) : eval x ((swift d F₀ G₀).v i) = eval x (swift d F₀ G₀).D*d (x i) := by
    simp only [swift]
    split
    · subst i;exact hv
    rename_i hi
    have hh := ha.trimmed i hi
    rw [freeze_full] at hh
    rw [eval_mul,hh]
  refine ⟨h.regular _ he hn hu,?_,hw⟩
  have hy : (swift d F₀ G₀).differential d (swift d F₀ G₀).D =
      (swift d F₀ G₀).D * (swift d F₀ G₀).R := h.normal
  have hy' := congrArg (eval x) hy
  rw [Motion.differential,dr_eval d _ _ x hw,eval_mul] at hy'
  exact mul_left_cancel₀ (h.regular _ he hn hu) hy'.symm
theorem quick_scale_price (c r l q v : ℕ) (L C₀ : ℚ)
    (hc : 95000 ≤ c) (hr : 49584 ≤ r) (hl : 0 < l)
    (hs : l = 3*q) (hv : 0 < v) (hp : 0 < L) (he : L*((q*v:ℕ):ℚ)^2 ≤ C₀) :
    180000000*v*L ≤ ((c+1:ℚ)/l)*(r/l)*C₀ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ ((c+1:ℚ)/l)*(r/l)))
  rw [div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [hs]
  push_cast
  have hc' : (95000:ℚ) ≤ c := by exact_mod_cast hc
  have hr' : (49584:ℚ) ≤ r := by exact_mod_cast hr
  have hv' : (1:ℚ) ≤ v := by exact_mod_cast (show 1 ≤ v from hv)
  have hh : (1620000000 : ℚ) ≤ (c+1:ℚ)*r*v :=
    calc
      _ ≤ (95000:ℚ)*49584*1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul (by linarith only [hc']) hr'
          (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
  calc
    _ = 1620000000*(L*q^2*v) := by ring
    _ ≤ ((c+1:ℚ)*r*v)*(L*q^2*v) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem Sleek.quickClosed (h : Sleek D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 2 ≤ v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  have ht := hr.bounds.2.2.2.2.2.1
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hr (by omega) (by omega) (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*7*L) := by
    refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) (by decide) h.law hR hcut h.heavy.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t := by
    apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
    have hi' := (h.regular z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm := hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
    (b:=180000000*v₀*L) (by
      norm_num [Nat.factorial]
      have hx : (2:ℚ)*L≤v₀*L := mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
      linarith)
  apply h.heavy.excess
  refine cap_mono hm (fun _ => le_rfl) ?_
  have hl' := h.heavy.scale
  obtain ⟨q,hq⟩ := h3
  have hq' : 0 < q := by omega
  apply quick_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]

variable {steps extra price : ℕ}

/-- Price the tangent degree at this row's actual weight. -/
structure RapidReserve (r : Rate) (d b s price extra steps : ℕ) : Prop where
  upper : (r.c+1)*(r.surface+extra) ≤ price^2
  room : r.wt d + steps ≤ (r.x-18818)*(r.surface+extra)
  size : steps < 2130706433
  positive : 0 < steps
  tangent : b*(r.wt d*s) ≤ steps*43200

theorem RapidReserve.money (h : RapidReserve r b.d b₀ s price extra steps) :
    ((r.c+1:ℚ)/l)*((↑(r.surface+extra:ℕ):ℚ)/l) ≤ (price:ℚ)^2/(l:ℚ)^2 := by
  rw [div_mul_div_comm,pow_two (l:ℚ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h.upper

theorem reserveWide (hr : r.Valid b.d) (hb : b₀≤17) (hs : s≤3*b₀-5)
    (hw : 7720000000*(43200+b₀*s) ≤ price^2*43200) :
    ∃ extra steps, RapidReserve r b.d b₀ s price extra steps ∧
      65000 ≤ r.surface+extra := by
  let t := b₀*s
  let a := r.surface*t/43200+1
  let e := max a (65000-r.surface)
  let x := r.x-18818
  have hx : 0<x := by have := hr.bounds;unfold x;omega
  have hstep : r.surface*t ≤ a*43200 := by unfold a;omega
  have hcut : a*43200 ≤ r.surface*t+43200 := by unfold a;omega
  have hc := hr.bounds.2.2.2.2.1
  have hlim := hr.charges.2.2.1
  have hsize : t ≤ 782 := (Nat.mul_le_mul hb (by omega : s ≤ 46)).trans (by decide)
  have ha : a ≤ 1400 := by
    have := Nat.mul_le_mul hr.ceiling hsize
    unfold a
    omega
  have hu : (r.c+1)*(r.surface+a)*43200 ≤ 7720000000*(43200+t) := by
    have h₀ := Nat.mul_le_mul_left (r.c+1) hcut
    have h₁ := Nat.mul_le_mul_right (43200+t) hlim.le
    nlinarith only [h₀,h₁,hc]
  have hru := hr.charges.1.le
  rw [Nat.mul_comm r.surface] at hru
  refine ⟨e,x*a,⟨?_,?_,?_,mul_pos hx (Nat.succ_pos _),?_⟩,by unfold e;omega⟩
  · apply Nat.le_of_mul_le_mul_right _ (by decide : 0<43200)
    by_cases hh : 65000 ≤ r.surface+a
    · rw [show e=a by unfold e;omega]
      exact hu.trans hw
    rw [show r.surface+e=65000 by unfold e;omega]
    calc
      _ ≤ 117790*65000*43200 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
      _ ≤ 7720000000*43200 := by decide
      _ ≤ 7720000000*(43200+b₀*s) := Nat.mul_le_mul_left _ (Nat.le_add_right ..)
      _ ≤ price^2*43200 := hw
  · change r.wt b.d + x*a ≤ x*(r.surface+e)
    rw [Nat.mul_add x r.surface e]
    have hxa : x*a ≤ x*e := Nat.mul_le_mul_left x (by unfold e;exact le_max_left ..)
    exact Nat.add_le_add hru hxa
  · have hmx : x ≤ 37236 := (Nat.sub_le ..).trans hr.bounds.2.2.1
    exact lt_of_le_of_lt (Nat.mul_le_mul hmx ha) (by decide)
  calc
    _ ≤ b₀*(x*r.surface*s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hru)
    _ = x*(r.surface*t) := by unfold t;ring
    _ ≤ x*(a*43200) := Nat.mul_le_mul_left _ hstep
    _ = x*a*43200 := by ring

theorem Heavy.rapidFresh [CharP E 2130706433]
    (spec : RapidReserve r b.d b₀ s price extra steps)
    (hh' : Quick d R F₀ G₀ s v₀) (hmax' : b₀ ≤ 17)
    (h : Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra))
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n)
    (hJ : JetData f ι u d j₀ T 3 n)
    (hm : ∀ z ∈ T,(swift d F₀ G₀).Regular d (j₀ z))
    (hcost : 65000 ≤ r.surface+extra)
    (hs : Speeds B₀ l s v₀) (h₁ : (swift d F₀ G₀).Small B₀.S s)
    (h₂ : (swift d F₀ G₀).Small B₀.T v₀)
    (hv : 2 ≤ v₀) (hs' : v₀ ≤ s) (hmax : s ≤ 54)
    (hR : R ∈ D) (hq : Prime R) (hdeg : R.totalDegree ≤ b₀) (hbnd : b₀ ≤ 28)
    (hsep : pderiv 3 R ∉ D)
    (hf : (swift d F₀ G₀).check d b ι u n r.x ∉ Ideal.span {R}) :
    Tangent ((swift d F₀ G₀).differential d) D ∧ (swift d F₀ G₀).check d b ι u n r.x ∈ D := by
  let M₀ := swift d F₀ G₀
  let Q := M₀.check d b ι u n r.x
  obtain ⟨hb,hx,_,_,_,ht,_⟩ := hr.bounds
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ Q (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hw : 18818 < r.x := by omega
  have he := spec.room
  generalize hδ : (18818:ℕ) = δ₁ at hw he
  have hc := Motion.controlled h₁ h₂ hm
  have hQ : Still (M₀.differential d) D steps Q := h.still hfee
    (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
    (fun z hz => Tangent.thickened (hm z hz).velocity _) hc.deriv
  refine ⟨?_,hQ 0 spec.positive⟩
  have hzero : Tangent (M₀.differential d) (Ideal.span {R}) :=
    hh'.invariant
  have hT := hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
    (Ideal.mem_span_singleton_self R)
  by_cases hl : affineDegree D ≤ 43200
  · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
      (p:=2130706433) (by decide) (by omega) ?_
    intro F hF hF'
    have hh : F.totalDegree ≤ 43200 := by exact_mod_cast hF'.trans hl
    have ht' : Tariff B₀ s v₀ F 64800 := by
      constructor
      · rw [hs.first]
        exact (WeightCap.of_total hh).mono (by omega)
      rw [hs.second]
      exact (weight_ordinary (k:=3) (fun i => by omega) _).mono (by omega)
    exact h.still ht' (t:=1) (by decide) (by omega)
      (fun z hz => thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
  apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.size
  have hd : Q.totalDegree ≤ r.wt b.d*s := by
    have ht' := hfee.first
    rw [hs.first] at ht'
    exact total_of_cap ht'
  have hq' : (R.totalDegree:ℚ)*Q.totalDegree ≤ steps*43200 := by
    exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.tangent
  change (R.totalDegree:ℚ)*Q.totalDegree < _
  exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.positive))

theorem JetData.rapid_surface [CharP E 2130706433]
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 60000000000000000 ≤ T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hs : Speeds B₀ 6 s v₀)
    (hdeg : Law R 3 b₀ 6) (hq' : Quick d R F₀ G₀ s v₀) (hmax : b₀ ≤ 17)
    (hu' : ∀ z ∈ T,eval (j₀ z) (pderiv 3 (pderiv 3 R)) ≠ 0)
    (hv₀ : 2 ≤ v₀) (hs' : v₀ ≤ s) (hmax' : s ≤ 3*b₀-5)
    (hw : 7720000000*(43200+b₀*s) ≤ price^2*43200) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (((price:ℕ):ℚ)^2/(6:ℚ)^2) := by
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hW : (scalarMotion d R).Small Fin.val 7 := hdeg.second (by decide)
  have hf := h.ambientFresh hb hr ⟨ht,Or.inl (by decide)⟩ hq (hdeg.ordinary.trans (by omega : b₀ ≤ 30))
    hR hv ha hW (by decide) (by decide)
  have h₁ : (swift d F₀ G₀).Small B₀.S s := by
    rw [hs.first];exact hq'.first
  have h₂ : (swift d F₀ G₀).Small B₀.T v₀ := by
    rw [hs.second];exact hq'.second
  have hn := hb.length
  have hc := hr.bounds.2.2.2.1
  have hx := hr.bounds.2.2.1
  have ht' := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hquick := fun z hz => hq'.samples (h.aligned z hz) (hv z hz) (ha z hz) (hu' z hz)
  have hc' := (swift d F₀ G₀).onCurve hquick h.init h.constant h.unit h.char h.fresh
    h.inside h.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
  have hcurve : RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 1 ((r.c:ℚ)/6) := by
    refine hc'.all hr (by omega) (by omega) ?_
    simpa only [Motion.flow,swift,eval_X] using h.values
  obtain ⟨extra,steps,spec,hcost⟩ := reserveWide (b₀:=b₀) hr hmax hmax' hw
  refine RateCap.mono ?_ (spec.money (l:=6))
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hsites (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  have hreg (z : K) (hz : z ∈ U) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
  by_contra hh
  have hH : Heavy B₀ D U j₀ s v₀ 6 ((r.c+1:ℚ)/6) (r.surface+extra) :=
    ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
      ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
  have hD' := hD (Ideal.mem_span_singleton_self R)
  have hsep : pderiv 3 R ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => ha z (hu hz) (by rw [←aeval_eq_eval];exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he,Nat.cast_zero];positivity))
  have hsep' : F₀ ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => (hquick z (hu hz)).unit (by rw [←aeval_eq_eval];exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he,Nat.cast_zero];positivity))
  have hb' : b.d ≤ r.x := by have := hr.bounds; omega
  have hcomp (P : Ideal (MvPolynomial Coord E)) (hp : P.IsPrime) (hhP : Ideal.span {R} ≤ P) (hu : pderiv 3 R ∉ P) (hf₀ : F₀ ∉ P)
      (htan : Tangent ((swift d F₀ G₀).differential d) P) :
      (swift d F₀ G₀).check d b ι (ν Polynomial.X) n r.x ∈ P ↔
      (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∈ P :=
    hq'.parallel.check hp hhP hf₀ (hp.mul_notMem hu hu) htan
      hq'.normal (scalar_rate d R) rfl h.char b ι _ hb' (by omega)
  have hzero := hq'.invariant
  have haux := mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq) le_rfl
    (fun hx => hsep (hD hx)) (fun hx => hsep' (hD hx)) hzero).mp hf
  have hr' := fun z hz => hquick z (hu hz)
  obtain ⟨htan,hsing⟩ := hH.rapidFresh spec hq' hmax hr (by omega) (h.sub hu (le_refl 3))
    hr' hcost hs h₁ h₂ hv₀ hs' (by omega) hD' hq hdeg.ordinary (by omega) hsep haux
  have hI : Sleek D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R :=
    ⟨hH.weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
      by rw [hs.second]; exact hW,hq'.parallel.tangent hp hD hsep' htan,
      (hcomp _ hp hD hsep hsep' htan).mp hsing⟩
  exact hI.quickClosed hι hb.deriv hb.char hr (by omega) hb.upper hv₀ (by decide)
    (by decide) hs.second
    (fun i => by rw [hs.first,mul_one];exact (Nat.mul_le_mul_left _ hs').trans hs.horizontal)
    hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))


end Pine71
end
end UnitAffineSurface

section UnitAffineSelect
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Affine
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

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)


variable {σ : Scheme}
open Plane

structure Path (σ : Scheme) (φ : MvPolynomial Coord E →ₐ[E] Φ) (δ : Derivation ℤ Φ Φ)
    (d₀ : Derivation ℤ E E) (H : MvPolynomial Coord E) (b : ℕ) : Prop where
  follows : Follows φ H d₀ δ
  mult : Plane.Multiplicity φ δ (stride σ)
  rapid : σ.2 = true → ∃ R V, Quick d₀ H R V
    (horizontalFast σ.1.1 σ.1.2.1 σ.1.2.2 b) (verticalFast σ.1.2.1 σ.1.2.2)
  low : 8 ≤ b
  high : b ≤ 17

theorem disc_degree (hh : DoubleCut.topPair H = 2) :
    (middle H^2-pderiv 3 (pderiv 3 H)*rootPart H).degreeOf 2 ≤ 2 := by
  have hw : WeightCap DoubleCut.tag 2 H := Finset.sup_le_iff.mp hh.le
  obtain ⟨ha,hb,hc⟩ := quad_ranges hw (by decide)
  have he : WeightCap DoubleCut.tag 2 (middle H^2-pderiv 3 (pderiv 3 H)*rootPart H) := by
    rw [sq]
    exact (hb.mul hb).sub (ha.mul hc)
  apply degreeOf_le_iff.mpr
  intro ν hν
  have hh := he ν hν
  rw [DoubleCut.tag_eq] at hh
  omega

theorem choice (χ : ℕ) (hχ : χ<30) {r₂ : ℕ} (htop : DoubleCut.topPair H = r₂) (hh : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hc : H.degreeOf 3=2) (hn : pderiv 3 (pderiv 3 H)≠0)
    (hl : 8 ≤ b) (hu : b ≤ 17)
    (hlow : r₂=2 → χ=15 → b=12 → WeightCap Bevel.slope 14 H) :
    ∃ (q m : Bool) (δ : Derivation ℤ Φ Φ), Path ((χ,r₂,if q=true ∧ r₂=2 then m else false),q) φ δ g.d H b := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  by_cases hm : Plane.Multiplicity φ δ 2
  · exact ⟨false,false,δ,hd,by simpa [stride, Nat.not_le_of_lt hχ] using hm,fun h => by contradiction,hl,hu⟩
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨z,hz,ht,hs⟩ : ∃ z,δ z=0 ∧ Transcendental (base φ 2) z ∧
      Plane.axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z} := by
    by_contra! h
    exact hm (Plane.double h)
  obtain ⟨D₀,hflow,hhz⟩ := Plane.has_flow hd hsep
  have hw : WeightCap Fin.val 6 H := Finset.sup_le_iff.mp hh.index.le
  by_cases hr : r₂=2
  · rw [hr] at htop ⊢
    by_cases ht₀ : χ=15 ∧ b=12
    · obtain ⟨R,V,s,t,hq,hw'⟩ := hflow.edge hφ hf hsep hc hn
        (hhz _ hz) ht hs hw hh.degree.le hl hu ht₀.2 (hlow hr ht₀.1 ht₀.2) (disc_degree htop)
      rcases hw' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · refine ⟨true,false,δ,hd,Plane.single φ δ,fun _ => ⟨R,V,?_⟩,hl,hu⟩
        rw [ht₀.2] at hq
        rw [ht₀.1,ht₀.2]
        exact hq
      refine ⟨true,true,δ,hd,Plane.single φ δ,fun _ => ⟨R,V,?_⟩,hl,hu⟩
      rw [ht₀.2] at hq
      rw [ht₀.1,ht₀.2]
      exact hq
    obtain ⟨R,V,s,t,hq,hw'⟩ := hflow.quick hφ hf hsep hc hn
      (hhz _ hz) ht hs hw hh.degree.le hl hu (disc_degree htop)
    rcases hw' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨true,false,δ,hd,Plane.single φ δ,fun _ => ⟨R,V,?_⟩,hl,hu⟩
      simpa [horizontalFast,verticalFast,ht₀,max_eq_right (by omega : 3≤3*b-5)] using hq
    refine ⟨true,true,δ,hd,Plane.single φ δ,fun _ => ⟨R,V,?_⟩,hl,hu⟩
    simpa [horizontalFast,verticalFast,ht₀,max_eq_right (by omega : 3≤2*b-5)] using hq
  by_cases hp3 : r₂=3 ∧ 12≤b
  · obtain ⟨R,V,hq⟩ := hflow.cubic hφ hf hsep hc hn
      (hhz _ hz) ht hs hw hh.degree.le hl hu hp3.2 (htop.trans hp3.1)
    refine ⟨true,false,δ,hd,Plane.single φ δ,fun _ => ⟨R,V,?_⟩,hl,hu⟩
    simpa [horizontalFast,verticalFast,hp3.1,hp3.2,max_eq_right (by omega : 3≤3*b-10)] using hq
  obtain ⟨R,V,hq⟩ := hflow.rapid hφ hf hsep hc hn
    (hhz _ hz) ht hs hw hh.degree.le hl hu
  refine ⟨true,false,δ,hd,Plane.single φ δ,fun _ => ⟨R,V,hq.lower,?_,?_,hq.regular,hq.contact⟩,hl,hu⟩
  · simpa [horizontalFast,hr,hp3,max_eq_right (by omega : 3≤3*b-5)] using hq.first
  simpa [verticalFast,hr] using hq.second

theorem rapid_rates {χ r₂ : ℕ} {m : Bool} {R V : MvPolynomial Coord E}
    (h : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (hx : Tile B₁ (horizontalFast χ r₂ m b) (verticalFast r₂ m))
    (ht : 60000000000000000 ≤ I₀.card) (hr : ShortEq k₀ H)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hq : Quick g.d H R V (horizontalFast χ r₂ m b) (verticalFast r₂ m)) (hl : 8 ≤ b) (hu : b ≤ 17) :
    B₁.Scene H I₀ J (fun _ => 1) (((fastWage (b*horizontalFast χ r₂ m b):ℕ):ℚ)^2/(6:ℚ)^2) (117790/(6:ℚ)) := by
  have hl₀ : 2 ≤ verticalFast r₂ m := by unfold verticalFast;split_ifs <;> omega
  have hs₀ : verticalFast r₂ m ≤ horizontalFast χ r₂ m b := by unfold verticalFast horizontalFast;split_ifs <;> omega
  have hu₀ : horizontalFast χ r₂ m b ≤ 3*b-5 := by unfold horizontalFast;split_ifs <;> omega
  have hm := h.model hx.toRoom
  have h₁ : ∀ z∈I₀,H∈thick (J z) 1 := fun z hz => by
    rw [thick_one,aeval_eq_eval];exact h.vanishes z hz
  have h₂ : 0<∑ _z∈I₀,(1:ℕ) := by simpa using card_pos.mpr h.nonempty
  have hj := g.jets_at h.inside
  have h₂' := hj.rapid_surface g.properties g.rates ht h.prime hr h.vanishes he hx.speed hm.law
    hq hu he₂ hl₀ hs₀ hu₀
    (fastWage_bound _ ((Nat.mul_le_mul hu (show horizontalFast χ r₂ m b≤46 by omega)).trans (by decide)))
  have hw' := fastWage_pos (b*horizontalFast χ r₂ m b)
  refine ⟨h.prime,hx.toStandard,h₁,h₂,h₂',?_,by positivity,by positivity⟩
  have hquick := fun z hz => hq.samples (hj.aligned z hz) (h.vanishes z hz) (he z hz) (he₂ z hz)
  have hc' := (swift g.d R V).onCurve hquick hj.init hj.constant hj.unit hj.char hj.fresh
    hj.inside hj.inj hx.speed.pos (by rw [hx.speed.first];exact hq.first)
      (by rw [hx.speed.second];exact hq.second) hx.speed.horizontal hx.speed.vertical
  have hb := g.rates.bounds
  have hc : RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 1 ((g.rate.c:ℚ)/6) := by
    refine hc'.all g.rates (by omega) (by omega) ?_
    simpa only [Motion.flow,swift,eval_X] using hj.values
  have hn : g.rate.c≤117790 := by omega
  exact hc.mono (by gcongr; exact_mod_cast hn)
theorem fuel_le (hx : floorCash u₁≤fuel σ b u₁) :
    1000000*((fuel σ b u₁:ℚ)+18)+Layers.discard b u₁ ≤ budget σ b u₁ := by
  have h : 720*(1000000*(fuel σ b u₁+18))+Tests.fee b u₁ b u₁≤720*budget σ b u₁ := by
    unfold fuel at *
    unfold floorCash at hx
    split_ifs at hx <;> omega
  have h' : 720*(1000000*((fuel σ b u₁:ℚ)+18))+(Tests.fee b u₁ b u₁:ℚ)≤720*(budget σ b u₁:ℚ) := by
    exact_mod_cast h
  rw [fee_eq] at h'
  unfold Layers.discard
  linarith only [h']


theorem clear_price (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁) :
    1000000*((fuel σ b u₁:ℚ)+18) < (clearSet H J I₀).card ∧
    60000000000000000 ≤ (clearSet H J I₀).card ∧
      (vertical u₁ ≤ 7 ∨ vertical u₁ ≤ 13 ∧ 90000000000000000 ≤ (clearSet H J I₀).card ∨ vertical u₁ ≤ 19 ∧ 155000000000000000 ≤ (clearSet H J I₀).card ∨ 185000000000000000 ≤ (clearSet H J I₀).card) := by
  have hs := h.singular g.toSetup
  have hc : ((I₀.filter (fun z => eval (J z) (pderiv 3 H)=0)).card:ℚ) +
      (clearSet H J I₀).card = I₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
      (fun z => eval (J z) (pderiv 3 H)=0)
  have ht : 1000000*((fuel σ b u₁:ℚ)+18) < (clearSet H J I₀).card := by
    have hv : (budget σ b u₁:ℚ)<I₀.card := by exact_mod_cast hn
    linarith only [hs,hc,fuel_le hx,hv]
  refine ⟨ht,?_⟩
  have h₁ : 1000000*(fuel σ b u₁+18) < (clearSet H J I₀).card := by exact_mod_cast ht
  unfold floorCash at hx
  split at hx
  next he => exact ⟨by omega,Or.inl (by rw [he];decide)⟩
  split at hx
  · exact ⟨by omega,Or.inr (Or.inl ⟨by unfold vertical;split <;> omega,by omega⟩)⟩
  split at hx
  · exact ⟨by omega,Or.inr (Or.inr (Or.inl ⟨by unfold vertical;split <;> omega,by omega⟩))⟩
  exact ⟨by omega,Or.inr (Or.inr (Or.inr (by omega)))⟩

theorem regular (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₆ : u₁=6) (hp₂ : Path σ φ δ g.d H b)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (lengthX σ b u₁) (height σ u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((wage σ b u₁:ℚ)^2) (117790/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_,_,_,_,hv,hs',_⟩ := bounds hp
  have had : 0<height σ u₁ ∧ height σ u₁<lengthX σ b u₁ := by
    unfold height lengthX
    have := hp₂.low
    unfold verticalFast horizontalFast
    split_ifs <;> omega
  obtain ⟨B,hB⟩ := tile had.1 had.2
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1)
      (((wage σ b u₁:ℚ)^2)/(6:ℚ)^2) (117790/(6:ℚ)) := by
    unfold height lengthX at hB
    unfold wage lengthX
    split
    next ht' =>
      obtain ⟨R,V,hq⟩ := hp₂.rapid ht'
      subst u₁
      rw [if_pos ht',if_pos ht'] at hB
      exact rapid_rates (χ:=σ.1.1) hh g hB ht.1 hr he (fun z hz => he₂ z (hs hz)) hq hp₂.low hp₂.high
    next ht' =>
      rw [if_neg ht',if_neg ht'] at hB
      exact tile_rates hh g hp hB ht hr he
  obtain ⟨v,hv⟩ := has_setting (A₀:=((wage σ b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩



theorem price_rule (hx : Tile B₁ (lengthX σ b u₁) (height σ u₁)) (a w : ℕ) :
    ticket B₁ 6 b u₁ ((wage σ b u₁:ℚ)^2) a w = cost σ b u₁ a w := by
  unfold ticket Pine71.Layers.charge cost
  rw [hx.x,hx.y]
  unfold Census.mixed
  push_cast
  ring

theorem selectD {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Path σ φ δ g.d H b)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hM : r₂=2 ∨ r₂=3) (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : u₁*n<6*stride σ*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel σ b u₁:ℚ)+18) < shared l k μ τ (cost σ b u₁ a w)
      (cost σ b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  have hd := hpath.follows
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr h₆ hpath he₂ hφ hf
  have hv : Plane.Multiplicity φ δ (stride σ) := hpath.mult
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu' : 6*n < 6*stride σ*(k+1) := by simpa only [h₆] using hu
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
    intro F hF
    refine Banner.tail_mem.mpr fun x hx => ?_
    obtain ⟨h1,h2,_,_,_⟩ := DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
    refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
    rw [Banner.tail_eq]
    rw [Contact.ord_eq] at h2
    omega
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [price_rule hB,price_rule hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectDBand {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Path σ φ δ g.d H b)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) {bandSpace : Submodule E (Polynomial Φ)}
    {bandA bandB : Submodule E Φ} {bandIndex : ℕ}
    (bandEsc : Banner.Escape bandSpace bandA bandB bandIndex bandIndex)
    (bandLe : bandIndex ≤ l) (bandTop : bandA ≤ Banner.tailView φ a w (w+1))
    (bandLow : bandB ≤ DoubleCut.tailViewC φ a w z₀ p₀ r₂ (n+1))
    (hM : r₂=2 ∨ r₂=3) (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : u₁*n<6*stride σ*(k+1))
    (hslant : ∀ h ∈ bandSpace, ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel σ b u₁:ℚ)+18) < shared l k μ τ (cost σ b u₁ a w)
      (cost σ b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  have hd := hpath.follows
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr h₆ hpath he₂ hφ hf
  have hv : Plane.Multiplicity φ δ (stride σ) := hpath.mult
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu' : 6*n < 6*stride σ*(k+1) := by simpa only [h₆] using hu
  obtain ⟨h,hInBand,h₀,hroof,hguard⟩ :=
    bandEsc.chooseGuarded bandLe bandTop bandLow hsep hd
      ⟨_,ne_of_eq_of_ne g.properties.deriv.var one_ne_zero⟩ (fun _ h₀ hroof =>
        Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW)
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    (hslant h hInBand)
  rw [price_rule hB,price_rule hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectDF {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Path σ φ δ g.d H b)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hM : r₂=2 ∨ r₂=3) (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : u₁*n<6*stride σ*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel σ b u₁:ℚ)+18) < sharpened l k μ τ (cost σ b u₁ a w)
      (cost σ b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  have hd := hpath.follows
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr h₆ hpath he₂ hφ hf
  have hv : Plane.Multiplicity φ δ (stride σ) := hpath.mult
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu' : 6*n < 6*stride σ*(k+1) := by simpa only [h₆] using hu
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
    intro F hF
    refine Banner.tail_mem.mpr fun x hx => ?_
    obtain ⟨h1,h2,_,_,_⟩ := DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
    refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
    rw [Banner.tail_eq]
    rw [Contact.ord_eq] at h2
    omega
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [price_rule hB,price_rule hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectDFBand {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Path σ φ δ g.d H b)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) {bandSpace : Submodule E (Polynomial Φ)}
    {bandA bandB : Submodule E Φ} {bandIndex : ℕ}
    (bandEsc : Banner.Escape bandSpace bandA bandB bandIndex bandIndex)
    (bandLe : bandIndex ≤ l) (bandTop : bandA ≤ Banner.tailView φ a w (w+1))
    (bandLow : bandB ≤ DoubleCut.tailViewC φ a w z₀ p₀ r₂ (n+1))
    (hM : r₂=2 ∨ r₂=3) (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : u₁*n<6*stride σ*(k+1))
    (hslant : ∀ h ∈ bandSpace, ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel σ b u₁:ℚ)+18) < sharpened l k μ τ (cost σ b u₁ a w)
      (cost σ b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  have hd := hpath.follows
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr h₆ hpath he₂ hφ hf
  have hv : Plane.Multiplicity φ δ (stride σ) := hpath.mult
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu' : 6*n < 6*stride σ*(k+1) := by simpa only [h₆] using hu
  obtain ⟨h,hInBand,h₀,hroof,hguard⟩ :=
    bandEsc.chooseGuarded bandLe bandTop bandLow hsep hd
      ⟨_,ne_of_eq_of_ne g.properties.deriv.var one_ne_zero⟩ (fun _ h₀ hroof =>
        Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW)
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    (hslant h hInBand)
  rw [price_rule hB,price_rule hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectBase {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Path σ φ δ g.d H b)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (page : Basics σ b u₁ a w l e) (hr₂ : r₂=2 ∨ r₂=3)
    (hs : Mixed σ b u₁ a w l e u₁ n r)
    (hd : d≤1031) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectD hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hr₂ hW h₆ page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectDF hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hr₂ hW h₆ page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


theorem rejectD {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Path σ φ δ g.d H b)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (page : CardD σ b u₁ a w z₀ p₀ r₂ l e c)
    (hs : Mixed σ b u₁ a w l e u₁ n r)
    (hd : d≤1031) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  exact rejectBase hh g hn hp hr hpath he₂ hφ hf ρ h₀ hroof hW h₆ page.toBasics page.rule hs hd he ht


end Pine71.Swell.Affine
end
end
end UnitAffineSelect

section UnitSevenSurface
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

open MvPolynomial
variable {b₀ w₀ : ℕ}

open Coast


variable {F₀ G₀ : MvPolynomial Coord E}

open Plane

structure SleekSeven (P : Ideal (MvPolynomial Coord E)) (S : Finset K)
    (basis : f.Basis) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (n : ℕ) (r : Rate) (B : Box Coord) (l s v : ℕ)
    (Q : MvPolynomial Coord E) : Prop where
  heavy : Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
  jets : JetData f ι u d j S 3 n
  law : Q ∈ P
  sep : pderiv 3 Q ∉ P
  regular : ∀ z ∈ S, (scalarMotion d Q).Regular d (j z)
  speed₂ : (scalarMotion d Q).Small B.T 9
  tangent : Tangent ((scalarMotion d Q).differential d) P
  singular : (scalarMotion d Q).check d basis ι u n r.x ∈ P

variable {P₀ : Ideal (MvPolynomial Coord E)} {j : K → Coord → E} {basis : f.Basis} {v₂ : ℕ} {B₁ : Box Coord}
  {U : MvPolynomial Coord E}

theorem SleekSeven.reconstruct (h : SleekSeven P₀ T basis ι u d j n r B₁ l s v₂ U)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hl : l ≤ r.c) (ht : l ≤ r.surface) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), P₀ = RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (scalarMotion d U) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P₀ h.heavy.prime
  have hD : φ (scalarMotion d U).D ≠ 0 := by
    have h₀ : φ (pderiv 3 U) ≠ 0 := h.sep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh h.tangent hD (by rw [scalar_rate,map_mul])
  have hl' := h.heavy.scale
  have h₁ : 1 ≤ (r.c+1:ℚ)/l := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show l ≤ r.c+1 by omega)
  have h₂ : 1 ≤ (r.surface:ℚ)/l := by rw [le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
  have hm := h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=basis) h.jets.constant h.jets.unit
    h.jets.char h.jets.fresh hm (by omega : basis.d < r.x) hn (RingHom.mem_ker.mp h.singular)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

theorem SleekSeven.quickClosed (h : SleekSeven D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 2 ≤ v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  have ht := hr.bounds.2.2.2.2.2.1
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hr (by omega) (by omega) (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*9*L) := by
    refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) (by decide) h.law hR hcut h.heavy.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t := by
    apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
    have hi' := (h.regular z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm := hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
    (b:=180000000*v₀*L) (by
      norm_num [Nat.factorial]
      have hx : (2:ℚ)*L≤v₀*L := mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
      linarith)
  apply h.heavy.excess
  refine cap_mono hm (fun _ => le_rfl) ?_
  have hl' := h.heavy.scale
  obtain ⟨q,hq⟩ := h3
  have hq' : 0 < q := by omega
  apply quick_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]

variable {steps extra price : ℕ}
theorem JetData.seven_surface [CharP E 2130706433]
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 90000000000000000 ≤ T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hs : Speeds B₀ 6 s v₀)
    (hdeg : Law R 3 b₀ 7) (hq' : Quick d R F₀ G₀ s v₀) (hmax : b₀ ≤ 17)
    (hu' : ∀ z ∈ T,eval (j₀ z) (pderiv 3 (pderiv 3 R)) ≠ 0)
    (hv₀ : 2 ≤ v₀) (hs' : v₀ ≤ s) (hmax' : s ≤ 3*b₀-5)
    (hw : 7720000000*(43200+b₀*s) ≤ price^2*43200) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (((price:ℕ):ℚ)^2/(6:ℚ)^2) := by
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hW : (scalarMotion d R).Small Fin.val 9 := hdeg.second (by decide)
  have hf := h.ambientFresh hb hr ⟨by omega,Or.inr (Or.inl ⟨by decide,ht⟩)⟩ hq (hdeg.ordinary.trans (by omega : b₀ ≤ 30))
    hR hv ha hW (by decide) (by decide)
  have h₁ : (swift d F₀ G₀).Small B₀.S s := by
    rw [hs.first];exact hq'.first
  have h₂ : (swift d F₀ G₀).Small B₀.T v₀ := by
    rw [hs.second];exact hq'.second
  have hn := hb.length
  have hc := hr.bounds.2.2.2.1
  have hx := hr.bounds.2.2.1
  have ht' := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hquick := fun z hz => hq'.samples (h.aligned z hz) (hv z hz) (ha z hz) (hu' z hz)
  have hc' := (swift d F₀ G₀).onCurve hquick h.init h.constant h.unit h.char h.fresh
    h.inside h.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
  have hcurve : RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 1 ((r.c:ℚ)/6) := by
    refine hc'.all hr (by omega) (by omega) ?_
    simpa only [Motion.flow,swift,eval_X] using h.values
  obtain ⟨extra,steps,spec,hcost⟩ := reserveWide (b₀:=b₀) hr hmax hmax' hw
  refine RateCap.mono ?_ (spec.money (l:=6))
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hsites (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  have hreg (z : K) (hz : z ∈ U) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
  by_contra hh
  have hH : Heavy B₀ D U j₀ s v₀ 6 ((r.c+1:ℚ)/6) (r.surface+extra) :=
    ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
      ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
  have hD' := hD (Ideal.mem_span_singleton_self R)
  have hsep : pderiv 3 R ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => ha z (hu hz) (by rw [←aeval_eq_eval];exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he,Nat.cast_zero];positivity))
  have hsep' : F₀ ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => (hquick z (hu hz)).unit (by rw [←aeval_eq_eval];exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he,Nat.cast_zero];positivity))
  have hb' : b.d ≤ r.x := by have := hr.bounds; omega
  have hcomp (P : Ideal (MvPolynomial Coord E)) (hp : P.IsPrime) (hhP : Ideal.span {R} ≤ P) (hu : pderiv 3 R ∉ P) (hf₀ : F₀ ∉ P)
      (htan : Tangent ((swift d F₀ G₀).differential d) P) :
      (swift d F₀ G₀).check d b ι (ν Polynomial.X) n r.x ∈ P ↔
      (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∈ P :=
    hq'.parallel.check hp hhP hf₀ (hp.mul_notMem hu hu) htan
      hq'.normal (scalar_rate d R) rfl h.char b ι _ hb' (by omega)
  have hzero := hq'.invariant
  have haux := mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq) le_rfl
    (fun hx => hsep (hD hx)) (fun hx => hsep' (hD hx)) hzero).mp hf
  have hr' := fun z hz => hquick z (hu hz)
  obtain ⟨htan,hsing⟩ := hH.rapidFresh spec hq' hmax hr (by omega) (h.sub hu (le_refl 3))
    hr' hcost hs h₁ h₂ hv₀ hs' (by omega) hD' hq hdeg.ordinary (by omega) hsep haux
  have hI : SleekSeven D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R :=
    ⟨hH.weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
      by rw [hs.second]; exact hW,hq'.parallel.tangent hp hD hsep' htan,
      (hcomp _ hp hD hsep hsep' htan).mp hsing⟩
  exact hI.quickClosed hι hb.deriv hb.char hr (by omega) hb.upper hv₀ (by decide)
    (by decide) hs.second
    (fun i => by rw [hs.first,mul_one];exact (Nat.mul_le_mul_left _ hs').trans hs.horizontal)
    hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))


end Pine71
end
end UnitSevenSurface

section UnitSevenPath
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 2700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Affine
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

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)


variable {σ : Scheme}
open Plane


def bend7 (χ : ℕ) (fast : Bool) : Scheme := ((if χ%2=1 then 10 else 20,7,true),fast)
def dial7 (fast : Bool) : ℕ := if fast then 7 else 5
theorem bend_stride (χ : ℕ) (fast : Bool) : stride (bend7 χ fast)=radius (dial7 fast) := by
  unfold stride bend7 dial7 radius
  split_ifs <;> simp_all <;> omega

theorem choice7 (χ : ℕ) (hW : Banner.width H=7)
    (hh : Full family J H b 7 I₀) (g : Concrete k₀ family J)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hc : H.degreeOf 3=2) (hn : pderiv 3 (pderiv 3 H)≠0)
    (hl : 8 ≤ b) (hu : b ≤ 17) :
    ∃ (q : Bool) (δ : Derivation ℤ Φ Φ), Path (bend7 χ q) φ δ g.d H b := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  by_cases hm : Plane.Multiplicity φ δ 2
  · exact ⟨false,δ,hd,by rw [bend_stride];exact hm,fun h => by contradiction,hl,hu⟩
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨z,hz,ht,hs⟩ : ∃ z,δ z=0 ∧ Transcendental (base φ 2) z ∧
      Plane.axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z} := by
    by_contra! h
    exact hm (Plane.double h)
  obtain ⟨D₀,hflow,hhz⟩ := Plane.has_flow hd hsep
  have hw : WeightCap Fin.val 7 H := Finset.sup_le_iff.mp hh.index.le
  obtain ⟨R,V,hq⟩ := hflow.rapid7 hφ hf hsep hc hn
    (hhz _ hz) ht hs hw hW hh.degree.le hl hu
  refine ⟨true,δ,hd,Plane.single φ δ,fun _ => ⟨R,V,hq.lower,?_,?_,hq.regular,hq.contact⟩,hl,hu⟩
  · simpa [bend7,horizontalFast,max_eq_right (by omega : 4≤3*b-7)] using hq.first
  exact hq.second

theorem rapid_rates7 {χ r₂ : ℕ} {m : Bool} {R V : MvPolynomial Coord E}
    (h : Full family J H b 7 I₀) (g : Concrete k₀ family J)
    (hx : Tile B₁ (horizontalFast χ r₂ m b) (verticalFast r₂ m))
    (ht : 90000000000000000 ≤ I₀.card) (hr : ShortEq k₀ H)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hq : Quick g.d H R V (horizontalFast χ r₂ m b) (verticalFast r₂ m)) (hl : 8 ≤ b) (hu : b ≤ 17) :
    B₁.Scene H I₀ J (fun _ => 1) (((fastWage (b*horizontalFast χ r₂ m b):ℕ):ℚ)^2/(6:ℚ)^2) (117790/(6:ℚ)) := by
  have hl₀ : 2 ≤ verticalFast r₂ m := by unfold verticalFast;split_ifs <;> omega
  have hs₀ : verticalFast r₂ m ≤ horizontalFast χ r₂ m b := by unfold verticalFast horizontalFast;split_ifs <;> omega
  have hu₀ : horizontalFast χ r₂ m b ≤ 3*b-5 := by unfold horizontalFast;split_ifs <;> omega
  have hm := h.model hx.toRoom
  have h₁ : ∀ z∈I₀,H∈thick (J z) 1 := fun z hz => by
    rw [thick_one,aeval_eq_eval];exact h.vanishes z hz
  have h₂ : 0<∑ _z∈I₀,(1:ℕ) := by simpa using card_pos.mpr h.nonempty
  have hj := g.jets_at h.inside
  have h₂' := hj.seven_surface g.properties g.rates ht h.prime hr h.vanishes he hx.speed hm.law
    hq hu he₂ hl₀ hs₀ hu₀
    (fastWage_bound _ ((Nat.mul_le_mul hu (show horizontalFast χ r₂ m b≤46 by omega)).trans (by decide)))
  have hw' := fastWage_pos (b*horizontalFast χ r₂ m b)
  refine ⟨h.prime,hx.toStandard,h₁,h₂,h₂',?_,by positivity,by positivity⟩
  have hquick := fun z hz => hq.samples (hj.aligned z hz) (h.vanishes z hz) (he z hz) (he₂ z hz)
  have hc' := (swift g.d R V).onCurve hquick hj.init hj.constant hj.unit hj.char hj.fresh
    hj.inside hj.inj hx.speed.pos (by rw [hx.speed.first];exact hq.first)
      (by rw [hx.speed.second];exact hq.second) hx.speed.horizontal hx.speed.vertical
  have hb := g.rates.bounds
  have hc : RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 1 ((g.rate.c:ℚ)/6) := by
    refine hc'.all g.rates (by omega) (by omega) ?_
    simpa only [Motion.flow,swift,eval_X] using hj.values
  have hn : g.rate.c≤117790 := by omega
  exact hc.mono (by gcongr; exact_mod_cast hn)
theorem regular7 (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₆ : u₁=7) (hp₂ : Path σ φ δ g.d H b)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (lengthX σ b u₁) (height σ u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((wage σ b u₁:ℚ)^2) (117790/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_,_,_,_,hv,hs',_⟩ := bounds hp
  have had : 0<height σ u₁ ∧ height σ u₁<lengthX σ b u₁ := by
    unfold height lengthX
    have := hp₂.low
    unfold verticalFast horizontalFast
    split_ifs <;> omega
  obtain ⟨B,hB⟩ := tile had.1 had.2
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1)
      (((wage σ b u₁:ℚ)^2)/(6:ℚ)^2) (117790/(6:ℚ)) := by
    unfold height lengthX at hB
    unfold wage lengthX
    split
    next ht' =>
      obtain ⟨R,V,hq⟩ := hp₂.rapid ht'
      subst u₁
      rw [if_pos ht',if_pos ht'] at hB
      have hc : 90000000000000000≤(clearSet H J I₀).card := by
        rcases ht.2 with h|h|h
        · have : ¬vertical 7 ≤ 7 := by decide
          contradiction
        · exact h.2
        omega
      exact rapid_rates7 (χ:=σ.1.1) hh g hB hc hr he (fun z hz => he₂ z (hs hz)) hq hp₂.low hp₂.high
    next ht' =>
      rw [if_neg ht',if_neg ht'] at hB
      exact tile_rates hh g hp hB ht hr he
  obtain ⟨v,hv⟩ := has_setting (A₀:=((wage σ b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩



end Pine71.Swell.Affine
end
end
end UnitSevenPath

section UnitGlenDisc
set_option autoImplicit false
section
set_option maxHeartbeats 3500000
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


def Lone (H : MvPolynomial Coord E) :=
  ∀ x∈H.support, Contact.ord x≤6 ∨ 7≤x 1

theorem lone_partial (hw : WeightCap Fin.val 7 H) (h : Lone H)
    (i : Coord) (hi : 2 ≤ i) : WeightCap Fin.val (6-i.val) (pd i H) := by
  intro x hx
  have he := mem_support_iff.mp hx
  rw [coeff_pderiv] at he
  have hm := mem_support_iff.mpr (left_ne_zero_of_mul he)
  have hc := hw _ hm
  have hh := h _ hm
  change Contact.ord x ≤ _
  change Contact.ord (x+Finsupp.single i 1) ≤ _ at hc
  have hu : Contact.ord (x+Finsupp.single i 1) = Contact.ord x + i.val := by
    rw [Contact.ord,map_add,Finsupp.weight_single,one_smul]
    rfl
  rw [hu] at hc hh
  simp only [Finsupp.add_apply,Finsupp.single_eq_of_ne (by omega : (1:Coord)≠i),add_zero] at hh
  rw [Contact.ord_eq] at hc hh ⊢
  omega

theorem one_width {n : ℕ} (hw : WeightCap Fin.val n H) : H.degreeOf 1 ≤ n := by
  refine degreeOf_le_iff.mpr fun x hx => ?_
  have h := hw _ hx
  change Contact.ord x ≤ _ at h
  rw [Contact.ord_eq] at h
  omega

theorem lone_rank (hw : WeightCap Fin.val 7 H) (h : Lone H)
    (hf : DoubleCut.topPair H=3) (hn : H ≠ 0) : 3≤H.degreeOf 2 := by
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun z => Finsupp.weight DoubleCut.tag z)
  have he' : Finsupp.weight DoubleCut.tag x=3 := he.symm.trans hf
  have ha := h x hx
  have hc := hw x hx
  change Contact.ord x ≤ _ at hc
  rw [DoubleCut.tag_eq] at he'
  rw [Contact.ord_eq] at hc ha
  have := le_degreeOf_of_mem_support 2 hx
  omega

theorem lone_disc [CharP E 2130706433] (hw : WeightCap Fin.val 7 H) (h : Lone H)
    (hf : DoubleCut.topPair H=3) (hx : 7≤H.degreeOf 1)
    (han : pd 3 (pd 3 H)≠0)
    (hΔ : Δ=(pd 3 H)^2-pd 3 (pd 3 H)*(H+H)) :
    3≤Δ.degreeOf 2 ∧ 7≤Δ.degreeOf 1 ∧ WeightCap Fin.val 7 Δ ∧ WeightCap Fin.val 4 (pd 2 Δ) := by
  have hn : H≠0 := by intro he;rw [he,map_zero,map_zero] at han;contradiction
  have hh : H+H≠0 := by rw [←two_mul];exact mul_ne_zero ClearRate.two hn
  have hg : WeightCap Fin.val 3 (pd 3 H) := lone_partial hw h 3 (by decide)
  have ha : WeightCap Fin.val 0 (pd 3 (pd 3 H)) := hg.pd 3
  have hm : WeightCap Fin.val 6 ((pd 3 H)^2) := by rw [sq];exact hg.mul hg
  have hd (i : Coord) : H.degreeOf i ≤ max (((pd 3 H)^2).degreeOf i) (Δ.degreeOf i) := by
    have hc := degreeOf_sub_le i ((pd 3 H)^2) Δ
    rw [hΔ,sub_sub_cancel,degreeOf_mul_eq han hh] at hc
    rw [←two_mul,degreeOf_mul_eq ClearRate.two hn] at hc
    rw [hΔ,←two_mul];omega
  refine ⟨?_,?_,?_,?_⟩
  · have := lone_rank hw h hf hn
    have := hd 2
    have hd' : (pd 3 H).degreeOf 2 ≤ 1 := by
      have hh := (val_bound _).trans (show (pd 3 H).weightedTotalDegree Fin.val≤3 from Finset.sup_le_iff.mpr hg)
      omega
    have hs : ((pd 3 H)^2).degreeOf 2≤2 := by
      rw [sq];exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add hd' hd')
    omega
  · have := hd 1
    have := one_width hm
    omega
  · rw [hΔ]
    exact (hm.mono (by decide : 6≤7)).sub (ha.mul (hw.add hw))
  rw [hΔ,map_sub,pderiv_mul,map_add]
  have hz : pd 2 (pd 3 (pd 3 H))=0 := pderiv_eq_zero_of_degreeOf_eq_zero (by
    have := (val_bound _).trans (show (pd 3 (pd 3 H)).weightedTotalDegree Fin.val ≤ 0 from Finset.sup_le_iff.mpr ha)
    omega)
  rw [hz,zero_mul,zero_add]
  have hh : WeightCap Fin.val 4 (pd 2 H) := lone_partial hw h 2 (by decide)
  exact (hm.pd 2).sub (ha.mul (hh.add hh))

end Pine71.Plane
end
end
end UnitGlenDisc
