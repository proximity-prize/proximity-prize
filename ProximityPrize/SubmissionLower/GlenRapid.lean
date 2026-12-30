import ProximityPrize.SubmissionLower.AffineQuick

set_option linter.all false
set_option Elab.async false

section UnitGlenRapid
set_option autoImplicit false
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

variable {U₂ V₂ J₂ : MvPolynomial Coord E}


theorem Flow.quotientsLone [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (hg : G.degreeOf 3 = 1) (hg' : φ G ≠ 0)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (ha : active A₀ 1) (ha' : φ A₀ ≠ 0)
    (hb : active B₁ 2) (hb' : B₁.weightedTotalDegree Fin.val ≤ 4)
    (hΔ : active Δ 2) (hw : Δ.weightedTotalDegree Fin.val ≤ 8) (hfour : 3≤Δ.degreeOf 2)
    (h₁ : (φ G)^2 = φ Δ) (h₂ : G = A₀*TT + B₁)
    (h₃ : Δ=B₁^2-A₀*C₁) :
    ∃ R P Q U V : MvPolynomial Coord E, R ∣ A₀ ∧ Δ=P*(R*Q) ∧
      2≤Q.degreeOf 2 ∧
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
  refine ⟨R,P,Q,U,V,hr,he.symm,?_,hu,hv⟩
  have hz' : R.degreeOf 2=0 := by
    obtain ⟨T,hT⟩ := hr
    have hh := low_two ha
    rw [hT] at hh h₀
    rw [degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at hh
    omega
  have h₄ : 3 ≤ (P*(R*Q)).degreeOf 2 := he.symm ▸ hfour
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn') hrq] at h₄
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hrq) (right_ne_zero_of_mul hrq),hz'] at htop h₄
  omega


theorem lone_speed (he : Δ=P*(R*Q)) (hn : Δ ≠ 0)
    (hu : U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
    (hv : Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁)
    (ha : WeightCap Fin.val 0 A₀) (hb : WeightCap Fin.val 3 B₁)
    (hc : WeightCap Fin.val 7 C₁)
    (hpr : WeightCap Fin.val 3 (P*R)) (hD : WeightCap Fin.val 7 Δ)
    (hp : WeightCap Fin.val 4 (pd 2 Δ)) (hg : 4≤Q.weightedTotalDegree Fin.val) :
    (swift d₀ (2*A₀*(P*R)) (numerator d₀ A₀ B₁ R P U₂ V₂)).Small Fin.val 4 := by
  have hw : ∀ i,WeightCap Fin.val (i.val+1) (after 3 i : MvPolynomial Coord E) := after_index 3
  have next (i : Coord) : WeightCap Fin.val (i.val+1) (after 2 i : MvPolynomial Coord E) := by
    by_cases h : i<2
    · simpa only [after,dite_eq_left h,dite_eq_left (show i<3 by omega)] using hw i
    simp only [after,dite_eq_right h]; exact WeightCap.zero
  have hS {n} {F : MvPolynomial Coord E} (h : WeightCap Fin.val n F) :
      WeightCap Fin.val (n+1) (pathD d₀ F) := dr_cap d₀ _ _ (WeightCap.one.mono (Nat.zero_le _)) next h
  have htwo : WeightCap Fin.val 0 (2 : MvPolynomial Coord E) := by
    simpa only [map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
  have he' : Δ=P*R*Q := by rw [he,mul_assoc]
  have hm : P*R*Q ≠ 0 := he' ▸ hn
  have hq := right_ne_zero_of_mul hm
  have hx : WeightCap Fin.val 3 TT := WeightCap.var 3
  have hr : WeightCap Fin.val 4 (headRise d₀ A₀ B₁) :=
    ((hS ha).mul hx).add ((hS hb).add (hx.mul (hb.pd 2)))
  refine swift_small d₀ ((htwo.mul ha).mul hpr) (weight_cancel hq ?_) (by decide) (by decide) hw
  rw [numerator_formula he hu hv]
  have hnum := (((hS hD).mul ((ha.mul hx).add hb)).sub
    (hp.mul (((hb.mul hx).mono (by decide : 3+3≤7)).add hc))).sub
      ((htwo.mul hD).mul hr)
  exact hnum.mono (by change 11 ≤ Q.weightedTotalDegree Fin.val + (3+4);omega)

theorem Flow.rapidLone [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (ha₀ : pd 3 (pd 3 H) ≠ 0)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (hw : WeightCap Fin.val 7 H) (h7 : Lone H) (h3 : DoubleCut.topPair H=3)
    (hx : 7≤H.degreeOf 1) (hb : H.totalDegree ≤ b) (hbl : 8 ≤ b) (hbh : b ≤ 17) :
    ∃ R V, Rapid7 d₀ H b R V := by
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
  obtain ⟨hdd,hone,hweight,hpd⟩ := lone_disc hw h7 h3 hx ha₀ he
  obtain ⟨R,P,Q,U,V,hr,hf₁,hdq,hu,hv⟩ := hf.quotientsLone hp hφ hH hd hg hH hz ht hs hA hAn hB
    (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc')
    hdd he' hh' rfl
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
  have hwq : 4 ≤ Q.weightedTotalDegree Fin.val := by have := val_bound Q;omega
  have hpr : WeightCap Fin.val 3 (P*R) := by
    have h₇ : Δ.weightedTotalDegree Fin.val ≤ 7 := Finset.sup_le_iff.mpr hweight
    rw [hΔ₀,weightedTotalDegree_mul _ _ _ hn₁ hn₂] at h₇
    exact Finset.sup_le_iff.mp (show (P*R).weightedTotalDegree Fin.val≤3 by omega)
  refine ⟨L,F,hL,?_,?_,rapid_nonzero hf₁ he,rapid_contact hp hH hf hV⟩
  · obtain ⟨ha₁,hb₁,hc₁⟩ := quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
    have h₀ : Δ.totalDegree ≤ 2*b-2 := by
      apply total_of_cap
      rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
      exact ((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;omega)).sub
        ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;omega))
    have hpr : (P*R).totalDegree ≤ 2*b-5 := by
      rw [hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at h₀
      have hh := degreeOf_le_totalDegree Q 1
      have hh' := one_width hpr
      rw [hΔ₀,degreeOf_mul_eq hn₁ hn₂] at hone
      omega
    exact fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total hpr)
      (by change 2*1≤b;omega) (by decide : 1+0=1)
      (by change 2*b-5+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
      (by rw [weighed_singleton]; exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
  have hg' : WeightCap Fin.val 3 G := lone_partial hw h7 3 (by decide)
  have ha₁ : WeightCap Fin.val 0 A := hg'.pd 3
  have hb₁ : WeightCap Fin.val 3 B := hg'.sub (ha₁.mul (WeightCap.var 3))
  exact lone_speed hf₁ hn hu hv ha₁ hb₁ hc hpr hweight hpd hwq

end Aster71.Plane
end
end
end UnitGlenRapid

section UnitGlenPath
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 2700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Affine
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


theorem choiceLone (χ : ℕ) (hW : Lone H) (h3 : DoubleCut.topPair H=3)
    (hx : 7≤H.degreeOf 1)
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
  obtain ⟨R,V,hq⟩ := hflow.rapidLone hφ hf hsep hc hn
    (hhz _ hz) ht hs hw hW h3 hx hh.degree.le hl hu
  refine ⟨true,δ,hd,Plane.single φ δ,fun _ => ⟨R,V,hq.lower,?_,?_,hq.regular,hq.contact⟩,hl,hu⟩
  · simpa [bend7,horizontalFast,max_eq_right (by omega : 4≤3*b-7)] using hq.first
  exact hq.second

end Aster71.Swell.Affine
end
end

noncomputable section
section
namespace Aster71.Tests
open Layers Raw Census
theorem priceSeventeen :
    568400000000000*firstCost 16 4 + discard 17 6 ≤ (income 17 6 : ℚ) := by
  have h : 568400000000000*180*(6*16*4^2)+fee 17 6 17 6 ≤
      720*income 17 6+568400000000000*180*(3*4^3) := by decide +kernel
  have hh := graph_cleared h
  push_cast at hh
  unfold firstCost
  norm_num at hh ⊢
  exact hh
end Aster71.Tests

namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Tests Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP E 2130706433] [Infinite E]
  {fam : Family} {y : K → Coord → E} {R H : Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

theorem PrimeCase.close_seventeen (hh : PrimeCase fam y R H)
    (table : Concrete k fam y) (seed : Seed fam y R)
    (hi : Raw.index H = 6) (hb : H.totalDegree = 17)
    (ht : Clipped.endWeight (toE H) ≤ 1)
    (hd : pderiv 2 (pderiv 3 (toE H)) = 0) : False := by
  let m := 16
  have hf := hh.full.graph_countC table (hh.toAtom.short seed)
    (show Raw.index H = 4+2 from hi) (show m≤17 by unfold m;omega)
    (by decide) (by decide) ht hd (by unfold m;omega) (by unfold m;omega)
    (show firstCost m 4 ≤ firstCost m 4 from le_rfl)
  have hm : m = 16 := rfl
  rw [hi,hb,hm] at hf
  apply hh.large.not_ge
  rw [hb,hi]
  exact (Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only [Nat.cast_ofNat] using priceSeventeen))

end Aster71.Contact
end
end
end UnitGlenPath
