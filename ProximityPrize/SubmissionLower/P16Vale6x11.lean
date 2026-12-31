import ProximityPrize.SubmissionLower.DegreeEarly
import ProximityPrize.SubmissionLower.LabelGuard
import ProximityPrize.SubmissionLower.P16AffineQuick
import ProximityPrize.SubmissionLower.P16Slateord9_17

section PackP16GlenRapid
set_option linter.all false
set_option Elab.async false

section UnitGlenRapid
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

end Pine71.Plane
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

end Pine71.Swell.Affine
end
end

noncomputable section
section
namespace Pine71.Tests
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
end Pine71.Tests

namespace Pine71.Contact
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

end Pine71.Contact
end
end
end UnitGlenPath
end PackP16GlenRapid

section PackP16DuoVoucher
set_option linter.all false
set_option Elab.async false

section UnitDuoVoucher
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Affine
open Finset FourthMotion
variable {σ : Scheme} {a b u w z p f l e c t q i j x v k : ℕ} {xs : List Node}

def scaleV (f : ℕ) := if f=2 then DoubleCut.rate 2 else Banner.scale
def shiftV (f q : ℕ) := if f=2 then 4 else q
def orderV (b u f q a w z p : ℕ) :=
  ∀ t, (FourthMotion.row ⟨a-b,w-u,z-2,p-f,2*z-4⟩ (scaleV f) (shiftV f q) t).card ≤
    (FourthMotion.row ⟨a,w,z,p,2*z⟩ (scaleV f) 0 t).card

def planV (b u f q a w z p : ℕ) :=
  if f=2 then Duo.plan a w z p (2*z) b u
  else FourthMotion.plan a w z p (2*z) b u f q

theorem planV_sound (ha : FourthMotion.zone a w z p (2*z)) (hb : FourthMotion.zone (a-b) (w-u) (z-2) (p-f) (2*z-4))
    (h : orderV b u f q a w z p) :
    (planV b u f q a w z p).Sound
      (FourthMotion.increment ⟨a,w,z,p,2*z⟩ ⟨a-b,w-u,z-2,p-f,2*z-4⟩ (scaleV f) (shiftV f q)) := by
  by_cases he : f=2
  · subst f
    exact Duo.sound ha hb h
  simp only [planV,scaleV,shiftV,if_neg he] at *
  apply FourthMotion.sound ha hb
  simpa only [orderV,scaleV,shiftV,if_neg he] using h

def checkV (b u f q a w z p v i x c : ℕ) (xs : List Node) :=
  match (planV b u f q a w z p).scaled w v q 0 i x xs with
  | none => false
  | some y => decide (y≤c)

structure Voucher (σ : Scheme) (b u f q a w z p l e c : ℕ) : Prop extends Basics σ b u a w l e where
  supply : orderV b u f q a w z p → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),FourthMotion.increment ⟨a,w,z,p,2*z⟩ ⟨a-b,w-u,z-2,p-f,2*z-4⟩ (scaleV f) (shiftV f q) t*r t)≤(l+1)*c ∧
      ∀ t≤w,Bands (fun j k => Mixed σ b u a w j e q t k) 0 (l+1) (r t)

theorem voucher (h : pageMix σ b u a w l e i x xs=true)
    (ok : FourthMotion.zone a w z p (2*z) ∧ FourthMotion.zone (a-b) (w-u) (z-2) (p-f) (2*z-4) ∧
      0<q ∧ q≤u ∧ stride σ=radius v)
    (hc : checkV b u f q a w z p v i x c xs=true) :
    Voucher σ b u f q a w z p l e c := by
  obtain ⟨ha,hb,hq,hu,hv⟩ := ok
  obtain ⟨hh,h'⟩ := page_basic h
  refine ⟨hh,fun hn => oneBand (g:=FourthMotion.increment ⟨a,w,z,p,2*z⟩ ⟨a-b,w-u,z-2,p-f,2*z-4⟩ (scaleV f) (shiftV f q)) (good:= fun t j k => Mixed σ b u a w j e q t k) (bdr v q i x xs) ?_ ?_⟩
  · unfold checkV at hc
    split at hc
    · contradiction
    rename_i y hy
    rw [range_eq_Ico]
    exact (RowPlan.scaled_sound (planV_sound ha hb hn) (Nat.zero_le _) hq hy).trans (of_decide_eq_true hc)
  intro t ht
  have h₀ := bdr_mix hh.positive hu ht h'
  rw [hv] at h₀
  exact h₀

def pageMixBands (σ : Scheme) (b u a w l e : ℕ) (bands : List LabelChain) :=
  decide (floorCash u≤fuel σ b u ∧ b*a<2130706433 ∧ a≤l ∧ l<18000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) &&
    bands.all (fun p => chainMix σ b u a w p.j e p.i p.x p.xs)

theorem voucherBands {bands : List LabelChain}
    (h : pageMixBands σ b u a w l e bands=true)
    (ok : FourthMotion.zone a w z p (2*z) ∧ FourthMotion.zone (a-b) (w-u) (z-2) (p-f) (2*z-4) ∧
      0<q ∧ q≤u ∧ stride σ=radius v)
    (hc : bandsCheck (planV b u f q a w z p) w v q l c bands=true) :
    Voucher σ b u f q a w z p l e c := by
  obtain ⟨ha,hb,hq,hu,hv⟩ := ok
  rw [pageMixBands,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨hf,hm,hl,hh,he,hw,ht⟩,hs⟩ := h
  refine ⟨⟨hf,hm,hl,hh,he,hw,ht⟩,fun hn =>
    bands_sound (good:= fun t j r => Mixed σ b u a w j e q t r)
      (planV_sound ha hb hn) hq ?_ hc⟩
  intro n hn' t htw
  have hx := bdr_mix he hu htw (hs n hn')
  rw [hv] at hx
  exact hx

end Pine71.Swell.Affine
end
end UnitDuoVoucher

section UnitDuoSelect
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 3400000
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

theorem regularSimple (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hσ : σ.2=false)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (lengthX σ b u₁) (height σ u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((wage σ b u₁:ℚ)^2) (117790/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_,_,_,_,hv,hs',_⟩ := bounds hp
  have had : 0<height σ u₁ ∧ height σ u₁<lengthX σ b u₁ := by
    simpa [height,lengthX,hσ] using And.intro hv hs'
  obtain ⟨B,hB⟩ := tile had.1 had.2
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1)
      (((wage σ b u₁:ℚ)^2)/(6:ℚ)^2) (117790/(6:ℚ)) := by
    simp only [lengthX,height,hσ,Bool.false_eq_true,ite_false] at hB
    simpa only [wage,hσ,Bool.false_eq_true,ite_false] using tile_rates hh g hp hB ht hr he
  obtain ⟨v,hv⟩ := has_setting (A₀:=((wage σ b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩




def Highway (σ : Scheme) (φ : MvPolynomial Coord E →ₐ[E] Φ) (δ : Derivation ℤ Φ Φ)
    (d₀ : Derivation ℤ E E) (H : MvPolynomial Coord E) (J : K → Coord → E) (I₀ : Finset K)
    (b u : ℕ) :=
  (σ.2=false ∧ stride σ=1 ∧ Follows φ H d₀ δ) ∨
    (Path σ φ δ d₀ H b ∧ (u=6 ∨ u=7) ∧ ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)

theorem alongside (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hs : Highway σ φ δ g.d H J I₀ b u₁)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    Follows φ H g.d δ ∧ Plane.Multiplicity φ δ (stride σ) ∧
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (lengthX σ b u₁) (height σ u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((wage σ b u₁:ℚ)^2) (117790/6) := by
  rcases hs with ⟨hσ,hs,hh⟩|⟨path,hu,he⟩
  · exact ⟨hh,by rw [hs];exact Plane.single φ δ,regularSimple h g hn hx hp hr hσ hφ hf⟩
  refine ⟨path.follows,path.mult,?_⟩
  rcases hu with hu|hu
  · exact regular h g hn hx hp hr hu path he hφ hf
  exact regular7 h g hn hx hp hr hu path he hφ hf

theorem duoWiden {z₀ p₀ r₂ : ℕ} :
    FourthMotion.roof φ l ⟨a,w,z₀,p₀,2*z₀⟩ (scaleV r₂) t ≤ DoubleCut.roofC φ l a w z₀ p₀ r₂ t := by
  refine Banner.palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine DoubleCut.tail_memC.mpr fun x hx => ?_
  obtain ⟨ha,hw,hz,hp,_,ht⟩ := FourthMotion.mem_strip.mp (FourthMotion.mem_box.mp hF x hx)
  refine DoubleCut.strip_memC.mpr ⟨ha,hw,(Clipped.tag_eq x).symm.le.trans hz,
    (DoubleCut.tag_eq x).symm.le.trans hp,?_⟩
  have he : scaleV r₂=DoubleCut.rate r₂ := by
    funext j
    by_cases h : r₂=2 <;> simp [scaleV,DoubleCut.rate,h]
  rw [he] at ht
  exact ht

theorem duoGuard {z₀ p₀ r₂ : ℕ} [CharP Φ 2130706433]
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hsep : φ (pderiv 3 H)≠0) (hd : Follows φ H d₀ δ)
    (hb : H.totalDegree<2130706433) (hsmall : H.totalDegree*a<2130706433)
    (hv : Plane.Multiplicity φ δ (stride σ)) (hu : Banner.width H*n<6*stride σ*(k+1))
    (h₀ : h≠0) (hroof : h∈FourthMotion.roof φ l ⟨a,w,z₀,p₀,2*z₀⟩ (scaleV r₂) (n+1))
    (hW : r₂=2 → DoubleCut.spanIndex 2 H=4 ∧ Banner.width H=6) :
    Guarded E δ h k := by
  by_cases he : r₂=2
  · subst r₂
    rw [(hW rfl).2] at hu
    exact Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu h₀ (duoWiden hroof) (Or.inl rfl) (hW rfl).1
  rw [scaleV,if_neg he] at hroof
  exact Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ (FourthMotion.ordinary hroof)

theorem selectDuo {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Highway σ φ δ g.d H J I₀ b u₁)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) {bandSpace : Submodule E (Polynomial Φ)}
    {bandA bandB : Submodule E Φ} {bandIndex : ℕ}
    (bandEsc : Banner.Escape bandSpace bandA bandB bandIndex bandIndex)
    (bandLe : bandIndex ≤ l) (bandTop : bandA ≤ Banner.tailView φ a w (w+1))
    (bandLow : bandB ≤ FourthMotion.view φ ⟨a,w,z₀,p₀,2*z₀⟩ (scaleV r₂) (n+1))
    (hW : r₂=2 → DoubleCut.spanIndex 2 H=4 ∧ Banner.width H=6)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*stride σ*(k+1))
    (hslant : ∀ h ∈ bandSpace, ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel σ b u₁:ℚ)+18) < shared l k μ τ (cost σ b u₁ a w)
      (cost σ b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨hd,hv,B,v,hB,hSet⟩ := alongside hh g hn hx hp hr hpath hφ hf
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  obtain ⟨h,hInBand,h₀,hroof,hguard⟩ :=
    bandEsc.chooseGuarded bandLe bandTop bandLow hsep hd
      ⟨_,ne_of_eq_of_ne g.properties.deriv.var one_ne_zero⟩ (fun _ h₀ hroof =>
        duoGuard hφ hf hsep hd hb hsmall hv hu h₀ hroof hW)
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    (hslant h hInBand)
  rw [price_rule hB,price_rule hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectDuoF {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Highway σ φ δ g.d H J I₀ b u₁)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) {bandSpace : Submodule E (Polynomial Φ)}
    {bandA bandB : Submodule E Φ} {bandIndex : ℕ}
    (bandEsc : Banner.Escape bandSpace bandA bandB bandIndex bandIndex)
    (bandLe : bandIndex ≤ l) (bandTop : bandA ≤ Banner.tailView φ a w (w+1))
    (bandLow : bandB ≤ FourthMotion.view φ ⟨a,w,z₀,p₀,2*z₀⟩ (scaleV r₂) (n+1))
    (hW : r₂=2 → DoubleCut.spanIndex 2 H=4 ∧ Banner.width H=6)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*stride σ*(k+1))
    (hslant : ∀ h ∈ bandSpace, ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel σ b u₁:ℚ)+18) < sharpened l k μ τ (cost σ b u₁ a w)
      (cost σ b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨hd,hv,B,v,hB,hSet⟩ := alongside hh g hn hx hp hr hpath hφ hf
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  obtain ⟨h,hInBand,h₀,hroof,hguard⟩ :=
    bandEsc.chooseGuarded bandLe bandTop bandLow hsep hd
      ⟨_,ne_of_eq_of_ne g.properties.deriv.var one_ne_zero⟩ (fun _ h₀ hroof =>
        duoGuard hφ hf hsep hd hb hsmall hv hu h₀ hroof hW)
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    (hslant h hInBand)
  rw [price_rule hB,price_rule hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectDuo {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Highway σ φ δ g.d H J I₀ b u₁)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) {bandSpace : Submodule E (Polynomial Φ)}
    {bandA bandB : Submodule E Φ} {bandIndex bandPrice : ℕ}
    (bandEsc : Banner.Escape bandSpace bandA bandB bandIndex bandIndex)
    (bandLe : bandIndex ≤ bandPrice) (bandTop : bandA ≤ Banner.tailView φ a w (w+1))
    (bandLow : bandB ≤ FourthMotion.view φ ⟨a,w,z₀,p₀,2*z₀⟩ (scaleV r₂) (n+1)) (bandMax : bandPrice ≤ l)
    (hW : r₂=2 → DoubleCut.spanIndex 2 H=4 ∧ Banner.width H=6)
    (page : Basics σ b u₁ a w l e)
    (hs : Mixed σ b u₁ a w bandPrice e (Banner.width H) n r)
    (hd : d≤1031) (he : e≤m)
    (ht : ∀ h ∈ bandSpace, ∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp (bandMax.trans_lt page.bound) hμ hk).not_gt
      (selectDuo hh g hn page.floor hp hr hpath hφ hf ρ bandEsc bandLe bandTop bandLow hW page.small (bandMax.trans_lt page.bound)
        hμ hk hτ hu ?_)
    intro h hInBand z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht h hInBand z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp (bandMax.trans_lt page.bound) hμ hk₀ hk).not_gt
      (selectDuoF hh g hn page.floor hp hr hpath hφ hf ρ bandEsc bandLe bandTop bandLow hW page.small (bandMax.trans_lt page.bound)
        hμ hk₀ hk hτ hu ?_)
    intro h hInBand z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht h hInBand z hz i j h₅ h₆



end Pine71.Swell.Affine
end
end
end UnitDuoSelect

section UnitAspen6x2r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x2r2p2q6m0a0e0 : pageMixBands ((32,0,false),false) 2 6 345000 130583 2071005 3762 [⟨1035502,3431,21795553,[⟨4456,22113481⟩,⟨5824,22708953⟩,⟨7192,23409797⟩,⟨9016,24443819⟩,⟨12207,27120045⟩,⟨16463,27681524⟩,⟨17568,28133733⟩,⟨19043,28863331⟩,⟨20517,29707714⟩,⟨22483,30973785⟩,⟨23957,32006158⟩,⟨25923,33470651⟩,⟨27888,35014780⟩,⟨30510,37173157⟩,⟨33950,40134143⟩,⟨35915,41876466⟩,⟨38537,44246878⟩,⟨43124,48492043⟩,⟨45745,50961693⟩,⟨49240,54293714⟩,⟨52004,56954843⟩,⟨55690,60532979⟩,⟨59375,64137885⟩,⟨64290,68980920⟩,⟨70433,75078208⟩,⟨78624,83265896⟩,⟨81081,85732073⟩,⟨84358,89031675⟩,⟨104425,109710463⟩,⟨131183,137289336⟩]⟩,⟨2071005,3431,30740778,[⟨4456,30764208⟩,⟨5824,31116762⟩,⟨7192,31650879⟩,⟨9016,32514916⟩,⟨12207,34262871⟩,⟨16463,36876784⟩,⟨17568,37594589⟩,⟨19043,38574236⟩,⟨20517,38574236⟩,⟨22483,38886710⟩,⟨23957,39420176⟩,⟨25923,40308565⟩,⟨27888,41359155⟩,⟨30510,42959509⟩,⟨33950,45321260⟩,⟨35915,46773719⟩,⟨38537,48804228⟩,⟨43124,52555898⟩,⟨45745,54788770⟩,⟨49240,57844931⟩,⟨52004,60314579⟩,⟨55690,63667387⟩,⟨59375,67075391⟩,⟨64290,71691395⟩,⟨70433,77550006⟩,⟨78624,85478068⟩,⟨81081,87876695⟩,⟨84358,91196931⟩,⟨104425,111843061⟩,⟨131183,139394866⟩]⟩]=true := by decide +kernel
theorem leaf6x2r2p2q6m0a0e0 : Voucher ((32,0,false),false) 2 6 2 6 345000 130583 32645 56278 2071005 3762 124322261860305089180204 := by
  apply voucherBands (v:=6) road6x2r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x2r2p2q6m0

section UnitAspen6x3r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x3r2p2q6m0a0e0 : pageMixBands ((32,0,false),false) 3 6 345000 128830 2955872 5150 [⟨985290,2808,14735717,[⟨3648,15080326⟩,⟨4768,15642586⟩,⟨7383,17185853⟩,⟨9997,18922839⟩,⟨13484,19734699⟩,⟨14595,20428413⟩,⟨16078,21453124⟩,⟨17560,22563467⟩,⟨19537,24144664⟩,⟨21019,25387097⟩,⟨22996,27102508⟩,⟨24972,28868716⟩,⟨27608,31285869⟩,⟨31066,34534804⟩,⟨35678,38964082⟩,⟨40290,43468383⟩,⟨42925,46066162⟩,⟨46440,49552615⟩,⟨52925,56033075⟩,⟨56630,59756689⟩,⟨61572,64741599⟩,⟨70219,73501117⟩,⟨75160,78522513⟩,⟨81750,85233457⟩,⟨86691,90273463⟩,⟨93279,97002410⟩,⟨99867,103739717⟩,⟨108652,112734189⟩,⟨114417,118641903⟩,⟨128830,133484503⟩]⟩,⟨1970581,2808,20563891,[⟨3648,20742125⟩,⟨4768,21160258⟩,⟨7383,22479856⟩,⟨9997,24031616⟩,⟨13484,26316115⟩,⟨14595,26316115⟩,⟨16078,26399054⟩,⟨17560,27081831⟩,⟨19537,28195057⟩,⟨21019,29145347⟩,⟨22996,30530670⟩,⟨24972,32020111⟩,⟨27608,34130819⟩,⟨31066,37057932⟩,⟨35678,41156563⟩,⟨40290,45406963⟩,⟨42925,47884487⟩,⟨46440,51232019⟩,⟨52925,57505089⟩,⟨56630,61131731⟩,⟨61572,66005604⟩,⟨70219,74608690⟩,⟨75160,79556955⟩,⟨81750,86184190⟩,⟨86691,91169821⟩,⟨93279,97835266⟩,⟨99867,104517479⟩,⟨108652,113448914⟩,⟨114417,119320537⟩,⟨128830,134152429⟩]⟩,⟨2955872,2808,25201870,[⟨3648,25219660⟩,⟨4768,25507306⟩,⟨7383,26651611⟩,⟨9997,28082920⟩,⟨13484,30223966⟩,⟨14595,31391369⟩,⟨16078,31391369⟩,⟨17560,31634444⟩,⟨19537,32275950⟩,⟨21019,32931348⟩,⟨22996,33983166⟩,⟨24972,35192789⟩,⟨27608,36993573⟩,⟨31066,39595226⟩,⟨35678,43359652⟩,⟨40290,47353651⟩,⟨42925,49709830⟩,⟨46440,52917267⟩,⟨52925,58981389⟩,⟨56630,62510414⟩,⟨61572,67272580⟩,⟨70219,75718416⟩,⟨75160,80593218⟩,⟨81750,87136404⟩,⟨86691,92067460⟩,⟨93279,98669190⟩,⟨99867,105296146⟩,⟨108652,114164374⟩,⟨114417,119999818⟩,⟨128830,134827618⟩]⟩]=true := by decide +kernel
theorem leaf6x3r2p2q6m0a0e0 : Voucher ((32,0,false),false) 3 6 2 6 345000 128830 31879 55928 2955872 5150 116027370886138981964560 := by
  apply voucherBands (v:=6) road6x3r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x3r2p2q6m0a1e0 : pageMixBands ((32,0,false),false) 3 6 345000 128830 2955872 4594 [⟨1477935,2808,17867357,[⟨3648,18127174⟩,⟨4768,18614142⟩,⟨7383,20034663⟩,⟨9997,22235900⟩,⟨13484,22689517⟩,⟨14595,23152760⟩,⟨16078,23920055⟩,⟨17560,24817209⟩,⟨19537,26165174⟩,⟨21019,27262047⟩,⟨22996,28813015⟩,⟨24972,30441349⟩,⟨27608,32705835⟩,⟨31066,35794415⟩,⟨33042,37604580⟩,⟨35678,40058890⟩,⟨40290,44436595⟩,⟨42925,46974397⟩,⟨46440,50391551⟩,⟨50145,54024989⟩,⟨55087,58910768⟩,⟨60028,63830187⟩,⟨66617,70430897⟩,⟨71558,75404022⟩,⟨78146,82058735⟩,⟨84734,88734886⟩,⟨93520,97663952⟩,⟨100725,105003139⟩,⟨103608,107943313⟩,⟨128830,133938855⟩]⟩,⟨2955872,2808,25201870,[⟨3648,25219660⟩,⟨4768,25507306⟩,⟨7383,26651611⟩,⟨9997,28082920⟩,⟨13484,30223966⟩,⟨14595,31391369⟩,⟨16078,31391369⟩,⟨17560,31634444⟩,⟨19537,32275950⟩,⟨21019,32931348⟩,⟨22996,33983166⟩,⟨24972,35192789⟩,⟨27608,36993573⟩,⟨31066,39595226⟩,⟨33042,41173725⟩,⟨35678,43359652⟩,⟨40290,47353651⟩,⟨42925,49709830⟩,⟨46440,52917267⟩,⟨50145,56361921⟩,⟨55087,61035907⟩,⟨60028,65778829⟩,⟨66617,72185313⟩,⟨71558,77036467⟩,⟨78146,83552732⟩,⟨84734,90112113⟩,⟨93520,98911204⟩,⟨100725,106160816⟩,⟨103608,109080764⟩,⟨128830,135074247⟩]⟩]=true := by decide +kernel
theorem leaf6x3r2p2q6m0a1e0 : Voucher ((32,0,false),false) 3 6 2 6 345000 128830 31479 55928 2955872 4594 117573770244060888882990 := by
  apply voucherBands (v:=6) road6x3r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x3r2p2q6m0

section UnitAspen6x3r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x3r2p3q6m0a0e0 : pageMixBands ((32,0,false),false) 3 6 345000 135909 2975309 4809 [⟨1487654,2850,18140514,[⟨3702,18403835⟩,⟨4839,18898005⟩,⟨7491,20338277⟩,⟨10143,22577464⟩,⟨13681,23033304⟩,⟨14854,23523658⟩,⟨16420,24340623⟩,⟨17986,25298477⟩,⟨20074,26737312⟩,⟨21639,27907398⟩,⟨23727,29560882⟩,⟨25814,31295364⟩,⟨28598,33705082⟩,⟨32251,36988923⟩,⟨34338,38911560⟩,⟨37122,41516771⟩,⟨41993,46160180⟩,⟨44777,48851361⟩,⟨48489,52471803⟩,⟨52402,56320163⟩,⟨57621,61492447⟩,⟨62840,66699513⟩,⟨69799,73683163⟩,⟨75017,78942978⟩,⟨81976,85981571⟩,⟨88935,93041520⟩,⟨98214,102480479⟩,⟨105824,110238409⟩,⟨108869,113346051⟩,⟨135509,140807294⟩,⟨135909,141219665⟩]⟩,⟨2975309,2850,25587489,[⟨3702,25605131⟩,⟨4839,25896801⟩,⟨7491,27056775⟩,⟨10143,28508474⟩,⟨13681,30680360⟩,⟨14854,31867668⟩,⟨16420,31871163⟩,⟨17986,32157869⟩,⟨20074,32866050⟩,⟨21639,33581987⟩,⟨23727,34724129⟩,⟨25814,36031466⟩,⟨28598,37970069⟩,⟨32251,40761244⟩,⟨34338,42450306⟩,⟨37122,44785538⟩,⟨41993,49044084⟩,⟨44777,51553489⟩,⟨48489,54964504⟩,⟨52402,58624650⟩,⟨57621,63586166⟩,⟨62840,68617853⟩,⟨69799,75408838⟩,⟨75017,80547837⟩,⟨81976,87449416⟩,⟨88935,94393935⟩,⟨98214,103704573⟩,⟨105824,111374143⟩,⟨108869,114467253⟩,⟨135509,141923474⟩,⟨135909,142335760⟩]⟩]=true := by decide +kernel
theorem leaf6x3r2p3q6m0a0e0 : Voucher ((32,0,false),false) 3 6 3 6 345000 135909 33142 58437 2975309 4809 139437354661464309582946 := by
  apply voucherBands (v:=6) road6x3r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x3r2p3q6m0

section UnitAspen6x4r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x4r2p2q6m0a0e0 : pageMixBands ((32,0,false),false) 4 6 345000 127084 3042900 4916 [⟨1521449,2841,18068624,[⟨3690,18331372⟩,⟨4823,18824038⟩,⟨7467,20260267⟩,⟨10110,22485062⟩,⟨13636,22944180⟩,⟨14729,23398548⟩,⟨16187,24147969⟩,⟨17645,25023752⟩,⟨19589,26338865⟩,⟨21047,27409978⟩,⟨22991,28924601⟩,⟨24935,30516622⟩,⟨27527,32731050⟩,⟨30929,35755305⟩,⟨35465,39933288⟩,⟨40001,44225331⟩,⟨42593,46714990⟩,⟨46049,50066751⟩,⟨52427,56325979⟩,⟨56072,59935601⟩,⟨60932,64776169⟩,⟨69437,73304671⟩,⟨74297,78202869⟩,⟨80778,84755923⟩,⟨85638,89682785⟩,⟨92118,96265720⟩,⟨98598,102861555⟩,⟨107238,111672018⟩,⟨110073,114566288⟩,⟨127084,132088692⟩]⟩,⟨3042900,2841,25486938,[⟨3690,25505211⟩,⟨4823,25796286⟩,⟨7467,26953181⟩,⟨10110,28400128⟩,⟨13636,30564782⟩,⟨14729,31748672⟩,⟨16187,31748672⟩,⟨17645,31963979⟩,⟨19589,32573761⟩,⟨21047,33202273⟩,⟨22991,34215226⟩,⟨24935,35384972⟩,⟨27527,37130667⟩,⟨30929,39660973⟩,⟨35465,43330272⟩,⟨40001,47230900⟩,⟨42593,49534933⟩,⟨46049,52672198⟩,⟨52427,58610829⟩,⟨56072,62070393⟩,⟨60932,66739127⟩,⟨69437,75025360⟩,⟨74297,79810239⟩,⟨80778,86233558⟩,⟨85638,91076108⟩,⟨92118,97560552⟩,⟨98598,104070917⟩,⟨107238,112783569⟩,⟨110073,115649106⟩,⟨127084,133172708⟩]⟩]=true := by decide +kernel
theorem leaf6x4r2p2q6m0a0e0 : Voucher ((32,0,false),false) 4 6 2 6 345000 127084 31044 56085 3042900 4916 117738393587608621878969 := by
  apply voucherBands (v:=6) road6x4r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x4r2p2q6m0a1e0 : pageMixBands ((32,0,false),false) 4 6 345000 127684 3042900 4385 [⟨1014299,2841,14916389,[⟨3690,15264413⟩,⟨4823,15832887⟩,⟨5956,16470575⟩,⟨7467,17392647⟩,⟨10110,19148282⟩,⟨13636,19968817⟩,⟨14729,20649434⟩,⟨16187,21652539⟩,⟨17645,22739495⟩,⟨19589,24286494⟩,⟨21047,25502921⟩,⟨22991,27182108⟩,⟨24935,28912570⟩,⟨27527,31280637⟩,⟨30929,34466824⟩,⟨32873,36317606⟩,⟨35465,38811684⟩,⟨40001,43232265⟩,⟨42593,45782936⟩,⟨46049,49205245⟩,⟨49694,52836029⟩,⟨54554,57703619⟩,⟨59414,62594694⟩,⟨65894,69143643⟩,⟨70754,74071253⟩,⟨77234,80657693⟩,⟨83714,87258781⟩,⟨92354,96077676⟩,⟨97315,101148544⟩,⟨127084,131819549⟩,⟨127684,132438124⟩]⟩,⟨2028600,2841,20817830,[⟨3690,20997472⟩,⟨4823,21419939⟩,⟨5956,21950142⟩,⟨7467,22753285⟩,⟨10110,24321495⟩,⟨13636,26630568⟩,⟨14729,26630568⟩,⟨16187,26688180⟩,⟨17645,27348883⟩,⟨19589,28427607⟩,⟨21047,29350495⟩,⟨22991,30697203⟩,⟨24935,32147947⟩,⟨27527,34205600⟩,⟨30929,37064667⟩,⟨32873,38759431⟩,⟨35465,41072515⟩,⟨40001,45233603⟩,⟨42593,47661137⟩,⟨46049,50941092⟩,⟨49694,54443429⟩,⟨54554,59166720⟩,⟨59414,63937308⟩,⟨65894,70353466⟩,⟨70754,75197552⟩,⟨77234,81689075⟩,⟨83714,88210016⟩,⟨92354,96939622⟩,⟨97315,101966416⟩,⟨127084,132625957⟩,⟨127684,133244455⟩]⟩,⟨3042900,2841,25514671,[⟨3690,25531908⟩,⟨4823,25822154⟩,⟨5956,26263350⟩,⟨7467,26977980⟩,⟨10110,28424243⟩,⟨13636,30588123⟩,⟨14729,31784537⟩,⟨16187,31784537⟩,⟨17645,31993806⟩,⟨19589,32600562⟩,⟨21047,33227174⟩,⟨22991,34237970⟩,⟨24935,35405901⟩,⟨27527,37149579⟩,⟨30929,39677759⟩,⟨32873,41214750⟩,⟨35465,43344868⟩,⟨40001,47243812⟩,⟨42593,49547047⟩,⟨46049,52683388⟩,⟨49694,56056231⟩,⟨54554,60634154⟩,⟨59414,65283457⟩,⟨65894,71566042⟩,⟨70754,76326168⟩,⟨77234,82722328⟩,⟨83714,89162789⟩,⟨92354,97802780⟩,⟨97315,102785354⟩,⟨127084,133443020⟩,⟨127684,134061388⟩]⟩]=true := by decide +kernel
theorem leaf6x4r2p2q6m0a1e0 : Voucher ((32,0,false),false) 4 6 2 6 345000 127684 31644 56085 3042900 4385 117410949169267089370949 := by
  apply voucherBands (v:=6) road6x4r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x4r2p2q6m0

section UnitAspen6x4r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x4r2p3q6m0a0e0 : pageMixBands ((32,0,false),false) 4 6 345000 134674 3086414 5101 [⟨1543207,2900,18442587,[⟨3767,18710967⟩,⟨4923,19213682⟩,⟨7622,20679829⟩,⟨10320,22950262⟩,⟨13918,23418952⟩,⟨15081,23904681⟩,⟨16633,24710389⟩,⟨18184,25653000⟩,⟨20254,27069945⟩,⟨21805,28222179⟩,⟨23875,29851712⟩,⟨25944,31562020⟩,⟨28704,33939617⟩,⟨32325,37181478⟩,⟨34394,39080779⟩,⟨37153,41654396⟩,⟨41981,46244374⟩,⟨44740,48905206⟩,⟨48419,52486091⟩,⟨55208,59168684⟩,⟨59087,63019736⟩,⟨64261,68184425⟩,⟨73314,77278961⟩,⟨78487,82500537⟩,⟨85385,89484442⟩,⟨90557,94733668⟩,⟨97455,101748423⟩,⟨106652,111120661⟩,⟨113550,118161795⟩,⟨134674,139917797⟩]⟩,⟨3086414,2900,26014241,[⟨3767,26033020⟩,⟨4923,26330089⟩,⟨7622,27511114⟩,⟨10320,28988233⟩,⟨13918,31197128⟩,⟨15081,32400248⟩,⟨16633,32400248⟩,⟨18184,32667354⟩,⟨20254,33350143⟩,⟨21805,34044628⟩,⟨23875,35157140⟩,⟨25944,36434382⟩,⟨28704,38333084⟩,⟨32325,41072806⟩,⟨34394,42733508⟩,⟨37153,45031034⟩,⟨41981,49226629⟩,⟨44740,51700915⟩,⟨48419,55066617⟩,⟨55208,61428400⟩,⟨59087,65129646⟩,⟨64261,70122973⟩,⟨73314,78976397⟩,⟨78487,84085378⟩,⟨85385,90940523⟩,⟨90557,96106161⟩,⟨97455,103023322⟩,⟨106652,112285180⟩,⟨113550,119255315⟩,⟨134674,141004677⟩]⟩]=true := by decide +kernel
theorem leaf6x4r2p3q6m0a0e0 : Voucher ((32,0,false),false) 4 6 3 6 345000 134674 33534 57775 3086414 5101 141612822091552072595769 := by
  apply voucherBands (v:=6) road6x4r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x4r2p3q6m0a1e0 : pageMix ((32,0,false),false) 4 6 345000 134674 2469131 4550 2900 23241484 [⟨3767,23359326⟩,⟨4923,23736413⟩,⟨7622,25023019⟩,⟨10320,26570596⟩,⟨13918,28942716⟩,⟨15081,28993024⟩,⟨16633,29312863⟩,⟨18184,29853346⟩,⟨20254,30830526⟩,⟨21805,31708689⟩,⟨23875,33028768⟩,⟨25944,34479943⟩,⟨28704,36571036⟩,⟨32325,39512513⟩,⟨34394,41269080⟩,⟨37153,43677522⟩,⟨41981,48031522⟩,⟨44740,50580714⟩,⟨48419,54032800⟩,⟨52298,57724948⟩,⟨57471,62713754⟩,⟨62644,67759846⟩,⟨69542,74555492⟩,⟨74714,79689244⟩,⟨81612,86575576⟩,⟨88509,93496189⟩,⟨97707,102767604⟩,⟨100724,105817133⟩,⟨102988,108119777⟩,⟨134674,140778781⟩]=true := by decide +kernel
theorem leaf6x4r2p3q6m0a1e0 : Voucher ((32,0,false),false) 4 6 3 6 345000 134674 33534 57775 2469131 4550 142799156207493211916204 := by
  apply voucher (v:=6) road6x4r2p3q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x4r2p3q6m0

section UnitAspen6x5r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x5r2p2q6m0a0e0 : pageMixBands ((32,0,false),false) 5 6 345000 127995 2999386 4951 [⟨1499693,2977,18936187,[⟨3867,19211515⟩,⟨5054,19727530⟩,⟨7825,21232451⟩,⟨10595,23563835⟩,⟨14290,24044831⟩,⟨15385,24497722⟩,⟨16847,25241277⟩,⟨18308,26107932⟩,⟨20257,27409801⟩,⟨21718,28470215⟩,⟨23666,29970980⟩,⟨25614,31550037⟩,⟨28213,33750323⟩,⟨31622,36757204⟩,⟨36169,40918379⟩,⟨40715,45197322⟩,⟨43313,47681474⟩,⟨46777,51027514⟩,⟨53170,57280391⟩,⟨56823,60887691⟩,⟨61694,65727180⟩,⟨70218,74257211⟩,⟨75089,79158075⟩,⟨81584,85715468⟩,⟨86454,90645986⟩,⟨92949,97236485⟩,⟨99444,103840840⟩,⟨108104,112663876⟩,⟨110945,115561954⟩,⟨127995,133124824⟩]⟩,⟨2999386,2977,26713227,[⟨3867,26732180⟩,⟨5054,27036899⟩,⟨7825,28248871⟩,⟨10595,29764926⟩,⟨14290,32032825⟩,⟨15385,32744721⟩,⟨16847,33719323⟩,⟨18308,33719323⟩,⟨20257,34035758⟩,⟨21718,34639361⟩,⟨23666,35619868⟩,⟨25614,36758944⟩,⟨28213,38468334⟩,⟨31622,40955728⟩,⟨36169,44579015⟩,⟨40715,48442305⟩,⟨43313,50728751⟩,⟨46777,53845886⟩,⟨53170,59755733⟩,⟨56823,63202134⟩,⟨61694,67857075⟩,⟨70218,76126402⟩,⟨75089,80905112⟩,⟨81584,87322507⟩,⟨86454,92161958⟩,⟨92949,98645954⟩,⟨99444,105157807⟩,⟨108104,113874891⟩,⟨110945,116741832⟩,⟨127995,134309283⟩]⟩]=true := by decide +kernel
theorem leaf6x5r2p2q6m0a0e0 : Voucher ((32,0,false),false) 5 6 2 6 345000 127995 31871 56901 2999386 4951 124956548784956910310006 := by
  apply voucherBands (v:=6) road6x5r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x5r2p2q6m0a1e0 : pageMixBands ((32,0,false),false) 5 6 345000 128995 2999386 4416 [⟨1499693,2977,18969942,[⟨3867,19244303⟩,⟨5054,19759485⟩,⟨6241,20366446⟩,⟨7825,21263135⟩,⟨10595,23611080⟩,⟨14290,24079634⟩,⟨15385,24529990⟩,⟨16847,25270678⟩,⟨18308,26134930⟩,⟨20257,27434141⟩,⟨21718,28492880⟩,⟨23666,29991739⟩,⟨25614,31569185⟩,⟨28213,33767674⟩,⟨31622,36772654⟩,⟨33570,38536785⟩,⟨36169,40931860⟩,⟨40715,45209279⟩,⟨43313,47692707⟩,⟨46777,51037906⟩,⟨50430,54599510⟩,⟨55301,59390944⟩,⟨60172,64219900⟩,⟨66667,70702915⟩,⟨71537,75589439⟩,⟨78032,82132681⟩,⟨84527,88699521⟩,⟨93187,97483461⟩,⟨98159,102538169⟩,⟨127995,133271867⟩,⟨128995,134302755⟩]⟩,⟨2999386,2977,26763357,[⟨3867,26780437⟩,⟨5054,27083656⟩,⟨6241,27545225⟩,⟨7825,28293698⟩,⟨10595,29808515⟩,⟨14290,32075017⟩,⟨15385,32786511⟩,⟨16847,33760576⟩,⟨18308,33760576⟩,⟨20257,34084890⟩,⟨21718,34685110⟩,⟨23666,35661762⟩,⟨25614,36797575⟩,⟨28213,38503323⟩,⟨31622,40986862⟩,⟨33570,42501428⟩,⟨36169,44606154⟩,⟨40715,48466359⟩,⟨43313,50751337⟩,⟨46777,53866773⟩,⟨50430,57220782⟩,⟨55301,61778653⟩,⟨60172,66412329⟩,⟨66667,72679840⟩,⟨71537,77430706⟩,⟨78032,83819608⟩,⟨84527,90256017⟩,⟨93187,98894527⟩,⟨98159,103877408⟩,⟨127995,134609190⟩,⟨128995,135639733⟩]⟩]=true := by decide +kernel
theorem leaf6x5r2p2q6m0a1e0 : Voucher ((32,0,false),false) 5 6 2 6 345000 128995 31871 56901 2999386 4416 127076184566874650134407 := by
  apply voucherBands (v:=6) road6x5r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x5r2p2q6m0

section UnitAspen6x5r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x5r2p3q6m0a0e0 : pageMixBands ((32,0,false),false) 5 6 345000 133232 2999386 5064 [⟨1499693,3007,19118923,[⟨3905,19396894⟩,⟨5104,19918233⟩,⟨7901,21437402⟩,⟨10698,23790764⟩,⟨14428,24276669⟩,⟨15572,24751626⟩,⟨17099,25534493⟩,⟨18626,26448997⟩,⟨20662,27822257⟩,⟨22188,28940157⟩,⟨24224,30522300⟩,⟨26260,32185718⟩,⟨28975,34500377⟩,⟨32537,37661201⟩,⟨34573,39515760⟩,⟨37288,42030778⟩,⟨42038,46519950⟩,⟨44752,49124120⟩,⟨48372,52631744⟩,⟨55051,59181396⟩,⟨58868,62958935⟩,⟨63958,68025754⟩,⟨72864,76952254⟩,⟨77953,82079278⟩,⟨84740,88939434⟩,⟨89829,94096930⟩,⟨96615,100988931⟩,⟨105663,110199161⟩,⟨112449,117119347⟩,⟨133232,138519796⟩]⟩,⟨2999386,3007,26970232,[⟨3905,26989681⟩,⟨5104,27297673⟩,⟨7901,28521217⟩,⟨10698,30052134⟩,⟨14428,32341588⟩,⟨15572,33596255⟩,⟨17099,33596255⟩,⟨18626,33812038⟩,⟨20662,34442270⟩,⟨22188,35093568⟩,⟨24224,36145876⟩,⟨26260,37362828⟩,⟨28975,39181331⟩,⟨32537,41818925⟩,⟨34573,43423707⟩,⟨37288,45648852⟩,⟨42038,49722455⟩,⟨44752,52129436⟩,⟨48372,55409020⟩,⟨55051,61617730⟩,⟨58868,65235610⟩,⟨63958,70119517⟩,⟨72864,78788061⟩,⟨77953,83794387⟩,⟨84740,90516313⟩,⟨89829,95583965⟩,⟨96615,102370984⟩,⟨105663,111462336⟩,⟨112449,118305983⟩,⟨133232,139698818⟩]⟩]=true := by decide +kernel
theorem leaf6x5r2p3q6m0a0e0 : Voucher ((32,0,false),false) 5 6 3 6 345000 133232 32575 56549 2999386 5064 142060645018521567093037 := by
  apply voucherBands (v:=6) road6x5r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x5r2p3q6m0a1e0 : pageMixBands ((32,0,false),false) 5 6 345000 133432 2999386 4517 [⟨999795,3007,15772632,[⟨3905,16141047⟩,⟨5104,16742865⟩,⟨7901,18393201⟩,⟨10698,20251418⟩,⟨14428,21119166⟩,⟨15572,21831829⟩,⟨17099,22881853⟩,⟨18626,24019101⟩,⟨20662,25637332⟩,⟨22188,26908853⟩,⟨24224,28665277⟩,⟨26260,30475461⟩,⟨28975,32953178⟩,⟨32537,36285977⟩,⟨34573,38222666⟩,⟨37288,40833042⟩,⟨42038,45459029⟩,⟨44752,48128172⟩,⟨48372,51710986⟩,⟨52188,55510330⟩,⟨57278,60606211⟩,⟨62367,65725965⟩,⟨69153,72582142⟩,⟨74242,77740627⟩,⟨81028,84636573⟩,⟨87814,91548069⟩,⟨96863,100782947⟩,⟨99831,103815656⟩,⟨102058,106092254⟩,⟨133232,138225962⟩,⟨133432,138432153⟩]⟩,⟨1999590,3007,22013072,[⟨3905,22203649⟩,⟨5104,22651100⟩,⟨7901,24061956⟩,⟨10698,25721720⟩,⟨14428,28164615⟩,⟨15572,28164615⟩,⟨17099,28212177⟩,⟨18626,28901726⟩,⟨20662,30027359⟩,⟨22188,30989875⟩,⟨24224,32395678⟩,⟨26260,33910571⟩,⟨28975,36060228⟩,⟨32537,39047072⟩,⟨34573,40818575⟩,⟨37288,43237194⟩,⟨42038,47588132⟩,⟨44752,50126688⟩,⟨48372,53558413⟩,⟨52188,57221438⟩,⟨57278,62164048⟩,⟨62367,67155796⟩,⟨69153,73870821⟩,⟨74242,78940503⟩,⟨81028,85735493⟩,⟨87814,92561720⟩,⟨96863,101701568⟩,⟨99831,104706876⟩,⟨102058,106968712⟩,⟨133232,139101529⟩,⟨133432,139307693⟩]⟩,⟨2999386,3007,26980168,[⟨3905,26999246⟩,⟨5104,27306941⟩,⟨7901,28530103⟩,⟨10698,30060774⟩,⟨14428,32349951⟩,⟨15572,33609112⟩,⟨17099,33609112⟩,⟨18626,33822748⟩,⟨20662,34451901⟩,⟨22188,35102521⟩,⟨24224,36154059⟩,⟨26260,37370361⟩,⟨28975,39188142⟩,⟨32537,41824974⟩,⟨34573,43429392⟩,⟨37288,45654114⟩,⟨42038,49727113⟩,⟨44752,52133806⟩,⟨48372,55413058⟩,⟨52188,58938611⟩,⟨57278,63726768⟩,⟨62367,68589623⟩,⟨69153,75162627⟩,⟨74242,80143017⟩,⟨81028,86836551⟩,⟨87814,93577133⟩,⟨96863,102621582⟩,⟨99831,105599392⟩,⟨102058,107866027⟩,⟨133232,139989122⟩,⟨133432,140195239⟩]⟩]=true := by decide +kernel
theorem leaf6x5r2p3q6m0a1e0 : Voucher ((32,0,false),false) 5 6 3 6 345000 133432 33175 56549 2999386 4517 141362652892439377553906 := by
  apply voucherBands (v:=6) road6x5r2p3q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x5r2p3q6m0

section UnitAspen6x6r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x6r2p2q6m0a0e0 : pageMixBands ((32,0,false),false) 6 6 345000 128830 3129928 4819 [⟨1564963,2988,18999232,[⟨3881,19275632⟩,⟨5072,19793449⟩,⟨7852,21303235⟩,⟨10631,23641128⟩,⟨14338,24124244⟩,⟨15441,24580701⟩,⟨16912,25329505⟩,⟨18383,26202948⟩,⟨20346,27515500⟩,⟨21817,28584220⟩,⟨23779,30097162⟩,⟨25741,31688919⟩,⟨28357,33905268⟩,⟨31790,36935276⟩,⟨33752,38714019⟩,⟨36368,41127067⟩,⟨40946,45438024⟩,⟨43562,47940339⟩,⟨47050,51310703⟩,⟨53487,57608406⟩,⟨57165,61241265⟩,⟨62070,66115559⟩,⟨70653,74706132⟩,⟨75558,79641927⟩,⟨82098,86245598⟩,⟨88637,92868833⟩,⟨97357,101725986⟩,⟨105532,110049596⟩,⟨108802,113383459⟩,⟨128830,134025472⟩]⟩,⟨3129928,2988,26803201,[⟨3881,26822502⟩,⟨5072,27128368⟩,⟨7852,28344216⟩,⟨10631,29865017⟩,⟨14338,32140018⟩,⟨15441,32857071⟩,⟨16912,33837691⟩,⟨18383,33837691⟩,⟨20346,34157085⟩,⟨21817,34766852⟩,⟨23779,35757109⟩,⟨25741,36907003⟩,⟨28357,38630831⟩,⟨31790,41139557⟩,⟨33752,42668857⟩,⟨36368,44791939⟩,⟨40946,48686134⟩,⟨43562,50990289⟩,⟨47050,54131263⟩,⟨53487,60085303⟩,⟨57165,63557005⟩,⟨62070,68246459⟩,⟨70653,76575980⟩,⟨75558,81389473⟩,⟨82098,87852999⟩,⟨88637,94356944⟩,⟨97357,103080117⟩,⟨105532,111298347⟩,⟨108802,114611551⟩,⟨128830,135251142⟩]⟩]=true := by decide +kernel
theorem leaf6x6r2p2q6m0a0e0 : Voucher ((32,0,false),false) 6 6 2 6 345000 128830 32079 57644 3129928 4819 130781981844403397848779 := by
  apply voucherBands (v:=6) road6x6r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x6r2p2q6m0a1e0 : pageMixBands ((32,0,false),false) 6 6 345000 129830 3129928 4299 [⟨1564963,2988,19034164,[⟨3881,19309564⟩,⟨5072,19826520⟩,⟨6263,20435517⟩,⟨7852,21334991⟩,⟨10631,23690017⟩,⟨14338,24160261⟩,⟨15441,24614085⟩,⟨16912,25359917⟩,⟨18383,26230867⟩,⟨20346,27540663⟩,⟨21817,28607648⟩,⟨23779,30118615⟩,⟨25741,31708704⟩,⟨28357,33923193⟩,⟨31790,36951233⟩,⟨33752,38729035⟩,⟨36368,41140988⟩,⟨40946,45450369⟩,⟨43562,47951936⟩,⟨47050,51321431⟩,⟨50728,54908457⟩,⟨55633,59734556⟩,⟨60537,64597280⟩,⟨67077,71126410⟩,⟨71981,76047824⟩,⟨78521,82637301⟩,⟨85061,89250417⟩,⟨93781,98096099⟩,⟨98788,103208939⟩,⟨128830,134177513⟩,⟨129830,135208395⟩]⟩,⟨3129928,2988,26855079,[⟨3881,26872442⟩,⟨5072,27176758⟩,⟨6263,27639863⟩,⟨7852,28390609⟩,⟨10631,29910129⟩,⟨14338,32183684⟩,⟨15441,32900320⟩,⟨16912,33880383⟩,⟨18383,33880383⟩,⟨20346,34207880⟩,⟨21817,34814142⟩,⟨23779,35800405⟩,⟨25741,36946920⟩,⟨28357,38666979⟩,⟨31790,41171715⟩,⟨33752,42699105⟩,⟨36368,44819967⟩,⟨40946,48710970⟩,⟨43562,51013607⟩,⟨47050,54152825⟩,⟨50728,57531845⟩,⟨55633,62123930⟩,⟨60537,66791072⟩,⟨67077,73104366⟩,⟨71981,77889927⟩,⟨78521,84324873⟩,⟨85061,90807411⟩,⟨93781,99507521⟩,⟨98788,104607475⟩,⟨128830,135561415⟩,⟨129830,136591932⟩]⟩]=true := by decide +kernel
theorem leaf6x6r2p2q6m0a1e0 : Voucher ((32,0,false),false) 6 6 2 6 345000 129830 32079 57644 3129928 4299 133031499590150152991114 := by
  apply voucherBands (v:=6) road6x6r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x6r2p2q6m0

section UnitAspen6x6r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x6r2p3q6m0a0e0 : pageMixBands ((32,0,false),false) 6 6 345000 134257 3147556 4932 [⟨1573777,3027,19248849,[⟨3932,19528942⟩,⟨5139,20053735⟩,⟨7955,21583099⟩,⟨10771,23951810⟩,⟨14526,24441163⟩,⟨15679,24919906⟩,⟨17218,25709109⟩,⟨18756,26630420⟩,⟨20808,28014792⟩,⟨22346,29141749⟩,⟨24398,30736691⟩,⟨26450,32413542⟩,⟨29186,34746558⟩,⟨32776,37932770⟩,⟨34827,39801270⟩,⟨37563,42336075⟩,⟨42350,46860732⟩,⟨45086,49486276⟩,⟨48734,53021353⟩,⟨55466,59623493⟩,⟨59312,63429985⟩,⟨64442,68536918⟩,⟨68288,72383646⟩,⟨73418,77534016⟩,⟨78547,82701551⟩,⟨85386,89614516⟩,⟨94362,98718037⟩,⟨106330,110895738⟩,⟨110319,114962425⟩,⟨134257,139623817⟩]⟩,⟨3147556,3027,27155328,[⟨3932,27174845⟩,⟨5139,27484855⟩,⟨7955,28716492⟩,⟨10771,30257568⟩,⟨14526,32562053⟩,⟨15679,33825300⟩,⟨17218,33825300⟩,⟨18756,34043300⟩,⟨20808,34679014⟩,⟨22346,35335881⟩,⟨24398,36397079⟩,⟨26450,37624211⟩,⟨29186,39457561⟩,⟨32776,42116831⟩,⟨34827,43733922⟩,⟨37563,45976862⟩,⟨42350,50083110⟩,⟨45086,52510076⟩,⟨48734,55815610⟩,⟨55466,62074525⟩,⟨59312,65720356⟩,⟨64442,70643190⟩,⟨68288,74370238⟩,⟨73418,79380683⟩,⟨78547,84426759⟩,⟨85386,91200653⟩,⟨94362,100152457⟩,⟨106330,112167953⟩,⟨110319,116188439⟩,⟨134257,140851730⟩]⟩]=true := by decide +kernel
theorem leaf6x6r2p3q6m0a0e0 : Voucher ((32,0,false),false) 6 6 3 6 345000 134257 32830 57419 3147556 4932 149654798698184921694439 := by
  apply voucherBands (v:=6) road6x6r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x6r2p3q6m0a1e0 : pageMixBands ((32,0,false),false) 6 6 345000 134857 3147556 4400 [⟨1573777,3027,19269660,[⟨3932,19549157⟩,⟨5139,20073438⟩,⟨6345,20690374⟩,⟨7955,21602018⟩,⟨10771,23980925⟩,⟨14526,24462614⟩,⟨15679,24939742⟩,⟨17218,25727129⟩,⟨18756,26646928⟩,⟨20808,28029634⟩,⟨22346,29155546⟩,⟨24398,30749303⟩,⟨26450,32425155⟩,⟨29186,34757063⟩,⟨32776,37942106⟩,⟨34827,39810048⟩,⟨37563,42344205⟩,⟨42350,46867932⟩,⟨45086,49493035⟩,⟨48734,53027602⟩,⟨52580,56788269⟩,⟨57710,61847126⟩,⟨62839,66942753⟩,⟨69678,73781500⟩,⟨74807,78935874⟩,⟨81646,85834911⟩,⟨90764,95068674⟩,⟨96626,101021774⟩,⟨97604,102016035⟩,⟨134257,139773982⟩,⟨134857,140392517⟩]⟩,⟨3147556,3027,27186234,[⟨3932,27204596⟩,⟨5139,27513684⟩,⟨6345,27983060⟩,⟨7955,28744132⟩,⟨10771,30284444⟩,⟨14526,32588067⟩,⟨15679,33337638⟩,⟨17218,34364366⟩,⟨18756,34364366⟩,⟨20808,34708975⟩,⟨22346,35363732⟩,⟨24398,36422531⟩,⟨26450,37647642⟩,⟨29186,39478744⟩,⟨32776,42135643⟩,⟨34827,43751602⟩,⟨37563,45993228⟩,⟨42350,50097593⟩,⟨45086,52523665⟩,⟨48734,55828166⟩,⟨52580,59381357⟩,⟨57710,64207090⟩,⟨62839,69108153⟩,⟨69678,75732507⟩,⟨74807,80752068⟩,⟨81646,87497924⟩,⟨90764,96563636⟩,⟨96626,102425559⟩,⟨97604,103405681⟩,⟨134257,141157932⟩,⟨134857,141776264⟩]⟩]=true := by decide +kernel
theorem leaf6x6r2p3q6m0a1e0 : Voucher ((32,0,false),false) 6 6 3 6 345000 134857 33430 57419 3147556 4400 152009417270424485785456 := by
  apply voucherBands (v:=6) road6x6r2p3q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x6r2p3q6m0

section UnitAspen6x7r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x7r2p2q6m0a0e0 : pageMixBands ((32,0,false),false) 7 6 345000 129437 3439164 4395 [⟨1719581,2705,17200071,[⟨3513,17450148⟩,⟨4592,17919283⟩,⟨7108,19285747⟩,⟨9624,21402732⟩,⟨12980,21839898⟩,⟨14102,22310336⟩,⟨15599,23093843⟩,⟨17095,24011684⟩,⟨19091,25390915⟩,⟨20587,26512187⟩,⟨22583,28096325⟩,⟨24578,29757596⟩,⟨27239,32064771⟩,⟨30731,35208370⟩,⟨32726,37048523⟩,⟨35387,39541371⟩,⟨40043,43983943⟩,⟨42704,46558258⟩,⟨46253,50022138⟩,⟨49994,53703584⟩,⟨54983,58650518⟩,⟨59972,63630329⟩,⟨66624,70308394⟩,⟨71612,75337969⟩,⟨78264,82067901⟩,⟨84916,88817983⟩,⟨93786,97842684⟩,⟨97423,101549459⟩,⟨98879,103034281⟩,⟨129437,134528433⟩]⟩,⟨3439164,2705,24264512,[⟨3513,24281949⟩,⟨4592,24559074⟩,⟨7108,25659556⟩,⟨9624,27036491⟩,⟨12980,29096170⟩,⟨14102,30214605⟩,⟨15599,30222852⟩,⟨17095,30502132⟩,⟨19091,31186380⟩,⟨20587,31876062⟩,⟨22583,32974598⟩,⟨24578,34230529⟩,⟨27239,36091002⟩,⟨30731,38767780⟩,⟨32726,40386752⟩,⟨35387,42624087⟩,⟨40043,46702616⟩,⟨42704,49105086⟩,⟨46253,52371003⟩,⟨49994,55874622⟩,⟨54983,60622527⟩,⟨59972,65436793⟩,⟨66624,71933075⟩,⟨71612,76848693⟩,⟨78264,83449432⟩,⟨84916,90090701⟩,⟨93786,98994466⟩,⟨97423,102658056⟩,⟨98879,104133565⟩,⟨129437,135626419⟩]⟩]=true := by decide +kernel
theorem leaf6x7r2p2q6m0a0e0 : Voucher ((32,0,false),false) 7 6 2 6 345000 129437 28994 57985 3439164 4395 130946173150304899728499 := by
  apply voucherBands (v:=6) road6x7r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x7r2p2q6m0a1e0 : pageMix ((32,0,false),false) 7 6 345000 129437 2751331 3920 2705 21677299 [⟨3513,21787069⟩,⟨4592,22138905⟩,⟨7108,23337880⟩,⟨9624,24780603⟩,⟨12980,26992860⟩,⟨14102,27044287⟩,⟨15599,27362907⟩,⟨17095,27898045⟩,⟨19091,28860996⟩,⟨20587,29723877⟩,⟨22583,31017389⟩,⟨24578,32436139⟩,⟨27239,34476094⟩,⟨30731,37340460⟩,⟨32726,39048309⟩,⟨35387,41388305⟩,⟨40043,45613066⟩,⟨42704,48084545⟩,⟨46253,51429941⟩,⟨49058,54106402⟩,⟨52800,57712849⟩,⟨56541,61351853⟩,⟨61531,66247321⟩,⟨65272,69942586⟩,⟨70261,74897529⟩,⟨75250,79877612⟩,⟨81903,86549855⟩,⟨85783,90454518⟩,⟨88693,93405915⟩,⟨129437,135398249⟩]=true := by decide +kernel
theorem leaf6x7r2p2q6m0a1e0 : Voucher ((32,0,false),false) 7 6 2 6 345000 129437 28994 57985 2751331 3920 132028300262804877855447 := by
  apply voucher (v:=6) road6x7r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x7r2p2q6m0

section UnitAspen6x7r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x7r2p3q6m0a0e0 : pageMixBands ((32,0,false),false) 7 6 345000 133650 3439164 4757 [⟨1719581,2726,17341419,[⟨3541,17593490⟩,⟨4628,18065973⟩,⟨7166,19444259⟩,⟨9703,21579075⟩,⟨13087,22019825⟩,⟨14248,22508132⟩,⟨15798,23324614⟩,⟨17347,24282101⟩,⟨19413,25720298⟩,⟨20962,26889357⟩,⟨23028,28539473⟩,⟨25094,30269674⟩,⟨27849,32670327⟩,⟨31464,35938468⟩,⟨33530,37851128⟩,⟨36285,40440521⟩,⟨41105,45052357⟩,⟨43859,47722956⟩,⟨47533,51316337⟩,⟨50437,54176782⟩,⟨54311,58015034⟩,⟨58184,61873136⟩,⟨63350,67045057⟩,⟨67223,70938100⟩,⟨72388,76146539⟩,⟨77553,81370565⟩,⟨84440,88355558⟩,⟨93478,97548038⟩,⟨105530,109839593⟩,⟨133650,138805679⟩]⟩,⟨3439164,2726,24464363,[⟨3541,24481617⟩,⟨4628,24760561⟩,⟨7166,25870471⟩,⟨9703,27258891⟩,⟨13087,29335779⟩,⟨14248,30460292⟩,⟨15798,30479348⟩,⟨17347,30782878⟩,⟨19413,31512522⟩,⟨20962,32242957⟩,⟨23028,33401143⟩,⟨25094,34721672⟩,⟨27849,36672187⟩,⟨31464,39471309⟩,⟨33530,41162147⟩,⟨36285,43495735⟩,⟨41105,47743839⟩,⟨43859,50243062⟩,⟨47533,53639184⟩,⟨50437,56364326⟩,⟨54311,60044891⟩,⟨58184,63766583⟩,⟨63350,68782785⟩,⟨67223,72574935⟩,⟨72388,77665770⟩,⟨77553,82787980⟩,⟨84440,89656727⟩,⟨93478,98722802⟩,⟨105530,110879658⟩,⟨133650,139834565⟩]⟩]=true := by decide +kernel
theorem leaf6x7r2p3q6m0a0e0 : Voucher ((32,0,false),false) 7 6 3 6 345000 133650 32679 56341 3439164 4757 148403504022109578897744 := by
  apply voucherBands (v:=6) road6x7r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x7r2p3q6m0a1e0 : pageMix ((32,0,false),false) 7 6 345000 133650 2751331 4244 2726 21855718 [⟨3541,21966170⟩,⟨4628,22320424⟩,⟨7166,23529717⟩,⟨9703,24984474⟩,⟨13087,27215111⟩,⟨14248,27270760⟩,⟨15798,27609072⟩,⟨17347,28174642⟩,⟨19413,29188447⟩,⟨20962,30094916⟩,⟨23028,31450630⟩,⟨25094,32935724⟩,⟨27849,35067105⟩,⟨31464,38054699⟩,⟨33530,39834668⟩,⟨36285,42271030⟩,⟨41105,46665234⟩,⟨43859,49233273⟩,⟨47533,52708585⟩,⟨54311,59231871⟩,⟨58184,63008286⟩,⟨63350,68086941⟩,⟨67223,71919547⟩,⟨72388,77057528⟩,⟨77553,82220547⟩,⟨84440,89135878⟩,⟨92474,97237901⟩,⟨94195,98977502⟩,⟨98500,103390508⟩,⟨133650,139620403⟩]=true := by decide +kernel
theorem leaf6x7r2p3q6m0a1e0 : Voucher ((32,0,false),false) 7 6 3 6 345000 133650 33279 56341 2751331 4244 150387108802507662255134 := by
  apply voucher (v:=6) road6x7r2p3q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x7r2p3q6m0

section UnitAspen6x8r2p2q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x8r2p2q6m4a0e0 : pageMixBands ((10,2,true),true) 8 6 345000 131462 6455295 4209 [⟨293422,2042,5154364,[⟨3467,5350447⟩,⟨5368,6673333⟩,⟨7268,8331852⟩,⟨9803,10727377⟩,⟨10578,11480735⟩,⟨11612,12495404⟩,⟨12645,13517523⟩,⟨14024,14891888⟩,⟨15057,15927122⟩,⟨16436,17314958⟩,⟨17814,18707047⟩,⟨19652,20570101⟩,⟨21590,22540416⟩,⟨24174,25174439⟩,⟨26758,27814278⟩,⟨30205,31342237⟩,⟨32789,33990501⟩,⟨36235,37525720⟩,⟨39681,41063999⟩,⟨44277,45786600⟩,⟨48153,49771724⟩,⟨53322,55088747⟩,⟨58491,60407930⟩,⟨65383,67502649⟩,⟨70551,72824059⟩,⟨77443,79922059⟩,⟨84335,87021309⟩,⟨93525,96489131⟩,⟨98801,101926782⟩,⟨130462,134569262⟩,⟨130862,134981662⟩,⟨131462,135600262⟩]⟩,⟨586844,2042,6271009,[⟨3467,7153358⟩,⟨5368,7825191⟩,⟨7268,9177035⟩,⟨9803,11351036⟩,⟨10578,12058161⟩,⟨11612,13020881⟩,⟨12645,13999685⟩,⟨14024,15326272⟩,⟨15057,16331503⟩,⟨16436,17685210⟩,⟨17814,19048510⟩,⟨19652,20879489⟩,⟨21590,22821930⟩,⟨24174,25425768⟩,⟨26758,28041276⟩,⟨30205,31543276⟩,⟨32789,34175668⟩,⟨36235,37693252⟩,⟨39681,41216964⟩,⟨44277,45923669⟩,⟨48153,49897750⟩,⟨53322,55202548⟩,⟨58491,60511667⟩,⟨65383,67595445⟩,⟨70551,72910055⟩,⟨77443,80000398⟩,⟨84335,87093244⟩,⟨93525,96553996⟩,⟨98801,101989817⟩,⟨130462,134632266⟩,⟨130862,135044665⟩,⟨131462,135663265⟩]⟩,⟨880267,2042,7436928,[⟨3467,8255406⟩,⟨5368,9535717⟩,⟨7268,10027227⟩,⟨9803,11977392⟩,⟨10578,12637854⟩,⟨11612,13548177⟩,⟨12645,14483325⟩,⟨14024,15761800⟩,⟨15057,16736838⟩,⟨16436,18056226⟩,⟨17814,19390595⟩,⟨19652,21189357⟩,⟨21590,23103819⟩,⟨24174,25677377⟩,⟨26758,28268486⟩,⟨30205,31744469⟩,⟨32789,34360961⟩,⟨36235,37860879⟩,⟨39681,41370004⟩,⟨44277,46060796⟩,⟨48153,50023823⟩,⟨53322,55316383⟩,⟨58491,60615432⟩,⟨65383,67688262⟩,⟨70551,72996068⟩,⟨77443,80078751⟩,⟨84335,87165191⟩,⟨93525,96618869⟩,⟨98801,102052939⟩,⟨130462,134695334⟩,⟨130862,135107733⟩,⟨131462,135726332⟩]⟩,⟨1173689,2042,8435624,[⟨3467,9204921⟩,⟨5368,10430148⟩,⟨7268,10881269⟩,⟨9803,12606052⟩,⟨10578,13219522⟩,⟨11612,14077092⟩,⟨12645,14968303⟩,⟨14024,16198380⟩,⟨15057,17143062⟩,⟨16436,18427958⟩,⟨17814,19733266⟩,⟨19652,21499684⟩,⟨21590,23386068⟩,⟨24174,25929255⟩,⟨26758,28495904⟩,⟨30205,31945814⟩,⟨32789,34546375⟩,⟨36235,38028601⟩,⟨39681,41523118⟩,⟨44277,46197979⟩,⟨48153,50149941⟩,⟨53322,55430254⟩,⟨58491,60719225⟩,⟨65383,67781100⟩,⟨70551,73082098⟩,⟨77443,80157118⟩,⟨84335,87237148⟩,⟨93525,96683750⟩,⟨98801,102116147⟩,⟨130462,134758466⟩,⟨130862,135170865⟩,⟨131462,135789462⟩]⟩,⟨1467112,2042,9326209,[⟨3467,10052717⟩,⟨5368,11319194⟩,⟨7268,11738337⟩,⟨9803,13236700⟩,⟨10578,13802926⟩,⟨11612,14607458⟩,⟨12645,15454501⟩,⟨14024,16635935⟩,⟨15057,17550117⟩,⟨16436,18800370⟩,⟨17814,20076498⟩,⟨19652,21810453⟩,⟨21590,23668668⟩,⟨24174,26181398⟩,⟨26758,28723526⟩,⟨30205,32147309⟩,⟨32789,34731911⟩,⟨36235,38196417⟩,⟨39681,41676308⟩,⟨44277,46335219⟩,⟨48153,50276104⟩,⟨53322,55544160⟩,⟨58491,60823046⟩,⟨65383,67873960⟩,⟨70551,73168146⟩,⟨77443,80235499⟩,⟨84335,87309117⟩,⟨93525,96748641⟩,⟨98801,102179441⟩,⟨130462,134821664⟩,⟨130862,135234061⟩,⟨131462,135852657⟩]⟩,⟨1760534,2042,10139496,[⟨3467,10826846⟩,⟨5368,12490725⟩,⟨7268,12597816⟩,⟨9803,13869065⟩,⟨10578,14387855⟩,⟨11612,15139123⟩,⟨12645,15941806⟩,⟨14024,17074390⟩,⟨15057,17957947⟩,⟨16436,19173420⟩,⟨17814,20420261⟩,⟨19652,22121644⟩,⟨21590,23951604⟩,⟨24174,26433794⟩,⟨26758,28951346⟩,⟨30205,32348949⟩,⟨32789,34917565⟩,⟨36235,38364325⟩,⟨39681,41829570⟩,⟨44277,46472513⟩,⟨48153,50402312⟩,⟨53322,55658100⟩,⟨58491,60926893⟩,⟨65383,67966840⟩,⟨70551,73254211⟩,⟨77443,80313893⟩,⟨84335,87381096⟩,⟨93525,96813540⟩,⟨98801,102242821⟩,⟨130462,134884925⟩,⟨130862,135297321⟩,⟨131462,135915916⟩]⟩,⟨2053957,2042,10893976,[⟨3467,11544448⟩,⟨5368,12658849⟩,⟨7268,13914469⟩,⟨9803,14502932⟩,⟨10578,14974138⟩,⟨11612,15671962⟩,⟨12645,16430127⟩,⟨14024,17513683⟩,⟨15057,18366503⟩,⟨16436,19547075⟩,⟨17814,20764533⟩,⟨19652,22433242⟩,⟨21590,24234867⟩,⟨24174,26686441⟩,⟨26758,29179360⟩,⟨30205,32550734⟩,⟨32789,35103338⟩,⟨36235,38532324⟩,⟨39681,41982904⟩,⟨44277,46609863⟩,⟨48153,50528565⟩,⟨53322,55772075⟩,⟨58491,61030769⟩,⟨65383,68059740⟩,⟨70551,73340293⟩,⟨77443,80392301⟩,⟨84335,87453087⟩,⟨93525,96878448⟩,⟨98801,102306288⟩,⟨130462,134948252⟩,⟨130862,135360647⟩,⟨131462,135979239⟩]⟩,⟨2347379,2042,11601768,[⟨3467,12216890⟩,⟨5368,13302927⟩,⟨7268,14533065⟩,⟨9803,15138109⟩,⟨10578,15561621⟩,⟨11612,16205857⟩,⟨12645,16919373⟩,⟨14024,17953750⟩,⟨15057,18775738⟩,⟨16436,19921301⟩,⟨17814,21109287⟩,⟨19652,22745229⟩,⟨21590,24518445⟩,⟨24174,26939329⟩,⟨26758,29407564⟩,⟨30205,32752660⟩,⟨32789,35289225⟩,⟨36235,38700413⟩,⟨39681,42136311⟩,⟨44277,46747267⟩,⟨48153,50654861⟩,⟨53322,55886084⟩,⟨58491,61134671⟩,⟨65383,68152662⟩,⟨70551,73426392⟩,⟨77443,80470723⟩,⟨84335,87525089⟩,⟨93525,96943364⟩,⟨98801,102369841⟩,⟨130462,135011643⟩,⟨130862,135424036⟩,⟨131462,136042627⟩]⟩,⟨2640802,2042,12271336,[⟨3467,12852184⟩,⟨5368,13912155⟩,⟨7268,15186649⟩,⟨9803,15774445⟩,⟨10578,16150178⟩,⟨11612,16740714⟩,⟨12645,17409473⟩,⟨14024,18394540⟩,⟨15057,19185611⟩,⟨16436,20296069⟩,⟨17814,21454502⟩,⟨19652,23057591⟩,⟨21590,24802328⟩,⟨24174,27192454⟩,⟨26758,29635955⟩,⟨30205,32954725⟩,⟨32789,35475226⟩,⟨36235,38868592⟩,⟨39681,42289788⟩,⟨44277,46884725⟩,⟨48153,50781202⟩,⟨53322,56000127⟩,⟨58491,61238600⟩,⟨65383,68245604⟩,⟨70551,73512508⟩,⟨77443,80549158⟩,⟨84335,87597102⟩,⟨93525,97008289⟩,⟨98801,102433482⟩,⟨130462,135075099⟩,⟨130862,135487491⟩,⟨131462,136106078⟩]⟩,⟨2934224,2042,12908857,[⟨3467,13456215⟩,⟨5368,14491848⟩,⟨7268,16052126⟩,⟨9803,16411802⟩,⟨10578,16739694⟩,⟨11612,17276440⟩,⟨12645,17900354⟩,⟨14024,18836002⟩,⟨15057,19596082⟩,⟨16436,20671347⟩,⟨17814,21800156⟩,⟨19652,23370314⟩,⟨21590,25086506⟩,⟨24174,27445807⟩,⟨26758,29864526⟩,⟨30205,33156927⟩,⟨32789,35661339⟩,⟨36235,39036858⟩,⟨39681,42443336⟩,⟨44277,47022237⟩,⟨48153,50907586⟩,⟨53322,56114204⟩,⟨58491,61342557⟩,⟨65383,68338566⟩,⟨70551,73598641⟩,⟨77443,80627607⟩,⟨84335,87669126⟩,⟨93525,97073223⟩,⟨98801,102497209⟩,⟨130462,135138620⟩,⟨130862,135551010⟩,⟨131462,136169595⟩]⟩,⟨3227647,2042,13519014,[⟨3467,14033467⟩,⟨5368,15046098⟩,⟨7268,16918550⟩,⟨9803,17050070⟩,⟨10578,17330076⟩,⟨11612,17812962⟩,⟨12645,18391957⟩,⟨14024,19278092⟩,⟨15057,20007117⟩,⟨16436,21047113⟩,⟨17814,22146231⟩,⟨19652,23683384⟩,⟨21590,25370970⟩,⟨24174,27699385⟩,⟨26758,30093276⟩,⟨30205,33359262⟩,⟨32789,35847562⟩,⟨36235,39205211⟩,⟨39681,42596954⟩,⟨44277,47159802⟩,⟨48153,51034014⟩,⟨53322,56228315⟩,⟨58491,61446540⟩,⟨65383,68431549⟩,⟨70551,73684792⟩,⟨77443,80706069⟩,⟨84335,87741161⟩,⟨93525,97138165⟩,⟨98801,102561023⟩,⟨130462,135202206⟩,⟨130862,135614594⟩,⟨131462,136233176⟩]⟩,⟨3521070,2042,14105446,[⟨3467,14587444⟩,⟨5368,15578129⟩,⟨7268,16729637⟩,⟨9803,18420357⟩,⟨10578,18420357⟩,⟨11612,18420357⟩,⟨12645,18884225⟩,⟨14024,19720768⟩,⟨15057,20418681⟩,⟨16436,21423340⟩,⟨17814,22492706⟩,⟨19652,23996787⟩,⟨21590,25655711⟩,⟨24174,27953180⟩,⟨26758,30322200⟩,⟨30205,33561730⟩,⟨32789,36033895⟩,⟨36235,39373650⟩,⟨39681,42750640⟩,⟨44277,47297420⟩,⟨48153,51160485⟩,⟨53322,56342460⟩,⟨58491,61550550⟩,⟨65383,68524553⟩,⟨70551,73770959⟩,⟨77443,80784545⟩,⟨84335,87813207⟩,⟨93525,97203116⟩,⟨98801,102624925⟩,⟨130462,135265858⟩,⟨130862,135678243⟩,⟨131462,136296821⟩]⟩,⟨3814492,2042,14671053,[⟨3467,15120944⟩,⟨5368,16090536⟩,⟨7268,17226015⟩,⟨9803,18896329⟩,⟨10578,18896329⟩,⟨11612,18896329⟩,⟨12645,19377108⟩,⟨14024,20163990⟩,⟨15057,20830742⟩,⟨16436,21800003⟩,⟨17814,22839564⟩,⟨19652,24310511⟩,⟨21590,25940718⟩,⟨24174,28207187⟩,⟨26758,30551293⟩,⟨30205,33764327⟩,⟨32789,36220334⟩,⟨36235,39542173⟩,⟨39681,42904395⟩,⟨44277,47435090⟩,⟨48153,51286998⟩,⟨53322,56456637⟩,⟨58491,61654587⟩,⟨65383,68617576⟩,⟨70551,73857143⟩,⟨77443,80863034⟩,⟨84335,87885264⟩,⟨93525,97268075⟩,⟨98801,102688914⟩,⟨130462,135329574⟩,⟨130862,135741957⟩,⟨131462,136360531⟩]⟩,⟨4107915,2042,15218195,[⟨3467,15636251⟩,⟨5368,16585449⟩,⟨7268,17705846⟩,⟨9803,19357268⟩,⟨10578,19357268⟩,⟨11612,19426638⟩,⟨12645,19870563⟩,⟨14024,20607727⟩,⟨15057,21243275⟩,⟨16436,22177082⟩,⟨17814,23186788⟩,⟨19652,24624545⟩,⟨21590,26225986⟩,⟨24174,28461401⟩,⟨26758,30780554⟩,⟨30205,33967051⟩,⟨32789,36406879⟩,⟨36235,39710780⟩,⟨39681,43058217⟩,⟨44277,47572813⟩,⟨48153,51413554⟩,⟨53322,56570848⟩,⟨58491,61758650⟩,⟨65383,68710620⟩,⟨70551,73943344⟩,⟨77443,80941537⟩,⟨84335,87957331⟩,⟨93525,97333043⟩,⟨98801,102752991⟩,⟨130462,135393356⟩,⟨130862,135805736⟩,⟨131462,136424306⟩]⟩,⟨4401337,2042,15748812,[⟨3467,16135251⟩,⟨5368,17064635⟩,⟨7268,18170744⟩,⟨9803,19804553⟩,⟨10578,19804553⟩,⟨11612,19965716⟩,⟨12645,20364545⟩,⟨14024,21051944⟩,⟨15057,21656251⟩,⟨16436,22554556⟩,⟨17814,23534363⟩,⟨19652,24938875⟩,⟨21590,26511503⟩,⟨24174,28715815⟩,⟨26758,31009976⟩,⟨30205,34169901⟩,⟨32789,36593528⟩,⟨36235,39879469⟩,⟨39681,43212105⟩,⟨44277,47710586⟩,⟨48153,51540151⟩,⟨53322,56685091⟩,⟨58491,61862739⟩,⟨65383,68803684⟩,⟨70551,74029561⟩,⟨77443,81020053⟩,⟨84335,88029410⟩,⟨93525,97398019⟩,⟨98801,102817155⟩,⟨130462,135457204⟩,⟨130862,135869580⟩,⟨131462,136488146⟩]⟩,⟨4694760,2042,16264533,[⟨3467,16619528⟩,⟨5368,17529585⟩,⟨7268,18622080⟩,⟨9803,20252041⟩,⟨10578,20292310⟩,⟨11612,20505312⟩,⟨12645,20859021⟩,⟨14024,21496614⟩,⟨15057,22069647⟩,⟨16436,22932408⟩,⟨17814,23882274⟩,⟨19652,25253494⟩,⟨21590,26797265⟩,⟨24174,28970426⟩,⟨26758,31239559⟩,⟨30205,34372873⟩,⟨32789,36780280⟩,⟨36235,40048241⟩,⟨39681,43366061⟩,⟨44277,47848411⟩,⟨48153,51666791⟩,⟨53322,56799368⟩,⟨58491,61966855⟩,⟨65383,68896768⟩,⟨70551,74115795⟩,⟨77443,81098582⟩,⟨84335,88101500⟩,⟨93525,97463004⟩,⟨98801,102881408⟩,⟨130462,135521117⟩,⟨130862,135933490⟩,⟨131462,136552051⟩]⟩,⟨4988182,2042,16766732,[⟨3467,17090421⟩,⟨5368,17981565⟩,⟨7268,19061024⟩,⟨9803,20894105⟩,⟨10578,20894105⟩,⟨11612,21045384⟩,⟨12645,21353953⟩,⟨14024,21941707⟩,⟨15057,22483438⟩,⟨16436,23310616⟩,⟨17814,24230505⟩,⟨19652,25568388⟩,⟨21590,27083262⟩,⟨24174,29225228⟩,⟨26758,31469298⟩,⟨30205,34575967⟩,⟨32789,36967132⟩,⟨36235,40217093⟩,⟨39681,43520081⟩,⟨44277,47986287⟩,⟨48153,51793472⟩,⟨53322,56913677⟩,⟨58491,62070996⟩,⟨65383,68989871⟩,⟨70551,74202046⟩,⟨77443,81177125⟩,⟨84335,88173600⟩,⟨93525,97527997⟩,⟨98801,102945749⟩,⟨130462,135585095⟩,⟨130862,135997465⟩,⟨131462,136616021⟩]⟩,⟨5281605,2042,17256589,[⟨3467,17549084⟩,⟨5368,18421670⟩,⟨7268,19488590⟩,⟨9803,21075564⟩,⟨10578,21588868⟩,⟨11612,21588868⟩,⟨12645,21849314⟩,⟨14024,22387201⟩,⟨15057,22897605⟩,⟨16436,23689167⟩,⟨17814,24579045⟩,⟨19652,25883550⟩,⟨21590,27369488⟩,⟨24174,29480217⟩,⟨26758,31699190⟩,⟨30205,34779180⟩,⟨32789,37154085⟩,⟨36235,40386025⟩,⟨39681,43674167⟩,⟨44277,48124213⟩,⟨48153,51920195⟩,⟨53322,57028018⟩,⟨58491,62175164⟩,⟨65383,69082995⟩,⟨70551,74288313⟩,⟨77443,81255681⟩,⟨84335,88245711⟩,⟨93525,97592999⟩,⟨98801,103010178⟩,⟨130462,135649139⟩,⟨130862,136061506⟩,⟨131462,136680057⟩]⟩,⟨5575027,2042,17735118,[⟨3467,17996508⟩,⟨5368,18850841⟩,⟨7268,19905659⟩,⟨9803,21478606⟩,⟨10578,22075923⟩,⟨11612,22126819⟩,⟨12645,22345072⟩,⟨14024,22833070⟩,⟨15057,23312127⟩,⟨16436,24068042⟩,⟨17814,24927880⟩,⟨19652,26198969⟩,⟨21590,27655936⟩,⟨24174,29735387⟩,⟨26758,31929232⟩,⟨30205,34982509⟩,⟨32789,37341135⟩,⟨36235,40555035⟩,⟨39681,43828316⟩,⟨44277,48262188⟩,⟨48153,52046958⟩,⟨53322,57142392⟩,⟨58491,62279358⟩,⟨65383,69176139⟩,⟨70551,74374597⟩,⟨77443,81334250⟩,⟨84335,88317833⟩,⟨93525,97658009⟩,⟨98801,103074695⟩,⟨130462,135713249⟩,⟨130862,136125612⟩,⟨131462,136744157⟩]⟩,⟨5868450,2042,18203207,[⟨3467,18433562⟩,⟨5368,19269909⟩,⟨7268,20313006⟩,⟨9803,21872563⟩,⟨10578,22671261⟩,⟨11612,22671261⟩,⟨12645,22841205⟩,⟨14024,23279295⟩,⟨15057,23726988⟩,⟨16436,24447229⟩,⟨17814,25276999⟩,⟨19652,26514637⟩,⟨21590,27942599⟩,⟨24174,29990735⟩,⟨26758,32159420⟩,⟨30205,35185954⟩,⟨32789,37528283⟩,⟨36235,40724124⟩,⟨39681,43982529⟩,⟨44277,48400213⟩,⟨48153,52173763⟩,⟨53322,57256798⟩,⟨58491,62383577⟩,⟨65383,69269302⟩,⟨70551,74460898⟩,⟨77443,81412832⟩,⟨84335,88389966⟩,⟨93525,97723028⟩,⟨98801,103139301⟩,⟨130462,135777426⟩,⟨130862,136189784⟩,⟨131462,136808323⟩]⟩,⟨6161872,2042,18661628,[⟨3467,18861005⟩,⟨5368,19679598⟩,⟨7268,20711311⟩,⟨9803,22258043⟩,⟨10578,22759356⟩,⟨11612,23445740⟩,⟨12645,23445740⟩,⟨14024,23725854⟩,⟨15057,24142167⟩,⟨16436,24826712⟩,⟨17814,25626390⟩,⟨19652,26830544⟩,⟨21590,28229470⟩,⟨24174,30246256⟩,⟨26758,32389752⟩,⟨30205,35389512⟩,⟨32789,37715526⟩,⟨36235,40893290⟩,⟨39681,44136805⟩,⟨44277,48538287⟩,⟨48153,52300607⟩,⟨53322,57371235⟩,⟨58491,62487822⟩,⟨65383,69362485⟩,⟨70551,74547214⟩,⟨77443,81491428⟩,⟨84335,88462109⟩,⟨93525,97788055⟩,⟨98801,103203996⟩,⟨130462,135841668⟩,⟨130862,136254022⟩,⟨131462,136872555⟩]⟩,⟨6455295,2042,19111069,[⟨3467,19279512⟩,⟨5368,20080556⟩,⟨7268,21101183⟩,⟨9803,22635595⟩,⟨10578,23133284⟩,⟨11612,23814836⟩,⟨12645,23834496⟩,⟨14024,24172731⟩,⟨15057,24557651⟩,⟨16436,25206479⟩,⟨17814,25976042⟩,⟨19652,27146684⟩,⟨21590,28516545⟩,⟨24174,30501946⟩,⟨26758,32620225⟩,⟨30205,35593181⟩,⟨32789,37902863⟩,⟨36235,41062532⟩,⟨39681,44291144⟩,⟨44277,48676410⟩,⟨48153,52427492⟩,⟨53322,57485704⟩,⟨58491,62592092⟩,⟨65383,69455688⟩,⟨70551,74633548⟩,⟨77443,81570037⟩,⟨84335,88534264⟩,⟨93525,97853090⟩,⟨98801,103268780⟩,⟨130462,135905976⟩,⟨130862,136318326⟩,⟨131462,136936852⟩]⟩]=true := by decide +kernel
theorem leaf6x8r2p2q6m4a0e0 : Voucher ((10,2,true),true) 8 6 2 6 345000 131462 28180 56357 6455295 4209 126897036559001948335144 := by
  apply voucherBands (v:=6) road6x8r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p2q6m4a0e1 : pageMixBands ((10,2,false),true) 8 6 345000 131462 6455295 4209 [⟨322764,2042,4951450,[⟨3467,5919682⟩,⟨5368,6780744⟩,⟨7268,8410738⟩,⟨9803,10785642⟩,⟨10578,11534692⟩,⟨11612,12544518⟩,⟨12645,13562598⟩,⟨14024,14932505⟩,⟨15057,15964938⟩,⟨16436,17349587⟩,⟨17814,18738987⟩,⟨19652,20599044⟩,⟨21590,22566754⟩,⟨24174,25197955⟩,⟨26758,27835519⟩,⟨30205,31361050⟩,⟨32789,34007829⟩,⟨36235,37541399⟩,⟨39681,41078315⟩,⟨44277,45799428⟩,⟨48153,49783519⟩,⟨53322,55099399⟩,⟨58491,60417640⟩,⟨65383,67511334⟩,⟨70551,72832109⟩,⟨77443,79929391⟩,⟨84335,87028042⟩,⟨93525,96495203⟩,⟨98801,101932679⟩,⟨130462,134575157⟩,⟨130862,134987557⟩,⟨131462,135606156⟩]⟩,⟨645529,2042,6506755,[⟨3467,7492559⟩,⟨5368,8041972⟩,⟨7268,9335951⟩,⟨9803,11468159⟩,⟨10578,12166571⟩,⟨11612,13119505⟩,⟨12645,14090154⟩,⟨14024,15407752⟩,⟨15057,16407340⟩,⟨16436,17754633⟩,⟨17814,19112524⟩,⟨19652,20937479⟩,⟨21590,22874687⟩,⟨24174,25472862⟩,⟨26758,28083804⟩,⟨30205,31580936⟩,⟨32789,34210353⟩,⟨36235,37724631⟩,⟨39681,41245613⟩,⟨44277,45949340⟩,⟨48153,49921352⟩,⟨53322,55223858⟩,⟨58491,60531093⟩,⟨65383,67612821⟩,⟨70551,72926158⟩,⟨77443,80015067⟩,⟨84335,87106713⟩,⟨93525,96566141⟩,⟨98801,102001629⟩,⟨130462,134644068⟩,⟨130862,135056468⟩,⟨131462,135675067⟩]⟩,⟨968293,2042,7731196,[⟨3467,8534910⟩,⟨5368,9798047⟩,⟨7268,10266890⟩,⟨9803,12153826⟩,⟨10578,12801107⟩,⟨11612,13696634⟩,⟨12645,14619458⟩,⟨14024,15884356⟩,⟨15057,16850878⟩,⟨16436,18160588⟩,⟨17814,19486803⟩,⟨19652,21276488⟩,⟨21590,23183069⟩,⟨24174,25748103⟩,⟨26758,28332346⟩,⟨30205,31801009⟩,⟨32789,34413027⟩,⟨36235,37907978⟩,⟨39681,41413001⟩,⟨44277,46099320⟩,⟨48153,50059240⟩,⟨53322,55348361⟩,⟨58491,60644580⟩,⟨65383,67714333⟩,⟨70551,73020228⟩,⟨77443,80100759⟩,⟨84335,87185398⟩,⟨93525,96637089⟩,⟨98801,102070682⟩,⟨130462,134713057⟩,⟨130862,135125456⟩,⟨131462,135744054⟩]⟩,⟨1291058,2042,8780113,[⟨3467,9532786⟩,⟨5368,10740734⟩,⟨7268,11202157⟩,⟨9803,12842157⟩,⟨10578,13437941⟩,⟨11612,14275657⟩,⟨12645,15150336⟩,⟨14024,16362205⟩,⟨15057,17295471⟩,⟨16436,18567399⟩,⟨17814,19861784⟩,⟨19652,21616049⟩,⟨21590,23491887⟩,⟨24174,26023671⟩,⟨26758,28581139⟩,⟨30205,32021266⟩,⟨32789,34615851⟩,⟨36235,38091442⟩,⟨39681,41580482⟩,⟨44277,46249370⟩,⟨48153,50197184⟩,⟨53322,55472907⟩,⟨58491,60758101⟩,⟨65383,67815872⟩,⟨70551,73114319⟩,⟨77443,80186468⟩,⟨84335,87264097⟩,⟨93525,96708049⟩,⟨98801,102139838⟩,⟨130462,134782123⟩,⟨130862,135194521⟩,⟨131462,135813118⟩]⟩,⟨1613823,2042,9715667,[⟨3467,10423440⟩,⟨5368,11867829⟩,⟨7268,12140763⟩,⟨9803,13532752⟩,⟨10578,14076765⟩,⟨11612,14856358⟩,⟨12645,15682633⟩,⟨14024,16841196⟩,⟨15057,17741041⟩,⟨16436,18975011⟩,⟨17814,20237429⟩,⟨19652,21956134⟩,⟨21590,23801121⟩,⟨24174,26299554⟩,⟨26758,28830176⟩,⟨30205,32241703⟩,⟨32789,34818821⟩,⟨36235,38275018⟩,⟨39681,41748052⟩,⟨44277,46399488⟩,⟨48153,50335183⟩,⟨53322,55597495⟩,⟨58491,60871656⟩,⟨65383,67917436⟩,⟨70551,73208432⟩,⟨77443,80272194⟩,⟨84335,87342809⟩,⟨93525,96779019⟩,⟨98801,102209098⟩,⟨130462,134851267⟩,⟨130862,135263664⟩,⟨131462,135882259⟩]⟩,⟨1936588,2042,10570224,[⟨3467,11236572⟩,⟨5368,12364267⟩,⟨7268,13632162⟩,⟨9803,14225289⟩,⟨10578,14717328⟩,⟨11612,15438553⟩,⟨12645,16216212⟩,⟨14024,17321238⟩,⟨15057,18187519⟩,⟨16436,19383376⟩,⟨17814,20613703⟩,⟨19652,22296723⟩,⟨21590,24110759⟩,⟨24174,26575744⟩,⟨26758,29079453⟩,⟨30205,32462316⟩,⟨32789,35021934⟩,⟨36235,38458707⟩,⟨39681,41915711⟩,⟨44277,46549673⟩,⟨48153,50473237⟩,⟨53322,55722126⟩,⟨58491,60985245⟩,⟨65383,68019025⟩,⟨70551,73302566⟩,⟨77443,80357937⟩,⟨84335,87421535⟩,⟨93525,96850000⟩,⟨98801,102278461⟩,⟨130462,134920488⟩,⟨130862,135332883⟩,⟨131462,135951477⟩]⟩,⟨2259353,2042,11363182,[⟨3467,11990277⟩,⟨5368,13085716⟩,⟨7268,14324193⟩,⟨9803,14919502⟩,⟨10578,15359415⟩,⟨11612,16022081⟩,⟨12645,16750954⟩,⟨14024,17802247⟩,⟨15057,18634841⟩,⟨16436,19792449⟩,⟨17814,20990575⟩,⟨19652,22637791⟩,⟨21590,24420784⟩,⟨24174,26852230⟩,⟨26758,29328962⟩,⟨30205,32683103⟩,⟨32789,35225189⟩,⟨36235,38642506⟩,⟨39681,42083458⟩,⟨44277,46699925⟩,⟨48153,50611344⟩,⟨53322,55846799⟩,⟨58491,61098867⟩,⟨65383,68120640⟩,⟨70551,73396721⟩,⟨77443,80443697⟩,⟨84335,87500274⟩,⟨93525,96920991⟩,⟨98801,102347928⟩,⟨130462,134989786⟩,⟨130862,135402180⟩,⟨131462,136020772⟩]⟩,⟨2582117,2042,12107255,[⟨3467,12696545⟩,⟨5368,13762793⟩,⟨7268,14975727⟩,⟨9803,15615166⟩,⟨10578,16002843⟩,⟨11612,16606803⟩,⟨12645,17286752⟩,⟨14024,18284148⟩,⟨15057,19082950⟩,⟨16436,20202186⟩,⟨17814,21368011⟩,⟨19652,22979319⟩,⟨21590,24731182⟩,⟨24174,27129005⟩,⟨26758,29578697⟩,⟨30205,32904059⟩,⟨32789,35428583⟩,⟨36235,38826413⟩,⟨39681,42251292⟩,⟨44277,46850243⟩,⟨48153,50749506⟩,⟨53322,55971513⟩,⟨58491,61212522⟩,⟨65383,68222280⟩,⟨70551,73490897⟩,⟨77443,80529473⟩,⟨84335,87579027⟩,⟨93525,96991993⟩,⟨98801,102417500⟩,⟨130462,135059163⟩,⟨130862,135471555⟩,⟨131462,136090143⟩]⟩,⟨2904882,2042,12811314,[⟨3467,13363815⟩,⟨5368,14403089⟩,⟨7268,15916789⟩,⟨9803,16312103⟩,⟨10578,16647463⟩,⟨11612,17192604⟩,⟨12645,17823516⟩,⟨14024,18766876⟩,⟨15057,19531794⟩,⟨16436,20612553⟩,⟨17814,21745987⟩,⟨19652,23321289⟩,⟨21590,25041941⟩,⟨24174,27406061⟩,⟨26758,29828656⟩,⟨30205,33125183⟩,⟨32789,35632113⟩,⟨36235,39010428⟩,⟨39681,42419212⟩,⟨44277,47000627⟩,⟨48153,50887721⟩,⟨53322,56096270⟩,⟨58491,61326210⟩,⟨65383,68323946⟩,⟨70551,73585093⟩,⟨77443,80615266⟩,⟨84335,87657794⟩,⟨93525,97063005⟩,⟨98801,102487175⟩,⟨130462,135128617⟩,⟨130862,135541007⟩,⟨131462,136159593⟩]⟩,⟨3227647,2042,13481836,[⟨3467,13998281⟩,⟨5368,15012245⟩,⟨7268,16864386⟩,⟨9803,17010155⟩,⟨10578,17293141⟩,⟨11612,17779375⟩,⟨12645,18361160⟩,⟨14024,19250370⟩,⟨15057,19981324⟩,⟨16436,21023511⟩,⟨17814,22124474⟩,⟨19652,23663680⟩,⟨21590,25353048⟩,⟨24174,27683389⟩,⟨26758,30078831⟩,⟨30205,33346470⟩,⟨32789,35835779⟩,⟨36235,39194549⟩,⟨39681,42587217⟩,⟨44277,47151076⟩,⟨48153,51025989⟩,⟨53322,56221067⟩,⟨58491,61439932⟩,⟨65383,68425636⟩,⟨70551,73679311⟩,⟨77443,80701076⟩,⟨84335,87736574⟩,⟨93525,97134029⟩,⟨98801,102556955⟩,⟨130462,135198150⟩,⟨130862,135610538⟩,⟨131462,136229119⟩]⟩,⟨3550412,2042,14123721,[⟨3467,14604656⟩,⟨5368,15594594⟩,⟨7268,16745513⟩,⟨9803,18435486⟩,⟨10578,18435486⟩,⟨11612,18435486⟩,⟨12645,18899612⟩,⟨14024,19734575⟩,⟨15057,20431496⟩,⟨16436,21435029⟩,⟨17814,22503447⟩,⟨19652,24006477⟩,⟨21590,25664491⟩,⟨24174,27960981⟩,⟨26758,30329217⟩,⟨30205,33567917⟩,⟨32789,36039577⟩,⟨36235,39378774⟩,⟨39681,42755307⟩,⟨44277,47301590⟩,⟨48153,51164310⟩,⟨53322,56345906⟩,⟨58491,61553686⟩,⟨65383,68527352⟩,⟨70551,73773550⟩,⟨77443,80786902⟩,⟨84335,87815368⟩,⟨93525,97205062⟩,⟨98801,102626840⟩,⟨130462,135267761⟩,⟨130862,135680146⟩,⟨131462,136298724⟩]⟩,⟨3873177,2042,14740784,[⟨3467,15186624⟩,⟨5368,16153549⟩,⟨7268,17287018⟩,⟨9803,18954803⟩,⟨10578,18954803⟩,⟨11612,18955474⟩,⟨12645,19438805⟩,⟨14024,20219439⟩,⟨15057,20882270⟩,⟨16436,21847074⟩,⟨17814,22882883⟩,⟨19652,24349662⟩,⟨21590,25976258⟩,⟨24174,28238831⟩,⟨26758,30579810⟩,⟨30205,33789522⟩,⟨32789,36243506⟩,⟨36235,39563103⟩,⟨39681,42923479⟩,⟨44277,47452167⟩,⟨48153,51302683⟩,⟨53322,56470785⟩,⟨58491,61667473⟩,⟨65383,68629092⟩,⟨70551,73867809⟩,⟨77443,80872745⟩,⟨84335,87894176⟩,⟨93525,97276107⟩,⟨98801,102696830⟩,⟨130462,135337450⟩,⟨130862,135749832⟩,⟨131462,136368406⟩]⟩,⟨4195941,2042,15336064,[⟨3467,15747125⟩,⟨5368,16691855⟩,⟨7268,17808981⟩,⟨9803,19456350⟩,⟨10578,19456350⟩,⟨11612,19544648⟩,⟨12645,19978677⟩,⟨14024,20704917⟩,⟨15057,21333605⟩,⟨16436,22259617⟩,⟨17814,23262759⟩,⟨19652,24693218⟩,⟨21590,26288337⟩,⟨24174,28516929⟩,⟨26758,30830604⟩,⟨30205,34011281⟩,⟨32789,36447562⟩,⟨36235,39747533⟩,⟨39681,43091734⟩,⟨44277,47602808⟩,⟨48153,51441108⟩,⟨53322,56595705⟩,⟨58491,61781292⟩,⟨65383,68730857⟩,⟨70551,73962089⟩,⟨77443,80958604⟩,⟨84335,87972996⟩,⟨93525,97347161⟩,⟨98801,102766925⟩,⟨130462,135407217⟩,⟨130862,135819596⟩,⟨131462,136438165⟩]⟩,⟨4518706,2042,15912029,[⟨3467,16288559⟩,⟨5368,17211762⟩,⟨7268,18313462⟩,⟨9803,19941896⟩,⟨10578,19941896⟩,⟨11612,20134487⟩,⟨12645,20519179⟩,⟨14024,21190969⟩,⟨15057,21785472⟩,⟨16436,22672635⟩,⟨17814,23643056⟩,⟨19652,25037133⟩,⟨21590,26600718⟩,⟨24174,28795272⟩,⟨26758,31081596⟩,⟨30205,34233192⟩,⟨32789,36651745⟩,⟨36235,39932064⟩,⟨39681,43260070⟩,⟨44277,47753512⟩,⟨48153,51579584⟩,⟨53322,56720665⟩,⟨58491,61895143⟩,⟨65383,68832647⟩,⟨70551,74056389⟩,⟨77443,81044480⟩,⟨84335,88051830⟩,⟨93525,97418227⟩,⟨98801,102837125⟩,⟨130462,135477063⟩,⟨130862,135889439⟩,⟨131462,136508003⟩]⟩,⟨4841471,2042,16470713,[⟨3467,16812905⟩,⟨5368,17715135⟩,⟨7268,18802177⟩,⟨9803,20513165⟩,⟨10578,20533923⟩,⟨11612,20724933⟩,⟨12645,21060262⟩,⟨14024,21677555⟩,⟨15057,22237836⟩,⟨16436,23086100⟩,⟨17814,24023753⟩,⟨19652,25381392⟩,⟨21590,26913392⟩,⟨24174,29073850⟩,⟨26758,31332780⟩,⟨30205,34455252⟩,⟨32789,36856053⟩,⟨36235,40116695⟩,⟨39681,43428486⟩,⟨44277,47904278⟩,⟨48153,51718112⟩,⟨53322,56845666⟩,⟨58491,62009027⟩,⟨65383,68934462⟩,⟨70551,74150710⟩,⟨77443,81130372⟩,⟨84335,88130678⟩,⟨93525,97489303⟩,⟨98801,102907431⟩,⟨130462,135546987⟩,⟨130862,135959360⟩,⟨131462,136577919⟩]⟩,⟨5164236,2042,17013819,[⟨3467,17321825⟩,⟨5368,18203546⟩,⟨7268,19276581⟩,⟨9803,20870716⟩,⟨10578,21386178⟩,⟨11612,21386178⟩,⟨12645,21601882⟩,⟨14024,22164642⟩,⟨15057,22690669⟩,⟨16436,23499990⟩,⟨17814,24404832⟩,⟨19652,25725980⟩,⟨21590,27226348⟩,⟨24174,29352658⟩,⟨26758,31584153⟩,⟨30205,34677458⟩,⟨32789,37060482⟩,⟨36235,40301423⟩,⟨39681,43596983⟩,⟨44277,48055106⟩,⟨48153,51856690⟩,⟨53322,56970706⟩,⟨58491,62122942⟩,⟨65383,69036301⟩,⟨70551,74245052⟩,⟨77443,81216281⟩,⟨84335,88209539⟩,⟨93525,97560389⟩,⟨98801,102977843⟩,⟨130462,135616991⟩,⟨130862,136029359⟩,⟨131462,136647912⟩]⟩,⟨5487001,2042,17542786,[⟨3467,17816725⟩,⟨5368,18678333⟩,⟨7268,19737917⟩,⟨9803,21316358⟩,⟨10578,21834651⟩,⟨11612,21907451⟩,⟨12645,22144000⟩,⟨14024,22652197⟩,⟨15057,23143943⟩,⟨16436,23914283⟩,⟨17814,24786276⟩,⟨19652,26070886⟩,⟨21590,27539577⟩,⟨24174,29631689⟩,⟨26758,31835709⟩,⟨30205,34899808⟩,⟨32789,37265033⟩,⟨36235,40486248⟩,⟨39681,43765557⟩,⟨44277,48205995⟩,⟨48153,51995318⟩,⟨53322,57095786⟩,⟨58491,62236889⟩,⟨65383,69138164⟩,⟨70551,74339413⟩,⟨77443,81302206⟩,⟨84335,88288413⟩,⟨93525,97631485⟩,⟨98801,103048360⟩,⟨130462,135687073⟩,⟨130862,136099438⟩,⟨131462,136717985⟩]⟩,⟨5809765,2042,18058847,[⟨3467,18298813⟩,⟨5368,19140642⟩,⟨7268,20187258⟩,⟨9803,21750807⟩,⟨10578,22485742⟩,⟨11612,22499436⟩,⟨12645,22686578⟩,⟨14024,23140190⟩,⟨15057,23597631⟩,⟨16436,24328957⟩,⟨17814,25168068⟩,⟨19652,26416096⟩,⟨21590,27853069⟩,⟨24174,29910937⟩,⟨26758,32087444⟩,⟨30205,35122298⟩,⟨32789,37469701⟩,⟨36235,40671167⟩,⟨39681,43934210⟩,⟨44277,48356944⟩,⟨48153,52133996⟩,⟨53322,57220904⟩,⟨58491,62350868⟩,⟨65383,69240051⟩,⟨70551,74433795⟩,⟨77443,81388147⟩,⟨84335,88367301⟩,⟨93525,97702592⟩,⟨98801,103118984⟩,⟨130462,135757234⟩,⟨130862,136169594⟩,⟨131462,136788135⟩]⟩,⟨6132530,2042,18563069,[⟨3467,18769132⟩,⟨5368,19591475⟩,⟨7268,20625541⟩,⟨9803,22174899⟩,⟨10578,22676989⟩,⟨11612,23364411⟩,⟨12645,23364411⟩,⟨14024,23628595⟩,⟨15057,24051714⟩,⟨16436,24743996⟩,⟨17814,25550194⟩,⟨19652,26761601⟩,⟨21590,28166817⟩,⟨24174,30190397⟩,⟨26758,32339355⟩,⟨30205,35344927⟩,⟨32789,37674486⟩,⟨36235,40856182⟩,⟨39681,44102940⟩,⟨44277,48507954⟩,⟨48153,52272724⟩,⟨53322,57346062⟩,⟨58491,62464878⟩,⟨65383,69341963⟩,⟨70551,74528197⟩,⟨77443,81474104⟩,⟨84335,88446201⟩,⟨93525,97773710⟩,⟨98801,103189714⟩,⟨130462,135827475⟩,⟨130862,136239830⟩,⟨131462,136858364⟩]⟩,⟨6455295,2042,19056375,[⟨3467,19228592⟩,⟨5368,20031699⟩,⟨7268,21053582⟩,⟨9803,22589368⟩,⟨10578,23087461⟩,⟨11612,23769553⟩,⟨12645,23773000⟩,⟨14024,24117388⟩,⟨15057,24506168⟩,⟨16436,25159382⟩,⟨17814,25932639⟩,⟨19652,27107389⟩,⟨21590,28480813⟩,⟨24174,30470063⟩,⟨26758,32591439⟩,⟨30205,35567692⟩,⟨32789,37879386⟩,⟨36235,41041289⟩,⟨39681,44271746⟩,⟨44277,48659023⟩,⟨48153,52411501⟩,⟨53322,57471259⟩,⟨58491,62578920⟩,⟨65383,69443899⟩,⟨70551,74622620⟩,⟨77443,81560078⟩,⟨84335,88525115⟩,⟨93525,97844838⟩,⟨98801,103260552⟩,⟨130462,135897794⟩,⟨130862,136310145⟩,⟨131462,136928671⟩]⟩]=true := by decide +kernel
theorem leaf6x8r2p2q6m4a0e1 : Voucher ((10,2,false),true) 8 6 2 6 345000 131462 28180 56357 6455295 4209 126897036559001948335144 := by
  apply voucherBands (v:=6) road6x8r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p2q6m4a0e2 : pageMix ((10,2,false),false) 8 6 345000 131462 6455295 4209 3843 35952169 [⟨4992,35952169⟩,⟨6524,36269045⟩,⟨8056,36836085⟩,⟨10099,37773505⟩,⟨11631,38561803⟩,⟨13674,39691605⟩,⟨15717,40890399⟩,⟨18442,42574727⟩,⟨20020,43588164⟩,⟨20921,44178109⟩,⟨22124,44977844⟩,⟨23025,44977844⟩,⟨24228,44977844⟩,⟨25431,45178970⟩,⟨27035,45683865⟩,⟨29139,46540163⟩,⟨30342,47112647⟩,⟨31946,47955280⟩,⟨33148,48638924⟩,⟨34752,49611962⟩,⟨36355,50645309⟩,⟨38494,52105740⟩,⟨40598,53620021⟩,⟨43404,55739848⟩,⟨46210,57954974⟩,⟨49952,61029209⟩,⟨52758,63408447⟩,⟨56500,66661799⟩,⟨60241,69990333⟩,⟨65231,74525628⟩,⟨65431,74709363⟩,⟨65731,74985227⟩]=true := by decide +kernel
theorem leaf6x8r2p2q6m4a0e2 : Voucher ((10,2,false),false) 8 6 2 6 345000 131462 28180 56357 6455295 4209 126897036559001948335144 := by
  apply voucher (v:=5) road6x8r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x8r2p2q6m4

section UnitAspen6x8r2p3q6m3
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x8r2p3q6m3a0e0 : pageMixBands ((10,3,false),true) 8 6 345000 135509 4978091 4643 [⟨1659363,2369,12425577,[⟨3077,12716076⟩,⟨4022,13190446⟩,⟨6227,14491579⟩,⟨8431,15955941⟩,⟨11371,16640097⟩,⟨13231,17855182⟩,⟨14294,18632906⟩,⟨15713,19739152⟩,⟨18194,21808756⟩,⟨19612,23047792⟩,⟨21504,24747304⟩,⟨23498,26582658⟩,⟨26157,29082870⟩,⟨28815,31626987⟩,⟨32361,35071597⟩,⟨35019,37681826⟩,⟨38565,41192175⟩,⟨42111,44727151⟩,⟨46839,49469047⟩,⟨50827,53488021⟩,⟨56145,58867862⟩,⟨61462,64264556⟩,⟨68553,71482431⟩,⟨73870,76906292⟩,⟨80961,84151673⟩,⟨88052,91407607⟩,⟨97507,101094960⟩,⟨102935,106661399⟩,⟨107588,111443832⟩,⟨135509,140229809⟩]⟩,⟨3318727,2369,17342370,[⟨3077,17492693⟩,⟨4022,17845429⟩,⟨6227,18957773⟩,⟨8431,20265708⟩,⟨11371,22191289⟩,⟨13231,22191289⟩,⟨14294,22584551⟩,⟨15713,23325292⟩,⟨18194,24894841⟩,⟨19612,25905844⟩,⟨21504,27348764⟩,⟨23498,28959207⟩,⟨26157,31213762⟩,⟨28815,33558361⟩,⟨32361,36788582⟩,⟨35019,39266972⟩,⟨38565,42630082⟩,⟨42111,46042891⟩,⟨46839,50650953⟩,⟨50827,54576567⟩,⟨56145,59852701⟩,⟨61462,65163768⟩,⟨68553,72288233⟩,⟨73870,77653875⟩,⟨80961,84833563⟩,⟨88052,92034426⟩,⟨97507,101660848⟩,⟨102935,107197380⟩,⟨107588,111969872⟩,⟨135509,140754108⟩]⟩,⟨4978091,2369,21256160,[⟨3077,21271308⟩,⟨4022,21513932⟩,⟨6227,22478336⟩,⟨8431,23684528⟩,⟨11371,25488893⟩,⟨13231,26713028⟩,⟨14294,26713028⟩,⟨15713,26940055⟩,⟨18194,28004858⟩,⟨19612,28785363⟩,⟨21504,29968746⟩,⟨23498,31351619⟩,⟨26157,33357616⟩,⟨28815,35500411⟩,⟨32361,38513926⟩,⟨35019,40859153⟩,⟨38565,44073656⟩,⟨42111,47363267⟩,⟨46839,51836480⟩,⟨50827,55668100⟩,⟨56145,60839901⟩,⟨61462,66064884⟩,⟨68553,73095501⟩,⟨73870,78402686⟩,⟨80961,85516441⟩,⟨88052,92662053⟩,⟨97507,102227371⟩,⟨102935,107733919⟩,⟨107588,112501424⟩,⟨135509,141282723⟩]⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a0e0 : Voucher ((10,3,false),true) 8 6 3 6 345000 135509 33742 55889 4978091 4643 153716900341192910556387 := by
  apply voucherBands (v:=6) road6x8r2p3q6m3a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p3q6m3a0e1 : pageMix ((10,3,false),false) 8 6 345000 135509 4978091 4643 3545 31807178 [⟨4604,31829658⟩,⟨6018,32192252⟩,⟨7431,32742373⟩,⟨9316,33633403⟩,⟨10729,34376197⟩,⟨12613,35436417⟩,⟨14497,36558685⟩,⟨17011,38133929⟩,⟨17744,38607823⟩,⟨18722,39577927⟩,⟨19700,39577927⟩,⟨21005,39682962⟩,⟨21983,39872124⟩,⟨23287,40232503⟩,⟨24591,40698454⟩,⟨26331,41457410⟩,⟨28613,42646119⟩,⟨29917,43406255⟩,⟨31656,44495985⟩,⟨34699,46574938⟩,⟨36438,47843588⟩,⟨38758,49610449⟩,⟨41040,51418338⟩,⟨44083,53918146⟩,⟨47126,56501423⟩,⟨51184,60050198⟩,⟨54227,62774473⟩,⟨58285,66475326⟩,⟨62343,70239732⟩,⟨67754,75338178⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a0e1 : Voucher ((10,3,false),false) 8 6 3 6 345000 135509 33742 55889 4978091 4643 153716900341192910556387 := by
  apply voucher (v:=5) road6x8r2p3q6m3a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p3q6m3a1e0 : pageMix ((10,3,false),true) 8 6 345000 135509 3982473 4142 2369 18989603 [⟨3077,19085682⟩,⟨4022,19393753⟩,⟨6227,20444483⟩,⟨8431,21708306⟩,⟨11371,23646090⟩,⟨12168,23670558⟩,⟨13231,23854093⟩,⟨14294,24174828⟩,⟨15713,24768454⟩,⟨16776,25310812⟩,⟨18194,26136444⟩,⟨19612,27055451⟩,⟨21504,28394814⟩,⟨23498,29914475⟩,⟨26157,32069889⟩,⟨28815,34333998⟩,⟨32361,37477779⟩,⟨35019,39903045⟩,⟨38565,43206862⟩,⟨42111,46570506⟩,⟨46839,51124743⟩,⟨53818,57950776⟩,⟨57806,61891635⟩,⟨63125,67181511⟩,⟨67113,71167939⟩,⟨72431,76505380⟩,⟨77749,81862787⟩,⟨84840,89030875⟩,⟨92078,96370297⟩,⟨135509,141118393⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a1e0 : Voucher ((10,3,false),true) 8 6 3 6 345000 135509 33742 55889 3982473 4142 156017918751290256935167 := by
  apply voucher (v:=6) road6x8r2p3q6m3a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p3q6m3a1e1 : pageMix ((10,3,false),false) 8 6 345000 135509 3982473 4142 3545 28412908 [⟨4604,28556475⟩,⟨6018,29017070⟩,⟨7431,29632458⟩,⟨9316,30587541⟩,⟨10729,31369767⟩,⟨12613,32476988⟩,⟨14497,33643147⟩,⟨17011,35374271⟩,⟨17744,35377622⟩,⟨18722,35474627⟩,⟨19700,35662992⟩,⟨21005,36034536⟩,⟨21983,36389683⟩,⟨23287,36949649⟩,⟨24591,37593939⟩,⟨26331,38563181⟩,⟨28613,39988572⟩,⟨29917,40867560⟩,⟨31656,42100349⟩,⟨34699,44394625⟩,⟨36438,45769911⟩,⟨38758,47663873⟩,⟨41040,49582506⟩,⟨44083,52211817⟩,⟨47126,54907561⟩,⟨51184,58585128⟩,⟨54227,61393107⟩,⟨58285,65191747⟩,⟨62343,69040999⟩,⟨67754,74236523⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a1e1 : Voucher ((10,3,false),false) 8 6 3 6 345000 135509 33742 55889 3982473 4142 156017918751290256935167 := by
  apply voucher (v:=5) road6x8r2p3q6m3a1e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x8r2p3q6m3

section UnitAspen6x9r2p2q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x9r2p2q6m4a0e0 : pageMixBands ((10,2,true),true) 9 6 345000 132207 6136403 4257 [⟨767049,2143,7503055,[⟨2784,7856442⟩,⟨3639,8907923⟩,⟨5635,9108632⟩,⟨7630,10289296⟩,⟨10291,12398905⟩,⟨11074,13078369⟩,⟨12118,14010303⟩,⟨13162,14965384⟩,⟨14556,16268027⟩,⟨15600,17259488⟩,⟨16993,18598751⟩,⟨18385,19951819⟩,⟨20243,21775544⟩,⟨22201,23714146⟩,⟨24812,26319028⟩,⟨27423,28940545⟩,⟨30906,32456151⟩,⟨33517,35101891⟩,⟨36999,38640388⟩,⟨40481,42187750⟩,⟨45124,46928143⟩,⟨49040,50933146⟩,⟨54263,56282139⟩,⟨59486,61637445⟩,⟨66450,68785099⟩,⟨71672,74148924⟩,⟨78636,81306208⟩,⟨85599,88466143⟩,⟨94885,98019101⟩,⟨132207,136493132⟩]⟩,⟨1534100,2143,10200105,[⟨2784,10489152⟩,⟨3639,10942965⟩,⟨5635,12460074⟩,⟨7630,12746246⟩,⟨10291,14207164⟩,⟨11074,14756011⟩,⟨12118,15540514⟩,⟨13162,16371970⟩,⟨14556,17537664⟩,⟨15600,18442858⟩,⟨16993,19683781⟩,⟨18385,20953684⟩,⟨20243,22684459⟩,⟨22201,24542146⟩,⟨24812,27059201⟩,⟨27423,29609767⟩,⟨30906,33049530⟩,⟨33517,35648820⟩,⟨36999,39135631⟩,⟨40481,42640242⟩,⟨45124,47333938⟩,⟨49040,51306453⟩,⟨54263,56619435⟩,⟨59486,61945070⟩,⟨66450,69060433⟩,⟨71672,74404171⟩,⟨78636,81538823⟩,⟨85599,88679816⟩,⟨94885,98211845⟩,⟨132207,136681412⟩]⟩,⟨2301151,2143,12326374,[⟨2784,12560986⟩,⟨3639,12964476⟩,⟨5635,14098865⟩,⟨7630,15385349⟩,⟨10291,16028375⟩,⟨11074,16445268⟩,⟨12118,17080742⟩,⟨13162,17787193⟩,⟨14556,18814414⟩,⟨15600,19632402⟩,⟨16993,20773958⟩,⟨18385,21959873⟩,⟨20243,23596846⟩,⟨22201,25372941⟩,⟨24812,27801515⟩,⟨27423,30280665⟩,⟨30906,33644154⟩,⟨33517,36196767⟩,⟨36999,39631668⟩,⟨40481,43093369⟩,⟨45124,47740214⟩,⟨49040,51680151⟩,⟨54263,56957035⟩,⟨59486,62252937⟩,⟨66450,69335952⟩,⟨71672,74659570⟩,⟨78636,81771560⟩,⟨85599,88893588⟩,⟨94885,98404665⟩,⟨132207,136870261⟩]⟩,⟨3068201,2143,14154575,[⟨2784,14337715⟩,⟨3639,14696453⟩,⟨5635,15760935⟩,⟨7630,17706154⟩,⟨10291,17858623⟩,⟨11074,18142941⟩,⟨12118,18628545⟩,⟨13162,19209185⟩,⟨14556,20096954⟩,⟨15600,20827092⟩,⟨16993,21868534⟩,⟨18385,22969837⟩,⟨20243,24512330⟩,⟨22201,26206275⟩,⟨24812,28545809⟩,⟨27423,30953134⟩,⟨30906,34239963⟩,⟨33517,36745688⟩,⟨36999,40128472⟩,⟨40481,43547110⟩,⟨45124,48146962⟩,⟨49040,52054233⟩,⟨54263,57294933⟩,⟨59486,62561041⟩,⟨66450,69611652⟩,⟨71672,74915119⟩,⟨78636,82004417⟩,⟨85599,89107459⟩,⟨94885,98597563⟩,⟨132207,137059680⟩]⟩,⟨3835251,2143,15791719,[⟨2784,15924592⟩,⟨3639,16241116⟩,⟨5635,17244439⟩,⟨7630,18425772⟩,⟨10291,20165418⟩,⟨11074,20165418⟩,⟨12118,20182205⟩,⟨13162,20636569⟩,⟨14556,21384265⟩,⟨15600,22026110⟩,⟨16993,22966900⟩,⟨18385,23983114⟩,⟨20243,25430590⟩,⟨22201,27041924⟩,⟨24812,29291938⟩,⟨27423,31627079⟩,⟨30906,34836899⟩,⟨33517,37295543⟩,⟨36999,40626017⟩,⟨40481,44001448⟩,⟨45124,48554169⟩,⟨49040,52428690⟩,⟨54263,57633126⟩,⟨59486,62869382⟩,⟨66450,69887532⟩,⟨71672,75170819⟩,⟨78636,82237393⟩,⟨85599,89321427⟩,⟨94885,98790536⟩,⟨132207,137249672⟩]⟩,⟨4602302,2143,17293001,[⟨2784,17376144⟩,⟨3639,17651812⟩,⟨5635,18598931⟩,⟨7630,19740218⟩,⟨10291,21537065⟩,⟨11074,21555646⟩,⟨12118,21740478⟩,⟨13162,22068313⟩,⟨14556,22675548⟩,⟨15600,23228800⟩,⟨16993,24068548⟩,⟨18385,24999313⟩,⟨20243,26351344⟩,⟨22201,27879687⟩,⟨24812,30039774⟩,⟨27423,32302414⟩,⟨30906,35434909⟩,⟨33517,37846295⟩,⟨36999,41124277⟩,⟨40481,44456368⟩,⟨45124,48961827⟩,⟨49040,52803517⟩,⟨54263,57971608⟩,⟨59486,63177954⟩,⟨66450,70163590⟩,⟨71672,75426667⟩,⟨78636,82470489⟩,⟨85599,89535492⟩,⟨94885,98983586⟩,⟨132207,137440239⟩]⟩,⟨5369353,2143,18691309,[⟨2784,18724952⟩,⟨3639,18960554⟩,⟨5635,19854573⟩,⟨7630,20960153⟩,⟨10291,22609006⟩,⟨11074,23268143⟩,⟨12118,23302442⟩,⟨13162,23503626⟩,⟨14556,23970168⟩,⟨15600,24434627⟩,⟨16993,25173055⟩,⟨18385,26018098⟩,⟨20243,27274347⟩,⟨22201,28719385⟩,⟨24812,30789194⟩,⟨27423,32979055⟩,⟨30906,36033941⟩,⟨33517,38397906⟩,⟨36999,41623227⟩,⟨40481,44911851⟩,⟨45124,49369923⟩,⟨49040,53178705⟩,⟨54263,58310375⟩,⟨59486,63486756⟩,⟨66450,70439825⟩,⟨71672,75682663⟩,⟨78636,82703703⟩,⟨85599,89749654⟩,⟨94885,99176712⟩,⟨132207,137631384⟩]⟩,⟨6136403,2143,20008113,[⟨2784,20008113⟩,⟨3639,20188344⟩,⟨5635,21031340⟩,⟨7630,22104190⟩,⟨10291,23716173⟩,⟨11074,24219147⟩,⟨12118,24906868⟩,⟨13162,24941893⟩,⟨14556,25267614⟩,⟨15600,25643151⟩,⟨16993,26280064⟩,⟨18385,27039180⟩,⟨20243,28199381⟩,⟨22201,29560855⟩,⟨24812,31540089⟩,⟨27423,33656925⟩,⟨30906,36633946⟩,⟨33517,38950340⟩,⟨36999,42122845⟩,⟨40481,45367881⟩,⟨45124,49778447⟩,⟨49040,53554247⟩,⟨54263,58649422⟩,⟨59486,63795783⟩,⟨66450,70716233⟩,⟨71672,75938803⟩,⟨78636,82937033⟩,⟨85599,89963911⟩,⟨94885,99369912⟩,⟨132207,137823109⟩]⟩]=true := by decide +kernel
theorem leaf6x9r2p2q6m4a0e0 : Voucher ((10,2,true),true) 9 6 2 6 345000 132207 28557 57111 6136403 4257 133767441616331683037510 := by
  apply voucherBands (v:=6) road6x9r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p2q6m4a0e1 : pageMixBands ((10,2,false),true) 9 6 345000 132207 6136403 4257 [⟨767049,2143,7464260,[⟨2784,7818575⟩,⟨3639,8844857⟩,⟨5635,9068288⟩,⟨7630,10259718⟩,⟨10291,12377109⟩,⟨11074,13058139⟩,⟨12118,13991841⟩,⟨13162,14948406⟩,⟨14556,16252693⟩,⟨15600,17245190⟩,⟨16993,18585636⟩,⟨18385,19939705⟩,⟨20243,21764548⟩,⟨22201,23704126⟩,⟨24812,26310067⟩,⟨27423,28932441⟩,⟨30906,32448963⟩,⟨33517,35095264⟩,⟨36999,38634385⟩,⟨40481,42182265⟩,⟨45124,46923223⟩,⟨49040,50928620⟩,⟨54263,56278049⟩,⟨59486,61633714⟩,⟨66450,68781759⟩,⟨71672,74145828⟩,⟨78636,81303386⟩,⟨85599,88463550⟩,⟨94885,98016762⟩,⟨132207,136490850⟩]⟩,⟨1534100,2143,10143497,[⟨2784,10433919⟩,⟨3639,10889060⟩,⟨5635,12378805⟩,⟨7630,12686623⟩,⟨10291,14163274⟩,⟨11074,14715292⟩,⟨12118,15503375⟩,⟨13162,16337834⟩,⟨14556,17506854⟩,⟨15600,18414142⟩,⟨16993,19657454⟩,⟨18385,20929375⟩,⟨20243,22662407⟩,⟨22201,24522058⟩,⟨24812,27041244⟩,⟨27423,29593532⟩,⟨30906,33035134⟩,⟨33517,35635551⟩,⟨36999,39123616⟩,⟨40481,42629264⟩,⟨45124,47324092⟩,⟨49040,51297396⟩,⟨54263,56611251⟩,⟨59486,61937606⟩,⟨66450,69053752⟩,⟨71672,74397977⟩,⟨78636,81533178⟩,⟨85599,88674631⟩,⟨94885,98207167⟩,⟨132207,136676836⟩]⟩,⟨2301151,2143,12255604,[⟨2784,12492107⟩,⟨3639,12897275⟩,⟨5635,14034408⟩,⟨7630,15323295⟩,⟨10291,15962244⟩,⟨11074,16383920⟩,⟨12118,17024799⟩,⟨13162,17735785⟩,⟨14556,18768030⟩,⟨15600,19589183⟩,⟨16993,20734345⟩,⟨18385,21923309⟩,⟨20243,23563688⟩,⟨22201,25342746⟩,⟨24812,27774533⟩,⟨27423,30256276⟩,⟨30906,33622536⟩,⟨33517,36176844⟩,⟨36999,39613631⟩,⟨40481,43076890⟩,⟨45124,47725438⟩,⟨49040,51666559⟩,⟨54263,56944754⟩,⟨59486,62241737⟩,⟨66450,69325928⟩,⟨71672,74650277⟩,⟨78636,81763091⟩,⟨85599,88885809⟩,⟨94885,98397648⟩,⟨132207,136863378⟩]⟩,⟨3068201,2143,14071510,[⟨2784,14257084⟩,⟨3639,14617888⟩,⟨5635,15685451⟩,⟨7630,17586125⟩,⟨10291,17770179⟩,⟨11074,18060890⟩,⟨12118,18553723⟩,⟨13162,19140432⟩,⟨14556,20034930⟩,⟨15600,20769307⟩,⟨16993,21815582⟩,⟨18385,22920970⟩,⟨20243,24468026⟩,⟨22201,26165939⟩,⟨24812,28509775⟩,⟨27423,30920571⟩,⟨30906,34211106⟩,⟨33517,36719098⟩,⟨36999,40104403⟩,⟨40481,43525124⟩,⟨45124,48127249⟩,⟨49040,52036101⟩,⟨54263,57278553⟩,⟨59486,62546104⟩,⟨66450,69598284⟩,⟨71672,74902727⟩,⟨78636,81993123⟩,⟨85599,89097085⟩,⟨94885,98588206⟩,⟨132207,137050477⟩]⟩,⟨3835251,2143,15697540,[⟨2784,15833408⟩,⟨3639,16152408⟩,⟨5635,17159197⟩,⟨7630,18343076⟩,⟨10291,20085909⟩,⟨11074,20085909⟩,⟨12118,20088459⟩,⟨13162,20550425⟩,⟨14556,21306554⟩,⟨15600,21953716⟩,⟨16993,22900567⟩,⟨18385,23921906⟩,⟨20243,25375107⟩,⟨22201,26991420⟩,⟨24812,29246831⟩,⟨27423,31586325⟩,⟨30906,34800791⟩,⟨33517,37262276⟩,⟨36999,40595907⟩,⟨40481,43973948⟩,⟨45124,48529516⟩,⟨49040,52406016⟩,⟨54263,57612643⟩,⟨59486,62850704⟩,⟨66450,69870818⟩,⟨71672,75155325⟩,⟨78636,82223274⟩,⟨85599,89308459⟩,⟨94885,98778839⟩,⟨132207,137238136⟩]⟩,⟨4602302,2143,17188542,[⟨2784,17275254⟩,⟨3639,17553820⟩,⟨5635,18504822⟩,⟨7630,19648779⟩,⟨10291,21403907⟩,⟨11074,21432086⟩,⟨12118,21627782⟩,⟨13162,21964749⟩,⟨14556,22582120⟩,⟨15600,23141765⟩,⟨16993,23988804⟩,⟨18385,24925735⟩,⟨20243,26284657⟩,⟨22201,27818992⟩,⟨24812,29985574⟩,⟨27423,32253452⟩,⟨30906,35391537⟩,⟨33517,37806340⟩,⟨36999,41088119⟩,⟨40481,44423347⟩,⟨45124,48932228⟩,⟨49040,52776296⟩,⟨54263,57947020⟩,⟨59486,63155535⟩,⟨66450,70143528⟩,⟨71672,75408071⟩,⟨78636,82453544⟩,⟨85599,89519928⟩,⟨94885,98969548⟩,⟨132207,137426357⟩]⟩,⟨5369353,2143,18577199,[⟨2784,18614994⟩,⟨3639,18853926⟩,⟨5635,19752265⟩,⟨7630,20860661⟩,⟨10291,22512749⟩,⟨11074,23123807⟩,⟨12118,23170781⟩,⟨13162,23382623⟩,⟨14556,23861000⟩,⟨15600,24332927⟩,⟨16993,25079876⟩,⟨18385,25932127⟩,⟨20243,27196433⟩,⟨22201,28648478⟩,⟨24812,30725884⟩,⟨27423,32921872⟩,⟨30906,35983294⟩,⟨33517,38351254⟩,⟨36999,41581015⟩,⟨40481,44873304⟩,⟨45124,49335374⟩,⟨49040,53146935⟩,⟨54263,58281680⟩,⟨59486,63460592⟩,⟨66450,70416414⟩,⟨71672,75660963⟩,⟨78636,82683930⟩,⟨85599,89731494⟩,⟨94885,99160332⟩,⟨132207,137615143⟩]⟩,⟨6136403,2143,19884848,[⟨2784,19884848⟩,⟨3639,20073591⟩,⟨5635,20921359⟩,⟨7630,21997188⟩,⟨10291,23612460⟩,⟨11074,24116365⟩,⟨12118,24805327⟩,⟨13162,24805327⟩,⟨14556,25142693⟩,⟨15600,25526771⟩,⟨16993,26173432⟩,⟨18385,26940799⟩,⟨20243,28110222⟩,⟨22201,29479721⟩,⟨24812,31467655⟩,⟨27423,33591508⟩,⟨30906,36576014⟩,⟨33517,38896983⟩,⟨36999,42074570⟩,⟨40481,45323802⟩,⟨45124,49738945⟩,⟨49040,53517923⟩,⟨54263,58616617⟩,⟨59486,63765874⟩,⟨66450,70689472⟩,⟨71672,75914000⟩,⟨78636,82914433⟩,⟨85599,89943155⟩,⟨94885,99351191⟩,⟨132207,137804496⟩]⟩]=true := by decide +kernel
theorem leaf6x9r2p2q6m4a0e1 : Voucher ((10,2,false),true) 9 6 2 6 345000 132207 28557 57111 6136403 4257 133767441616331683037510 := by
  apply voucherBands (v:=6) road6x9r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p2q6m4a0e2 : pageMix ((10,2,false),false) 9 6 345000 132207 6136403 4257 3963 36994103 [⟨5147,36994103⟩,⟨6727,37326121⟩,⟨8307,37912304⟩,⟨10414,38880329⟩,⟨11994,39694026⟩,⟨14101,40860006⟩,⟨16207,42096454⟩,⟨19017,43834177⟩,⟨20605,44854208⟩,⟨21512,45447929⟩,⟨22723,46252528⟩,⟨23630,46252528⟩,⟨24841,46252528⟩,⟨26051,46456469⟩,⟨27665,46952680⟩,⟨29782,47797638⟩,⟨30992,48363707⟩,⟨32606,49198577⟩,⟨33816,49877123⟩,⟨35430,50843606⟩,⟨37044,51871786⟩,⟨39196,53325387⟩,⟨41313,54834314⟩,⟨44137,56949302⟩,⟨46961,59161533⟩,⟨50727,62234618⟩,⟨53550,64613954⟩,⟨57316,67870669⟩,⟨61081,71204696⟩,⟨66103,75750137⟩]=true := by decide +kernel
theorem leaf6x9r2p2q6m4a0e2 : Voucher ((10,2,false),false) 9 6 2 6 345000 132207 28557 57111 6136403 4257 133767441616331683037510 := by
  apply voucher (v:=5) road6x9r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x9r2p2q6m4

section UnitAspen6x9r2p3q6m3
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x9r2p3q6m3a0e0 : pageMixBands ((10,3,false),true) 9 6 345000 135509 4811585 4639 [⟨1202895,2484,11408059,[⟨3226,11752633⟩,⟨4217,12288338⟩,⟨6528,13856148⟩,⟨8839,14341730⟩,⟨11922,16146357⟩,⟨12715,16719752⟩,⟨13774,17529970⟩,⟨14833,18380966⟩,⟨16245,19565118⟩,⟨18715,21736254⟩,⟨20127,23019251⟩,⟨22010,24765047⟩,⟨23995,26638938⟩,⟨26642,29178107⟩,⟨29289,31751828⟩,⟨32819,35223315⟩,⟨35466,37848482⟩,⟨38996,41371404⟩,⟨42525,44912735⟩,⟨47232,49658829⟩,⟨51202,53677112⟩,⟨56496,59051888⟩,⟨61790,64440973⟩,⟨68850,71644323⟩,⟨74144,77055263⟩,⟨81204,84280796⟩,⟨88263,91513844⟩,⟨97676,101169012⟩,⟨103080,106716140⟩,⟨135509,140138483⟩]⟩,⟨2405792,2484,15797599,[⟨3226,16027152⟩,⟨4217,16457922⟩,⟨6528,17712869⟩,⟨8839,19657238⟩,⟨11922,20058913⟩,⟨12715,20382242⟩,⟨13774,20903982⟩,⟨14833,21508291⟩,⟨16245,22414358⟩,⟨18715,24201620⟩,⟨20127,25308241⟩,⟨22010,26854664⟩,⟨23995,28552841⟩,⟨26642,30899084⟩,⟨29289,33315267⟩,⟨32819,36616728⟩,⟨35466,39136874⟩,⟨38996,42542166⟩,⟨42525,45985608⟩,⟨47232,50624095⟩,⟨51202,54567112⟩,⟨56496,59858085⟩,⟨61790,65177807⟩,⟨68850,72305331⟩,⟨74144,77668926⟩,⟨81204,84840960⟩,⟨88263,92029100⟩,⟨97676,101634511⟩,⟨103080,107157189⟩,⟨135509,140570090⟩]⟩,⟨3608689,2484,19278390,[⟨3226,19400321⟩,⟨4217,19740747⟩,⟨6528,20865495⟩,⟨8839,22207116⟩,⟨11922,24189558⟩,⟨12715,24189558⟩,⟨13774,24304581⟩,⟨14833,24660173⟩,⟨16245,25285502⟩,⟨18715,26684719⟩,⟨20127,27612924⟩,⟨22010,28957632⟩,⟨23995,30478050⟩,⟨26642,32629199⟩,⟨29289,34886174⟩,⟨32819,38015950⟩,⟨35466,40430137⟩,⟨38996,43716841⟩,⟨42525,47061675⟩,⟨47232,51591850⟩,⟨51202,55459167⟩,⟨56496,60665905⟩,⟨61790,65915949⟩,⟨68850,72967347⟩,⟨74144,78283433⟩,⟨81204,85401803⟩,⟨88263,92544913⟩,⟨97676,102100447⟩,⟨103080,107598624⟩,⟨135509,141004626⟩]⟩,⟨4811585,2484,22287479,[⟨3226,22303311⟩,⟨4217,22557655⟩,⟨6528,23568177⟩,⟨8839,24832687⟩,⟨11922,26724561⟩,⟨12715,27239261⟩,⟨13774,27941925⟩,⟨14833,27941925⟩,⟨16245,28171941⟩,⟨18715,29181111⟩,⟨20127,29929752⟩,⟨22010,31071309⟩,⟨23995,32412610⟩,⟨26642,34367119⟩,⟨29289,36463621⟩,⟨32819,39420387⟩,⟨35466,41727839⟩,⟨38996,44895135⟩,⟨42525,48140732⟩,⟨47232,52561966⟩,⟨51202,56353182⟩,⟨56496,61475286⟩,⟨61790,66655357⟩,⟨68850,73630347⟩,⟨74144,78898765⟩,⟨81204,85963312⟩,⟨88263,93061274⟩,⟨97676,102566816⟩,⟨103080,108040439⟩,⟨135509,141442120⟩]⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a0e0 : Voucher ((10,3,false),true) 9 6 3 6 345000 135509 33269 56068 4811585 4639 157601768981635360380606 := by
  apply voucherBands (v:=6) road6x9r2p3q6m3a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p3q6m3a0e1 : pageMix ((10,3,false),false) 9 6 345000 135509 4811585 4639 3675 32969047 [⟨4773,32992530⟩,⟨6237,33367845⟩,⟨7701,33937553⟩,⟨9655,34860856⟩,⟨11119,35630213⟩,⟨13072,36728948⟩,⟨15025,37892031⟩,⟨17630,39523929⟩,⟨19320,40624829⟩,⟨20286,41267561⟩,⟨21575,41267561⟩,⟨22541,41271858⟩,⟨23829,41604307⟩,⟨25117,42039994⟩,⟨26836,42756530⟩,⟨29090,43887598⟩,⟨30378,44614516⟩,⟨32096,45660304⟩,⟨33384,46494057⟩,⟨35102,47663472⟩,⟨36820,48889915⟩,⟨39111,50601017⟩,⟨41365,52355911⟩,⟨44371,54787559⟩,⟨47377,57305118⟩,⟨51386,60770017⟩,⟨54392,63433514⟩,⟨58400,67055460⟩,⟨62408,70743698⟩,⟨67754,75745809⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a0e1 : Voucher ((10,3,false),false) 9 6 3 6 345000 135509 33269 56068 4811585 4639 157601768981635360380606 := by
  apply voucher (v:=5) road6x9r2p3q6m3a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p3q6m3a1e0 : pageMix ((10,3,false),true) 9 6 345000 135509 3849268 4138 2484 19910598 [⟨3226,20011255⟩,⟨4217,20334248⟩,⟨6528,21435281⟩,⟨8839,22760255⟩,⟨11922,24792146⟩,⟨12715,24813788⟩,⟨13774,24986945⟩,⟨14833,25292698⟩,⟨16245,25861727⟩,⟨18715,27183049⟩,⟨20127,28075411⟩,⟨22010,29379582⟩,⟨23995,30864268⟩,⟨26642,32976196⟩,⟨29289,35201167⟩,⟨32819,38296437⟩,⟨35466,40689335⟩,⟨38996,43952219⟩,⟨42525,47277253⟩,⟨47232,51785688⟩,⟨50209,54670699⟩,⟨54180,58550731⟩,⟨58151,62460179⟩,⟨63446,67709259⟩,⟨67416,71666582⟩,⟨72711,76967845⟩,⟨78005,82289620⟩,⟨85065,89413157⟩,⟨92271,96708595⟩,⟨135509,141261079⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a1e0 : Voucher ((10,3,false),true) 9 6 3 6 345000 135509 33269 56068 3849268 4138 160906326858775515119596 := by
  apply voucher (v:=6) road6x9r2p3q6m3a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p3q6m3a1e1 : pageMix ((10,3,false),false) 9 6 345000 135509 3849268 4138 3675 29449876 [⟨4773,29598868⟩,⟨6237,30075663⟩,⟨7701,30713036⟩,⟨9655,31702787⟩,⟨11119,32513038⟩,⟨13072,33660544⟩,⟨15025,34869174⟩,⟨17630,36663261⟩,⟨19320,36755060⟩,⟨20286,36932169⟩,⟨21575,37283897⟩,⟨22541,37621603⟩,⟨23829,38155936⟩,⟨25117,38772743⟩,⟨26836,39703777⟩,⟨29090,41077390⟩,⟨30378,41926578⟩,⟨32096,43119990⟩,⟨33384,44054312⟩,⟨35102,45346208⟩,⟨36820,46683514⟩,⟨39111,48527040⟩,⟨41365,50397645⟩,⟨44371,52964978⟩,⟨47377,55600681⟩,⟨51386,59201238⟩,⟨54392,61953091⟩,⟨58400,65678444⟩,⟨62408,69456580⟩,⟨67754,74561775⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a1e1 : Voucher ((10,3,false),false) 9 6 3 6 345000 135509 33269 56068 3849268 4138 160906326858775515119596 := by
  apply voucher (v:=5) road6x9r2p3q6m3a1e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x9r2p3q6m3

section UnitAspen6x10r2p2q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x10r2p2q6m4a0e0 : pageMixBands ((10,2,true),true) 10 6 345000 134205 5954846 4188 [⟨744355,2261,7912847,[⟨2937,8285585⟩,⟨3839,9393022⟩,⟨5943,9605632⟩,⟨8047,10851002⟩,⟨10853,13075679⟩,⟨11645,13762591⟩,⟨12702,14704813⟩,⟨13758,15669018⟩,⟨15168,16983735⟩,⟨16224,17984329⟩,⟨17634,19336933⟩,⟨19043,20703633⟩,⟨20922,22544349⟩,⟨22903,24502226⟩,⟨25545,27133877⟩,⟨28187,29782885⟩,⟨31710,33334705⟩,⟨34352,36009165⟩,⟨37875,39586204⟩,⟨41398,43172651⟩,⟨46096,47966160⟩,⟨53031,55058400⟩,⟨56994,59117571⟩,⟨62279,64536111⟩,⟨71526,74027541⟩,⟨76810,79455782⟩,⟨83857,86698988⟩,⟨92077,95152159⟩,⟨98242,101499838⟩,⟨134205,138577556⟩]⟩,⟨1488711,2261,10757113,[⟨2937,11062019⟩,⟨3839,11540834⟩,⟨5943,13139669⟩,⟨8047,13441838⟩,⟨10853,14982528⟩,⟨11645,15536934⟩,⟨12702,16328516⟩,⟨13758,17165752⟩,⟨15168,18338975⟩,⟨16224,19249979⟩,⟨17634,20499953⟩,⟨19043,21779506⟩,⟨20922,23522516⟩,⟨22903,25394956⟩,⟨25545,27933506⟩,⟨28187,30507029⟩,⟨31710,33977917⟩,⟨34352,36602652⟩,⟨37875,40124243⟩,⟨41398,43664728⟩,⟨46096,48407925⟩,⟨53031,55442246⟩,⟨56994,59474667⟩,⟨62279,64862846⟩,⟨71526,74311968⟩,⟨76810,79720616⟩,⟨83857,86941540⟩,⟨92077,95373035⟩,⟨98242,101713157⟩,⟨134205,138790468⟩]⟩,⟨2233067,2261,12999533,[⟨2937,13247061⟩,⟨3839,13672796⟩,⟨5943,14868575⟩,⟨8047,16225302⟩,⟨10853,16903160⟩,⟨11645,17323699⟩,⟨12702,17963005⟩,⟨13758,18671849⟩,⟨15168,19701990⟩,⟨16224,20522417⟩,⟨17634,21668671⟩,⟨19043,22860196⟩,⟨20922,24504578⟩,⟨22903,26290844⟩,⟨25545,28735570⟩,⟨28187,31233092⟩,⟨31710,34622566⟩,⟨34352,37197319⟩,⟨37875,40663207⟩,⟨41398,44157546⟩,⟨46096,48850257⟩,⟨53031,55826491⟩,⟨56994,59832097⟩,⟨62279,65189848⟩,⟨71526,74596586⟩,⟨76810,79985610⟩,⟨83857,87184221⟩,⟨92077,95594014⟩,⟨98242,101927467⟩,⟨134205,139004095⟩]⟩,⟨2977423,2261,14927664,[⟨2937,15120939⟩,⟨3839,15499477⟩,⟨5943,16621557⟩,⟨8047,18672368⟩,⟨10853,18833411⟩,⟨11645,19119456⟩,⟨12702,19605631⟩,⟨13758,20185258⟩,⟨15168,21071309⟩,⟨16224,21800488⟩,⟨17634,22842240⟩,⟨19043,23945073⟩,⟨20922,25490103⟩,⟨22903,27189591⟩,⟨25545,29539882⟩,⟨28187,31960949⟩,⟨31710,35268578⟩,⟨34352,37793112⟩,⟨37875,41203061⟩,⟨41398,44651082⟩,⟨46096,49293140⟩,⟨53031,56211128⟩,⟨56994,60189856⟩,⟨62279,65517115⟩,⟨71526,74881392⟩,⟨76810,80250763⟩,⟨83857,87427031⟩,⟨92077,95815097⟩,⟨98242,102142774⟩,⟨134205,139218440⟩]⟩,⟨3721778,2261,16654335,[⟨2937,16794630⟩,⟨3839,17128651⟩,⟨5943,18186256⟩,⟨8047,19432043⟩,⟨10853,21266367⟩,⟨11645,21266367⟩,⟨12702,21266367⟩,⟨13758,21704472⟩,⟨15168,22445800⟩,⟨16224,23083277⟩,⟨17634,24019965⟩,⟨19043,25033608⟩,⟨20922,26478715⟩,⟨22903,28090931⟩,⟨25545,30346267⟩,⟨28187,32690487⟩,⟨31710,35915883⟩,⟨34352,38389981⟩,⟨37875,41743773⟩,⟨41398,45145312⟩,⟨46096,49736562⟩,⟨53031,56596149⟩,⟨56994,60547937⟩,⟨62279,65844642⟩,⟨71526,75166386⟩,⟨76810,80516073⟩,⟨83857,87669968⟩,⟨92077,96036280⟩,⟨98242,102359083⟩,⟨134205,139433507⟩]⟩,⟨4466134,2261,18237749,[⟨2937,18325632⟩,⟨3839,18616567⟩,⟨5943,19614925⟩,⟨8047,20818460⟩,⟨10853,22713007⟩,⟨11645,22729480⟩,⟨12702,22908361⟩,⟨13758,23228369⟩,⟨15168,23824585⟩,⟨16224,24370054⟩,⟨17634,25201279⟩,⟨19043,26125357⟩,⟨20922,27470094⟩,⟨22903,28994633⟩,⟨25545,31154574⟩,⟨28187,33421600⟩,⟨31710,36564415⟩,⟨34352,38987880⟩,⟨37875,42285312⟩,⟨41398,45640218⟩,⟨46096,50180508⟩,⟨53031,56981547⟩,⟨56994,60906336⟩,⟨62279,66172427⟩,⟨71526,75451564⟩,⟨76810,80781539⟩,⟨83857,87913032⟩,⟨92077,96257566⟩,⟨98242,102576402⟩,⟨134205,139649299⟩]⟩,⟨5210490,2261,19712584,[⟨2937,19748298⟩,⟨3839,19996983⟩,⟨5943,20939365⟩,⟨8047,22105226⟩,⟨10853,23843761⟩,⟨11645,24541037⟩,⟨12702,24566133⟩,⟨13758,24756089⟩,⟨15168,25206965⟩,⟨16224,25660227⟩,⟨17634,26385708⟩,⟨19043,27219941⟩,⟨20922,28463957⟩,⟨22903,29900488⟩,⟨25545,31964661⟩,⟨28187,34154192⟩,⟨31710,37214114⟩,⟨34352,39586765⟩,⟨37875,42827649⟩,⟨41398,46135777⟩,⟨46096,50624967⟩,⟨53031,57367316⟩,⟨56994,61265048⟩,⟨62279,66500466⟩,⟨71526,75736926⟩,⟨76810,81047160⟩,⟨83857,88156222⟩,⟨92077,96478953⟩,⟨98242,102794737⟩,⟨134205,139865819⟩]⟩,⟨5954846,2261,21101482,[⟨2937,21101482⟩,⟨3839,21292043⟩,⟨5943,22180640⟩,⟨8047,23311969⟩,⟨10853,25011602⟩,⟨11645,25520071⟩,⟨12702,26227100⟩,⟨13758,26286968⟩,⟨15168,26592384⟩,⟨16224,26953314⟩,⟨17634,27572856⟩,⟨19043,28317037⟩,⟨20922,29460058⟩,⟨22903,30808311⟩,⟨25545,32776399⟩,⟨28187,34888171⟩,⟨31710,37864922⟩,⟨34352,40186594⟩,⟨37875,43370754⟩,⟨41398,46631971⟩,⟨46096,51069925⟩,⟨53031,57753447⟩,⟨56994,61624067⟩,⟨62279,66828755⟩,⟨71526,76022468⟩,⟨76810,81312935⟩,⟨83857,88399536⟩,⟨92077,96700440⟩,⟨98242,103014094⟩,⟨134205,140083071⟩]⟩]=true := by decide +kernel
theorem leaf6x10r2p2q6m4a0e0 : Voucher ((10,2,true),true) 10 6 2 6 345000 134205 28988 57974 5954846 4188 143492426748059554398135 := by
  apply voucherBands (v:=6) road6x10r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x10r2p2q6m4a0e1 : pageMixBands ((10,2,false),true) 10 6 345000 134205 5954846 4188 [⟨744355,2261,7859432,[⟨2937,8233453⟩,⟨3839,9306333⟩,⟨5943,9550160⟩,⟨8047,10810344⟩,⟨10853,13045727⟩,⟨11645,13734711⟩,⟨12702,14679289⟩,⟨13758,15645481⟩,⟨15168,16962413⟩,⟨16224,17964412⟩,⟨17634,19318623⟩,⟨19043,20686691⟩,⟨20922,22528939⟩,⟨22903,24488157⟩,⟨25545,27121272⟩,⟨28187,29771467⟩,⟨31710,33324560⟩,⟨34352,35999803⟩,⟨37875,39577715⟩,⟨41398,43164886⟩,⟨46096,47959188⟩,⟨53031,55052341⟩,⟨56994,59111934⟩,⟨62279,64530953⟩,⟨71526,74023050⟩,⟨76810,79451601⟩,⟨83857,86695158⟩,⟨92077,95148671⟩,⟨98242,101496476⟩,⟨134205,138574198⟩]⟩,⟨1488711,2261,10679075,[⟨2937,10985883⟩,⟨3839,11466538⟩,⟨5943,13027816⟩,⟨8047,13359780⟩,⟨10853,14922140⟩,⟨11645,15480749⟩,⟨12702,16277110⟩,⟨13758,17118374⟩,⟨15168,18296086⟩,⟨16224,19209931⟩,⟨17634,20463160⟩,⟨19043,21745475⟩,⟨20922,23491581⟩,⟨22903,25366728⟩,⟨25545,27908226⟩,⟨28187,30484138⟩,⟨31710,33957587⟩,⟨34352,36583896⟩,⟨37875,40107240⟩,⟨41398,43649179⟩,⟨46096,48393967⟩,⟨53031,55430118⟩,⟨56994,59463385⟩,⟨62279,64852523⟩,⟨71526,74302982⟩,⟨76810,79712249⟩,⟨83857,86933877⟩,⟨92077,95366057⟩,⟨98242,101706404⟩,⟨134205,138783731⟩]⟩,⟨2233067,2261,12901882,[⟨2937,13152023⟩,⟨3839,13580087⟩,⟨5943,14779683⟩,⟨8047,16139757⟩,⟨10853,16812087⟩,⟨11645,17238971⟩,⟨12702,17885497⟩,⟨13758,18600430⟩,⟨15168,19637359⟩,⟨16224,20462084⟩,⟨17634,21613260⟩,⟨19043,22808962⟩,⟨20922,24458023⟩,⟨22903,26248378⟩,⟨25545,28697555⟩,⟨28187,31198681⟩,⟨31710,34592016⟩,⟨34352,37169138⟩,⟨37875,40637667⟩,⟨41398,44134194⟩,⟨46096,48829297⟩,⟨53031,55808284⟩,⟨56994,59815161⟩,⟨62279,65174354⟩,⟨71526,74583100⟩,⟨76810,79973054⟩,⟨83857,87172722⟩,⟨92077,95583544⟩,⟨98242,101917292⟩,⟨134205,138993957⟩]⟩,⟨2977423,2261,14812958,[⟨2937,15009598⟩,⟨3839,15391002⟩,⟨5943,16517371⟩,⟨8047,18506948⟩,⟨10853,18711519⟩,⟨11645,19006047⟩,⟨12702,19501884⟩,⟨13758,20089666⟩,⟨15168,20984814⟩,⟨16224,21719756⟩,⟨17634,22768108⟩,⟨19043,23876543⟩,⟨20922,25427850⟩,⟨22903,27132820⟩,⟨25545,29489077⟩,⟨28187,31914975⟩,⟨31710,35227774⟩,⟨34352,37755480⟩,⟨37875,41168963⟩,⟨41398,44619909⟩,⟨46096,49265167⟩,⟨53031,56186833⟩,⟨56994,60167258⟩,⟨62279,65496443⟩,⟨71526,74863402⟩,⟨76810,80234014⟩,⟨83857,87411693⟩,⟨92077,95801131⟩,⟨98242,102129146⟩,⟨134205,139204880⟩]⟩,⟨3721778,2261,16524195,[⟨2937,16668630⟩,⟨3839,17006083⟩,⟨5943,18068516⟩,⟨8047,19317864⟩,⟨10853,21156643⟩,⟨11645,21156643⟩,⟨12702,21156643⟩,⟨13758,21584619⟩,⟨15168,22337354⟩,⟨16224,22982060⟩,⟨17634,23927032⟩,⟨19043,24947709⟩,⟨20922,26400699⟩,⟨22903,28019799⟩,⟨25545,30282626⟩,⟨28187,32632909⟩,⟨31710,35864794⟩,⟨34352,38342871⟩,⟨37875,41701095⟩,⟨41398,45106302⟩,⟨46096,49701561⟩,⟨53031,56565756⟩,⟨56994,60519670⟩,⟨62279,65818787⟩,⟨71526,75143887⟩,⟨76810,80495128⟩,⟨83857,87650788⟩,⟨92077,96018818⟩,⟨98242,102341972⟩,⟨134205,139416501⟩]⟩,⟨4466134,2261,18093318,[⟨2937,18186134⟩,⟨3839,18481086⟩,⟨5943,19484851⟩,⟨8047,20692126⟩,⟨10853,22529289⟩,⟨11645,22558500⟩,⟨12702,22751907⟩,⟨13758,23084193⟩,⟨15168,23694123⟩,⟨16224,24248289⟩,⟨17634,25089484⟩,⟨19043,26022030⟩,⟨20922,27376260⟩,⟨22903,28909091⟩,⟨25545,31078056⟩,⟨28187,33352385⟩,⟨31710,36503014⟩,⟨34352,38931270⟩,⟨37875,42234035⟩,⟨41398,45593354⟩,⟨46096,50138468⟩,⟨53031,56945048⟩,⟨56994,60872393⟩,⟨62279,66141382⟩,⟨71526,75424552⟩,⟨76810,80756394⟩,⟨83857,87890007⟩,⟨92077,96236604⟩,⟨98242,102555775⟩,⟨134205,139628825⟩]⟩,⟨5210490,2261,19554725,[⟨2937,19596176⟩,⟨3839,19849477⟩,⟨5943,20797875⟩,⟨8047,21967683⟩,⟨10853,23710756⟩,⟨11645,24341218⟩,⟨12702,24383262⟩,⟨13758,24587549⟩,⟨15168,25054441⟩,⟨16224,25517866⟩,⟨17634,26255001⟩,⟨19043,27099139⟩,⟨20922,28354259⟩,⟨22903,29800494⟩,⟨25545,31875228⟩,⟨28187,34073307⟩,⟨31710,37142374⟩,⟨34352,39520632⟩,⟨37875,42767755⟩,⟨41398,46081045⟩,⟨46096,50575875⟩,⟨53031,57324702⟩,⟨56994,61225420⟩,⟨62279,66464225⟩,⟨71526,75705397⟩,⟨76810,81017811⟩,⟨83857,88129349⟩,⟨92077,96454489⟩,⟨98242,102770564⟩,⟨134205,139841855⟩]⟩,⟨5954846,2261,20930872,[⟨2937,20930872⟩,⟨3839,21133212⟩,⟨5943,22028454⟩,⟨8047,23163959⟩,⟨10853,24868216⟩,⟨11645,25377938⟩,⟨12702,26074869⟩,⟨13758,26094036⟩,⟨15168,26417766⟩,⟨16224,26790320⟩,⟨17634,27423200⟩,⟨19043,28178720⟩,⟨20922,29334458⟩,⟨22903,30693829⟩,⟨25545,32674021⟩,⟨28187,34795589⟩,⟨31710,37782820⟩,⟨34352,40110916⟩,⟨37875,43302226⟩,⟨41398,46569356⟩,⟨46096,51013770⟩,⟨53031,57704710⟩,⟨56994,61578749⟩,⟨62279,66787312⟩,⟨71526,75986418⟩,⟨76810,81279378⟩,⟨83857,88368813⟩,⟨92077,96672471⟩,⟨98242,102986342⟩,⟨134205,140055594⟩]⟩]=true := by decide +kernel
theorem leaf6x10r2p2q6m4a0e1 : Voucher ((10,2,false),true) 10 6 2 6 345000 134205 28988 57974 5954846 4188 143492426748059554398135 := by
  apply voucherBands (v:=6) road6x10r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x10r2p2q6m4a0e2 : pageMix ((10,2,false),false) 10 6 345000 134205 5954846 4188 4121 38462230 [⟨5352,38462230⟩,⟨6995,38807773⟩,⟨8637,39416857⟩,⟨10827,40422756⟩,⟨12469,41268153⟩,⟨14659,42479741⟩,⟨16849,43765198⟩,⟨19770,45571180⟩,⟨21366,46595728⟩,⟨22278,47192023⟩,⟨23495,47999331⟩,⟨24407,47999331⟩,⟨25624,47999331⟩,⟨26840,48235191⟩,⟨28463,48710750⟩,⟨30592,49529423⟩,⟨31808,50080711⟩,⟨33431,50897196⟩,⟨36269,52511729⟩,⟨37891,53523992⟩,⟨40055,54958994⟩,⟨42183,56450993⟩,⟨45022,58546390⟩,⟨47860,60741152⟩,⟨51646,63796011⟩,⟨54484,66164399⟩,⟨58270,69409667⟩,⟨62055,72735428⟩,⟨64218,74666909⟩,⟨67102,77272540⟩]=true := by decide +kernel
theorem leaf6x10r2p2q6m4a0e2 : Voucher ((10,2,false),false) 10 6 2 6 345000 134205 28988 57974 5954846 4188 143492426748059554398135 := by
  apply voucher (v:=5) road6x10r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x10r2p2q6m4

section UnitAspen6x10r2p3q6m3
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x10r2p3q6m3a0e0 : pageMix ((10,3,false),true) 10 6 345000 137393 3659115 4335 2584 20707800 [⟨3356,20812671⟩,⟨4386,21148419⟩,⟨6790,22293713⟩,⟨9193,23671360⟩,⟨12399,25784254⟩,⟨13603,25851100⟩,⟨15210,26232806⟩,⟨16816,26860543⟩,⟨18958,27972361⟩,⟨20564,28957934⟩,⟨22706,30422148⟩,⟨24848,32016540⟩,⟨27704,34292171⟩,⟨31451,37464390⟩,⟨33593,39347924⟩,⟨36449,41919392⟩,⟨41447,46544442⟩,⟨44303,49241309⟩,⟨48111,52883261⟩,⟨55138,59707606⟩,⟨59154,63652939⟩,⟨64509,68951727⟩,⟨68524,72947481⟩,⟨73879,78301234⟩,⟨79234,83677687⟩,⟨86374,90874275⟩,⟨94703,99300778⟩,⟨96487,101109281⟩,⟨100950,105688745⟩,⟨137393,143254031⟩]=true := by decide +kernel
theorem leaf6x10r2p3q6m3a0e0 : Voucher ((10,3,false),true) 10 6 3 6 345000 137393 30776 61549 3659115 4335 168858544770885785857128 := by
  apply voucher (v:=6) road6x10r2p3q6m3a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x10r2p3q6m3a0e1 : pageMix ((10,3,false),false) 10 6 345000 137393 3659115 4335 3782 30304517 [⟨4912,30457914⟩,⟨6419,30948724⟩,⟨7925,31604328⟩,⟨9935,32622290⟩,⟨11441,33455647⟩,⟨13451,34636463⟩,⟨15461,35880207⟩,⟨18141,37725665⟩,⟨19846,37815411⟩,⟨20820,37990378⟩,⟨22120,38338860⟩,⟨23094,38673960⟩,⟨24394,39205498⟩,⟨25693,39819449⟩,⟨27426,40746977⟩,⟨29700,42118331⟩,⟨30999,42966739⟩,⟨32732,44160190⟩,⟨34031,45094996⟩,⟨35764,46388572⟩,⟨37496,47727640⟩,⟨39807,49575778⟩,⟨42081,51452460⟩,⟨45113,54029083⟩,⟨48145,56675817⟩,⟨52188,60292794⟩,⟨55219,63057984⟩,⟨59262,66804337⟩,⟨63305,70605138⟩,⟨68696,75741113⟩]=true := by decide +kernel
theorem leaf6x10r2p3q6m3a0e1 : Voucher ((10,3,false),false) 10 6 3 6 345000 137393 30776 61549 3659115 4335 168858544770885785857128 := by
  apply voucher (v:=5) road6x10r2p3q6m3a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x10r2p3q6m3

section UnitAspen6x11r2p2q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x11r2p2q6m4a0e0 : pageMixBands ((10,2,true),true) 11 6 345000 136482 5706486 4113 [⟨713310,2360,8261248,[⟨3065,8649898⟩,⟨4007,9807407⟩,⟨6205,10028949⟩,⟨8402,11329414⟩,⟨11332,13652470⟩,⟨12136,14349554⟩,⟨13208,15304252⟩,⟨14280,16281789⟩,⟨15710,17613163⟩,⟨16782,18627341⟩,⟨18212,19997025⟩,⟨19641,21381076⟩,⟨21548,23246642⟩,⟨23558,25230683⟩,⟨26239,27898200⟩,⟨28919,30582689⟩,⟨32494,34183921⟩,⟨35174,36894893⟩,⟨38749,40522454⟩,⟨42323,44158859⟩,⟨47089,49019524⟩,⟨54125,56212386⟩,⟨58146,60329695⟩,⟨63508,65825713⟩,⟨72890,75453613⟩,⟨78251,80959965⟩,⟨85400,88306868⟩,⟨90612,93665510⟩,⟨92697,95809642⟩,⟨136482,140948492⟩]⟩,⟨1426621,2360,11231150,[⟨3065,11549018⟩,⟨4007,12048943⟩,⟨6205,13718871⟩,⟨8402,14034458⟩,⟨11332,15643318⟩,⟨12136,16205633⟩,⟨13208,17006619⟩,⟨14280,17853936⟩,⟨15710,19039748⟩,⟨16782,19961352⟩,⟨18212,21224783⟩,⟨19641,22518346⟩,⟨21548,24282107⟩,⟨23558,26176910⟩,⟨26239,28746912⟩,⟨28919,31352167⟩,⟨32494,34868218⟩,⟨35174,37526771⟩,⟨38749,41095766⟩,⟨42323,44683563⟩,⟨47089,49490943⟩,⟨54125,56622357⟩,⟨58146,60711249⟩,⟨63508,66174986⟩,⟨72890,75757855⟩,⟨78251,81243333⟩,⟨85400,88566485⟩,⟨90612,93910176⟩,⟨92697,96048800⟩,⟨136482,141184903⟩]⟩,⟨2139932,2360,13572714,[⟨3065,13830697⟩,⟨4007,14275153⟩,⟨6205,15524204⟩,⟨8402,16940838⟩,⟨11332,17648657⟩,⟨12136,18074816⟩,⟨13208,18720416⟩,⟨14280,19436049⟩,⟨15710,20474656⟩,⟨16782,21302657⟩,⟨18212,22458693⟩,⟨19641,23660839⟩,⟨21548,25321819⟩,⟨23558,27126595⟩,⟨26239,29598305⟩,⟨28919,32123768⟩,⟨32494,35554111⟩,⟨35174,38159963⟩,⟨38749,41670111⟩,⟨42323,45209099⟩,⟨47089,49962999⟩,⟨54125,57032780⟩,⟨58146,61093180⟩,⟨63508,66524563⟩,⟨72890,76062314⟩,⟨78251,81526884⟩,⟨85400,88826249⟩,⟨90612,94154971⟩,⟨92697,96288078⟩,⟨136482,141422180⟩]⟩,⟨2853243,2360,15586157,[⟨3065,15787514⟩,⟨4007,16182641⟩,⟨6205,17354671⟩,⟨8402,19495832⟩,⟨11332,19664110⟩,⟨12136,19953476⟩,⟨13208,20442820⟩,⟨14280,21025927⟩,⟨15710,21916294⟩,⟨16782,22649998⟩,⟨18212,23697825⟩,⟨19641,24807860⟩,⟨21548,26365293⟩,⟨23558,28079402⟩,⟨26239,30452165⟩,⟨28919,32897348⟩,⟨32494,36241515⟩,⟨35174,38794407⟩,⟨38749,42245450⟩,⟨42323,45735437⟩,⟨47089,50435676⟩,⟨54125,57443644⟩,⟨58146,61475483⟩,⟨63508,66874440⟩,⟨72890,76366987⟩,⟨78251,81810615⟩,⟨85400,89086160⟩,⟨90612,94399893⟩,⟨92697,96527477⟩,⟨136482,141660326⟩]⟩,⟨3566553,2360,17389276,[⟨3065,17535333⟩,⟨4007,17883930⟩,⟨6205,18988573⟩,⟨8402,20289326⟩,⟨11332,22204608⟩,⟨12136,22204608⟩,⟨13208,22204608⟩,⟨14280,22621957⟩,⟨15710,23363439⟩,⟨16782,24002379⟩,⟨18212,24941418⟩,⟨19641,25958825⟩,⟨21548,27412114⟩,⟨23558,29035033⟩,⟨26239,31308298⟩,⟨28919,33672777⟩,⟨32494,36930350⟩,⟨35174,39430047⟩,⟨38749,42821745⟩,⟨42323,46262553⟩,⟨47089,50908956⟩,⟨54125,57854941⟩,⟨58146,61858150⟩,⟨63508,67224611⟩,⟨72890,76671872⟩,⟨78251,82094525⟩,⟨85400,89346216⟩,⟨90612,94644940⟩,⟨92697,96766996⟩,⟨136482,141899346⟩]⟩,⟨4279864,2360,19042835,[⟨3065,19134183⟩,⟨4007,19437744⟩,⟨6205,20480463⟩,⟨8402,21737081⟩,⟨11332,23715090⟩,⟨12136,23730285⟩,⟨13208,23906084⟩,⟨14280,24222940⟩,⟨15710,24815145⟩,⟨16782,25359012⟩,⟨18212,26188855⟩,⟨19641,27113246⟩,⟨21548,28461926⟩,⟨23558,29993230⟩,⟨26239,32166530⟩,⟨28919,34449938⟩,⟨32494,37620541⟩,⟨35174,40066829⟩,⟨38749,43398962⟩,⟨42323,46790423⟩,⟨47089,51382826⟩,⟨54125,58266663⟩,⟨58146,62241176⟩,⟨63508,67575074⟩,⟨72890,76976968⟩,⟨78251,82378613⟩,⟨85400,89606417⟩,⟨90612,94890114⟩,⟨92697,97006633⟩,⟨136482,142139246⟩]⟩,⟨4993175,2360,20583040,[⟨3065,20619930⟩,⟨4007,20879327⟩,⟨6205,21863541⟩,⟨8402,23080804⟩,⟨11332,24896024⟩,⟨12136,25625576⟩,⟨13208,25644469⟩,⟨14280,25827960⟩,⟨15710,26270663⟩,⟨16782,26719257⟩,⟨18212,27439618⟩,⟨19641,28270708⟩,⟨21548,29514415⟩,⟨23558,30953760⟩,⟨26239,33026703⟩,⟨28919,35228719⟩,⟨32494,38312019⟩,⟨35174,40704702⟩,⟨38749,43977064⟩,⟨42323,47319023⟩,⟨47089,51857269⟩,⟨54125,58678802⟩,⟨58146,62624555⟩,⟨63508,67925824⟩,⟨72890,77282271⟩,⟨78251,82662876⟩,⟨85400,89866760⟩,⟨90612,95135412⟩,⟨92697,97248314⟩,⟨136482,142380028⟩]⟩,⟨5706486,2360,22033528,[⟨3065,22033528⟩,⟨4007,22231800⟩,⟨6205,23159795⟩,⟨8402,24340986⟩,⟨11332,26115567⟩,⟨12136,26631545⟩,⟨13208,27386216⟩,⟨14280,27436312⟩,⟨15710,27729398⟩,⟨16782,28082593⟩,⟨18212,28693279⟩,⟨19641,29430858⟩,⟨21548,30569312⟩,⟨23558,31916419⟩,⟨26239,33888674⟩,⟨28919,36009018⟩,⟨32494,39004717⟩,⟨35174,41343618⟩,⟨38749,44556020⟩,⟨42323,47848329⟩,⟨47089,52332271⟩,⟨54125,59091348⟩,⟨58146,63008280⟩,⟨63508,68276856⟩,⟨72890,77587779⟩,⟨78251,82947313⟩,⟨85400,90127246⟩,⟨90612,95380833⟩,⟨92697,97493293⟩,⟨136482,142621698⟩]⟩]=true := by decide +kernel
theorem leaf6x11r2p2q6m4a0e0 : Voucher ((10,2,true),true) 11 6 2 6 345000 136482 29480 58957 5706486 4113 154586701103223729102670 := by
  apply voucherBands (v:=6) road6x11r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x11r2p2q6m4a0e1 : pageMixBands ((10,2,false),true) 11 6 345000 136482 5706486 4113 [⟨815211,2360,8679379,[⟨3065,9058043⟩,⟨4007,9620993⟩,⟨6205,11096242⟩,⟨8402,11657528⟩,⟨11332,13894094⟩,⟨12136,14574870⟩,⟨13208,15510967⟩,⟨14280,16472744⟩,⟨15710,17786495⟩,⟨16782,18789462⟩,⟨18212,20146273⟩,⟨19641,21519357⟩,⟨21548,23372577⟩,⟨23558,25345792⟩,⟨26239,28001472⟩,⟨28919,30676338⟩,⟨32494,34267220⟩,⟨35174,36971821⟩,⟨38749,40592261⟩,⟨42323,44222753⟩,⟨47089,49076936⟩,⟨54125,56262320⟩,⟨58146,60376170⟩,⟨63508,65868258⟩,⟨72890,75490676⟩,⟨78251,80994486⟩,⟨85400,88338497⟩,⟨90612,93695317⟩,⟨92697,95838779⟩,⟨136482,140977255⟩]⟩,⟨1630424,2360,11842700,[⟨3065,12145459⟩,⟨4007,12630937⟩,⟨6205,14622066⟩,⟨8402,14697167⟩,⟨11332,16130931⟩,⟨12136,16660151⟩,⟨13208,17423381⟩,⟨14280,18238709⟩,⟨15710,19388767⟩,⟨16782,20287637⟩,⟨18212,21524985⟩,⟨19641,22796342⟩,⟨21548,24535135⟩,⟨23558,26408063⟩,⟨26239,28954175⟩,⟨28919,31540032⟩,⟨32494,35035240⟩,⟨35174,37680974⟩,⟨38749,41235651⟩,⟨42323,44811571⟩,⟨47089,49605934⟩,⟨54125,56722344⟩,⟨58146,60804298⟩,⟨63508,66260157⟩,⟨72890,75832037⟩,⟨78251,81312423⟩,⟨85400,88629781⟩,⟨90612,93969825⟩,⟨92697,96107105⟩,⟨136482,141242652⟩]⟩,⟨2445636,2360,14338753,[⟨3065,14575801⟩,⟨4007,15001762⟩,⟨6205,16221103⟩,⟨8402,17758717⟩,⟨11332,18384477⟩,⟨12136,18760675⟩,⟨13208,19349221⟩,⟨14280,20016479⟩,⟨15710,21000987⟩,⟨16782,21794580⟩,⟨18212,22911137⟩,⟨19641,24079678⟩,⟨21548,25702882⟩,⟨23558,27474578⟩,⟨26239,29910185⟩,⟨28919,32406351⟩,⟨32494,35805242⟩,⟨35174,38391761⟩,⟨38749,41880330⟩,⟨42323,45401425⟩,⟨47089,50135729⟩,⟨54125,57182932⟩,⟨58146,61232899⟩,⟨63508,66652436⟩,⟨72890,76173671⟩,⟨78251,81630589⟩,⟨85400,88921250⟩,⟨90612,94244494⟩,⟨92697,96375583⟩,⟨136482,141509140⟩]⟩,⟨3260849,2360,16486810,[⟨3065,16661104⟩,⟨4007,17033304⟩,⟨6205,18171613⟩,⟨8402,19497627⟩,⟨11332,21444813⟩,⟨12136,21444813⟩,⟨13208,21444813⟩,⟨14280,21803226⟩,⟨15710,22621080⟩,⟨16782,23308638⟩,⟨18212,24303496⟩,⟨19641,25368435⟩,⟨21548,26875169⟩,⟨23558,28544885⟩,⟨26239,30869211⟩,⟨28919,33275104⟩,⟨32494,36577110⟩,⟨35174,39104100⟩,⟨38749,42526244⟩,⟨42323,45992281⟩,⟨47089,50666298⟩,⟨54125,57644073⟩,⟨58146,61661965⟩,⟨63508,67045091⟩,⟨72890,76515574⟩,⟨78251,81948982⟩,⟨85400,89212904⟩,⟨90612,94519323⟩,⟨92697,96644213⟩,⟨136482,141776724⟩]⟩,⟨4076061,2360,18411953,[⟨3065,18524630⟩,⟨4007,18845656⟩,⟨6205,19912073⟩,⟨8402,21185252⟩,⟨11332,23066551⟩,⟨12136,23066551⟩,⟨13208,23228000⟩,⟨14280,23596934⟩,⟨15710,24247493⟩,⟨16782,24828533⟩,⟨18212,25701076⟩,⟨19641,26661845⟩,⟨21548,28051442⟩,⟨23558,29618583⟩,⟨26239,31830988⟩,⟨28919,34146109⟩,⟨32494,37350732⟩,⟨35174,39817910⟩,⟨38749,43173339⟩,⟨42323,46584099⟩,⟨47089,51197618⟩,⟨54125,58105754⟩,⟨58146,62091487⟩,⟨63508,67438114⟩,⟨72890,76857742⟩,⟨78251,82267599⟩,⟨85400,89504739⟩,⟨90612,94794309⟩,⟨92697,96912993⟩,⟨136482,142045412⟩]⟩,⟨4891274,2360,20178655,[⟨3065,20230171⟩,⟨4007,20501376⟩,⟨6205,21501053⟩,⟨8402,22728522⟩,⟨11332,24555518⟩,⟨12136,25115729⟩,⟨13208,25176800⟩,⟨14280,25396147⟩,⟨15710,25879054⟩,⟨16782,26353273⟩,⟨18212,27103087⟩,⟨19641,27959280⟩,⟨21548,29231235⟩,⟨23558,30695330⟩,⟨26239,32795285⟩,⟨28919,35019209⟩,⟨32494,38126008⟩,⟨35174,40533119⟩,⟨38749,43821568⟩,⟨42323,47176848⟩,⟨47089,51729668⟩,⟨54125,58567964⟩,⟨58146,62521455⟩,⟨63508,67831502⟩,⟨72890,77200174⟩,⟨78251,82586438⟩,⟨85400,89796756⟩,⟨90612,95069454⟩,⟨92697,97182684⟩,⟨136482,142315209⟩]⟩,⟨5706486,2360,21825315,[⟨3065,21825315⟩,⟨4007,22037964⟩,⟨6205,22974105⟩,⟨8402,24160428⟩,⟨11332,25940699⟩,⟨12136,26458177⟩,⟨13208,27164598⟩,⟨14280,27199774⟩,⟨15710,27514850⟩,⟨16782,27882069⟩,⟨18212,28508881⟩,⟨19641,29260212⟩,⟨21548,30414147⟩,⟨23558,31774823⟩,⟨26239,33761891⟩,⟨28919,35894253⟩,⟨32494,38902841⟩,⟨35174,41249656⟩,⟨38749,44470881⟩,⟨42323,47770494⟩,⟨47089,52262426⟩,⟨54125,59030690⟩,⟨58146,62951861⟩,⟨63508,68225246⟩,⟨72890,77542864⟩,⟨78251,82905497⟩,⟨85400,90088951⟩,⟨90612,95344754⟩,⟨92697,97457202⟩,⟨136482,142586121⟩]⟩]=true := by decide +kernel
theorem leaf6x11r2p2q6m4a0e1 : Voucher ((10,2,false),true) 11 6 2 6 345000 136482 29480 58957 5706486 4113 154586701103223729102670 := by
  apply voucherBands (v:=6) road6x11r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x11r2p2q6m4a0e2 : pageMix ((10,2,false),false) 11 6 345000 136482 5706486 4113 4254 39701391 [⟨5525,39701391⟩,⟨7220,40057899⟩,⟨8915,40686470⟩,⟨11175,41724266⟩,⟨12870,42596753⟩,⟨15130,43846807⟩,⟨17390,45173088⟩,⟨20405,47036851⟩,⟨22018,48071884⟩,⟨22940,48674264⟩,⟨24170,49489378⟩,⟨25091,49489378⟩,⟨26321,49501594⟩,⟨27551,49749661⟩,⟨29191,50215451⟩,⟨31342,51022842⟩,⟨32571,51568793⟩,⟨34211,52379083⟩,⟨37080,53986460⟩,⟨38719,54995849⟩,⟨40906,56428921⟩,⟨43057,57921072⟩,⟨45926,60018693⟩,⟨48795,62219023⟩,⟨52621,65283769⟩,⟨55489,67661865⟩,⟨59315,70922701⟩,⟨63140,74266655⟩,⟨65326,76209692⟩,⟨68241,78832079⟩]=true := by decide +kernel
theorem leaf6x11r2p2q6m4a0e2 : Voucher ((10,2,false),false) 11 6 2 6 345000 136482 29480 58957 5706486 4113 154586701103223729102670 := by
  apply voucher (v:=5) road6x11r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x11r2p2q6m4
end PackP16DuoVoucher

section PackP16RillLane
set_option linter.all false
set_option Elab.async false

section UnitRillLane
section RillProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {z₀ i' : ℕ}

def RillLane (b u r i j : ℕ) :=
  ∀ h L g, h≤1031 → (131071+h)*b≤L → i≤L → L<j → g≤u →
  ∃ a w z₀ t l d c,
    (z₀=w ∧ t=u ∧ Card b u a w l d c ∨ t=r ∧ Rill b u r a w z₀ l d c) ∧
    FundsB b u a w z₀ w t u l d c g L h

def RillPlan (b u : ℕ) :=
  ∀ r,1≤r → 3*r≤u → RillLane b u r (131071*b) ((b+u)*178324+1)

theorem RillLane.plain (hc : Card b u a w l d c)
    (hx : Bevel.Coverage b u a w w w u u l d c i j 0 u) : RillLane b u r i j := by
  intro h L g hh hd hl hr hg
  exact ⟨a,w,w,u,l,d,c,.inl ⟨rfl,rfl,hc⟩,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩

theorem RillLane.trim (hc : Rill b u r a w z₀ l d c)
    (hx : Bevel.Coverage b u a w z₀ w r u l d c i j 0 u) : RillLane b u r i j := by
  intro h L g hh hd hl hr hg
  exact ⟨a,w,z₀,r,l,d,c,.inr ⟨rfl,hc⟩,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩

theorem RillLane.join (p : RillLane b u r i j) (q : RillLane b u r j i') :
    RillLane b u r i i' := by
  intro h L g hh hd hl hr hg
  rcases lt_or_ge L j with he|he
  · exact p h L g hh hd hl he hg
  exact q h L g hh hd he hr hg

theorem ends (hh : PrimeCase fam jets R H) :
    1 ≤ endWeight H ∧ 3*endWeight H≤Raw.index H := by
  constructor
  · have hh' := mem_vars_iff_degreeOf_ne_zero.mpr (Plane.degree_if_partial hh.full.derivative)
    obtain ⟨x,hx,h⟩ := (mem_vars_iff_mem_support 3).mp hh'
    have hz : Finsupp.weight Clipped.tag x ≤ endWeight (toE H) := Finset.le_sup hx
    rw [tag_eq,base_top] at hz
    have := Finsupp.mem_support_iff.mp h
    omega
  suffices endWeight H ≤ Raw.index H / 3 by omega
  refine Finset.sup_le fun x hx => ?_
  have hi : Contact.ord x ≤ Raw.index H := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
  rw [ord_eq] at hi
  rw [tag_eq]
  omega

theorem Trace.haltLane (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : RillPlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178305 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  obtain ⟨a,w,z₀,t,l,d₀,c,hchoice,hfund⟩ := hp _ hl hr D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd'
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178305 ≤ 178324)))) (by omega)
  rw [FundsB,Nat.add_sub_of_le hs] at hfund
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoice with ⟨rfl,rfl,p⟩|⟨rfl,p⟩
  · have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateFullBands hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr hs
    exact rejectBBands hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ escB hijB le_rfl le_rfl hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (Plane.partial_width hh.full.derivative) hq
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateRBands hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr hs
    exact rejectBBands hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ escB hijB (Banner.LabelFleet.reflect_le (l:=0) (Clipped.widen_roof φ)) (Banner.LabelFleet.reflect_le (l:=0) (Clipped.widen_roof φ)) hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

end Pine71.Swell
end
end RillProof
end UnitRillLane

section UnitBrookLane
section BrookProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}


def BrookLane (b u r f q i j : ℕ) :=
  ∀ h L g, h≤1031 → (131071+h)*b≤L → i≤L → L<j → g≤u →
  ∃ a w z₀ p t s l d c,
    (((z₀=w ∧ p=w ∧ t=u ∧ s=u ∧ Card b u a w l d c) ∨
     (p=w ∧ t=r ∧ s=u ∧ StreamCard b u r q a w z₀ l d c)) ∧ FundsB b u a w z₀ p t s l d c g L h) ∨
     (t=r ∧ s=f ∧ Brook b u r f q a w z₀ p l d c) ∧
    FundsBF b u a w z₀ p t s l d c g L h

def BrookPlan (b u : ℕ) :=
  ∀ r f q,1≤r → 3*r≤u → 3≤q → q≤u → 2*f≤q → q≤2*f+r → q≤3*f →
    BrookLane b u r f q (131071*b) ((b+u)*178324+1)

theorem BrookLane.lift (t : RillLane b u r i j) : BrookLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  obtain ⟨a,w,z₀,t,l,d,c,hc,hx⟩ := t h L g hh hd hl hr hg
  refine ⟨a,w,z₀,w,t,u,l,d,c,.inl ⟨?_,hx⟩⟩
  rcases hc with ⟨rfl,rfl,hc⟩|⟨rfl,hc⟩
  · exact .inl ⟨rfl,rfl,rfl,rfl,hc⟩
  exact .inr ⟨rfl,rfl,rfl,hc.toBasics,fun i hi hj => hc.supply i hi (le_min_iff.mp hj).1⟩

theorem BrookLane.short (hc : StreamCard b u r v a w z₀ l d c)
    (hx : Bevel.Coverage b u a w z₀ w r u l d c i j 0 u) (hq : q≤v) :
    BrookLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  have hk : StreamCard b u r q a w z₀ l d c := ⟨hc.toBasics,fun q' hh' ht' =>
    hc.supply q' hh' (ht'.trans (min_le_min le_rfl hq))⟩
  exact ⟨a,w,z₀,w,r,u,l,d,c,.inl ⟨.inr ⟨rfl,rfl,rfl,hk⟩,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩⟩

theorem BrookLane.both (hc : Brook b u r f q a w z₀ p l d c)
    (hx : Bevel.CoverF b u a w z₀ p r f l d c i j 0 u) :
    BrookLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  exact ⟨a,w,z₀,p,r,f,l,d,c,.inr ⟨⟨rfl,rfl,hc⟩,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩⟩

theorem BrookLane.join (p : BrookLane b u r f q i j) (h : BrookLane b u r f q j i') :
    BrookLane b u r f q i i' := by
  intro h' L g hh hd hl hr hg
  rcases lt_or_ge L j with he|he
  · exact p h' L g hh hd hl he hg
  exact h h' L g hh hd he hr hg

theorem brook_span (P : MvPolynomial Coord E) (hn : P≠0) :
    2*DoubleCut.topPair P ≤ Banner.width P ∧
    Banner.width P ≤ 2*DoubleCut.topPair P+endWeight P ∧
    Banner.width P ≤ 3*DoubleCut.topPair P := by
  have ht (x : Shape) (hx : x∈P.support) : x 2+x 3 ≤ DoubleCut.topPair P := by
    rw [←DoubleCut.tag_eq]
    exact Finset.le_sup hx
  have hw (x : Shape) (hx : x∈P.support) : 2*x 2+3*x 3 ≤ Banner.width P := by
    rw [←Banner.tail_eq]
    exact Finset.le_sup hx
  have he (x : Shape) (hx : x∈P.support) : x 3 ≤ endWeight P := by
    rw [←Clipped.tag_eq]
    exact Finset.le_sup hx
  obtain ⟨x,hx,h⟩ := P.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight DoubleCut.tag y)
  change DoubleCut.topPair P = _ at h
  rw [DoubleCut.tag_eq] at h
  obtain ⟨y,hy,h'⟩ := P.support.exists_mem_eq_sup (support_nonempty.mpr hn) Banner.tail
  change Banner.width P = _ at h'
  rw [Banner.tail_eq] at h'
  have := hw x hx
  have := ht y hy
  have := he y hy
  omega

theorem Trace.haltBrook (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : BrookPlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178305 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hw := (Banner.width_bound (toE H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hspan := brook_span (toE H) hh.full.prime.ne_zero
  rw [DoubleCut.base_pair,DoubleCut.base_top] at hspan
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  obtain ⟨a,w,z₀,x,t,s,l,d₀,c,hchoice⟩ := hp _ _ _ hl hr hm hw hspan.1 hspan.2.1 hspan.2.2 D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd'
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178305 ≤ 178324)))) (by omega)
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoice with ⟨⟨rfl,rfl,rfl,rfl,p⟩|⟨rfl,rfl,rfl,p⟩,hfund⟩|⟨⟨rfl,rfl,p⟩,hfund⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateFullBands hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr hs
    exact rejectBBands hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ escB hijB le_rfl le_rfl hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateRBands hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr hs
    exact rejectBBands hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ escB hijB (Banner.LabelFleet.reflect_le (l:=0) (Clipped.widen_roof φ)) (Banner.LabelFleet.reflect_le (l:=0) (Clipped.widen_roof φ)) hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateFlexBands hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr) hs
    exact rejectBBands hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ escB hijB (Banner.LabelFleet.reflect_le (l:=0) (DoubleCut.roof_brook φ p.main)) (Banner.LabelFleet.reflect_le (l:=0) (DoubleCut.roof_brook φ p.main)) hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

end Pine71.Swell
end
end BrookProof
end UnitBrookLane

section UnitShoreLane
section BrookProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}


def ShoreLane (b u r f q i j : ℕ) :=
  ∀ h L g, h≤1031 → (131071+h)*b≤L → i≤L → L<j → g≤u →
  (∃ a w z₀ l d c, (StreamCard b u r q a w z₀ l d c ∨
     (b≤20 ∧ 6≤u ∧ u≤7 ∧ 90000000000≤Timber.fuel b u) ∧ r≤1 ∧ Timber.StreamCard b u r q a w z₀ l d c) ∧
     FundsBF b u a w z₀ w r u l d c g L h) ∨
  ∃ a w z₀ p t s l d c,
    (((z₀=w ∧ p=w ∧ t=u ∧ s=u ∧ Card b u a w l d c) ∨
     (p=w ∧ t=r ∧ s=u ∧ StreamCard b u r q a w z₀ l d c)) ∧ FundsB b u a w z₀ p t s l d c g L h) ∨
     (t=r ∧ s=f ∧ Brook b u r f q a w z₀ p l d c) ∧
    FundsBF b u a w z₀ p t s l d c g L h

def ShorePlan (b u : ℕ) :=
  ∀ r f q,1≤r → 3*r≤u → 3≤q → q≤u → 2*f≤q → q≤2*f+r → q≤3*f →
    ShoreLane b u r f q (131071*b) ((b+u)*178324+1)

theorem ShoreLane.short (hc : StreamCard b u r v a w z₀ l d c)
    (hx : Bevel.CoverF b u a w z₀ w r u l d c i j 0 u) (hq : q≤v) :
    ShoreLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  have hk : StreamCard b u r q a w z₀ l d c := ⟨hc.toBasics,fun q' hh' ht' =>
    hc.supply q' hh' (ht'.trans (min_le_min le_rfl hq))⟩
  exact .inl ⟨a,w,z₀,l,d,c,.inl hk,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩

theorem ShoreLane.line (hc : Timber.StreamCard b u r v a w z₀ l d c)
    (hx : Bevel.CoverF b u a w z₀ w r u l d c i j 0 u) (hq : q≤v)
    (ht : b≤20 ∧ 6≤u ∧ u≤7 ∧ 90000000000≤Timber.fuel b u) (hr' : r≤1) :
    ShoreLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  have hk : Timber.StreamCard b u r q a w z₀ l d c := ⟨hc.toBasics,fun q' hh' ht' =>
    hc.supply q' hh' (ht'.trans (min_le_min le_rfl hq))⟩
  exact .inl ⟨a,w,z₀,l,d,c,.inr ⟨ht,hr',hk⟩,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩

theorem ShoreLane.lift (t : BrookLane b u r f q i j) : ShoreLane b u r f q i j :=
  fun h L g hh hd hl hr hg => .inr (t h L g hh hd hl hr hg)

theorem ShoreLane.join (p : ShoreLane b u r f q i j) (h : ShoreLane b u r f q j i') :
    ShoreLane b u r f q i i' := by
  intro h' L g hh hd hl hr hg
  rcases lt_or_ge L j with he|he
  · exact p h' L g hh hd hl he hg
  exact h h' L g hh hd he hr hg

theorem Trace.haltShore (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : ShorePlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178305 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hw := (Banner.width_bound (toE H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hspan := brook_span (toE H) hh.full.prime.ne_zero
  rw [DoubleCut.base_pair,DoubleCut.base_top] at hspan
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hchoose := hp _ _ _ hl hr hm hw hspan.1 hspan.2.1 hspan.2.2 D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd'
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178305 ≤ 178324)))) (by omega)
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoose with ⟨a,w,z₀,l,d₀,c,p|⟨hx',htop,p⟩,hfund⟩|⟨a,w,z₀,x,t,s,l,d₀,c,hchoice⟩
  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateShoreBands hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr hs
    exact rejectBBands hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ escB hijB (Banner.LabelFleet.reflect_le (l:=0) (Clipped.widen_roof φ)) (Banner.LabelFleet.reflect_le (l:=0) (Clipped.widen_roof φ)) hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateShoreBands hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr hs
    have htop' : endWeight (toE H) ≤ 1 := (DoubleCut.base_top H).le.trans htop
    exact Timber.rejectBBands hh.full table hh.large hh.band (hh.toAtom.short g.seed) hx' htop' hh.mixed hφ hf
      ρ escB hijB (Banner.LabelFleet.reflect_le (l:=0) (Clipped.widen_roof φ)) (Banner.LabelFleet.reflect_le (l:=0) (Clipped.widen_roof φ)) hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  rcases hchoice with ⟨⟨rfl,rfl,rfl,rfl,p⟩|⟨rfl,rfl,rfl,p⟩,hfund⟩|⟨⟨rfl,rfl,p⟩,hfund⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateFullBands hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr hs
    exact rejectBBands hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ escB hijB le_rfl le_rfl hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateRBands hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr hs
    exact rejectBBands hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ escB hijB (Banner.LabelFleet.reflect_le (l:=0) (Clipped.widen_roof φ)) (Banner.LabelFleet.reflect_le (l:=0) (Clipped.widen_roof φ)) hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateFlexBands hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr) hs
    exact rejectBBands hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ escB hijB (Banner.LabelFleet.reflect_le (l:=0) (DoubleCut.roof_brook φ p.main)) (Banner.LabelFleet.reflect_le (l:=0) (DoubleCut.roof_brook φ p.main)) hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

end Pine71.Swell
end
end BrookProof
end UnitShoreLane

section UnitDuoSample
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel



local notation "pd" => MvPolynomial.pderiv

open Pine71.Contact.Triple
theorem second7_ne (ht : Clipped.endWeight H=2) :
    pd 3 (pd 3 H) ≠ 0 := by
  rw [Clipped.endWeight_eq] at ht
  have hx : ∃ x ∈ H.support, 1 < x 3 := by
    by_contra! h
    have := (degreeOf_le_iff.mpr h : H.degreeOf 3 ≤ 1)
    omega
  obtain ⟨x,hx,h⟩ := hx
  have h₂ := (le_degreeOf_of_mem_support 3 hx).trans ht.le
  obtain ⟨y,rfl⟩ := lower_term (show 0<x 3 by omega)
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h h₂
  obtain ⟨z,rfl⟩ := lower_term (show 0<y 3 by omega)
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h₂
  have hz : z 3=0 := by omega
  intro he
  have hzero := congrArg (fun f : Form k => f.coeff z) he
  have hunit : (1:Polynomial k)+1 ≠ 0 := by
    have h₀ : (2:k)≠0 := by
      exact_mod_cast (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr (by decide)
    rw [one_add_one_eq_two,←map_ofNat (Polynomial.C (R:=k))]
    exact Polynomial.C_ne_zero.mpr h₀
  simp only [coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,hz,zero_add,Nat.cast_one,
    Nat.cast_zero,mul_one] at hzero
  exact mul_ne_zero (mem_support_iff.mp hx) hunit hzero

theorem sample15 {σ : Affine.Scheme} (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : 6≤Raw.index H) (hu' : Raw.index H≤7)
    (htop : Clipped.endWeight H=2)
    (hl : 8≤H.totalDegree) (hr : H.totalDegree≤17) (hσ : σ.1.1=10)
    (hplus : Affine.extraIncome H.totalDegree (Raw.index H)<(hits fam jets H).card) :
    ∃ B : Finset K, B ⊆ hits fam jets H ∧
      Affine.budget σ H.totalDegree (Raw.index H)<B.card ∧
      (∀ z ∈ B,eval (jets z) (pd 3 (pd 3 (toE H)))≠0) := by
  let A := hits fam jets H
  have hlo : Affine.extraIncome H.totalDegree (Raw.index H)<A.card := hplus
  obtain ⟨table⟩ := g.table
  let F := pd 3 (pd 3 H)
  have hn : F≠0 := second7_ne htop
  have hw : Raw.index F ≤ 1 := index_lo 3 (index_lo 3 hu')
  let bad := fun z : K => eval (jets z) (toE F)=0
  let B := A.filter bad
  have hbad : B.card ≤ 170000000000000 := by
    by_cases hnB : B.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hnB,card_empty]
      exact Nat.zero_le _
    have hv : toE F ∈ flat.frame E 15 1 := by
      rw [flat_mem,base_degree,base_index]
      exact ⟨(degree_step 3 (degree_step 3 hr)).trans (by decide),hw⟩
    have hd : ¬toE H ∣ toE F := by
      intro hd
      have h := (local_dvd hh.prime hh.degree_pos).mp hd
      have hx := Raw.index_factor hn h
      omega
    have hh' := hh.full.restrict (show B ⊆ A from filter_subset ..) hnB
    have hroot := hh'.intersection table.toSetup hv hd (fun z hz => (mem_filter.mp hz).2)
    have Hpay : Below H.totalDegree (Raw.index H) 15 1 170000000000000 := by
      generalize H.totalDegree = b at hl hr ⊢
      generalize Raw.index H = u at hu hu' ⊢
      interval_cases b <;> interval_cases u <;> decide
    exact Nat.cast_le.mp (hroot.trans (Below.sound Hpay).le)
  refine ⟨A.filter (fun z => ¬bad z),filter_subset ..,?_,fun z hz => ?_⟩
  · have hsum : B.card+(A.filter (fun z => ¬bad z)).card=A.card :=
      card_filter_add_card_filter_not bad
    have hn' : 170000000000000 ≤ Affine.extraIncome H.totalDegree (Raw.index H) := by
      generalize H.totalDegree = b at hl hr ⊢
      generalize Raw.index H = u at hu hu' ⊢
      interval_cases b <;> interval_cases u <;> decide
    rw [Affine.budget,Affine.amount,hσ,if_neg (by decide : ¬30≤10),if_pos (by decide : 10<20)]
    clear * - hsum hn' hlo hbad
    omega
  rw [pderiv_map,pderiv_map]
  exact (mem_filter.mp hz).2
end Pine71.Swell
end
end UnitDuoSample

section UnitDuoStage
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Spire.Third.Cliff

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}




variable {T : Pay}
local notation "alt" => altitude (131071+D.natDegree) H
local notation "sz" => H.totalDegree
local notation "wt" => Raw.index H
local notation "bw" => Banner.width (toE H)
local notation "tp" => Bevel.topPair H

namespace Affine
def Stage (u f m : ℕ) (σ : Scheme) : Prop :=
  if m=0 then σ=((32,0,false),false)
  else if u=6 then ∃ q x : Bool, σ=((10,f,if q=true ∧ f=2 then x else false),q)
  else ∃ q : Bool, σ=bend7 1 q
def Firm (m b u f q a w z p l e c : ℕ) :=
  ∀ σ, Stage u f m σ → Voucher σ b u f q a w z p l e c

theorem basic_cost (b u : ℕ) : budget ((32,0,false),false) b u=extraIncome b u := by
  simp [budget]

theorem onStage (g : Inlet ρ fam R E) (hh : PrimeCase fam jets R H)
    (table : Concrete k fam jets)
    (ht : endWeight H=2)
    (hu : 6≤wt ∧ wt≤7) (hb : sz≤17)
    (hplus : extraIncome sz wt < (hits fam jets H).card)
    (hfast : m≠0 → 8≤sz ∧ (wt=7 → bw=7 ∨ tp=3 ∧ Plane.Lone (toE H) ∧ 7≤(toE H).degreeOf 1))
    (hφ : Banner.principal φ (toE H)) (hff : Fractions φ.toRingHom) :
    ∃ (σ : Scheme) (A : Finset K) (δ' : Derivation ℤ Φ Φ), Stage wt tp m σ ∧
      A⊆hits fam jets H ∧ budget σ sz wt<A.card ∧
      Highway σ φ δ' table.d (toE H) jets A sz wt := by
  by_cases hm : m=0
  · obtain ⟨δ',hd⟩ := Deck.has_shift hφ hff table.d
    exact ⟨((32,0,false),false),hits fam jets H,δ',by simp [Stage,hm],Subset.rfl,by rw [basic_cost];exact hplus,.inl ⟨rfl,rfl,hd⟩⟩
  obtain ⟨hl,hw⟩ := hfast hm
  have he : (toE H).degreeOf 3=2 := (Clipped.endWeight_eq _).symm.trans ((Clipped.base_top H).trans ht)
  have hn : pderiv 3 (pderiv 3 (toE H)) ≠ 0 := by
    rw [pderiv_map,pderiv_map]
    exact base_ne (second7_ne ht)
  have hf := hh.full
  have hp : DoubleCut.topPair (toE H)=tp := SlopeTrim.base_pair H
  rcases (show wt=6 ∨ wt=7 by omega) with hu₆|hu₇
  · rw [hu₆] at hf
    obtain ⟨fast,cut,δ',hpath⟩ := choice 10 (by decide) hp hf table hφ hff he hn hl hb (by intro _ h;omega)
    let σ : Scheme := ((10,tp,if fast=true ∧ tp=2 then cut else false),fast)
    obtain ⟨A,hA,hcard,hsecond⟩ := sample15 (σ:=σ) g hh hu.1 hu.2 ht hl hb rfl hplus
    refine ⟨σ,A,δ',?_,hA,hcard,.inr ⟨hpath,.inl hu₆,hsecond⟩⟩
    rw [Stage,if_neg hm,if_pos hu₆]
    exact ⟨fast,cut,rfl⟩
  rw [hu₇] at hf
  have pick : ∃ (fast : Bool) (δ' : Derivation ℤ Φ Φ), Path (bend7 1 fast) φ δ' table.d (toE H) sz := by
    rcases hw hu₇ with hw|⟨htp,h₁,h₂⟩
    · exact choice7 1 hw hf table hφ hff he hn hl hb
    exact choiceLone 1 h₁ (hp.trans htp) h₂ hf table hφ hff he hn hl hb
  obtain ⟨fast,δ',hpath⟩ := pick
  obtain ⟨A,hA,hcard,hsecond⟩ := sample15 (σ:=bend7 1 fast) g hh hu.1 hu.2 ht hl hb rfl hplus
  refine ⟨bend7 1 fast,A,δ',?_,hA,hcard,.inr ⟨hpath,.inr hu₇,hsecond⟩⟩
  rw [Stage,if_neg hm,if_neg (by omega : ¬wt=6)]
  exact ⟨fast,rfl⟩
end Affine
end Pine71.Swell
end
end
end UnitDuoStage

section UnitWillowLane
section BrookProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}


def PoleShape (r f q : ℕ) :=
  ∀ i j : ℕ, 2*i+3*j=q → i+j≤f → j≤r → j=r ∧ 0 < i

theorem leadingPole (P : MvPolynomial Coord E) (hn : P≠0)
    (hp : PoleShape (endWeight P) (DoubleCut.topPair P) (Banner.width P)) :
    ∃ ν ∈ P.support, ν 3=P.degreeOf 3 ∧ 0<ν 2 := by
  obtain ⟨x,hx,he⟩ := P.support.exists_mem_eq_sup (support_nonempty.mpr hn) Banner.tail
  have he' : Banner.tail x=Banner.width P := he.symm
  rw [Banner.tail_eq] at he'
  have hf : x 2 + x 3 ≤ DoubleCut.topPair P := by
    rw [←DoubleCut.tag_eq]; exact Finset.le_sup hx
  have ht : x 3 ≤ endWeight P := by
    rw [←Clipped.tag_eq];exact Finset.le_sup hx
  have hw : endWeight P=P.degreeOf 3 := by
    rw [degreeOf_eq_sup,endWeight,weightedTotalDegree]
    exact Finset.sup_congr rfl fun y _ => Clipped.tag_eq y
  obtain ⟨h₁,h₂⟩ := hp _ _ he' hf ht
  exact ⟨x,hx,h₁.trans hw,h₂⟩

def GroveLane (b u r f q i j : ℕ) :=
  ∀ h L g, h≤1031 → (131071+h)*b≤L → i≤L → L<j → g≤u →
  (∃ a w l d c, PoleShape r f q ∧ Willow b u q a w l d c ∧
    FundsB b u a w w w u u l d c g L h) ∨
  ∃ a w z₀ p t s l d c,
    (((z₀=w ∧ p=w ∧ t=u ∧ s=u ∧ Card b u a w l d c) ∨
     (p=w ∧ t=r ∧ s=u ∧ StreamCard b u r q a w z₀ l d c)) ∧ FundsB b u a w z₀ p t s l d c g L h) ∨
     (t=r ∧ s=f ∧ Brook b u r f q a w z₀ p l d c) ∧
    FundsBF b u a w z₀ p t s l d c g L h

def GrovePlan (b u : ℕ) :=
  ∀ r f q,1≤r → 3*r≤u → 3≤q → q≤u → 2*f≤q → q≤2*f+r → q≤3*f →
    GroveLane b u r f q (131071*b) ((b+u)*178324+1)

theorem GroveLane.willow (hc : Willow b u q a w l d c)
    (hx : Bevel.Coverage b u a w w w u u l d c i j 0 u)
    (hh' : PoleShape r f q) : GroveLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  exact .inl ⟨a,w,l,d,c,hh',hc,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩

theorem GroveLane.lift (t : BrookLane b u r f q i j) : GroveLane b u r f q i j :=
  fun h L g hh hd hl hr hg => .inr (t h L g hh hd hl hr hg)

theorem GroveLane.join (p : GroveLane b u r f q i j) (h : GroveLane b u r f q j i') :
    GroveLane b u r f q i i' := by
  intro h' L g hh hd hl hr hg
  rcases lt_or_ge L j with he|he
  · exact p h' L g hh hd hl he hg
  exact h h' L g hh hd he hr hg

theorem Trace.haltGrove (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (h₅ : Raw.index H≠5) (hp : GrovePlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178305 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hw := (Banner.width_bound (toE H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hspan := brook_span (toE H) hh.full.prime.ne_zero
  rw [DoubleCut.base_pair,DoubleCut.base_top] at hspan
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hchoose := hp _ _ _ hl hr hm hw hspan.1 hspan.2.1 hspan.2.2 D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd'
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178305 ≤ 178324)))) (by omega)
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoose with ⟨a,w,l,d₀,c,hshape,p,hfund⟩|⟨a,w,z₀,x,t,s,l,d₀,c,hchoice⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateFullBands hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr hs
    have hh₀ := leadingPole (toE H) hh.full.prime.ne_zero (by
      rw [DoubleCut.base_pair,DoubleCut.base_top];exact hshape)
    exact rejectWillow hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh₀ h₅ hφ hf
      ρ escB hijB le_rfl le_rfl hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  rcases hchoice with ⟨⟨rfl,rfl,rfl,rfl,p⟩|⟨rfl,rfl,rfl,p⟩,hfund⟩|⟨⟨rfl,rfl,p⟩,hfund⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateFullBands hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr hs
    exact rejectBBands hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ escB hijB le_rfl le_rfl hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateRBands hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr hs
    exact rejectBBands hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ escB hijB (Banner.LabelFleet.reflect_le (l:=0) (Clipped.widen_roof φ)) (Banner.LabelFleet.reflect_le (l:=0) (Clipped.widen_roof φ)) hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateFlexBands hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr) hs
    exact rejectBBands hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ escB hijB (Banner.LabelFleet.reflect_le (l:=0) (DoubleCut.roof_brook φ p.main)) (Banner.LabelFleet.reflect_le (l:=0) (DoubleCut.roof_brook φ p.main)) hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

end Pine71.Swell
end
end BrookProof
end UnitWillowLane

section UnitWindCard
set_option autoImplicit false
noncomputable section
namespace Pine71.Swell
open Finset Contact Biv Clipped Koala73.Geometry.HalyardP16
open scoped Classical
variable {a b u w z r v l e c t q i j x : ℕ} {xs : List Node}


def windCheck (a w z b u r q i x c : ℕ) (xs : List Node) :=
  match (rillPlan a w z b u r q).scaled w u ((q+1)/2) 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

structure Wind (b u r q a w z l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∃ f : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementR r a w z b u q t*f t)≤(l+1)*c ∧
      ∀ t≤w,Bands (fun j k => Mixed b u a w j e ((q+1)/2) t k) 0 (l+1) (f t)

theorem windCard (h : pageMix b u a w l e i x xs=true)
    (ha : fitsTest a w z=true) (ht : fitsTest (a-b) (w-u) (z-r)=true)
    (ok : 1 ≤ r ∧ r ≤ z ∧ u ≤ 2*b ∧ u ≤ w ∧ b ≤ a ∧ 3≤q ∧ q≤u)
    (hc : windCheck a w z b u r q i x c xs=true) :
    Wind b u r q a w z l e c := by
  obtain ⟨hr,hz,hd,hu',hb,hq,hu⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',oneBand (g:= incrementR r a w z b u q) (good:= fun t j r => Mixed b u a w j e ((q+1)/2) t r) (bdr u ((q+1)/2) i x xs) ?_ (fun t ht => bdr_mix ha'.positive (by omega) ht hc')⟩
  unfold windCheck at hc
  split at hc
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (rillPlan_sound (fits_sound ha) (fits_sound ht) hu hr hz hd hu' hb hq)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hc)


theorem windCardBands {bands : List LabelChain} (h : pageMixBands b u a w l e bands=true)
    (ha : fitsTest a w z=true) (ht : fitsTest (a-b) (w-u) (z-r)=true)
    (ok : 1 ≤ r ∧ r ≤ z ∧ u ≤ 2*b ∧ u ≤ w ∧ b ≤ a ∧ 3≤q ∧ q≤u)
    (hc : bandsCheck (rillPlan a w z b u r q) w u ((q+1)/2) l c bands=true) :
    Wind b u r q a w z l e c := by
  obtain ⟨hr,hz,hd,hu',hb,hq,hu⟩ := ok
  obtain ⟨ha',hval⟩ := pageBands_basic h
  refine ⟨ha',?_⟩
  exact bands_sound (good:= fun t j r => Mixed b u a w j e ((q+1)/2) t r)
    (rillPlan_sound (fits_sound ha) (fits_sound ht) hu hr hz hd hu' hb hq) (by omega)
    (fun p ht => hval p ht ((q+1)/2) (by omega)) hc

end Pine71.Swell
end
end UnitWindCard

section UnitHarvestLane
section BrookProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}


def GardenLane (b u r f q i j : ℕ) :=
  ∀ h L g, h≤1031 → (131071+h)*b≤L → i≤L → L<j → g≤u →
  (∃ a w z₀ p l d c, Harvest.Brook b u r f q a w z₀ p l d c ∧
    FundsBF b u a w z₀ p r f l d c g L h) ∨
  (∃ a w l d c, PoleShape r f q ∧ Willow b u q a w l d c ∧
    FundsB b u a w w w u u l d c g L h) ∨
  ∃ a w z₀ p t s l d c,
    (((z₀=w ∧ p=w ∧ t=u ∧ s=u ∧ Card b u a w l d c) ∨
     (p=w ∧ t=r ∧ s=u ∧ StreamCard b u r q a w z₀ l d c)) ∧ FundsB b u a w z₀ p t s l d c g L h) ∨
     (t=r ∧ s=f ∧ Brook b u r f q a w z₀ p l d c) ∧
    FundsBF b u a w z₀ p t s l d c g L h

def GardenPlan (b u : ℕ) :=
  ∀ r f q,1≤r → 3*r≤u → 3≤q → q≤u → 2*f≤q → q≤2*f+r → q≤3*f →
    GardenLane b u r f q (131071*b) ((b+u)*178324+1)

theorem GardenLane.willow (hc : Willow b u q a w l d c)
    (hx : Bevel.Coverage b u a w w w u u l d c i j 0 u)
    (hh' : PoleShape r f q) : GardenLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  exact .inr (.inl ⟨a,w,l,d,c,hh',hc,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩)

theorem GardenLane.lift (t : BrookLane b u r f q i j) : GardenLane b u r f q i j :=
  fun h L g hh hd hl hr hg => .inr (.inr (t h L g hh hd hl hr hg))

theorem GardenLane.extra (hc : Harvest.Brook b u r f q a w z₀ p l d c)
    (hx : Bevel.CoverF b u a w z₀ p r f l d c i j 0 u) :
    GardenLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  exact .inl ⟨a,w,z₀,p,l,d,c,hc,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩

theorem GardenLane.join (p : GardenLane b u r f q i j) (h : GardenLane b u r f q j i') :
    GardenLane b u r f q i i' := by
  intro h' L g hh hd hl hr hg
  rcases lt_or_ge L j with he|he
  · exact p h' L g hh hd hl he hg
  exact h h' L g hh hd he hr hg

theorem Trace.haltGarden (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hextra : Harvest.budget H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (h₅ : Raw.index H≠5) (hp : GardenPlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178305 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hw := (Banner.width_bound (toE H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hspan := brook_span (toE H) hh.full.prime.ne_zero
  rw [DoubleCut.base_pair,DoubleCut.base_top] at hspan
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hchoose := hp _ _ _ hl hr hm hw hspan.1 hspan.2.1 hspan.2.2 D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd'
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178305 ≤ 178324)))) (by omega)
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoose with ⟨a,w,z₀,x,l,d₀,c,p,hfund⟩|hchoose
  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateFlexBands hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr) hs
    exact Harvest.rejectBBands hh.full table hextra hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ escB hijB (Banner.LabelFleet.reflect_le (l:=0) (DoubleCut.roof_brook φ p.main)) (Banner.LabelFleet.reflect_le (l:=0) (DoubleCut.roof_brook φ p.main)) hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  rcases hchoose with ⟨a,w,l,d₀,c,hshape,p,hfund⟩|⟨a,w,z₀,x,t,s,l,d₀,c,hchoice⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateFullBands hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr hs
    have hh₀ := leadingPole (toE H) hh.full.prime.ne_zero (by
      rw [DoubleCut.base_pair,DoubleCut.base_top];exact hshape)
    exact rejectWillow hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh₀ h₅ hφ hf
      ρ escB hijB le_rfl le_rfl hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  rcases hchoice with ⟨⟨rfl,rfl,rfl,rfl,p⟩|⟨rfl,rfl,rfl,p⟩,hfund⟩|⟨⟨rfl,rfl,p⟩,hfund⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateFullBands hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr hs
    exact rejectBBands hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ escB hijB le_rfl le_rfl hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateRBands hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr hs
    exact rejectBBands hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ escB hijB (Banner.LabelFleet.reflect_le (l:=0) (Clipped.widen_roof φ)) (Banner.LabelFleet.reflect_le (l:=0) (Clipped.widen_roof φ)) hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,jB,hjlB,rB,hmixB,iB,hijB,escB⟩ := Bevel.interpolateFlexBands hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr) hs
    exact rejectBBands hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ escB hijB (Banner.LabelFleet.reflect_le (l:=0) (DoubleCut.roof_brook φ p.main)) (Banner.LabelFleet.reflect_le (l:=0) (DoubleCut.roof_brook φ p.main)) hjlB p.toBasics hmixB τ.short he
      (fun y hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

end Pine71.Swell
end
end BrookProof
end UnitHarvestLane

section UnitWillow8x13p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x13p7k0 : List Node := [⟨775,4820219⟩,⟨1014,4897569⟩,⟨1571,5161757⟩,⟨2127,5479401⟩,⟨2870,5950965⟩,⟨2894,5967428⟩,⟨2895,5967428⟩,⟨3257,6001546⟩,⟨3478,6057727⟩,⟨3774,6164763⟩,⟨4291,6417992⟩,⟨4586,6591112⟩,⟨4981,6847564⟩,⟨5670,7345903⟩,⟨6063,7652060⟩,⟨6589,8080594⟩,⟨6933,8370332⟩,⟨7796,9224734⟩,⟨8765,10202467⟩,⟨10058,11514393⟩,⟨11350,12830704⟩,⟨13074,14592495⟩,⟨16090,17683354⟩,⟨20112,21814462⟩]
theorem card_Willow8x13p7k0 : Willow 13 8 7 39500 15084 166034 357 38658573812733351364 := by
  have hp : pageMix 13 8 39500 15084 166034 357 597 4796438 ns_Willow8x13p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x13p7k0_0 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 38658573812733351364 1703923 2762857 0 8 :=
  agree (xs:=[⟨35058,532,1844145,57918460711694817,0⟩,⟨35060,532,1970964,57926559982297296,0⟩,⟨35051,515,2034315,58639001980195620,0⟩,⟨35246,516,2097667,59393881383583645,0⟩,⟨35269,503,2161018,60136631798834887,0⟩,⟨35461,504,2224370,60888225332260447,0⟩,⟨35550,504,2256046,61262715374451426,0⟩,⟨35640,504,2287721,61643328048111981,0⟩,⟨35570,492,2319397,62008089958707442,0⟩,⟨35658,492,2351072,62382660674533884,0⟩,⟨35759,493,2382748,62757812258230914,0⟩,⟨35847,493,2414423,63134500139303379,0⟩,⟨35935,493,2446099,63514191419578510,0⟩,⟨35994,491,2477775,63890631437757962,0⟩,⟨35938,481,2509450,64256020041949369,0⟩,⟨36038,482,2541126,64629242251400459,0⟩,⟨36124,482,2572802,65005482481138895,0⟩,⟨36225,483,2604478,65384991019981803,0⟩,⟨36311,483,2636153,65763432332505546,0⟩,⟨36214,471,2667829,66130651209589048,0⟩,⟨36298,471,2699505,66504693470961276,0⟩,⟨36397,472,2731181,66876836996844376,0⟩,⟨36481,472,2762856,67253092354287936,0⟩]) (by decide +kernel)

private theorem pass_Willow8x13p7k0_1 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 38658573812733351364 2762857 3364696 0 8 :=
  agree (xs:=[⟨36581,473,2794532,67631356235825951,0⟩,⟨36666,473,2826207,68014363119186350,0⟩,⟨36571,462,2857883,68380617702297358,0⟩,⟨36653,462,2889558,68752303445284478,0⟩,⟨36735,462,2921234,69126722451047013,0⟩,⟨36834,463,2952910,69502966111961845,0⟩,⟨36917,463,2984586,69884236631129580,0⟩,⟨36844,454,3016261,70252847190126880,0⟩,⟨36908,453,3047937,70626946004586118,0⟩,⟨36988,453,3079613,70997292382587918,0⟩,⟨37069,453,3111289,71374727678888644,0⟩,⟨37168,454,3142964,71754520931238391,0⟩,⟨37249,454,3174640,72134293274064375,0⟩,⟨37129,443,3206316,72501266705340874,0⟩,⟨37226,444,3237992,72873772520334464,0⟩,⟨37305,444,3269667,73247519716230134,0⟩,⟨37384,444,3301343,73624369038666425,0⟩,⟨37482,445,3333019,74002052993700539,0⟩,⟨37561,445,3364695,74380567640410118,0⟩]) (by decide +kernel)

private theorem pass_Willow8x13p7k0_2 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 38658573812733351364 3364696 3744805 0 8 :=
  agree (xs:=[⟨37447,435,3396370,74745488550836430,0⟩,⟨37525,435,3428046,75121612508572963,0⟩,⟨37622,436,3459722,75496918308080804,0⟩,⟨37700,436,3491398,75875348890064152,0⟩,⟨37777,436,3523073,76250968308962524,0⟩,⟨37653,426,3554749,76622474228643291,0⟩,⟨37749,427,3586425,76994735961346099,0⟩,⟨37825,427,3618101,77368428631969053,0⟩,⟨37922,428,3649776,77746434045799919,0⟩,⟨37998,428,3681452,78122400092760809,0⟩,⟨38074,428,3713128,78500519467113135,0⟩,⟨36641,357,3744804,78789589306888896,0⟩]) (by decide +kernel)

theorem edge_Willow8x13p7k0 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 38658573812733351364 1703923 3744805 0 8 :=
  (Coverage.join pass_Willow8x13p7k0_0 (Coverage.join pass_Willow8x13p7k0_1 pass_Willow8x13p7k0_2))
end Pine71.Bevel
end UnitWillow8x13p7

section UnitWillow8x13p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x13p8k0 : List Node := [⟨775,4820219⟩,⟨1014,4897569⟩,⟨1571,5161757⟩,⟨2127,5479401⟩,⟨2870,5950965⟩,⟨2894,5967428⟩,⟨2895,5967428⟩,⟨3257,6001546⟩,⟨3478,6057727⟩,⟨3774,6164763⟩,⟨4291,6417992⟩,⟨4586,6591112⟩,⟨4981,6847564⟩,⟨5670,7345903⟩,⟨6063,7652060⟩,⟨6589,8080594⟩,⟨6933,8370332⟩,⟨7796,9224734⟩,⟨8765,10202467⟩,⟨10058,11514393⟩,⟨11350,12830704⟩,⟨13074,14592495⟩,⟨16090,17683354⟩,⟨20112,21814462⟩]
theorem card_Willow8x13p8k0 : Willow 13 8 8 39500 15084 166034 357 37253269768020253277 := by
  have hp : pageMix 13 8 39500 15084 166034 357 597 4796438 ns_Willow8x13p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x13p8k0_0 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 37253269768020253277 1703923 2889559 0 8 :=
  agree (xs:=[⟨35060,532,1970964,57926559982297296,0⟩,⟨35062,516,2034316,58638599446978751,0⟩,⟨35246,516,2097667,59393881383583645,0⟩,⟨35269,503,2161018,60136631798834887,0⟩,⟨35461,504,2224370,60888225332260447,0⟩,⟨35640,504,2287721,61643328048111981,0⟩,⟨35570,492,2319397,62008089958707442,0⟩,⟨35658,492,2351072,62382660674533884,0⟩,⟨35847,493,2414423,63134500139303379,0⟩,⟨35949,494,2446099,63516152492155092,0⟩,⟨36037,494,2477775,63894964467536021,0⟩,⟨35953,482,2509451,64259435496832934,0⟩,⟨36038,482,2541126,64629242251400459,0⟩,⟨36139,483,2572802,65008785220512117,0⟩,⟨36225,483,2604478,65384991019981803,0⟩,⟨36311,483,2636153,65763432332505546,0⟩,⟨36214,471,2667829,66130651209589048,0⟩,⟨36298,471,2699505,66504693470961276,0⟩,⟨36397,472,2731181,66876836996844376,0⟩,⟨36481,472,2762856,67253092354287936,0⟩,⟨36581,473,2794532,67631356235825951,0⟩,⟨36666,473,2826207,68014363119186350,0⟩,⟨36571,462,2857883,68380617702297358,0⟩,⟨36653,462,2889558,68752303445284478,0⟩]) (by decide +kernel)

private theorem pass_Willow8x13p8k0_1 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 37253269768020253277 2889559 3491399 0 8 :=
  agree (xs:=[⟨36735,462,2921234,69126722451047013,0⟩,⟨36834,463,2952910,69502966111961845,0⟩,⟨36917,463,2984586,69884236631129580,0⟩,⟨36844,454,3016261,70252847190126880,0⟩,⟨36908,453,3047937,70626946004586118,0⟩,⟨36988,453,3079613,70997292382587918,0⟩,⟨37069,453,3111289,71374727678888644,0⟩,⟨37168,454,3142964,71754520931238391,0⟩,⟨37249,454,3174640,72134293274064375,0⟩,⟨37129,443,3206316,72501266705340874,0⟩,⟨37226,444,3237992,72873772520334464,0⟩,⟨37305,444,3269667,73247519716230134,0⟩,⟨37384,444,3301343,73624369038666425,0⟩,⟨37482,445,3333019,74002052993700539,0⟩,⟨37561,445,3364695,74380567640410118,0⟩,⟨37447,435,3396370,74745488550836430,0⟩,⟨37525,435,3428046,75121612508572963,0⟩,⟨37622,436,3459722,75496918308080804,0⟩,⟨37700,436,3491398,75875348890064152,0⟩]) (by decide +kernel)

private theorem pass_Willow8x13p8k0_2 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 37253269768020253277 3491399 3744805 0 8 :=
  agree (xs:=[⟨37777,436,3523073,76250968308962524,0⟩,⟨37653,426,3554749,76622474228643291,0⟩,⟨37749,427,3586425,76994735961346099,0⟩,⟨37825,427,3618101,77368428631969053,0⟩,⟨37922,428,3649776,77746434045799919,0⟩,⟨37998,428,3681452,78122400092760809,0⟩,⟨38074,428,3713128,78500519467113135,0⟩,⟨36641,357,3744804,78789589306888896,0⟩]) (by decide +kernel)

theorem edge_Willow8x13p8k0 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 37253269768020253277 1703923 3744805 0 8 :=
  (Coverage.join pass_Willow8x13p8k0_0 (Coverage.join pass_Willow8x13p8k0_1 pass_Willow8x13p8k0_2))
end Pine71.Bevel
end UnitWillow8x13p8

section UnitWillow8x14p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x14p7k0 : List Node := [⟨800,4969900⟩,⟨1046,5049605⟩,⟨1620,5321840⟩,⟨2193,5649126⟩,⟨2959,6135192⟩,⟨2984,6153008⟩,⟨2985,6153008⟩,⟨3352,6186030⟩,⟨3577,6242489⟩,⟨3877,6349742⟩,⟨4402,6604403⟩,⟨4702,6779021⟩,⟨5102,7036830⟩,⟨5501,7316722⟩,⟨6035,7718929⟩,⟨6635,8199766⟩,⟨6735,8282330⟩,⟨7961,9493503⟩,⟨8945,10483750⟩,⟨10258,11813370⟩,⟨11570,13148125⟩,⟨13321,14935590⟩,⟨16384,18072336⟩,⟨20468,22265224⟩]
theorem card_Willow8x14p7k0 : Willow 14 8 7 39500 15351 162523 353 41839595845830992321 := by
  have hp : pageMix 14 8 39500 15351 162523 353 616 4945165 ns_Willow8x14p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x14p7k0_0 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 41839595845830992321 1834994 3080789 0 8 :=
  agree (xs:=[⟨35072,531,1979137,60018385718369901,0⟩,⟨35362,523,2108860,61620123280586377,0⟩,⟨35391,510,2173655,62414917438618462,0⟩,⟨35577,510,2238450,63221532872204970,0⟩,⟨35776,511,2303245,64035602295661784,0⟩,⟨35799,499,2368041,64823811803987290,0⟩,⟨35981,499,2432836,65631974871181031,0⟩,⟨36086,500,2465234,66039361304008235,0⟩,⟨36177,500,2497631,66447581487536016,0⟩,⟨36181,488,2530029,67222772818817192,0⟩,⟨36183,488,2562426,67231811704760155,0⟩,⟨36287,489,2594824,67639155303991720,0⟩,⟨36376,489,2627222,68043112691686993,0⟩,⟨36313,479,2659620,68441296008506498,0⟩,⟨36400,479,2692017,68840756421541965,0⟩,⟨36472,478,2724415,69241296654897580,0⟩,⟨36559,478,2756812,69642912924485215,0⟩,⟨36662,479,2789210,70050236202360256,0⟩,⟨36749,479,2821607,70454005190367958,0⟩,⟨36641,467,2854005,70847097738376271,0⟩,⟨36726,467,2886403,71246430968383904,0⟩,⟨36828,468,2918801,71650963818871769,0⟩,⟨36913,468,2951198,72053058653283892,0⟩,⟨36998,468,2983595,72457904921564651,0⟩,⟨36980,462,3015993,72858986629038777,0⟩,⟨36995,458,3048390,73256264383876408,0⟩,⟨37078,458,3080788,73654503195703573,0⟩]) (by decide +kernel)

private theorem pass_Willow8x14p7k0_1 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 41839595845830992321 3080789 3696344 0 8 :=
  agree (xs:=[⟨37162,458,3113186,74060546789423821,0⟩,⟨37263,459,3145584,74463540489016169,0⟩,⟨37347,459,3177981,74872367664733094,0⟩,⟨37229,448,3210379,75262637736047634,0⟩,⟨37329,449,3242776,75663582738831968,0⟩,⟨37411,449,3275174,76065453110507047,0⟩,⟨37493,449,3307571,76471181168835829,0⟩,⟨37594,450,3339969,76877855879796191,0⟩,⟨37541,443,3372367,77275503704957621,0⟩,⟨37564,440,3404765,77674028390465051,0⟩,⟨37644,440,3437162,78073425766750481,0⟩,⟨37724,440,3469560,78476329720121491,0⟩,⟨37824,441,3501957,78880501579316851,0⟩,⟨37884,440,3534355,79285547040312211,0⟩,⟨37782,431,3566752,79681303295737014,0⟩,⟨37861,431,3599150,80083899347383457,0⟩,⟨37960,432,3631548,80485478508042733,0⟩,⟨38038,432,3663946,80885726000345285,0⟩,⟨38138,433,3696343,81293038022438475,0⟩]) (by decide +kernel)

private theorem pass_Willow8x14p7k0_2 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 41839595845830992321 3696344 3923129 0 8 :=
  agree (xs:=[⟨38026,424,3728741,81690847149973886,0⟩,⟨38082,423,3761139,82089450454271060,0⟩,⟨38159,423,3793537,82490709011443023,0⟩,⟨38258,424,3825934,82894224657419637,0⟩,⟨38335,424,3858332,83298248139443166,0⟩,⟨38413,424,3890730,83708471934366043,0⟩,⟨36909,353,3923128,84014034069887098,0⟩]) (by decide +kernel)

theorem edge_Willow8x14p7k0 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 41839595845830992321 1834994 3923129 0 8 :=
  (Coverage.join pass_Willow8x14p7k0_0 (Coverage.join pass_Willow8x14p7k0_1 pass_Willow8x14p7k0_2))
end Pine71.Bevel
end UnitWillow8x14p7

section UnitWillow8x14p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x14p8k0 : List Node := [⟨800,4969900⟩,⟨1046,5049605⟩,⟨1620,5321840⟩,⟨2193,5649126⟩,⟨2959,6135192⟩,⟨2984,6153008⟩,⟨2985,6153008⟩,⟨3352,6186030⟩,⟨3577,6242489⟩,⟨3877,6349742⟩,⟨4402,6604403⟩,⟨4702,6779021⟩,⟨5102,7036830⟩,⟨5501,7316722⟩,⟨6035,7718929⟩,⟨6635,8199766⟩,⟨6735,8282330⟩,⟨7961,9493503⟩,⟨8945,10483750⟩,⟨10258,11813370⟩,⟨11570,13148125⟩,⟨13321,14935590⟩,⟨16384,18072336⟩,⟨20468,22265224⟩]
theorem card_Willow8x14p8k0 : Willow 14 8 8 39500 15351 162523 353 40360297240538287407 := by
  have hp : pageMix 14 8 39500 15351 162523 353 616 4945165 ns_Willow8x14p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x14p8k0_0 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 40360297240538287407 1834994 3210380 0 8 :=
  agree (xs:=[⟨35072,531,1979144,60018385718369901,0⟩,⟨35423,528,2108860,61645718401140701,0⟩,⟨35391,510,2173655,62414917438618462,0⟩,⟨35577,510,2238450,63221532872204970,0⟩,⟨35776,511,2303245,64035602295661784,0⟩,⟨35799,499,2368041,64823811803987290,0⟩,⟨35981,499,2432836,65631974871181031,0⟩,⟨36177,500,2497631,66447581487536016,0⟩,⟨36183,488,2562426,67231811704760155,0⟩,⟨36376,489,2627222,68043112691686993,0⟩,⟨36313,479,2659620,68441296008506498,0⟩,⟨36400,479,2692017,68840756421541965,0⟩,⟨36559,478,2756812,69642912924485215,0⟩,⟨36662,479,2789210,70050236202360256,0⟩,⟨36749,479,2821607,70454005190367958,0⟩,⟨36641,467,2854005,70847097738376271,0⟩,⟨36726,467,2886403,71246430968383904,0⟩,⟨36828,468,2918801,71650963818871769,0⟩,⟨36913,468,2951198,72053058653283892,0⟩,⟨37015,469,2983596,72458931250141035,0⟩,⟨37101,469,3015993,72868548256329554,0⟩,⟨36995,458,3048391,73256264383876408,0⟩,⟨37078,458,3080788,73654503195703573,0⟩,⟨37180,459,3113186,74063330007762377,0⟩,⟨37263,459,3145584,74463540489016169,0⟩,⟨37347,459,3177981,74872367664733094,0⟩,⟨37229,448,3210379,75262637736047634,0⟩]) (by decide +kernel)

private theorem pass_Willow8x14p8k0_1 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 40360297240538287407 3210380 3858333 0 8 :=
  agree (xs:=[⟨37329,449,3242777,75663582738831968,0⟩,⟨37411,449,3275174,76065453110507047,0⟩,⟨37493,449,3307571,76471181168835829,0⟩,⟨37594,450,3339969,76877855879796191,0⟩,⟨37541,443,3372367,77275503704957621,0⟩,⟨37564,440,3404765,77674028390465051,0⟩,⟨37644,440,3437162,78073425766750481,0⟩,⟨37724,440,3469560,78476329720121491,0⟩,⟨37824,441,3501957,78880501579316851,0⟩,⟨37884,440,3534355,79285547040312211,0⟩,⟨37782,431,3566752,79681303295737014,0⟩,⟨37861,431,3599150,80083899347383457,0⟩,⟨37960,432,3631548,80485478508042733,0⟩,⟨38038,432,3663946,80885726000345285,0⟩,⟨38138,433,3696343,81293038022438475,0⟩,⟨38026,424,3728741,81690847149973886,0⟩,⟨38082,423,3761139,82089450454271060,0⟩,⟨38159,423,3793537,82490709011443023,0⟩,⟨38258,424,3825934,82894224657419637,0⟩,⟨38335,424,3858332,83298248139443166,0⟩]) (by decide +kernel)

private theorem pass_Willow8x14p8k0_2 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 40360297240538287407 3858333 3923129 0 8 :=
  agree (xs:=[⟨38413,424,3890730,83708471934366043,0⟩,⟨36909,353,3923128,84014034069887098,0⟩]) (by decide +kernel)

theorem edge_Willow8x14p8k0 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 40360297240538287407 1834994 3923129 0 8 :=
  (Coverage.join pass_Willow8x14p8k0_0 (Coverage.join pass_Willow8x14p8k0_1 pass_Willow8x14p8k0_2))
end Pine71.Bevel
end UnitWillow8x14p8

section UnitWillow8x16p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x16p7k0 : List Node := [⟨779,4842152⟩,⟨1019,4919868⟩,⟨1578,5184955⟩,⟨2137,5504241⟩,⟨2883,5977625⟩,⟨2907,5994234⟩,⟨2908,5994234⟩,⟨3293,6032715⟩,⟨3527,6095114⟩,⟨3840,6212974⟩,⟨4387,6489884⟩,⟨4700,6678776⟩,⟨5118,6956923⟩,⟨5665,7355475⟩,⟨6396,7932912⟩,⟨6639,8135348⟩,⟨8100,9594291⟩,⟨9126,10629333⟩,⟨10495,12018271⟩,⟨11864,13413022⟩,⟨13690,15279098⟩,⟨16885,18553530⟩,⟨18710,20427132⟩,⟨21145,22929264⟩]
theorem card_Willow8x16p7k0 : Willow 16 8 7 39500 15859 174783 344 46352385612619239275 := by
  have hp : pageMix 16 8 39500 15859 174783 344 600 4818156 ns_Willow8x16p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x16p7k0_0 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 46352385612619239275 2097136 3670629 0 8 :=
  agree (xs:=[⟨35799,525,2249141,67606891209273664,0⟩,⟨36199,525,2384651,69472778776189964,0⟩,⟨36216,512,2452334,70350167349079095,0⟩,⟨36411,512,2520017,71279210055672591,0⟩,⟨36414,499,2587700,72170857410494204,0⟩,⟨36618,500,2655383,73092404189176583,0⟩,⟨36622,488,2723066,73995514260990264,0⟩,⟨36808,488,2790749,74916135672402427,0⟩,⟨37010,489,2858432,75845666534199748,0⟩,⟨37012,478,2926115,76740151659755077,0⟩,⟨37194,478,2993798,77662697837224253,0⟩,⟨37184,467,3061481,78567944231089676,0⟩,⟨37380,468,3129164,79488198647498215,0⟩,⟨37576,469,3196847,80414018507226555,0⟩,⟨37550,458,3264530,81313755794313313,0⟩,⟨37743,459,3332213,82233667910929676,0⟩,⟨37840,455,3399896,83153364477945136,0⟩,⟨37895,449,3467579,84056976904254156,0⟩,⟨38086,450,3535262,84981735494153236,0⟩,⟨38032,439,3602945,85885408664086860,0⟩,⟨38220,440,3670628,86804877125582255,0⟩]) (by decide +kernel)

private theorem pass_Willow8x16p7k0_1 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 46352385612619239275 3670629 4279777 0 8 :=
  agree (xs:=[⟨38387,440,3738311,87728376319317367,0⟩,⟨38360,431,3805994,88629177243160413,0⟩,⟨38546,432,3873677,89551282021944727,0⟩,⟨38509,423,3941360,90460238821789234,0⟩,⟨38693,424,4009043,91378520470886145,0⟩,⟨38878,425,4076726,92306152964500438,0⟩,⟨38804,415,4144409,93204434671697630,0⟩,⟨38986,416,4212092,94125138090343852,0⟩,⟨39169,417,4279776,95056023611860298,0⟩]) (by decide +kernel)

theorem edge_Willow8x16p7k0 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 46352385612619239275 2097136 4279777 0 8 :=
  (Coverage.join pass_Willow8x16p7k0_0 pass_Willow8x16p7k0_1)
end Pine71.Bevel
end UnitWillow8x16p7

section UnitWillow8x16p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x16p8k0 : List Node := [⟨779,4842152⟩,⟨1019,4919868⟩,⟨1578,5184955⟩,⟨2137,5504241⟩,⟨2883,5977625⟩,⟨2907,5994234⟩,⟨2908,5994234⟩,⟨3293,6032715⟩,⟨3527,6095114⟩,⟨3840,6212974⟩,⟨4387,6489884⟩,⟨4700,6678776⟩,⟨5118,6956923⟩,⟨5665,7355475⟩,⟨6396,7932912⟩,⟨6639,8135348⟩,⟨8100,9594291⟩,⟨9126,10629333⟩,⟨10495,12018271⟩,⟨11864,13413022⟩,⟨13690,15279098⟩,⟨16885,18553530⟩,⟨18710,20427132⟩,⟨21145,22929264⟩]
theorem card_Willow8x16p8k0 : Willow 16 8 8 39500 15859 174783 344 44671518415651770640 := by
  have hp : pageMix 16 8 39500 15859 174783 344 600 4818156 ns_Willow8x16p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x16p8k0_0 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 44671518415651770640 2097136 3738312 0 8 :=
  agree (xs:=[⟨36199,525,2384651,69472778776189964,0⟩,⟨36411,512,2520017,71279210055672591,0⟩,⟨36428,500,2587700,72170857410494204,0⟩,⟨36618,500,2655383,73092404189176583,0⟩,⟨36622,488,2723066,73995514260990264,0⟩,⟨36808,488,2790749,74916135672402427,0⟩,⟨37010,489,2858432,75845666534199748,0⟩,⟨37012,478,2926115,76740151659755077,0⟩,⟨37194,478,2993798,77662697837224253,0⟩,⟨37184,467,3061481,78567944231089676,0⟩,⟨37380,468,3129164,79488198647498215,0⟩,⟨37576,469,3196847,80414018507226555,0⟩,⟨37550,458,3264530,81313755794313313,0⟩,⟨37743,459,3332213,82233667910929676,0⟩,⟨37840,455,3399896,83153364477945136,0⟩,⟨37895,449,3467579,84056976904254156,0⟩,⟨38086,450,3535262,84981735494153236,0⟩,⟨38032,439,3602945,85885408664086860,0⟩,⟨38220,440,3670628,86804877125582255,0⟩,⟨38387,440,3738311,87728376319317367,0⟩]) (by decide +kernel)

private theorem pass_Willow8x16p8k0_1 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 44671518415651770640 3738312 4279777 0 8 :=
  agree (xs:=[⟨38360,431,3805994,88629177243160413,0⟩,⟨38546,432,3873677,89551282021944727,0⟩,⟨38509,423,3941360,90460238821789234,0⟩,⟨38693,424,4009043,91378520470886145,0⟩,⟨38878,425,4076726,92306152964500438,0⟩,⟨38804,415,4144409,93204434671697630,0⟩,⟨38986,416,4212092,94125138090343852,0⟩,⟨39169,417,4279776,95056023611860298,0⟩]) (by decide +kernel)

theorem edge_Willow8x16p8k0 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 44671518415651770640 2097136 4279777 0 8 :=
  (Coverage.join pass_Willow8x16p8k0_0 pass_Willow8x16p8k0_1)
end Pine71.Bevel
end UnitWillow8x16p8

section UnitWillow8x17p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x17p7k0 : List Node := [⟨802,4983431⟩,⟨1049,5063435⟩,⟨1624,5336074⟩,⟨2199,5664430⟩,⟨2967,6151694⟩,⟨2992,6169504⟩,⟨2993,6169504⟩,⟨3384,6207306⟩,⟨3623,6270424⟩,⟨3942,6389612⟩,⟨4499,6669782⟩,⟨4817,6860625⟩,⟨5243,7142698⟩,⟨5800,7546846⟩,⟨6544,8132521⟩,⟨7287,8841157⟩,⟨8279,9833160⟩,⟨9324,10886372⟩,⟨10718,12299681⟩,⟨12111,13718140⟩,⟨13970,15617197⟩,⟨17222,18949158⟩,⟨19081,20857302⟩,⟨21560,23404264⟩]
theorem card_Willow8x17p7k0 : Willow 17 8 7 39500 16170 172111 350 50340837328421665350 := by
  have hp : pageMix 17 8 39500 16170 172111 350 618 4958680 ns_Willow8x17p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x17p7k0_0 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 50340837328421665350 2228207 3905085 0 8 :=
  agree (xs:=[⟨36197,525,2384140,72209572211981387,0⟩,⟨36590,524,2522546,74214458835844293,0⟩,⟨36724,506,2660800,76130918182869399,0⟩,⟨36749,495,2729927,77101283831307158,0⟩,⟨36942,495,2799054,78092914944107066,0⟩,⟨37134,495,2868180,79089658992609734,0⟩,⟨37125,483,2937307,80048213955095586,0⟩,⟨37330,484,3006434,81044335966746934,0⟩,⟨37308,472,3075561,82015120877127782,0⟩,⟨37509,473,3144688,83002535499726958,0⟩,⟨37711,474,3213815,84000621598181957,0⟩,⟨37690,463,3282942,84965691616183834,0⟩,⟨37889,464,3352069,85959559276252642,0⟩,⟨37855,453,3421195,86930640308524074,0⟩,⟨38051,454,3490322,87918600081677286,0⟩,⟨38248,455,3559449,88918115286679817,0⟩,⟨38218,445,3628576,89882557325898425,0⟩,⟨38412,446,3697703,90874171051679930,0⟩,⟨38350,435,3766830,91848122865215516,0⟩,⟨38541,436,3835957,92835105057313261,0⟩,⟨38733,437,3905084,93833021976255253,0⟩]) (by decide +kernel)

private theorem pass_Willow8x17p7k0_1 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 50340837328421665350 3905085 4458101 0 8 :=
  agree (xs:=[⟨38677,427,3974211,94800453837974843,0⟩,⟨38866,428,4043338,95791423506613636,0⟩,⟨38986,426,4112465,96786416037551481,0⟩,⟨39009,420,4181592,97755238167112262,0⟩,⟨39196,421,4250719,98746664074383838,0⟩,⟨39139,412,4319846,99719231869029867,0⟩,⟨39299,412,4388973,100704965367467726,0⟩,⟨39459,412,4458100,101699681404589086,0⟩]) (by decide +kernel)

theorem edge_Willow8x17p7k0 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 50340837328421665350 2228207 4458101 0 8 :=
  (Coverage.join pass_Willow8x17p7k0_0 pass_Willow8x17p7k0_1)
end Pine71.Bevel
end UnitWillow8x17p7

section UnitWillow8x17p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x17p8k0 : List Node := [⟨802,4983431⟩,⟨1049,5063435⟩,⟨1624,5336074⟩,⟨2199,5664430⟩,⟨2967,6151694⟩,⟨2992,6169504⟩,⟨2993,6169504⟩,⟨3384,6207306⟩,⟨3623,6270424⟩,⟨3942,6389612⟩,⟨4499,6669782⟩,⟨4817,6860625⟩,⟨5243,7142698⟩,⟨5800,7546846⟩,⟨6544,8132521⟩,⟨7287,8841157⟩,⟨8279,9833160⟩,⟨9324,10886372⟩,⟨10718,12299681⟩,⟨12111,13718140⟩,⟨13970,15617197⟩,⟨17222,18949158⟩,⟨19081,20857302⟩,⟨21560,23404264⟩]
theorem card_Willow8x17p8k0 : Willow 17 8 8 39500 16170 172111 350 48571629797998127126 := by
  have hp : pageMix 17 8 39500 16170 172111 350 618 4958680 ns_Willow8x17p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x17p8k0_0 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 48571629797998127126 2228207 3974212 0 8 :=
  agree (xs:=[⟨36605,525,2522546,74224402172014797,0⟩,⟨36724,506,2660800,76130918182869399,0⟩,⟨36942,495,2799054,78092914944107066,0⟩,⟨36954,484,2868181,79068788731370405,0⟩,⟨37142,484,2937307,80052438413655137,0⟩,⟨37330,484,3006434,81044335966746934,0⟩,⟨37308,472,3075561,82015120877127782,0⟩,⟨37509,473,3144688,83002535499726958,0⟩,⟨37711,474,3213815,84000621598181957,0⟩,⟨37690,463,3282942,84965691616183834,0⟩,⟨37889,464,3352069,85959559276252642,0⟩,⟨37855,453,3421195,86930640308524074,0⟩,⟨38051,454,3490322,87918600081677286,0⟩,⟨38248,455,3559449,88918115286679817,0⟩,⟨38218,445,3628576,89882557325898425,0⟩,⟨38412,446,3697703,90874171051679930,0⟩,⟨38350,435,3766830,91848122865215516,0⟩,⟨38541,436,3835957,92835105057313261,0⟩,⟨38733,437,3905084,93833021976255253,0⟩,⟨38677,427,3974211,94800453837974843,0⟩]) (by decide +kernel)

private theorem pass_Willow8x17p8k0_1 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 48571629797998127126 3974212 4458101 0 8 :=
  agree (xs:=[⟨38866,428,4043338,95791423506613636,0⟩,⟨38986,426,4112465,96786416037551481,0⟩,⟨39009,420,4181592,97755238167112262,0⟩,⟨39196,421,4250719,98746664074383838,0⟩,⟨39139,412,4319846,99719231869029867,0⟩,⟨39299,412,4388973,100704965367467726,0⟩,⟨39459,412,4458100,101699681404589086,0⟩]) (by decide +kernel)

theorem edge_Willow8x17p8k0 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 48571629797998127126 2228207 4458101 0 8 :=
  (Coverage.join pass_Willow8x17p8k0_0 pass_Willow8x17p8k0_1)
end Pine71.Bevel
end UnitWillow8x17p8

section UnitWillow8x20p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x20p7k0 : List Node := [⟨929,5772964⟩,⟨1215,5865462⟩,⟨1881,6180897⟩,⟨2547,6560883⟩,⟨3436,7124500⟩,⟨3465,7144830⟩,⟨3466,7144830⟩,⟨3685,7152331⟩,⟨4018,7211720⟩,⟨4350,7314510⟩,⟨4794,7504300⟩,⟨5376,7820864⟩,⟨5814,8154827⟩,⟨6396,8679676⟩,⟨7173,9405047⟩,⟨7950,10149114⟩,⟨8986,11160046⟩,⟨10078,12240903⟩,⟨11534,13697585⟩,⟨12990,15165743⟩,⟨14933,17136290⟩,⟨18332,20601883⟩,⟨20274,22588317⟩,⟨22864,25242093⟩]
theorem card_Willow8x20p7k0 : Willow 20 8 7 39500 17148 144645 336 67692000139309000139 := by
  have hp : pageMix 20 8 39500 17148 144645 336 716 5744373 ns_Willow8x20p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x20p7k0_0 : Coverage 20 8 39500 17148 17148 17148 8 8 144645 336 67692000139309000139 2621420 4993073 0 8 :=
  agree (xs:=[⟨37656,515,2936233,90486524596991572,0⟩,⟨37853,502,3083150,92898304787185141,0⟩,⟨38065,491,3230067,95321628869808168,0⟩,⟨38259,480,3376984,97746700605340721,0⟩,⟨38435,469,3523901,100172592219436976,0⟩,⟨38614,459,3670818,102607061660646425,0⟩,⟨39036,461,3817735,105091238375666081,0⟩,⟨39214,452,3964652,107515650956935757,0⟩,⟨39354,442,4111569,109938007369734360,0⟩,⟨39502,433,4258486,112367673993690303,0⟩,⟨39635,424,4405403,114798524729142998,0⟩,⟨39779,416,4552320,117235182047183807,0⟩,⟨40176,418,4699237,119717497257554672,0⟩,⟨40301,410,4846154,122137447481791391,0⟩,⟨40414,402,4993072,124567551957750046,0⟩]) (by decide +kernel)

theorem edge_Willow8x20p7k0 : Coverage 20 8 39500 17148 17148 17148 8 8 144645 336 67692000139309000139 2621420 4993073 0 8 :=
  pass_Willow8x20p7k0_0
end Pine71.Bevel
end UnitWillow8x20p7

section UnitWillow8x20p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x20p8k0 : List Node := [⟨929,5772964⟩,⟨1215,5865462⟩,⟨1881,6180897⟩,⟨2547,6560883⟩,⟨3436,7124500⟩,⟨3465,7144830⟩,⟨3466,7144830⟩,⟨3685,7152331⟩,⟨4018,7211720⟩,⟨4350,7314510⟩,⟨4794,7504300⟩,⟨5376,7820864⟩,⟨5814,8154827⟩,⟨6396,8679676⟩,⟨7173,9405047⟩,⟨7950,10149114⟩,⟨8986,11160046⟩,⟨10078,12240903⟩,⟨11534,13697585⟩,⟨12990,15165743⟩,⟨14933,17136290⟩,⟨18332,20601883⟩,⟨20274,22588317⟩,⟨22864,25242093⟩]
theorem card_Willow8x20p8k0 : Willow 20 8 8 39500 17148 144645 336 65590352663137200943 := by
  have hp : pageMix 20 8 39500 17148 144645 336 716 5744373 ns_Willow8x20p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x20p8k0_0 : Coverage 20 8 39500 17148 17148 17148 8 8 144645 336 65590352663137200943 2621420 4993073 0 8 :=
  agree (xs:=[⟨37656,515,2936233,90486524596991572,0⟩,⟨37853,502,3083150,92898304787185141,0⟩,⟨38065,491,3230067,95321628869808168,0⟩,⟨38259,480,3376984,97746700605340721,0⟩,⟨38435,469,3523901,100172592219436976,0⟩,⟨38614,459,3670818,102607061660646425,0⟩,⟨39036,461,3817735,105091238375666081,0⟩,⟨39214,452,3964652,107515650956935757,0⟩,⟨39354,442,4111569,109938007369734360,0⟩,⟨39502,433,4258486,112367673993690303,0⟩,⟨39635,424,4405403,114798524729142998,0⟩,⟨39779,416,4552320,117235182047183807,0⟩,⟨40176,418,4699237,119717497257554672,0⟩,⟨40301,410,4846154,122137447481791391,0⟩,⟨40414,402,4993072,124567551957750046,0⟩]) (by decide +kernel)

theorem edge_Willow8x20p8k0 : Coverage 20 8 39500 17148 17148 17148 8 8 144645 336 65590352663137200943 2621420 4993073 0 8 :=
  pass_Willow8x20p8k0_0
end Pine71.Bevel
end UnitWillow8x20p8

section UnitWillow8x15p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x15p7k0 : List Node := [⟨762,4733240⟩,⟨996,4809075⟩,⟨1543,5068552⟩,⟨2089,5380488⟩,⟨2818,5843150⟩,⟨2842,5860204⟩,⟨2843,5860204⟩,⟨3222,5897789⟩,⟨3453,5959835⟩,⟨3761,6076532⟩,⟨4300,6350746⟩,⟨4608,6537390⟩,⟨5020,6812531⟩,⟨5328,7033563⟩,⟨5739,7344897⟩,⟨6150,7671486⟩,⟨6698,8125766⟩,⟨7958,9368644⟩,⟨8969,10390540⟩,⟨10318,11761141⟩,⟨11666,13135937⟩,⟨13465,14975842⟩,⟨16612,18202759⟩,⟨20809,22515171⟩]
theorem card_Willow8x15p7k0 : Willow 15 8 7 39500 15607 179725 349 43157519798249874500 := by
  have hp : pageMix 15 8 39500 15607 179725 349 587 4709643 ns_Willow8x15p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x15p7k0_0 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 43157519798249874500 1966065 3505299 0 8 :=
  agree (xs:=[⟨35844,529,2246755,65489710356634703,0⟩,⟨35895,518,2312994,66313725490274173,0⟩,⟨36088,518,2379233,67190648363963760,0⟩,⟨36099,505,2445472,68017068310411636,0⟩,⟨36287,505,2511712,68888784302886926,0⟩,⟨36313,494,2577951,69728373553391426,0⟩,⟨36497,494,2644190,70594718143667316,0⟩,⟨36511,483,2710429,71444479313108008,0⟩,⟨36691,483,2776668,72305298127516881,0⟩,⟨36887,484,2842907,73174977438686796,0⟩,⟨36885,473,2909146,74020191328436656,0⟩,⟨37061,473,2975385,74882380016075249,0⟩,⟨37254,474,3041625,75752209454157953,0⟩,⟨37236,463,3107864,76591695051417853,0⟩,⟨37426,464,3174103,77456422037790459,0⟩,⟨37396,453,3240342,78305150158127528,0⟩,⟨37584,454,3306581,79168388008859994,0⟩,⟨37772,455,3372820,80036714266952845,0⟩,⟨37726,444,3439059,80879175295605664,0⟩,⟨37931,446,3505298,81743906512201390,0⟩]) (by decide +kernel)

private theorem pass_Willow8x15p7k0_1 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 43157519798249874500 3505299 4101453 0 8 :=
  agree (xs:=[⟨38097,446,3571538,82612391722052757,0⟩,⟨38057,436,3637777,83455707232446977,0⟩,⟨38240,437,3704016,84319914286979621,0⟩,⟨38189,427,3770255,85171718169485438,0⟩,⟨38370,428,3836495,86032905512558889,0⟩,⟨38551,429,3902734,86898632464548429,0⟩,⟨38508,420,3968973,87745911171183295,0⟩,⟨38687,421,4035212,88607436887925636,0⟩,⟨38844,421,4101452,89476716775252350,0⟩]) (by decide +kernel)

theorem edge_Willow8x15p7k0 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 43157519798249874500 1966065 4101453 0 8 :=
  (Coverage.join pass_Willow8x15p7k0_0 pass_Willow8x15p7k0_1)
end Pine71.Bevel
end UnitWillow8x15p7

section UnitWillow8x15p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x15p8k0 : List Node := [⟨762,4733240⟩,⟨996,4809075⟩,⟨1543,5068552⟩,⟨2089,5380488⟩,⟨2818,5843150⟩,⟨2842,5860204⟩,⟨2843,5860204⟩,⟨3222,5897789⟩,⟨3453,5959835⟩,⟨3761,6076532⟩,⟨4300,6350746⟩,⟨4608,6537390⟩,⟨5020,6812531⟩,⟨5328,7033563⟩,⟨5739,7344897⟩,⟨6150,7671486⟩,⟨6698,8125766⟩,⟨7958,9368644⟩,⟨8969,10390540⟩,⟨10318,11761141⟩,⟨11666,13135937⟩,⟨13465,14975842⟩,⟨16612,18202759⟩,⟨20809,22515171⟩]
theorem card_Willow8x15p8k0 : Willow 15 8 8 39500 15607 179725 349 41557587901886268045 := by
  have hp : pageMix 15 8 39500 15607 179725 349 587 4709643 ns_Willow8x15p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x15p8k0_0 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 41557587901886268045 1966065 3505299 0 8 :=
  agree (xs:=[⟨35844,529,2246755,65489710356634703,0⟩,⟨35895,518,2312994,66313725490274173,0⟩,⟨36088,518,2379233,67190648363963760,0⟩,⟨36099,505,2445472,68017068310411636,0⟩,⟨36287,505,2511712,68888784302886926,0⟩,⟨36313,494,2577951,69728373553391426,0⟩,⟨36497,494,2644190,70594718143667316,0⟩,⟨36511,483,2710429,71444479313108008,0⟩,⟨36691,483,2776668,72305298127516881,0⟩,⟨36887,484,2842907,73174977438686796,0⟩,⟨36885,473,2909146,74020191328436656,0⟩,⟨37061,473,2975385,74882380016075249,0⟩,⟨37254,474,3041625,75752209454157953,0⟩,⟨37236,463,3107864,76591695051417853,0⟩,⟨37426,464,3174103,77456422037790459,0⟩,⟨37396,453,3240342,78305150158127528,0⟩,⟨37584,454,3306581,79168388008859994,0⟩,⟨37772,455,3372820,80036714266952845,0⟩,⟨37726,444,3439059,80879175295605664,0⟩,⟨37931,446,3505298,81743906512201390,0⟩]) (by decide +kernel)

private theorem pass_Willow8x15p8k0_1 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 41557587901886268045 3505299 4101453 0 8 :=
  agree (xs:=[⟨38097,446,3571538,82612391722052757,0⟩,⟨38057,436,3637777,83455707232446977,0⟩,⟨38240,437,3704016,84319914286979621,0⟩,⟨38189,427,3770255,85171718169485438,0⟩,⟨38370,428,3836495,86032905512558889,0⟩,⟨38551,429,3902734,86898632464548429,0⟩,⟨38508,420,3968973,87745911171183295,0⟩,⟨38687,421,4035212,88607436887925636,0⟩,⟨38844,421,4101452,89476716775252350,0⟩]) (by decide +kernel)

theorem edge_Willow8x15p8k0 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 41557587901886268045 1966065 4101453 0 8 :=
  (Coverage.join pass_Willow8x15p8k0_0 pass_Willow8x15p8k0_1)
end Pine71.Bevel
end UnitWillow8x15p8
end PackP16RillLane

section PackP16Vale6x11
set_option linter.all false
set_option Elab.async false

section UnitVale6x11
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def bands_Vale6x11k0 : List Pine71.Swell.LabelChain := [⟨98128,1079,3331475,[⟨1832,3795837⟩,⟨1846,3806452⟩,⟨2837,4151142⟩,⟨3842,4862053⟩,⟨5183,6009201⟩,⟨5227,6048910⟩,⟨5229,6050718⟩,⟨5618,6405715⟩,⟨6198,6945856⟩,⟨6778,7495978⟩,⟨7553,8242610⟩,⟨8133,8807955⟩,⟨8908,9570042⟩,⟨9682,10337077⟩,⟨10715,11367778⟩,⟨12070,12728701⟩,⟨13877,14554595⟩,⟨15683,16388045⟩,⟨18093,18843565⟩,⟨20633,21438931⟩,⟨24021,24908484⟩,⟨27408,28382819⟩,⟨31925,33022127⟩,⟨35312,36503813⟩,⟨39829,41149820⟩,⟨41334,42698338⟩,⟨50369,52010762⟩]⟩,⟨196256,1079,4484160,[⟨1832,4889251⟩,⟨2611,5383882⟩,⟨2837,5396533⟩,⟨3842,5774650⟩,⟨5183,6681015⟩,⟨5227,6714953⟩,⟨5229,6716501⟩,⟨5618,7024517⟩,⟨6198,7505749⟩,⟨6778,8007214⟩,⟨7553,8700672⟩,⟨8133,9232949⟩,⟨8908,9957660⟩,⟨9682,10693410⟩,⟨10715,11689474⟩,⟨12070,13014033⟩,⟨13877,14802564⟩,⟨15683,16607329⟩,⟨18093,19033533⟩,⟨20633,21605445⟩,⟨24021,25051458⟩,⟨27408,28508092⟩,⟨31925,33129649⟩,⟨35312,36601010⟩,⟨39829,41235982⟩,⟨41334,42781360⟩,⟨50369,52091362⟩]⟩,⟨294384,1079,5391806,[⟨1832,5753224⟩,⟨2837,6357366⟩,⟨3198,6594276⟩,⟨3842,6694210⟩,⟨5183,7357441⟩,⟨5227,7385543⟩,⟨5229,7386828⟩,⟨5618,7647328⟩,⟨6198,8068979⟩,⟨6778,8521240⟩,⟨7553,9160957⟩,⟨8133,9659833⟩,⟨8908,10346817⟩,⟨9682,11051014⟩,⟨10715,12012171⟩,⟨12070,13300117⟩,⟨13877,15051070⟩,⟨15683,16827010⟩,⟨18093,19223781⟩,⟨20633,21772161⟩,⟨24021,25194572⟩,⟨27408,28633466⟩,⟨31925,33237242⟩,⟨35312,36698262⟩,⟨39829,41322186⟩,⟨41334,42864420⟩,⟨50369,52172241⟩]⟩,⟨392512,1079,6170990,[⟨1832,6493842⟩,⟨2837,7066136⟩,⟨3694,7617028⟩,⟨3842,7618231⟩,⟨5183,8037337⟩,⟨5227,8059567⟩,⟨5229,8060587⟩,⟨5618,8273263⟩,⟨6198,8634910⟩,⟨6778,9037596⟩,⟨7553,9623157⟩,⟨8133,10088376⟩,⟨8908,10737354⟩,⟨9682,11409774⟩,⟨10715,12335793⟩,⟨12070,13586908⟩,⟨13877,15300087⟩,⟨15683,17047074⟩,⟨18093,19414301⟩,⟨20633,21939076⟩,⟨24021,25337823⟩,⟨27408,28758941⟩,⟨31925,33344905⟩,⟨35312,36795568⟩,⟨39829,41408431⟩,⟨41334,42947518⟩,⟨50369,52253399⟩]⟩,⟨490640,1079,6867671,[⟨1832,7154300⟩,⟨2837,7699748⟩,⟨3842,8326046⟩,⟨4130,8516060⟩,⟨5183,8719900⟩,⟨5227,8736240⟩,⟨5229,8736994⟩,⟨5618,8901674⟩,⟨6198,9203053⟩,⟨6778,9555913⟩,⟨7553,10087015⟩,⟨8133,10518383⟩,⟨8908,11129131⟩,⟨9682,11769589⟩,⟨10715,12660274⟩,⟨12070,13874365⟩,⟨13877,15549592⟩,⟨15683,17267507⟩,⟨18093,19605086⟩,⟨20633,22106185⟩,⟨24021,25481210⟩,⟨27408,28884515⟩,⟨31925,33452636⟩,⟨35312,36892930⟩,⟨39829,41494717⟩,⟨41334,43030654⟩,⟨50369,52334840⟩]⟩,⟨588768,1079,7505609,[⟨1832,7757273⟩,⟨2837,8278748⟩,⟨3842,8886044⟩,⟨4525,9330550⟩,⟨5183,9404556⟩,⟨5227,9414996⟩,⟨5229,9415485⟩,⟨5618,9532077⟩,⟨6198,9773029⟩,⟨6778,10075893⟩,⟨7553,10552319⟩,⟨8133,10949685⟩,⟨8908,11522024⟩,⟨9682,12130368⟩,⟨10715,12985550⟩,⟨12070,14162448⟩,⟨13877,15799563⟩,⟨15683,17488295⟩,⟨18093,19796128⟩,⟨20633,22273485⟩,⟨24021,25624730⟩,⟨27408,29010187⟩,⟨31925,33560436⟩,⟨35312,36990345⟩,⟨39829,41581044⟩,⟨41334,43113827⟩,⟨50369,52416563⟩]⟩,⟨686896,1079,8098982,[⟨1832,8316421⟩,⟨2837,8815745⟩,⟨3842,9406485⟩,⟨4889,10081118⟩,⟨5183,10090880⟩,⟨5227,10095417⟩,⟨5229,10095640⟩,⟨5618,10164103⟩,⟨6198,10344538⟩,⟨6778,10597297⟩,⟨7553,11018890⟩,⟨8133,11382139⟩,⟨8908,11915927⟩,⟨9682,12492031⟩,⟨10715,13311568⟩,⟨12070,14451123⟩,⟨13877,16049980⟩,⟨15683,17709428⟩,⟨18093,19987421⟩,⟨20633,22440970⟩,⟨24021,25768382⟩,⟨27408,29135955⟩,⟨31925,33668304⟩,⟨35312,37087814⟩,⟨39829,41667412⟩,⟨41334,43197038⟩,⟨50369,52498570⟩]⟩,⟨785024,1079,8657056,[⟨1832,8840728⟩,⟨2837,9319135⟩,⟨3842,9895011⟩,⟨5183,10748195⟩,⟨5227,10778074⟩,⟨5229,10778074⟩,⟨5618,10797470⟩,⟨6198,10917341⟩,⟨6778,11119926⟩,⟨7553,11486575⟩,⟨8133,11815620⟩,⟨8908,12310745⟩,⟨9682,12854505⟩,⟨10715,13638274⟩,⟨12070,14740355⟩,⟨13877,16300823⟩,⟨15683,17930891⟩,⟨18093,20178957⟩,⟨20633,22608638⟩,⟨24021,25912163⟩,⟨27408,29261819⟩,⟨31925,33776239⟩,⟨35312,37185337⟩,⟨39829,41753821⟩,⟨41334,43280286⟩,⟨50369,52580862⟩]⟩]
theorem card_Vale6x11k0 : Card 11 6 104000 50369 785024 1867 2760458448899406933363 := by
  have hp : pageMixBands 11 6 104000 50369 785024 1867 bands_Vale6x11k0=true := by decide +kernel
  refine plainCardBands hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x11k0_0 : Coverage 11 6 104000 50369 50369 50369 6 6 785024 1867 2760458448899406933363 2103320 2786757 0 6 :=
  agree (xs:=[⟨99038,1867,2109647,4001254624327920666,0⟩,⟨99105,1867,2115975,4007888832731079740,0⟩,⟨99237,1867,2128631,4020972810657872359,0⟩,⟨99370,1867,2141287,4034174114108518621,0⟩,⟨99502,1867,2153944,4047315353551595770,0⟩,⟨99818,1871,2179256,4073986920347790171,0⟩,⟨100121,1874,2204569,4100706996758783154,0⟩,⟨100438,1878,2229881,4127611707934852111,0⟩,⟨100744,1881,2255194,4154791761261117020,0⟩,⟨101384,1889,2305819,4209572772171819536,0⟩,⟨101624,1867,2356444,4263610941637627160,0⟩,⟨102154,1867,2407069,4318336290545280960,0⟩,⟨102685,1867,2457694,4373439394762489421,0⟩,⟨103215,1867,2508319,4428709053978418199,0⟩,⟨103745,1867,2558944,4484245069986821294,0⟩,⟨104276,1867,2609569,4540149280460012831,0⟩,⟨104806,1867,2660194,4596207505664730046,0⟩,⟨105337,1867,2710819,4652627738536657192,0⟩,⟨105602,1867,2736131,4680934496333020292,0⟩,⟨105867,1867,2761444,4709642703164826681,0⟩,⟨106132,1867,2786756,4738413162381148422,0⟩]) (by decide +kernel)

private theorem pass_Vale6x11k0_1 : Coverage 11 6 104000 50369 50369 50369 6 6 785024 1867 2760458448899406933363 2786757 2913320 0 6 :=
  agree (xs:=[⟨106397,1867,2812069,4767245371495588521,0⟩,⟨106657,1867,2824725,4795593110676109775,0⟩,⟨106662,1867,2837381,4796138834309483621,0⟩,⟨106795,1867,2850037,4810663013272919408,0⟩,⟨106928,1867,2862694,4825202436611887762,0⟩,⟨107060,1867,2875350,4839647553752708821,0⟩,⟨107127,1867,2881678,4846985248307145960,0⟩,⟨107193,1867,2888006,4854217169943931823,0⟩,⟨107259,1867,2894334,4861452800960445255,0⟩,⟨107292,1867,2897498,4865072005199774691,0⟩,⟨107325,1867,2900662,4868692134043467224,0⟩,⟨107359,1867,2903826,4872422929855791205,0⟩,⟨107375,1867,2905408,4874178937471588926,0⟩,⟨107392,1867,2906990,4876044933127624281,0⟩,⟨107408,1867,2908572,4877801387814364414,0⟩,⟨107419,1867,2909363,4879009076064669835,0⟩,⟨107425,1867,2910154,4879667858249768034,0⟩,⟨107433,1867,2910945,4880546281853647949,0⟩,⟨107437,1867,2911341,4880985513947854487,0⟩,⟨107441,1867,2911736,4881424759568090697,0⟩,⟨107446,1867,2912132,4881973835611912391,0⟩,⟨107448,1867,2912330,4882193471945669545,0⟩,⟨107450,1867,2912528,4882413111659827002,0⟩,⟨107452,1867,2912726,4882632754754183535,0⟩,⟨107454,1867,2912924,4882852401228537938,0⟩,⟨107455,1867,2913023,4882962225733150604,0⟩,⟨107456,1867,2913122,4883072051082689025,0⟩,⟨107457,1867,2913221,4883181877277124595,0⟩,⟨107457,1867,2913270,4883181877277124595,0⟩,⟨107458,1867,2913319,4883291704316435631,0⟩]) (by decide +kernel)

theorem edge_Vale6x11k0 : Coverage 11 6 104000 50369 50369 50369 6 6 785024 1867 2760458448899406933363 2103320 2913320 0 6 :=
  (Coverage.join pass_Vale6x11k0_0 pass_Vale6x11k0_1)
private def ns_Vale6x11k1 : List Node := [⟨1853,8938651⟩,⟨2869,9422411⟩,⟨3885,10004646⟩,⟨5241,10867428⟩,⟨5285,10897670⟩,⟨5287,10897670⟩,⟨5690,10917971⟩,⟨6290,11044719⟩,⟨6889,11257650⟩,⟨7689,11641584⟩,⟨9087,12501307⟩,⟨9886,13067592⟩,⟨10953,13883250⟩,⟨12351,15027333⟩,⟨14217,16646649⟩,⟨16083,18337433⟩,⟨18571,20665383⟩,⟨20069,22095634⟩,⟨22068,24028565⟩,⟨24066,25981932⟩,⟨26731,28612348⟩,⟨29395,31263129⟩,⟨32949,34823722⟩,⟨36280,38179398⟩,⟨37613,39526186⟩,⟨51896,54242385⟩]
theorem card_Vale6x11k1 : Card 11 6 104000 51896 785024 1685 3160548613516089605333 := by
  have hp : pageMix 11 6 104000 51896 785024 1685 1091 8752646 ns_Vale6x11k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x11k1_0 : Coverage 11 6 104000 51896 51896 51896 6 6 785024 1685 3160548613516089605333 2913320 3031509 0 6 :=
  agree (xs:=[⟨105778,1698,3031508,5305172449121278125,0⟩]) (by decide +kernel)

theorem edge_Vale6x11k1 : Coverage 11 6 104000 51896 51896 51896 6 6 785024 1685 3160548613516089605333 2913320 3031509 0 6 :=
  pass_Vale6x11k1_0
end Pine71.Bevel
end UnitVale6x11

section UnitVale6x12
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x12k0 : List Node := [⟨1900,9166866⟩,⟨2942,9662901⟩,⟨3984,10259959⟩,⟨5374,11144271⟩,⟨5420,11176040⟩,⟨5422,11176040⟩,⟨6420,11317818⟩,⟨7017,11525284⟩,⟨7815,11901158⟩,⟨9210,12746666⟩,⟨10007,13304965⟩,⟨11070,14109486⟩,⟨12465,15241743⟩,⟨14325,16845305⟩,⟨16185,18521900⟩,⟨18666,20833797⟩,⟨20160,22255446⟩,⟨22153,24177051⟩,⟨24145,26119822⟩,⟨26803,28737989⟩,⟨31453,33368244⟩,⟨34110,36034115⟩,⟨37654,39606153⟩,⟨39979,41957455⟩,⟨41723,43735360⟩,⟨51896,54221021⟩]
theorem card_Vale6x12k0 : Card 12 6 104000 51896 812822 1824 3285059889036357469770 := by
  have hp : pageMix 12 6 104000 51896 812822 1824 1119 8976277 ns_Vale6x12k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x12k0_0 : Coverage 12 6 104000 51896 51896 51896 6 6 812822 1824 3285059889036357469770 2155440 3143933 0 6 :=
  agree (xs:=[⟨99933,1894,2159558,4317052108916587631,0⟩,⟨99938,1894,2163676,4317581454193559724,0⟩,⟨100038,1895,2171913,4326902472104852482,0⟩,⟨100239,1897,2188388,4345722774952381782,0⟩,⟨100452,1900,2204863,4364484983452177161,0⟩,⟨100653,1902,2221338,4383359051881377421,0⟩,⟨101069,1907,2254288,4421345937385220957,0⟩,⟨101474,1911,2287238,4459684828660897557,0⟩,⟨100739,1829,2320187,4495756992332817101,0⟩,⟨101144,1834,2353137,4532932734617579741,0⟩,⟨101961,1844,2419037,4608425755853852100,0⟩,⟨102771,1853,2484936,4685168437608813527,0⟩,⟨103033,1824,2550836,4760603989007443377,0⟩,⟨103708,1824,2616735,4837294241379423556,0⟩,⟨104382,1824,2682635,4914328638490404006,0⟩,⟨105057,1824,2748534,4991927946571698850,0⟩,⟨105731,1824,2814434,5069854633524067331,0⟩,⟨106406,1824,2880333,5148999485621610935,0⟩,⟨107080,1824,2946233,5228947003335298659,0⟩,⟨107755,1824,3012132,5309432481915483170,0⟩,⟨108429,1824,3078032,5390209280012716267,0⟩,⟨108766,1824,3110982,5430749045735307966,0⟩,⟨109104,1824,3143932,5471509173534565997,0⟩]) (by decide +kernel)

private theorem pass_Vale6x12k0_1 : Coverage 12 6 104000 51896 51896 51896 6 6 812822 1824 3285059889036357469770 3143933 3209833 0 6 :=
  agree (xs:=[⟨109441,1824,3176882,5512247531462385305,0⟩,⟨109778,1824,3209832,5553083635327018504,0⟩]) (by decide +kernel)

theorem edge_Vale6x12k0 : Coverage 12 6 104000 51896 51896 51896 6 6 812822 1824 3285059889036357469770 2155440 3209833 0 6 :=
  (Coverage.join pass_Vale6x12k0_0 pass_Vale6x12k0_1)
end Pine71.Bevel
end UnitVale6x12

section UnitVale6x13
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x13k0 : List Node := [⟨1884,9085665⟩,⟨2916,9576923⟩,⟨3948,10168135⟩,⟨5326,11044664⟩,⟨5371,11075002⟩,⟨5374,11075002⟩,⟨5729,11090258⟩,⟨6268,11190897⟩,⟨6806,11363977⟩,⟨7525,11681494⟩,⟨8782,12405438⟩,⟨9500,12887847⟩,⟨10459,13588211⟩,⟨11716,14578717⟩,⟨13392,15989778⟩,⟨15068,17472206⟩,⟨17304,19524820⟩,⟨19660,21750379⟩,⟨22803,24785351⟩,⟨25946,27870439⟩,⟨30137,32034905⟩,⟨32531,34431927⟩,⟨35724,37643871⟩,⟨39316,41272779⟩,⟨39915,41879242⟩,⟨47249,49431420⟩]
theorem card_Vale6x13k0 : Card 13 6 104000 47249 785024 1790 2573020572404768904778 := by
  have hp : pageMix 13 6 104000 47249 785024 1790 1110 8896461 ns_Vale6x13k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x13k0_0 : Coverage 13 6 104000 47249 47249 47249 6 6 785024 1790 2573020572404768904778 2177560 2571310 0 6 :=
  agree (xs:=[⟨98876,1797,2177669,3569080348416331184,0⟩,⟨98877,1797,2177779,3569169672549026147,0⟩,⟨98879,1797,2177999,3569348323767033997,0⟩,⟨98882,1797,2178219,3569616307975379460,0⟩,⟨98884,1797,2178438,3569794969035001336,0⟩,⟨98886,1797,2178658,3569973634031071738,0⟩,⟨98888,1797,2178878,3570152302963478027,0⟩,⟨98893,1797,2179317,3570598992515223963,0⟩,⟨98897,1797,2179757,3570956361868442227,0⟩,⟨98914,1798,2180196,3571374866847469172,0⟩,⟨98910,1797,2181075,3572117920985889304,0⟩,⟨98932,1798,2181954,3572965251756178504,0⟩,⟨98941,1798,2182833,3573760563719503117,0⟩,⟨98958,1798,2184590,3575263036986934124,0⟩,⟨98976,1798,2186348,3576855228399438853,0⟩,⟨98994,1798,2188106,3578464753497619015,0⟩,⟨99029,1798,2191621,3581595297052613899,0⟩,⟨99090,1800,2195137,3584814795495355181,0⟩,⟨99125,1800,2198653,3587912730639947417,0⟩,⟨99196,1800,2205684,3594219096868642767,0⟩,⟨99293,1802,2212715,3600671162998238975,0⟩,⟨99364,1802,2219746,3606969257505632728,0⟩,⟨99448,1803,2226778,3613361095290375721,0⟩,⟨99519,1803,2233809,3619704873694191875,0⟩,⟨99687,1805,2247871,3632477976241489272,0⟩,⟨99842,1806,2261934,3645269382772857211,0⟩,⟨100011,1808,2275996,3658171350024606112,0⟩,⟨99918,1790,2290059,3670912289598154887,0⟩,⟨100059,1790,2304122,3683672469951906254,0⟩,⟨100200,1790,2318184,3696451849105873725,0⟩,⟨100341,1790,2332247,3709250384783630191,0⟩,⟨100483,1790,2346309,3722159007887249400,0⟩,⟨100624,1790,2360372,3734995863699632761,0⟩,⟨100765,1790,2374434,3747851747120681339,0⟩,⟨101042,1790,2388497,3773162871981658043,0⟩,⟨101048,1790,2402559,3773711935617348677,0⟩,⟨101325,1790,2416622,3799097571085340299,0⟩,⟨101330,1790,2430684,3799556463542542955,0⟩,⟨101471,1790,2444747,3812506960338828430,0⟩,⟨101613,1790,2458809,3825568266646876171,0⟩,⟨101754,1790,2472872,3838556374892128911,0⟩,⟨101895,1790,2486934,3851563154083292588,0⟩,⟨102036,1790,2500997,3864588558380345397,0⟩,⟨102178,1790,2515059,3877725118405804867,0⟩,⟨102319,1790,2529121,3890787765478705554,0⟩,⟨102460,1790,2543184,3903868898026313785,0⟩,⟨102601,1790,2557246,3916968469020742856,0⟩,⟨102743,1790,2571309,3930179531895657280,0⟩]) (by decide +kernel)

private theorem pass_Vale6x13k0_1 : Coverage 13 6 104000 47249 47249 47249 6 6 785024 1790 2573020572404768904778 2571310 2627560 0 6 :=
  agree (xs:=[⟨102813,1790,2578340,3936698876763451771,0⟩,⟨102884,1790,2585371,3943315967439288461,0⟩,⟨102955,1790,2592403,3949937697037515498,0⟩,⟨103025,1790,2599434,3956470698226539624,0⟩,⟨103096,1790,2606465,3963101622089709637,0⟩,⟨103166,1790,2613496,3969643676041659167,0⟩,⟨103202,1790,2617012,3973009907838781763,0⟩,⟨103237,1790,2620527,3976283769778700207,0⟩,⟨103272,1790,2624043,3979558751538958653,0⟩,⟨103308,1790,2627559,3982928471689505457,0⟩]) (by decide +kernel)

theorem edge_Vale6x13k0 : Coverage 13 6 104000 47249 47249 47249 6 6 785024 1790 2573020572404768904778 2177560 2627560 0 6 :=
  (Coverage.join pass_Vale6x13k0_0 pass_Vale6x13k0_1)
private def ns_Vale6x13k1 : List Node := [⟨1953,9420300⟩,⟨3024,9930165⟩,⟨4095,10543835⟩,⟨5523,11452298⟩,⟨5569,11483278⟩,⟨5572,11483278⟩,⟨5969,11502350⟩,⟨6565,11621170⟩,⟨7161,11823375⟩,⟨7956,12190411⟩,⟨9346,13019562⟩,⟨10141,13569273⟩,⟨11201,14362698⟩,⟨12591,15480610⟩,⟨14445,17067328⟩,⟨16299,18728805⟩,⟨18772,21022669⟩,⟨20261,22434215⟩,⟨22248,24343848⟩,⟨24234,26275465⟩,⟨26884,28879756⟩,⟨31519,33486777⟩,⟨34168,36140801⟩,⟨37700,39696422⟩,⟨39728,41767542⟩,⟨51896,54308492⟩]
theorem card_Vale6x13k1 : Card 13 6 104000 51896 785024 1719 3413193575989070575140 := by
  have hp : pageMix 13 6 104000 51896 785024 1719 1150 9224280 ns_Vale6x13k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x13k1_0 : Coverage 13 6 104000 51896 51896 51896 6 6 785024 1719 3413193575989070575140 2627560 3388157 0 6 :=
  agree (xs:=[⟨103175,1720,2722633,4954773049990047096,0⟩,⟨104302,1733,2817708,5064366847026075474,0⟩,⟨104994,1719,2912782,5174499925078823443,0⟩,⟨105911,1719,3007857,5285580284257893303,0⟩,⟨106828,1719,3102931,5397465988415505715,0⟩,⟨107745,1719,3198006,5510135336078918023,0⟩,⟨108662,1719,3293081,5624633026842809056,0⟩,⟨109580,1719,3388156,5740676021625721135,0⟩]) (by decide +kernel)

theorem edge_Vale6x13k1 : Coverage 13 6 104000 51896 51896 51896 6 6 785024 1719 3413193575989070575140 2627560 3388157 0 6 :=
  pass_Vale6x13k1_0
end Pine71.Bevel
end UnitVale6x13

section UnitVale6x14
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def bands_Vale6x14k0 : List Pine71.Swell.LabelChain := [⟨193602,1186,4922523,[⟨2013,5367593⟩,⟨2865,5907630⟩,⟨3116,5923202⟩,⟨4219,6339067⟩,⟨5690,7333657⟩,⟨5738,7370685⟩,⟨5741,7373006⟩,⟨6667,8123150⟩,⟨7225,8600825⟩,⟨7971,9261044⟩,⟨9275,10457605⟩,⟨10020,11158658⟩,⟨11014,12108262⟩,⟨12317,13371581⟩,⟨14056,15080887⟩,⟨15794,16807695⟩,⟨18113,19131287⟩,⟨20557,21596613⟩,⟨23817,24902495⟩,⟨27076,28220672⟩,⟨28939,30121743⟩,⟨31423,32660140⟩,⟨33906,35200830⟩,⟨37217,38592766⟩,⟨40322,41776909⟩,⟨41564,43051283⟩,⟨49171,50891866⟩]⟩,⟨387204,1186,6774452,[⟨2013,7129275⟩,⟨3116,7757398⟩,⟨4054,8359348⟩,⟨4219,8362127⟩,⟨5690,8822431⟩,⟨5738,8846685⟩,⟨5741,8848215⟩,⟨6667,9388678⟩,⟨7225,9766362⟩,⟨7971,10315148⟩,⟨9275,11360706⟩,⟨10020,11993435⟩,⟨11014,12866511⟩,⟨12317,14048506⟩,⟨14056,15673084⟩,⟨15794,17334079⟩,⟨18113,19589725⟩,⟨20557,22000177⟩,⟨23817,25250518⟩,⟨27076,28526617⟩,⟨28939,30407913⟩,⟨31423,32923608⟩,⟨33906,35444943⟩,⟨37217,38815101⟩,⟨40322,41982081⟩,⟨41564,43250310⟩,⟨49171,51090144⟩]⟩,⟨580806,1186,8239965,[⟨2013,8516704⟩,⟨3116,9089023⟩,⟨4219,9755430⟩,⟨4968,10244016⟩,⟨5690,10323559⟩,⟨5738,10334950⟩,⟨5741,10335684⟩,⟨6667,10664674⟩,⟨7225,10941324⟩,⟨7971,11377404⟩,⟨9275,12270125⟩,⟨10020,12833689⟩,⟨11014,13629317⟩,⟨12317,14729057⟩,⟨14056,16268015⟩,⟨15794,17862575⟩,⟨18113,20049712⟩,⟨20557,22404900⟩,⟨23817,25599364⟩,⟨27076,28833172⟩,⟨28939,30694606⟩,⟨31423,33187507⟩,⟨33906,35689417⟩,⟨37217,39037728⟩,⟨40322,42187496⟩,⟨41564,43449563⟩,⟨49171,51290156⟩]⟩,⟨774409,1186,9504526,[⟨2013,9706698⟩,⟨3116,10231736⟩,⟨4219,10863608⟩,⟨5690,11799239⟩,⟨5738,11831756⟩,⟨5741,11831756⟩,⟨6667,11947835⟩,⟨7225,12123022⟩,⟨7971,12445774⟩,⟨9275,13184595⟩,⟨10020,13678449⟩,⟨11014,14395987⟩,⟨12317,15412778⟩,⟨14056,16865408⟩,⟨15794,18393014⟩,⟨18113,20511154⟩,⟨20557,22810725⟩,⟨23817,25949004⟩,⟨27076,29140322⟩,⟨28939,30981810⟩,⟨31423,33451831⟩,⟨33906,35934248⟩,⟨37217,39260643⟩,⟨40322,42393151⟩,⟨41564,43651774⟩,⟨49171,51491924⟩]⟩]
theorem card_Vale6x14k0 : Card 14 6 104000 49171 774409 1842 2888557202744606642586 := by
  have hp : pageMixBands 14 6 104000 49171 774409 1842 bands_Vale6x14k0=true := by decide +kernel
  refine plainCardBands hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x14k0_0 : Coverage 14 6 104000 49171 49171 49171 6 6 774409 1842 2888557202744606642586 2249680 2540070 0 6 :=
  agree (xs:=[⟨100296,1843,2259522,3959674019680618078,0⟩,⟨100411,1844,2269366,3969660070272821934,0⟩,⟨100526,1845,2279210,3979657180066088029,0⟩,⟨100588,1842,2289054,3989567161966187268,0⟩,⟨100690,1842,2298898,3999586238921745236,0⟩,⟨100792,1842,2308741,4009616331916623656,0⟩,⟨100995,1842,2328429,4029610904580762527,0⟩,⟨101199,1842,2348116,4049747753936951904,0⟩,⟨101402,1842,2367804,4069829342703106519,0⟩,⟨101606,1842,2387491,4090053400008324079,0⟩,⟨101809,1842,2407179,4110221531453927296,0⟩,⟨102013,1842,2426866,4130532316655507475,0⟩,⟨102216,1842,2446554,4150786508804194066,0⟩,⟨102420,1842,2466241,4171183533253530593,0⟩,⟨102521,1842,2476085,4181297997064902699,0⟩,⟨102623,1842,2485929,4191523295575125778,0⟩,⟨102725,1842,2495772,4201759322513203044,0⟩,⟨102827,1842,2505616,4212006062027671624,0⟩,⟨102928,1842,2515460,4222162883230588113,0⟩,⟨103030,1842,2525304,4232430895438202741,0⟩,⟨103081,1842,2530226,4237568901838192409,0⟩,⟨103132,1842,2535147,4242709572419632646,0⟩,⟨103183,1842,2540069,4247852905165230328,0⟩]) (by decide +kernel)

private theorem pass_Vale6x14k0_1 : Coverage 14 6 104000 49171 49171 49171 6 6 774409 1842 2888557202744606642586 2540070 2564680 0 6 :=
  agree (xs:=[⟨103234,1842,2544991,4252998898053470170,0⟩,⟨103284,1842,2549913,4258046569581209717,0⟩,⟨103330,1842,2552374,4262692682229204966,0⟩,⟨103335,1842,2554835,4263197824612663937,0⟩,⟨103361,1842,2557296,4265824976189589714,0⟩,⟨103386,1842,2559757,4268351733736777359,0⟩,⟨103412,1842,2562218,4270980237596568381,0⟩,⟨103431,1842,2563449,4272901503076312300,0⟩,⟨103437,1842,2564679,4273508294916310571,0⟩]) (by decide +kernel)

theorem edge_Vale6x14k0 : Coverage 14 6 104000 49171 49171 49171 6 6 774409 1842 2888557202744606642586 2249680 2564680 0 6 :=
  (Coverage.join pass_Vale6x14k0_0 pass_Vale6x14k0_1)
private def ns_Vale6x14k1 : List Node := [⟨2056,9915884⟩,⟨3183,10452329⟩,⟨4310,11097974⟩,⟨5813,12054006⟩,⟨5862,12087444⟩,⟨5865,12087444⟩,⟨6849,12215498⟩,⟨7441,12407209⟩,⟨8231,12757959⟩,⟨9612,13556555⟩,⟨10401,14088394⟩,⟨11455,14860280⟩,⟨12836,15950997⟩,⟨14679,17505536⟩,⟨16521,19137225⟩,⟨18979,21396313⟩,⟨20459,22788752⟩,⟨22433,24673616⟩,⟨24407,26582997⟩,⟨27040,29158601⟩,⟨29014,31106227⟩,⟨31646,33720154⟩,⟨34278,36349465⟩,⟨37788,39874229⟩,⟨39803,41907920⟩,⟨51896,54370875⟩]
theorem card_Vale6x14k1 : Card 14 6 104000 51896 774409 1769 3559332124723599618725 := by
  have hp : pageMix 14 6 104000 51896 774409 1769 1211 9709506 ns_Vale6x14k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x14k1_0 : Coverage 14 6 104000 51896 51896 51896 6 6 774409 1769 3559332124723599618725 2564680 3509680 0 6 :=
  agree (xs:=[⟨103831,1788,2682804,4914246024647876485,0⟩,⟨104713,1769,2800929,5051481291395371842,0⟩,⟨105886,1769,2919054,5190862058677284286,0⟩,⟨107058,1769,3037179,5331530154737990272,0⟩,⟨108231,1769,3155304,5474586557948596538,0⟩,⟨108817,1769,3214366,5547092147884168130,0⟩,⟨109403,1769,3273429,5619923687623990829,0⟩,⟨109990,1769,3332491,5693201615691318568,0⟩,⟨110283,1769,3362023,5729897350355378009,0⟩,⟨110576,1769,3391554,5766671706742863539,0⟩,⟨110869,1769,3421085,5803524134590187027,0⟩,⟨111162,1769,3450616,5840454091003811141,0⟩,⟨111309,1769,3465381,5859011126724156797,0⟩,⟨111455,1769,3480147,5877461040460249352,0⟩,⟨111602,1769,3494913,5896056504668707151,0⟩,⟨111675,1769,3502296,5905298118668281797,0⟩,⟨111749,1769,3509679,5914671149694042967,0⟩]) (by decide +kernel)

theorem edge_Vale6x14k1 : Coverage 14 6 104000 51896 51896 51896 6 6 774409 1769 3559332124723599618725 2564680 3509680 0 6 :=
  pass_Vale6x14k1_0
private def ns_Vale6x14k2 : List Node := [⟨2022,9750165⟩,⟨3130,10277640⟩,⟨4238,10912437⟩,⟨5716,11852607⟩,⟨5764,11885368⟩,⟨5767,11885368⟩,⟨6160,11902463⟩,⟨6754,12016437⟩,⟨7347,12211456⟩,⟨8139,12567683⟩,⟨8732,12889804⟩,⟨9523,13376356⟩,⟨10314,13914109⟩,⟨11370,14693142⟩,⟨12754,15792903⟩,⟨14601,17358461⟩,⟨16447,19000109⟩,⟨18910,21270838⟩,⟨21506,23731413⟩,⟨22989,25159121⟩,⟨24968,27083218⟩,⟨28430,30488350⟩,⟨30408,32450741⟩,⟨33046,35082330⟩,⟨35738,37832992⟩,⟨51896,54482654⟩]
theorem card_Vale6x14k2 : Card 14 6 104000 51896 748800 1518 3549770888408455707961 := by
  have hp : pageMix 14 6 104000 51896 748800 1518 1191 9547069 ns_Vale6x14k2=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x14k2_0 : Coverage 14 6 104000 51896 51896 51896 6 6 748800 1518 3549770888408455707961 3509680 3566481 0 6 :=
  agree (xs:=[⟨107246,1519,3566480,5917480952325807547,0⟩]) (by decide +kernel)

theorem edge_Vale6x14k2 : Coverage 14 6 104000 51896 51896 51896 6 6 748800 1518 3549770888408455707961 3509680 3566481 0 6 :=
  pass_Vale6x14k2_0
end Pine71.Bevel
end UnitVale6x14

section UnitVale6x15
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x15k0 : List Node := [⟨2113,10194642⟩,⟨3272,10746144⟩,⟨4430,11409421⟩,⟨5976,12392667⟩,⟨6027,12427674⟩,⟨6029,12427674⟩,⟨6418,12442781⟩,⟨7008,12550320⟩,⟨7598,12736425⟩,⟨8385,13078241⟩,⟨9762,13860764⟩,⟨10548,14383067⟩,⟨11598,15142616⟩,⟨12975,16219080⟩,⟨14811,17754981⟩,⟨16647,19370623⟩,⟨19096,21609615⟩,⟨20571,22991322⟩,⟨22538,24862488⟩,⟨24505,26759043⟩,⟨27128,29317977⟩,⟨29750,31901727⟩,⟨33248,35378218⟩,⟨36526,38658764⟩,⟨37838,39976616⟩,⟨51896,54456016⟩]
theorem card_Vale6x15k0 : Card 15 6 104000 51896 723191 1705 3692075449373143940916 := by
  have hp : pageMix 15 6 104000 51896 723191 1705 1245 9982835 ns_Vale6x15k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x15k0_0 : Coverage 15 6 104000 51896 51896 51896 6 6 723191 1705 3692075449373143940916 2321800 3744805 0 6 :=
  agree (xs:=[⟨100720,1818,2332916,4515384356345117505,0⟩,⟨100834,1818,2344033,4527962336627279968,0⟩,⟨101101,1821,2366267,4553164641448903695,0⟩,⟨101625,1826,2410736,4604158534211292093,0⟩,⟨102164,1832,2455205,4655527561911393196,0⟩,⟨101565,1758,2499674,4705094946915236666,0⟩,⟨102619,1770,2588612,4806253296553631871,0⟩,⟨103671,1781,2677550,4909799703629513829,0⟩,⟨103550,1717,2766487,5008550214138823066,0⟩,⟨104586,1728,2855425,5111990077837399200,0⟩,⟨105062,1705,2944363,5214307634843248225,0⟩,⟨105913,1705,3033301,5318236901363467649,0⟩,⟨107615,1705,3211176,5528339313615200546,0⟩,⟨108466,1705,3300114,5635772429305279196,0⟩,⟨109317,1705,3389052,5744113417388026456,0⟩,⟨110168,1705,3477990,5853144927245091060,0⟩,⟨111019,1705,3566928,5962852633714307563,0⟩,⟨111444,1705,3611397,6017890879963718857,0⟩,⟨111870,1705,3655866,6073222736100598923,0⟩,⟨112295,1705,3700335,6128586787568030754,0⟩,⟨112721,1705,3744804,6184336804039037845,0⟩]) (by decide +kernel)

theorem edge_Vale6x15k0 : Coverage 15 6 104000 51896 51896 51896 6 6 723191 1705 3692075449373143940916 2321800 3744805 0 6 :=
  pass_Vale6x15k0_0
end Pine71.Bevel
end UnitVale6x15

section UnitVale6x16
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x16k0 : List Node := [⟨2167,10453784⟩,⟨3355,11018987⟩,⟨4543,11699339⟩,⟨6128,12707268⟩,⟨6180,12743160⟩,⟨6182,12743160⟩,⟨7112,12850443⟩,⟨7675,13017569⟩,⟨8426,13327468⟩,⟨9739,14043494⟩,⟨10489,14525139⟩,⟨11490,15228159⟩,⟨12803,16229434⟩,⟨14554,17665038⟩,⟨16305,19181081⟩,⟨18640,21288308⟩,⟨20046,22591260⟩,⟨21922,24359353⟩,⟨23798,26153868⟩,⟨26300,28578447⟩,⟨30677,32881216⟩,⟨33178,35364816⟩,⟨36514,38697955⟩,⟨39249,41444150⟩,⟨40344,42556555⟩,⟨49920,52424504⟩]
theorem card_Vale6x16k0 : Card 16 6 104000 49920 708197 1783 3404512367003907932842 := by
  have hp : pageMix 16 6 104000 49920 708197 1783 1276 10236535 ns_Vale6x16k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x16k0_0 : Coverage 16 6 104000 49920 49920 49920 6 6 708197 1783 3404512367003907932842 2353920 2938920 0 6 :=
  agree (xs:=[⟨100522,1784,2358490,4190313639334264732,0⟩,⟨100568,1784,2363060,4195028721680566016,0⟩,⟨100659,1784,2372200,4204363516497977965,0⟩,⟨100869,1786,2390481,4223277693326084461,0⟩,⟨101291,1790,2427044,4261427750539532716,0⟩,⟨101715,1794,2463606,4299937991465386740,0⟩,⟨101926,1783,2500169,4338284014575296759,0⟩,⟨102292,1783,2536732,4376884263946375390,0⟩,⟨102658,1783,2573294,4415633321063301360,0⟩,⟨103383,1783,2609857,4492827409277994271,0⟩,⟨103389,1783,2646419,4493468670937467478,0⟩,⟨103755,1783,2682982,4532660267663281477,0⟩,⟨104121,1783,2719544,4571998322121636942,0⟩,⟨104487,1783,2756106,4611482224906367214,0⟩,⟨104852,1783,2792669,4651002889078473335,0⟩,⟨105218,1783,2829231,4690776252471750944,0⟩,⟨105578,1783,2847513,4730038079680116908,0⟩,⟨105584,1783,2865794,4730693620481742444,0⟩,⟨105767,1783,2884075,4750706112932803502,0⟩,⟨105950,1783,2902356,4770754374371497526,0⟩,⟨106041,1783,2911497,4780737020144795054,0⟩,⟨106133,1783,2920637,4790838327175327448,0⟩,⟨106224,1783,2929778,4800838692182404780,0⟩,⟨106270,1783,2934349,4805897169614273686,0⟩,⟨106316,1783,2938919,4810957893609644886,0⟩]) (by decide +kernel)

theorem edge_Vale6x16k0 : Coverage 16 6 104000 49920 49920 49920 6 6 708197 1783 3404512367003907932842 2353920 2938920 0 6 :=
  pass_Vale6x16k0_0
private def ns_Vale6x16k1 : List Node := [⟨2202,10621312⟩,⟨3409,11195622⟩,⟨4616,11886901⟩,⟨6226,12910766⟩,⟨6279,12947298⟩,⟨6281,12947298⟩,⟨6665,12960674⟩,⟨7252,13062646⟩,⟨7839,13240740⟩,⟨8622,13569871⟩,⟨9991,14327657⟩,⟨10774,14836796⟩,⟨11818,15578007⟩,⟨13187,16631540⟩,⟨15013,18139754⟩,⟨16839,19730215⟩,⟨19274,21938247⟩,⟨21841,24339750⟩,⟨23308,25736643⟩,⟨25265,27621197⟩,⟨28688,30961471⟩,⟨30644,32889268⟩,⟨33254,35478011⟩,⟨35917,38134710⟩,⟨40482,42816199⟩,⟨51896,54577082⟩]
theorem card_Vale6x16k1 : Card 16 6 104000 51896 708197 1645 3838016354043635729163 := by
  have hp : pageMix 16 6 104000 51896 708197 1645 1297 10400459 ns_Vale6x16k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x16k1_0 : Coverage 16 6 104000 51896 51896 51896 6 6 708197 1645 3838016354043635729163 2938920 3923129 0 6 :=
  agree (xs:=[⟨105698,1677,3061945,5349589861265357440,0⟩,⟨106276,1645,3184971,5490429251586172776,0⟩,⟨107412,1645,3307997,5634367733179436234,0⟩,⟨108547,1645,3431023,5780916611009951924,0⟩,⟨109683,1645,3554049,5929508377428753992,0⟩,⟨110819,1645,3677075,6079338640312338332,0⟩,⟨111954,1645,3800101,6230239680267518333,0⟩,⟨112522,1645,3861614,6306331453571654731,0⟩,⟨113090,1645,3923128,6383635251430172558,0⟩]) (by decide +kernel)

theorem edge_Vale6x16k1 : Coverage 16 6 104000 51896 51896 51896 6 6 708197 1645 3838016354043635729163 2938920 3923129 0 6 :=
  pass_Vale6x16k1_0
end Pine71.Bevel
end UnitVale6x16

section UnitVale6x17
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x17k0 : List Node := [⟨2180,10517261⟩,⟨3375,11085783⟩,⟨4570,11770139⟩,⟨6165,12784434⟩,⟨6217,12819454⟩,⟨6220,12819454⟩,⟨7193,12937827⟩,⟨7780,13117616⟩,⟨8564,13449756⟩,⟨9935,14213472⟩,⟨10718,14725271⟩,⟨11764,15471250⟩,⟨13135,16530351⟩,⟨14964,18045746⟩,⟨16792,19641951⟩,⟨19231,21858064⟩,⟨20700,23227127⟩,⟨22659,25082492⟩,⟨24618,26964247⟩,⟨27230,29504378⟩,⟨29189,31427555⟩,⟨31801,34010414⟩,⟨34413,36610083⟩,⟨37896,40096750⟩,⟨39896,42126475⟩,⟨51896,54492131⟩]
theorem card_Vale6x17k0 : Card 17 6 104000 51896 723191 1749 3940385854688993152401 := by
  have hp : pageMix 17 6 104000 51896 723191 1749 1284 10298747 ns_Vale6x17k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x17k0_0 : Coverage 17 6 104000 51896 51896 51896 6 6 723191 1749 3940385854688993152401 2426040 3416040 0 6 :=
  agree (xs:=[⟨101748,1818,2433774,4634227042356005766,0⟩,⟨101869,1821,2441508,4643337347215891172,0⟩,⟨102027,1821,2456976,4661160709930077933,0⟩,⟨101319,1749,2487914,4695353400559231158,0⟩,⟨102028,1756,2549789,4765335108091599916,0⟩,⟨103461,1770,2673539,4908468805909903364,0⟩,⟨104356,1749,2797289,5051900992423087651,0⟩,⟨105570,1749,2921039,5197539637515474618,0⟩,⟨106785,1749,3044789,5345012238540009420,0⟩,⟨107999,1749,3168539,5494930762071414919,0⟩,⟨108606,1749,3230414,5570942192900010808,0⟩,⟨109214,1749,3292289,5647483337653492540,0⟩,⟨109517,1749,3323226,5685778064606049461,0⟩,⟨109821,1749,3354164,5724298896862429514,0⟩,⟨109973,1749,3369633,5743596632942828685,0⟩,⟨110125,1749,3385101,5762919176186495324,0⟩,⟨110201,1749,3392836,5772589733463752970,0⟩,⟨110277,1749,3400570,5782266472106543076,0⟩,⟨110346,1749,3404437,5791057280065113566,0⟩,⟨110352,1749,3408304,5791821938507349268,0⟩,⟨110390,1749,3412172,5796665667887996323,0⟩,⟨110409,1749,3414106,5799088110550828500,0⟩,⟨110428,1749,3416039,5801510938387324333,0⟩]) (by decide +kernel)

theorem edge_Vale6x17k0 : Coverage 17 6 104000 51896 51896 51896 6 6 723191 1749 3940385854688993152401 2426040 3416040 0 6 :=
  pass_Vale6x17k0_0
private def ns_Vale6x17k1 : List Node := [⟨2180,10517261⟩,⟨3375,11085783⟩,⟨4570,11770139⟩,⟨6165,12784434⟩,⟨6217,12819454⟩,⟨6220,12819454⟩,⟨6605,12834439⟩,⟨7193,12937827⟩,⟨7780,13117616⟩,⟨8564,13449756⟩,⟨9935,14213472⟩,⟨10718,14725271⟩,⟨11764,15471250⟩,⟨13135,16530351⟩,⟨14964,18045746⟩,⟨16792,19641951⟩,⟨19231,21858064⟩,⟨20700,23227127⟩,⟨22659,25082492⟩,⟨24618,26964247⟩,⟨27230,29504378⟩,⟨30658,32877842⟩,⟨31392,33604759⟩,⟨33230,35485066⟩,⟨41229,43722467⟩,⟨51896,54712187⟩]
theorem card_Vale6x17k1 : Card 17 6 104000 51896 723191 1436 3945996827357808450747 := by
  have hp : pageMix 17 6 104000 51896 723191 1436 1284 10298747 ns_Vale6x17k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x17k1_0 : Coverage 17 6 104000 51896 51896 51896 6 6 723191 1436 3945996827357808450747 3416040 4101453 0 6 :=
  agree (xs:=[⟨107829,1539,3587392,5948194370443907452,0⟩,⟨108434,1498,3758745,6142687067249533165,0⟩,⟨109005,1459,3930098,6337247891482380341,0⟩,⟨109873,1436,4101452,6534263316645255792,0⟩]) (by decide +kernel)

theorem edge_Vale6x17k1 : Coverage 17 6 104000 51896 51896 51896 6 6 723191 1436 3945996827357808450747 3416040 4101453 0 6 :=
  pass_Vale6x17k1_0
end Pine71.Bevel
end UnitVale6x17

section UnitVale7x10
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def bands_Vale7x10k0 : List Pine71.Swell.LabelChain := [⟨85597,1142,3521998,[⟨1938,4012962⟩,⟨1951,4022962⟩,⟨3001,4388779⟩,⟨4063,5140474⟩,⟨5481,6353762⟩,⟨5527,6395283⟩,⟨5529,6397090⟩,⟨5920,6753794⟩,⟨6506,7298940⟩,⟨7092,7853923⟩,⟨7874,8606021⟩,⟨8460,9176219⟩,⟨9242,9943880⟩,⟨10023,10716600⟩,⟨11066,11755726⟩,⟨12433,13126882⟩,⟨14257,14967876⟩,⟨16081,16817864⟩,⟨18513,19293900⟩,⟨21077,21912174⟩,⟨24497,25412792⟩,⟨27916,28918613⟩,⟨29870,30924205⟩,⟨32476,33600695⟩,⟨35135,36333194⟩,⟨37415,38679188⟩,⟨51095,52783181⟩]⟩,⟨171194,1142,4740728,[⟨1938,5169005⟩,⟨2760,5691120⟩,⟨3001,5704436⟩,⟨4063,6104802⟩,⟨5481,7063604⟩,⟨5527,7099093⟩,⟨5529,7100641⟩,⟨5920,7409965⟩,⟨6506,7894953⟩,⟨7092,8399889⟩,⟨7874,9096987⟩,⟨8460,9632734⟩,⟨9242,10361320⟩,⟨10023,11101176⟩,⟨11066,12103729⟩,⟨12433,13436332⟩,⟨14257,15237491⟩,⟨16081,17056741⟩,⟨18513,19501267⟩,⟨21077,22094230⟩,⟨24497,25569364⟩,⟨27916,29055968⟩,⟨29870,31052557⟩,⟨32476,33718730⟩,⟨35135,36442283⟩,⟨37415,38784148⟩,⟨51095,52887877⟩]⟩,⟨256791,1142,5700611,[⟨1938,6082719⟩,⟨3001,6721646⟩,⟨3381,6971622⟩,⟨4063,7076792⟩,⟨5481,7778579⟩,⟨5527,7807966⟩,⟨5529,7809251⟩,⟨5920,8070641⟩,⟨6506,8494761⟩,⟨7092,8949066⟩,⟨7874,9590546⟩,⟨8460,10091475⟩,⟨9242,10780594⟩,⟨10023,11487282⟩,⟨11066,12452952⟩,⟨12433,13746712⟩,⟨14257,15507779⟩,⟨16081,17296124⟩,⟨18513,19708995⟩,⟨21077,22276551⟩,⟨24497,25726121⟩,⟨27916,29193458⟩,⟨29870,31181025⟩,⟨32476,33836860⟩,⟨35135,36551451⟩,⟨37415,38889749⟩,⟨51095,52993036⟩]⟩,⟨342389,1142,6524798,[⟨1938,6866146⟩,⟨3001,7471335⟩,⟨3905,8052110⟩,⟨4063,8053704⟩,⟨5481,8497424⟩,⟨5527,8520672⟩,⟨5529,8521692⟩,⟨5920,8734832⟩,⟨6506,9097641⟩,⟨7092,9500920⟩,⟨7874,10086336⟩,⟨8460,10552168⟩,⟨9242,11201511⟩,⟨10023,11874780⟩,⟨11066,12803304⟩,⟨12433,14057967⟩,⟨14257,15778710⟩,⟨16081,17535995⟩,⟨18513,19917075⟩,⟨21077,22459133⟩,⟨24497,25883061⟩,⟨27916,29331084⟩,⟨29870,31309608⟩,⟨32476,33955086⟩,⟨35135,36660698⟩,⟨37415,38995999⟩,⟨51095,53098662⟩]⟩,⟨427986,1142,7261821,[⟨1938,7564891⟩,⟨3001,8141642⟩,⟨4063,8803255⟩,⟨4367,9004754⟩,⟨5481,9219231⟩,⟨5527,9236321⟩,⟨5529,9237075⟩,⟨5920,9401791⟩,⟨6506,9703019⟩,⟨7092,10055010⟩,⟨7874,10584043⟩,⟨8460,11014567⟩,⟨9242,11623889⟩,⟨10023,12263535⟩,⟨11066,13154691⟩,⟨12433,14370037⟩,⟨14257,16050248⟩,⟨16081,17776330⟩,⟨18513,20125494⟩,⟨21077,22641966⟩,⟨24497,26040179⟩,⟨27916,29468840⟩,⟨29870,31438304⟩,⟨32476,34073404⟩,⟨35135,36770023⟩,⟨37415,39102900⟩,⟨51095,53204756⟩]⟩,⟨513583,1142,7936790,[⟨1938,8202916⟩,⟨3001,8754276⟩,⟨4063,9395759⟩,⟨4785,9866670⟩,⟨5481,9943369⟩,⟨5527,9954290⟩,⟨5529,9954779⟩,⟨5920,10070982⟩,⟨6506,10310468⟩,⟨7092,10610999⟩,⟨7874,11083420⟩,⟨8460,11478476⟩,⟨9242,12047584⟩,⟨10023,12653439⟩,⟨11066,13507040⟩,⟨12433,14682875⟩,⟨14257,16322367⟩,⟨16081,18017116⟩,⟨18513,20334242⟩,⟨21077,22825045⟩,⟨24497,26197472⟩,⟨27916,29606727⟩,⟨29870,31567111⟩,⟨32476,34191814⟩,⟨35135,36879425⟩,⟨37415,39210459⟩,⟨51095,53311322⟩]⟩,⟨599180,1142,8564684,[⟨1938,8794650⟩,⟨3001,9322549⟩,⟨4063,9946491⟩,⟨5169,10658478⟩,⟨5481,10669364⟩,⟨5527,10674115⟩,⟨5529,10674338⟩,⟨5920,10741989⟩,⟨6506,10919646⟩,⟨7092,11168607⟩,⟨7874,11584256⟩,⟨8460,11943724⟩,⟨9242,12472467⟩,⟨10023,13044393⟩,⟨11066,13860280⟩,⟨12433,14996436⟩,⟨14257,16595041⟩,⟨16081,18258334⟩,⟨18513,20543312⟩,⟨21077,23008367⟩,⟨24497,26354939⟩,⟨27916,29744743⟩,⟨29870,31696029⟩,⟨32476,34310316⟩,⟨35135,36988903⟩,⟨37415,39318682⟩,⟨51095,53418362⟩]⟩,⟨684778,1142,9155298,[⟨1938,9349587⟩,⟨3001,9855333⟩,⟨4063,10463529⟩,⟨5481,11365252⟩,⟨5527,11396674⟩,⟨5529,11396674⟩,⟨5920,11414503⟩,⟨6506,11530290⟩,⟨7092,11727612⟩,⟨7874,12086378⟩,⟨8460,12410169⟩,⟨9242,12898428⟩,⟨10023,13436313⟩,⟨11066,14214351⟩,⟨12433,15310680⟩,⟨14257,16868246⟩,⟨16081,18499972⟩,⟨18513,20752696⟩,⟨21077,23191927⟩,⟨24497,26512578⟩,⟨27916,29882888⟩,⟨29870,31825058⟩,⟨32476,34428910⟩,⟨35135,37098459⟩,⟨37415,39427575⟩,⟨51095,53525881⟩]⟩]
theorem card_Vale7x10k0 : Card 10 7 104000 43796 684778 1607 2274073489522123719063 := by
  have hp : pageMixBands 10 7 104000 43796 684778 1607 bands_Vale7x10k0=true := by decide +kernel
  refine plainCardBands hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale7x10k0_0 : Coverage 10 7 104000 43796 43796 43796 7 7 684778 1607 2274073489522123719063 1971200 2177918 0 7 :=
  agree (xs:=[⟨94690,1607,1976120,3135437394885755316,0⟩,⟨94734,1607,1981042,3139006538835500470,0⟩,⟨94823,1607,1990886,3146231723871286378,0⟩,⟨94912,1607,2000730,3153464634941231795,0⟩,⟨95001,1607,2010574,3160705260071085771,0⟩,⟨95089,1607,2020417,3167882753227757951,0⟩,⟨95190,1608,2030261,3175209604299804398,0⟩,⟨95279,1608,2040105,3182522121544211933,0⟩,⟨95379,1609,2049949,3189771024876162356,0⟩,⟨95480,1610,2059792,3197109999732317008,0⟩,⟨95569,1610,2069636,3204456703129569011,0⟩,⟨95761,1612,2079480,3218345656232952362,0⟩,⟨95771,1612,2089324,3219173244722180420,0⟩,⟨95812,1608,2099167,3226543057328486932,0⟩,⟨95888,1607,2109011,3233837611553129221,0⟩,⟨95977,1607,2118855,3241222679869976750,0⟩,⟨96066,1607,2128699,3248615399684177455,0⟩,⟨96155,1607,2138542,3256015757884367456,0⟩,⟨96243,1607,2148386,3263340463211846699,0⟩,⟨96332,1607,2158230,3270755973113905123,0⟩,⟨96421,1607,2168074,3278179081794434972,0⟩,⟨96510,1607,2177917,3285609775860521194,0⟩]) (by decide +kernel)

private theorem pass_Vale7x10k0_1 : Coverage 10 7 104000 43796 43796 43796 7 7 684778 1607 2274073489522123719063 2177918 2283739 0 7 :=
  agree (xs:=[⟨96598,1607,2187761,3292964423815178373,0⟩,⟨96687,1607,2197605,3300410163341033798,0⟩,⟨96776,1607,2207449,3307863447803450158,0⟩,⟨96865,1607,2217292,3315324263527969673,0⟩,⟨96954,1607,2227136,3322792596769545220,0⟩,⟨96998,1607,2232058,3326487579175708323,0⟩,⟨97042,1607,2236980,3330184393913751585,0⟩,⟨97087,1607,2241902,3333967120688656848,0⟩,⟨97131,1607,2246824,3337667636594136230,0⟩,⟨97175,1607,2251745,3341369979740475221,0⟩,⟨97220,1607,2256667,3345158355290141962,0⟩,⟨97264,1607,2261589,3348864389267206513,0⟩,⟨97298,1607,2264050,3351729390879025473,0⟩,⟨97309,1607,2266511,3352656535975179041,0⟩,⟨97331,1607,2268972,3354511167459673955,0⟩,⟨97353,1607,2271433,3356366253822400306,0⟩,⟨97375,1607,2273894,3358221794849502996,0⟩,⟨97397,1607,2276355,3360077790326863390,0⟩,⟨97409,1607,2277586,3361090342964824741,0⟩,⟨97420,1607,2278816,3362018634907291387,0⟩,⟨97431,1607,2280047,3362947040352630005,0⟩,⟨97442,1607,2281277,3363875559273981435,0⟩,⟨97453,1607,2282507,3364804191644474531,0⟩,⟨97464,1607,2283738,3365732937437217188,0⟩]) (by decide +kernel)

private theorem pass_Vale7x10k0_2 : Coverage 10 7 104000 43796 43796 43796 7 7 684778 1607 2274073489522123719063 2283739 2286200 0 7 :=
  agree (xs:=[⟨97470,1607,2284353,3366239573847891634,0⟩,⟨97475,1607,2284968,3366661796625305321,0⟩,⟨97481,1607,2285584,3367168494876639202,0⟩,⟨97486,1607,2286199,3367590769181813880,0⟩]) (by decide +kernel)

theorem edge_Vale7x10k0 : Coverage 10 7 104000 43796 43796 43796 7 7 684778 1607 2274073489522123719063 1971200 2286200 0 7 :=
  (Coverage.join pass_Vale7x10k0_0 (Coverage.join pass_Vale7x10k0_1 pass_Vale7x10k0_2))
private def ns_Vale7x10k1 : List Node := [⟨2008,9687662⟩,⟨3109,10211503⟩,⟨4210,10842073⟩,⟨5679,11776293⟩,⟨5727,11809074⟩,⟨5729,11809074⟩,⟨6177,11832716⟩,⟨6841,11975880⟩,⟨7505,12215856⟩,⟨8391,12646986⟩,⟨9054,13032194⟩,⟨9940,13609993⟩,⟨10825,14242801⟩,⟨12007,15153204⟩,⟨13556,16428783⟩,⟨15623,18231466⟩,⟨17690,20111777⟩,⟨20446,22698518⟩,⟨23351,25490753⟩,⟨25011,27107635⟩,⟨27226,29283188⟩,⟨29440,31474118⟩,⟨32392,34414967⟩,⟨35714,37744812⟩,⟨36268,38301824⟩,⟨57366,60036697⟩]
theorem card_Vale7x10k1 : Card 10 7 104000 49171 684778 1636 3339678139431420450195 := by
  have hp : pageMix 10 7 104000 49171 684778 1636 1183 9486365 ns_Vale7x10k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale7x10k1_0 : Coverage 10 7 104000 49171 49171 49171 7 7 684778 1636 3339678139431420450195 2286200 3031509 0 7 :=
  agree (xs:=[⟨98320,1638,2332780,4303358867302441588,0⟩,⟨98803,1642,2379362,4349582442088585694,0⟩,⟨99301,1647,2425944,4396188300649968771,0⟩,⟨99802,1652,2472526,4443323561959412478,0⟩,⟨100004,1636,2519107,4490109593276617657,0⟩,⟨100432,1636,2565689,4537310718945688508,0⟩,⟨100859,1636,2612271,4584594365319186989,0⟩,⟨101287,1636,2658853,4632179536488611921,0⟩,⟨101715,1636,2705434,4679953207127296132,0⟩,⟨102142,1636,2752016,4727800545371348466,0⟩,⟨102570,1636,2798598,4775943057992823061,0⟩,⟨102998,1636,2845180,4824266277184474880,0⟩,⟨103425,1636,2891762,4872654085165160788,0⟩,⟨103853,1636,2938344,4921774325412411138,0⟩,⟨104281,1636,2984926,4971227596566390625,0⟩,⟨104703,1636,3008217,5020157139114879037,0⟩,⟨104708,1636,3031508,5020737871179152162,0⟩]) (by decide +kernel)

theorem edge_Vale7x10k1 : Coverage 10 7 104000 49171 49171 49171 7 7 684778 1636 3339678139431420450195 2286200 3031509 0 7 :=
  pass_Vale7x10k1_0
end Pine71.Bevel
end UnitVale7x10

section UnitVale7x11
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def bands_Vale7x11k0 : List Pine71.Swell.LabelChain := [⟨329193,1187,6784130,[⟨2015,7139083⟩,⟨3120,7768086⟩,⟨4060,8371720⟩,⟨4225,8373700⟩,⟨5699,8835093⟩,⟨5747,8859354⟩,⟨5749,8860374⟩,⟨6149,9078218⟩,⟨6751,9450156⟩,⟨7352,9862702⟩,⟨8155,10462237⟩,⟨8756,10938758⟩,⟨9559,11603917⟩,⟨10361,12293758⟩,⟨11431,13244424⟩,⟨12834,14529906⟩,⟨14706,16293400⟩,⟨16578,18094813⟩,⟨19074,20536239⟩,⟨21705,23142754⟩,⟨25215,26654705⟩,⟨28724,30191859⟩,⟨30729,32221240⟩,⟨33404,34935849⟩,⟨34963,36520999⟩,⟨36133,37714462⟩,⟨52512,54599161⟩]⟩,⟨658386,1187,9520068,[⟨2015,9721955⟩,⟨3120,10247522⟩,⟨4225,10880218⟩,⟨5699,11817415⟩,⟨5747,11850314⟩,⟨5749,11850314⟩,⟨6149,11867933⟩,⟨6751,11985278⟩,⟨7352,12185479⟩,⟨8155,12550580⟩,⟨8756,12880112⟩,⟨9559,13378137⟩,⟨10361,13927326⟩,⟨11431,14721597⟩,⟨12834,15842215⟩,⟨14706,17435561⟩,⟨16578,19105885⟩,⟨19074,21413150⟩,⟨21705,23912102⟩,⟨25215,27315901⟩,⟨28724,30771615⟩,⟨30729,32762887⟩,⟨33404,35433832⟩,⟨34963,36996639⟩,⟨36133,38188815⟩,⟨52512,55067192⟩]⟩]
theorem card_Vale7x11k0 : Card 11 7 104000 45011 658386 1588 2605698812513503742349 := by
  have hp : pageMixBands 11 7 104000 45011 658386 1588 bands_Vale7x11k0=true := by decide +kernel
  refine plainCardBands hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale7x11k0_0 : Coverage 11 7 104000 45011 45011 45011 7 7 658386 1588 2605698812513503742349 2073320 2444570 0 7 :=
  agree (xs:=[⟨95989,1641,2075428,3390313364923907040,0⟩,⟨96009,1641,2077537,3392044074680975510,0⟩,⟨96042,1641,2079647,3394922595584004486,0⟩,⟨96048,1641,2081756,3395446083682894016,0⟩,⟨96081,1641,2083866,3398325931599495698,0⟩,⟨96087,1641,2085975,3398849660894318674,0⟩,⟨96120,1641,2088085,3401730834952013240,0⟩,⟨96125,1641,2090194,3402167474320997128,0⟩,⟨96171,1642,2092303,3405137304608309110,0⟩,⟨96176,1642,2094412,3405574144710625652,0⟩,⟨95565,1588,2098631,3408807560869325238,0⟩,⟨95603,1588,2102850,3412129832072540030,0⟩,⟨95640,1588,2107069,3415366101032685060,0⟩,⟨95716,1588,2115506,3422017981592833616,0⟩,⟨95791,1588,2123944,3428588145539975544,0⟩,⟨95936,1588,2132382,3441306794821057276,0⟩,⟨95941,1588,2140819,3441745752422207994,0⟩,⟨96104,1589,2157694,3455014295422571736,0⟩,⟨96267,1590,2174569,3468307163056104619,0⟩,⟨96430,1591,2191444,3481653822506238066,0⟩,⟨96606,1593,2208319,3495047487581675906,0⟩,⟨96928,1595,2225194,3521473723800937818,0⟩,⟨96933,1595,2242069,3521921283265983705,0⟩,⟨97275,1598,2275819,3549090671365807250,0⟩,⟨97445,1588,2309569,3576082352808525950,0⟩,⟨97746,1588,2343319,3603254762709244878,0⟩,⟨98047,1588,2377069,3630517529368452225,0⟩,⟨98342,1588,2393944,3657323985210609705,0⟩,⟨98347,1588,2410819,3657779072166460275,0⟩,⟨98498,1588,2427694,3671534285868992976,0⟩,⟨98648,1588,2444569,3685220566804432279,0⟩]) (by decide +kernel)

private theorem pass_Vale7x11k0_1 : Coverage 11 7 104000 45011 45011 45011 7 7 658386 1588 2605698812513503742349 2444570 2613320 0 7 :=
  agree (xs:=[⟨98799,1588,2461444,3699020325768007571,0⟩,⟨98949,1588,2478319,3712750711613559474,0⟩,⟨99099,1588,2495194,3726502967119033721,0⟩,⟨99250,1588,2512069,3740368918646854146,0⟩,⟨99400,1588,2528944,3754164836606237149,0⟩,⟨99550,1588,2545819,3767982401158123746,0⟩,⟨99626,1588,2554257,3774991538792302173,0⟩,⟨99701,1588,2562694,3781913870089552004,0⟩,⟨99776,1588,2571131,3788841575108515726,0⟩,⟨99851,1588,2579569,3795774644307643951,0⟩,⟨99926,1588,2588006,3802713068109796623,0⟩,⟨99964,1588,2592225,3806230576897715800,0⟩,⟨100002,1588,2596444,3809749456550808420,0⟩,⟨100039,1588,2600663,3813177050138135466,0⟩,⟨100077,1588,2604881,3816698631757747083,0⟩,⟨100114,1588,2609100,3820128853818431622,0⟩,⟨100146,1588,2611210,3823096576683744978,0⟩,⟨100152,1588,2613319,3823653132493348723,0⟩]) (by decide +kernel)

theorem edge_Vale7x11k0 : Coverage 11 7 104000 45011 45011 45011 7 7 658386 1588 2605698812513503742349 2073320 2613320 0 7 :=
  (Coverage.join pass_Vale7x11k0_0 pass_Vale7x11k0_1)
private def ns_Vale7x11k1 : List Node := [⟨2112,10187999⟩,⟨3270,10738921⟩,⟨4428,11402082⟩,⟨5972,12383903⟩,⟨6022,12417364⟩,⟨6025,12417364⟩,⟨6497,12443406⟩,⟨7199,12595261⟩,⟨7900,12849381⟩,⟨8835,13305468⟩,⟨9536,13713626⟩,⟨10471,14324529⟩,⟨11406,14994172⟩,⟨12654,15956748⟩,⟨14290,17305526⟩,⟨16472,19210247⟩,⟨18654,21196595⟩,⟨21564,23929417⟩,⟨23609,25889701⟩,⟨26337,28540782⟩,⟨29064,31221401⟩,⟨32701,34830727⟩,⟨34973,37100340⟩,⟨36678,38845734⟩,⟨46906,49383822⟩,⟨60545,63440135⟩]
theorem card_Vale7x11k1 : Card 11 7 104000 51896 658386 1587 4053823855122460810254 := by
  have hp : pageMix 11 7 104000 51896 658386 1587 1245 9976242 ns_Vale7x11k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale7x11k1_0 : Coverage 11 7 104000 51896 51896 51896 7 7 658386 1587 4053823855122460810254 2613320 3209833 0 7 :=
  agree (xs:=[⟨101875,1657,2687883,5212079383534979995,0⟩,⟨101686,1601,2762447,5294255313615007830,0⟩,⟨102485,1609,2837011,5380598270306560035,0⟩,⟨102793,1587,2911575,5466052171063954545,0⟩,⟨104122,1587,3060703,5639556097069767635,0⟩,⟨105450,1587,3209832,5815299192285469350,0⟩]) (by decide +kernel)

theorem edge_Vale7x11k1 : Coverage 11 7 104000 51896 51896 51896 7 7 658386 1587 4053823855122460810254 2613320 3209833 0 7 :=
  pass_Vale7x11k1_0
end Pine71.Bevel
end UnitVale7x11

section UnitVale7x12
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale7x12k0 : List Node := [⟨1668,9988759⟩,⟨2099,10133179⟩,⟨2674,10386483⟩,⟨3250,10680285⟩,⟨3825,10999668⟩,⟨4401,11339050⟩,⟨5168,11815037⟩,⟨5936,12314698⟩,⟨5990,12351380⟩,⟨5993,12351380⟩,⟨6168,12351767⟩,⟨6401,12369188⟩,⟨6711,12416554⟩,⟨7022,12488454⟩,⟨7332,12581342⟩,⟨7643,12693222⟩,⟨8057,12867465⟩,⟨8471,13066717⟩,⟨8781,13230160⟩,⟨9092,13404986⟩,⟨9506,13652733⟩,⟨9920,13915653⟩,⟨10334,14191907⟩,⟨10748,14479941⟩,⟨11300,14880052⟩,⟨11852,15296148⟩,⟨12576,15862569⟩,⟨13300,16448883⟩,⟨14266,17256849⟩,⟨15232,18088988⟩,⟨16198,18940926⟩,⟨17164,19809280⟩,⟨18452,20988114⟩,⟨19740,22186621⟩,⟨21098,23467556⟩,⟨22456,24763044⟩,⟨23232,25508864⟩,⟨24008,26258222⟩,⟨25043,27262619⟩,⟨26078,28272033⟩,⟨27889,30048636⟩,⟨29700,31836357⟩,⟨31080,33204871⟩,⟨32460,34578027⟩,⟨33495,35610593⟩,⟨34530,36645240⟩,⟨38755,40982859⟩,⟨42981,45336881⟩,⟨48615,51142402⟩,⟨54250,56949632⟩,⟨54308,57009408⟩,⟨54366,57069183⟩]
theorem card_Vale7x12k0 : Card 12 7 104000 46600 649623 1573 3068394124582831739748 := by
  have hp : pageMix 12 7 104000 46600 649623 1573 1237 9923324 ns_Vale7x12k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale7x12k0_0 : Coverage 12 7 104000 46600 46600 46600 7 7 649623 1573 3068394124582831739748 2155440 2796690 0 7 :=
  agree (xs:=[⟨96507,1623,2155857,3704871613936348197,0⟩,⟨96511,1623,2156274,3705251671736847829,0⟩,⟨96518,1623,2157109,3705916815412021647,0⟩,⟨96526,1623,2157944,3706677045877009931,0⟩,⟨96534,1623,2158779,3707437347015597575,0⟩,⟨96541,1623,2159614,3708102668479041764,0⟩,⟨96536,1622,2160449,3708863102105743588,0⟩,⟨96564,1623,2162118,3710289105564415270,0⟩,⟨96567,1622,2163788,3711810449608976222,0⟩,⟨96582,1622,2165458,3713236966169429645,0⟩,⟨96625,1623,2168798,3716090743773681960,0⟩,⟨96668,1624,2172138,3718945513614835525,0⟩,⟨96698,1624,2175478,3721801275203110340,0⟩,⟨96759,1624,2182157,3727611046835619021,0⟩,⟨96820,1624,2188837,3733424912627739197,0⟩,⟨96881,1624,2195516,3739242868431052622,0⟩,⟨97028,1626,2208876,3750795490304360548,0⟩,⟨97150,1626,2222235,3762459831648046029,0⟩,⟨97284,1627,2235595,3774044640662400744,0⟩,⟨97432,1629,2248955,3785741368120546205,0⟩,⟨97554,1629,2262314,3797454304335586206,0⟩,⟨97702,1631,2275673,3809183414960755827,0⟩,⟨97825,1631,2289032,3821025004565574424,0⟩,⟨97327,1575,2315751,3843404651798683501,0⟩,⟨97590,1577,2342470,3866360940159685850,0⟩,⟨97854,1579,2369189,3889475063413686662,0⟩,⟨98159,1584,2395908,3912550872077579284,0⟩,⟨98396,1584,2422626,3935883058153142369,0⟩,⟨98928,1588,2476064,3982925192927802254,0⟩,⟨99188,1573,2529501,4029609421217418956,0⟩,⟨99659,1573,2582939,4076624994781649586,0⟩,⟨100131,1573,2636376,4123971034495685959,0⟩,⟨100603,1573,2689814,4171545544132698072,0⟩,⟨101074,1573,2743251,4219244536744338695,0⟩,⟨101310,1573,2769970,4243228509308696882,0⟩,⟨101546,1573,2796689,4267268026936313742,0⟩]) (by decide +kernel)

private theorem pass_Vale7x12k0_1 : Coverage 12 7 104000 46600 46600 46600 7 7 649623 1573 3068394124582831739748 2796690 3009605 0 7 :=
  agree (xs:=[⟨101782,1573,2823407,4291362764240310479,0⟩,⟨102018,1573,2850126,4315512392344008329,0⟩,⟨102254,1573,2876845,4339716578880928560,0⟩,⟨102490,1573,2903564,4363974987994792472,0⟩,⟨102725,1573,2930282,4388332237703098388,0⟩,⟨102843,1573,2943641,4400632682113623190,0⟩,⟨102961,1573,2957001,4412946611389845325,0⟩,⟨103079,1573,2970360,4425273980543494842,0⟩,⟨103138,1573,2977040,4431442690949253692,0⟩,⟨103197,1573,2983720,4437614744343954572,0⟩,⟨103256,1573,2990399,4443790135035903583,0⟩,⟨103286,1573,2993739,4446931442260342518,0⟩,⟨103315,1573,2997079,4449968857318260124,0⟩,⟨103345,1573,3000419,4453111856378229453,0⟩,⟨103359,1573,3002089,4454578883334821452,0⟩,⟨103374,1573,3003759,4456150905469036894,0⟩,⟨103389,1573,3005429,4457723142205322156,0⟩,⟨103398,1573,3006264,4458666587216804662,0⟩,⟨103404,1573,3007099,4459295593449242629,0⟩,⟨103411,1573,3007934,4460029477412430756,0⟩,⟨103418,1573,3008769,4460763408060427852,0⟩,⟨103422,1573,3009187,4461182817958968190,0⟩,⟨103426,1573,3009604,4461602243096595548,0⟩]) (by decide +kernel)

private theorem pass_Vale7x12k0_2 : Coverage 12 7 104000 46600 46600 46600 7 7 649623 1573 3068394124582831739748 3009605 3010440 0 7 :=
  agree (xs:=[⟨103428,1573,3009813,4461811961379506197,0⟩,⟨103429,1573,3010021,4461916821949387636,0⟩,⟨103431,1573,3010230,4462126545945862546,0⟩,⟨103433,1573,3010439,4462336273751099889,0⟩]) (by decide +kernel)

theorem edge_Vale7x12k0 : Coverage 12 7 104000 46600 46600 46600 7 7 649623 1573 3068394124582831739748 2155440 3010440 0 7 :=
  (Coverage.join pass_Vale7x12k0_0 (Coverage.join pass_Vale7x12k0_1 pass_Vale7x12k0_2))
private def ns_Vale7x12k1 : List Node := [⟨1668,10350647⟩,⟨2180,10517166⟩,⟨3375,11085512⟩,⟨4570,11769687⟩,⟨6165,12783765⟩,⟨6217,12819454⟩,⟨6219,12819454⟩,⟨6688,12842678⟩,⟨7387,12988788⟩,⟨8086,13235250⟩,⟨9018,13679580⟩,⟨9716,14078123⟩,⟨10648,14676845⟩,⟨11580,15334722⟩,⟨12823,16281678⟩,⟨14453,17611904⟩,⟨16628,19495251⟩,⟨18802,21461741⟩,⟨20044,22612260⟩,⟨21702,24171567⟩,⟨23740,26117249⟩,⟨26458,28749716⟩,⟨29176,31414051⟩,⟨32800,35002280⟩,⟨44690,47227690⟩,⟨60545,63565743⟩]
theorem card_Vale7x12k1 : Card 12 7 104000 51896 649623 1508 4209286268411169202982 := by
  have hp : pageMix 12 7 104000 51896 649623 1508 1284 10298729 ns_Vale7x12k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale7x12k1_0 : Coverage 12 7 104000 51896 51896 51896 7 7 649623 1508 4209286268411169202982 3010440 3388157 0 7 :=
  agree (xs:=[⟨103153,1510,3104868,5685122895888022105,0⟩,⟨104153,1521,3199297,5794325395767456871,0⟩,⟨105509,1508,3293727,6012850982127667982,0⟩,⟨105515,1508,3388156,6013680553263606017,0⟩]) (by decide +kernel)

theorem edge_Vale7x12k1 : Coverage 12 7 104000 51896 51896 51896 7 7 649623 1508 4209286268411169202982 3010440 3388157 0 7 :=
  pass_Vale7x12k1_0
end Pine71.Bevel
end UnitVale7x12

section UnitVale7x13
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def bands_Vale7x13k0 : List Pine71.Swell.LabelChain := [⟨162405,1248,5179709,[⟨2118,5647708⟩,⟨3015,6216930⟩,⟨3280,6232274⟩,⟨4441,6670583⟩,⟨5990,7718324⟩,⟨6040,7756904⟩,⟨6043,7759226⟩,⟨6422,8058426⟩,⟨7000,8534079⟩,⟨7577,9027451⟩,⟨8347,9707980⟩,⟨9694,10942218⟩,⟨10464,11665802⟩,⟨11491,12645679⟩,⟨12838,13950167⟩,⟨14635,15714755⟩,⟨16431,17497721⟩,⟨18827,19896831⟩,⟨21353,22443466⟩,⟨22796,23904008⟩,⟨24721,25857365⟩,⟨28089,29285327⟩,⟨30014,31249088⟩,⟨32581,33871628⟩,⟨33703,35019056⟩,⟨35201,36551936⟩,⟨50921,52758204⟩]⟩,⟨324811,1248,7130097,[⟨2118,7503008⟩,⟨3280,8164332⟩,⟨4266,8796492⟩,⟨4441,8799928⟩,⟨5990,9285118⟩,⟨6040,9310391⟩,⟨6043,9311922⟩,⟨6422,9517178⟩,⟨7000,9869435⟩,⟨7577,10258706⟩,⟨8347,10823114⟩,⟨9694,11899334⟩,⟨10464,12551182⟩,⟨11491,13450598⟩,⟨12838,14669378⟩,⟨14635,16344537⟩,⟨16431,18057916⟩,⟨18827,20385087⟩,⟨21353,22873524⟩,⟨22796,24306657⟩,⟨24721,26228468⟩,⟨28089,29611705⟩,⟨30014,31554437⟩,⟨32581,34152820⟩,⟨33703,35290851⟩,⟨35201,36815086⟩,⟨50921,53019723⟩]⟩,⟨487217,1248,8674214,[⟨2118,8964847⟩,⟨3280,9567230⟩,⟨4441,10268221⟩,⟨5228,10780136⟩,⟨5990,10865799⟩,⟨6040,10877670⟩,⟨6043,10878404⟩,⟨6422,10988980⟩,⟨7000,11216694⟩,⟨7577,11500747⟩,⟨8347,11947658⟩,⟨9694,12863840⟩,⟨10464,13443016⟩,⟨11491,14260934⟩,⟨12838,15392944⟩,⟨14635,16977642⟩,⟨16431,18620706⟩,⟨18827,20875269⟩,⟨21353,23305037⟩,⟨22796,24710563⟩,⟨24721,26600619⟩,⟨28089,29938868⟩,⟨30014,31860462⟩,⟨32581,34434574⟩,⟨33703,35563165⟩,⟨35201,37082941⟩,⟨50921,53284149⟩]⟩,⟨649623,1248,10007061,[⟨2118,10219118⟩,⟨3280,10771557⟩,⟨4441,11436069⟩,⟨5990,12420624⟩,⟨6040,12454480⟩,⟨6043,12454480⟩,⟨6422,12469259⟩,⟨7000,12572081⟩,⟨7577,12750476⟩,⟨8347,13079239⟩,⟨9694,13834239⟩,⟨10464,14340143⟩,⟨11491,15075850⟩,⟨12838,16120305⟩,⟨14635,17613731⟩,⟨16431,19185877⟩,⟨18827,21367254⟩,⟨21353,23737933⟩,⟨22796,25115670⟩,⟨24721,26973778⟩,⟨28089,30266793⟩,⟨30014,32167144⟩,⟨32581,34716876⟩,⟨33703,35835990⟩,⟨35201,37355207⟩,⟨50921,53551527⟩]⟩]
theorem card_Vale7x13k0 : Card 13 7 104000 43647 649623 1550 2494505635490431941851 := by
  have hp : pageMixBands 13 7 104000 43647 649623 1550 bands_Vale7x13k0=true := by decide +kernel
  refine plainCardBands hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale7x13k0_0 : Coverage 13 7 104000 43647 43647 43647 7 7 649623 1550 2494505635490431941851 2207560 2355216 0 7 :=
  agree (xs:=[⟨96191,1556,2214590,3288971238460591513,0⟩,⟨96265,1557,2221621,3294111861084332896,0⟩,⟨96327,1557,2228652,3299340583874939215,0⟩,⟨96401,1558,2235684,3304488735194103286,0⟩,⟨96463,1558,2242715,3309725103645227200,0⟩,⟨96537,1559,2249746,3314880770931029888,0⟩,⟨96598,1559,2256777,3320040160895130607,0⟩,⟨96660,1559,2263809,3325287942479070221,0⟩,⟨96734,1560,2270840,3330454829182948149,0⟩,⟨96796,1560,2277871,3335710223821909972,0⟩,⟨96727,1550,2284902,3340884594288871374,0⟩,⟨96788,1550,2291934,3346062671371306062,0⟩,⟨96849,1550,2298965,3351244451841031477,0⟩,⟨96910,1550,2305996,3356429932457754020,0⟩,⟨96971,1550,2313027,3361619109969060895,0⟩,⟨97033,1550,2320059,3366897140899179458,0⟩,⟨97094,1550,2327090,3372093762864196571,0⟩,⟨97155,1550,2334121,3377294071839860126,0⟩,⟨97216,1550,2341152,3382498064525102400,0⟩,⟨97277,1550,2348184,3387705737606736396,0⟩,⟨97338,1550,2355215,3392917087759464184,0⟩]) (by decide +kernel)

private theorem pass_Vale7x13k0_1 : Coverage 13 7 104000 43647 43647 43647 7 7 649623 1550 2494505635490431941851 2355216 2432560 0 7 :=
  agree (xs:=[⟨97400,1550,2362246,3398217634428208683,0⟩,⟨97461,1550,2369277,3403436388841019227,0⟩,⟨97522,1550,2376309,3408658810221122969,0⟩,⟨97583,1550,2383340,3413884895194558711,0⟩,⟨97644,1550,2390371,3419114640375254399,0⟩,⟨97705,1550,2397402,3424348042365018598,0⟩,⟨97756,1550,2400918,3428726313859403205,0⟩,⟨97767,1550,2404434,3429670981538233904,0⟩,⟨97797,1550,2407949,3432247951128398161,0⟩,⟨97828,1550,2411465,3434911746710207472,0⟩,⟨97858,1550,2414980,3437490510083829339,0⟩,⟨97889,1550,2418496,3440156158367586207,0⟩,⟨97919,1550,2422011,3442736713831008345,0⟩,⟨97950,1550,2425527,3445404213063523930,0⟩,⟨97970,1550,2427285,3447125679179490385,0⟩,⟨97981,1550,2429043,3448072652268279732,0⟩,⟨97996,1550,2430801,3449364169844392235,0⟩,⟨98011,1550,2432559,3450655907339055005,0⟩]) (by decide +kernel)

theorem edge_Vale7x13k0 : Coverage 13 7 104000 43647 43647 43647 7 7 649623 1550 2494505635490431941851 2207560 2432560 0 7 :=
  (Coverage.join pass_Vale7x13k0_0 pass_Vale7x13k0_1)
private def ns_Vale7x13k1 : List Node := [⟨2197,10600505⟩,⟨3402,11173432⟩,⟨4606,11862595⟩,⟨6213,12884070⟩,⟨6266,12920492⟩,⟨6268,12920492⟩,⟨6697,12938719⟩,⟨7344,13062980⟩,⟨7990,13275613⟩,⟨8853,13664101⟩,⟨9499,14015288⟩,⟨10362,14546556⟩,⟨11224,15133043⟩,⟨12375,15982775⟩,⟨13884,17182652⟩,⟨15896,18889020⟩,⟨17908,20679123⟩,⟨20592,23154563⟩,⟨23421,25836840⟩,⟨27194,29490694⟩,⟨29349,31605087⟩,⟨32224,34448430⟩,⟨35458,37670366⟩,⟨35998,38210328⟩,⟨44802,47277114⟩,⟨56541,59373980⟩]
theorem card_Vale7x13k1 : Card 13 7 104000 48464 649623 1622 3562163514822578818318 := by
  have hp : pageMix 13 7 104000 48464 649623 1622 1294 10380529 ns_Vale7x13k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale7x13k1_0 : Coverage 13 7 104000 48464 48464 48464 7 7 649623 1622 3562163514822578818318 2432560 2927560 0 7 :=
  agree (xs:=[⟨99393,1629,2463497,4307211760344060125,0⟩,⟨99676,1629,2494434,4337279500808943475,0⟩,⟨99857,1622,2525372,4367284117973302443,0⟩,⟨100139,1622,2556309,4397701267050206832,0⟩,⟨100421,1622,2587247,4428208312390289985,0⟩,⟨100702,1622,2618184,4458696104435442431,0⟩,⟨100984,1622,2649122,4489381139160053640,0⟩,⟨101265,1622,2680059,4520045289310998507,0⟩,⟨101547,1622,2710996,4550906293492077488,0⟩,⟨101829,1622,2741934,4581854663642975617,0⟩,⟨102110,1622,2772871,4612779667296482815,0⟩,⟨102392,1622,2803809,4643900880771143176,0⟩,⟨102673,1622,2834746,4674997052124737730,0⟩,⟨102814,1622,2850215,4690632389152112959,0⟩,⟨102955,1622,2865684,4706288966945390482,0⟩,⟨103096,1622,2881152,4721966718490769072,0⟩,⟨103237,1622,2896621,4737665577090650833,0⟩,⟨103307,1622,2904356,4745467156578152143,0⟩,⟨103377,1622,2912090,4753273913787875503,0⟩,⟨103448,1622,2919825,4761197477015077456,0⟩,⟨103518,1622,2927559,4769014639144571327,0⟩]) (by decide +kernel)

theorem edge_Vale7x13k1 : Coverage 13 7 104000 48464 48464 48464 7 7 649623 1622 3562163514822578818318 2432560 2927560 0 7 :=
  pass_Vale7x13k1_0
private def ns_Vale7x13k2 : List Node := [⟨2251,10863804⟩,⟨3486,11450958⟩,⟨4721,12157912⟩,⟨6368,13204907⟩,⟨6422,13242164⟩,⟨6424,13242164⟩,⟨6890,13263642⟩,⟨7586,13404171⟩,⟨8282,13642657⟩,⟨9210,14074592⟩,⟨9906,14463928⟩,⟨10834,15049577⟩,⟨11762,15694647⟩,⟨13001,16626284⟩,⟨14625,17937396⟩,⟨16792,19797765⟩,⟨18958,21743719⟩,⟨21847,24428815⟩,⟨23877,26358439⟩,⟨26585,28971703⟩,⟨29292,31617278⟩,⟨32903,35183818⟩,⟨34031,36304776⟩,⟨36851,39200546⟩,⟨47005,49659899⟩,⟨60545,63612194⟩]
theorem card_Vale7x13k2 : Card 13 7 104000 51896 649623 1547 4363943037049862876382 := by
  have hp : pageMix 13 7 104000 51896 649623 1547 1326 10638587 ns_Vale7x13k2=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale7x13k2_0 : Coverage 13 7 104000 51896 51896 51896 7 7 649623 1547 4363943037049862876382 2927560 3566481 0 7 :=
  agree (xs:=[⟨103988,1566,3087289,5671554388222204245,0⟩,⟨105040,1547,3247019,5856883468802121137,0⟩,⟨106427,1547,3406749,6045906564793152321,0⟩,⟨107814,1547,3566480,6238886050819848639,0⟩]) (by decide +kernel)

theorem edge_Vale7x13k2 : Coverage 13 7 104000 51896 51896 51896 7 7 649623 1547 4363943037049862876382 2927560 3566481 0 7 :=
  pass_Vale7x13k2_0
end Pine71.Bevel
end UnitVale7x13

section UnitRill6x18p0
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Rill6x18p0k0 : List Node := [⟨122,766571⟩,⟨160,778809⟩,⟨198,795274⟩,⟨249,821044⟩,⟨338,871978⟩,⟨389,903521⟩,⟨457,947648⟩,⟨461,950582⟩,⟨462,950582⟩,⟨490,951380⟩,⟨535,959461⟩,⟨579,973179⟩,⟨639,998990⟩,⟨683,1021996⟩,⟨743,1057695⟩,⟨803,1097361⟩,⟨883,1155009⟩,⟨987,1236056⟩,⟨1047,1285214⟩,⟨1127,1352890⟩,⟨1266,1474985⟩,⟨1346,1547265⟩,⟨1453,1645717⟩,⟨1583,1767511⟩,⟨1757,1933388⟩,⟨1931,2101721⟩,⟨2030,2198349⟩,⟨2164,2329937⟩,⟨2309,2473192⟩,⟨2418,2584230⟩,⟨3072,3257705⟩,⟨3944,4156102⟩]
theorem card_Rill6x18p0k0 : Card 18 6 8376 3944 37200 106 140661457175831366 := by
  have hp : pageMix 18 6 8376 3944 37200 106 94 762910 ns_Rill6x18p0k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Rill6x18p0k0_0 : Coverage 18 6 8376 3944 3944 3944 6 6 37200 106 140661457175831366 2708160 4279777 0 6 :=
  agree (xs:=[⟨8305,134,2806385,187885695479027,0⟩,⟨8313,130,2904611,191919478718137,0⟩,⟨8385,130,3002837,196013241847218,0⟩,⟨8387,126,3101063,200066451780985,0⟩,⟨8475,127,3199289,204211357644136,0⟩,⟨8470,123,3297515,208190879231946,0⟩,⟨8539,123,3395741,212369352796591,0⟩,⟨8547,120,3493967,216349174276937,0⟩,⟨8553,117,3592193,220454364009803,0⟩,⟨8618,117,3690419,224541265958876,0⟩,⟨8682,114,3886871,232712913337396,0⟩,⟨8762,112,4083323,240893880593043,0⟩,⟨8814,109,4279776,249057503341596,0⟩]) (by decide +kernel)

theorem edge_Rill6x18p0k0 : Coverage 18 6 8376 3944 3944 3944 6 6 37200 106 140661457175831366 2708160 4279777 0 6 :=
  pass_Rill6x18p0k0_0
end Pine71.Bevel
end UnitRill6x18p0
end PackP16Vale6x11
