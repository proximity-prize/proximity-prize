import ProximityPrize.SubmissionLower.P16AffineQuick
import ProximityPrize.SubmissionLower.P16BevelQuartic
import ProximityPrize.SubmissionLower.P16CliffWindow
import ProximityPrize.SubmissionLower.P16LinearGraph
import ProximityPrize.SubmissionLower.P16BevelTangent
import ProximityPrize.SubmissionLower.P16BevelRank
import ProximityPrize.SubmissionLower.P16Slateord9_17
import ProximityPrize.SubmissionLower.P16AffineQuadratic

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
    (∑ t ∈ range (w+1),FourthMotion.increment ⟨a,w,z,p,2*z⟩ ⟨a-b,w-u,z-2,p-f,2*z-4⟩ (scaleV f) (shiftV f q) t*r t)≤c ∧
      ∀ t≤w,Mixed σ b u a w l e q t (r t)

theorem voucher (h : pageMix σ b u a w l e i x xs=true)
    (ok : FourthMotion.zone a w z p (2*z) ∧ FourthMotion.zone (a-b) (w-u) (z-2) (p-f) (2*z-4) ∧
      0<q ∧ q≤u ∧ stride σ=radius v)
    (hc : checkV b u f q a w z p v i x c xs=true) :
    Voucher σ b u f q a w z p l e c := by
  obtain ⟨ha,hb,hq,hu,hv⟩ := ok
  obtain ⟨hh,h'⟩ := page_basic h
  refine ⟨hh,fun hn => ⟨bdr v q i x xs,?_,?_⟩⟩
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
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈FourthMotion.roof φ l ⟨a,w,z₀,p₀,2*z₀⟩ (scaleV r₂) (n+1))
    (hW : r₂=2 → DoubleCut.spanIndex 2 H=4 ∧ Banner.width H=6)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*stride σ*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel σ b u₁:ℚ)+18) < shared l k μ τ (cost σ b u₁ a w)
      (cost σ b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨hd,hv,B,v,hB,hSet⟩ := alongside hh g hn hx hp hr hpath hφ hf
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := duoGuard hφ hf hsep hd hb hsmall hv hu h₀ hroof hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) (duoWiden hroof)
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

theorem selectDuoF {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Highway σ φ δ g.d H J I₀ b u₁)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈FourthMotion.roof φ l ⟨a,w,z₀,p₀,2*z₀⟩ (scaleV r₂) (n+1))
    (hW : r₂=2 → DoubleCut.spanIndex 2 H=4 ∧ Banner.width H=6)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*stride σ*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel σ b u₁:ℚ)+18) < sharpened l k μ τ (cost σ b u₁ a w)
      (cost σ b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨hd,hv,B,v,hB,hSet⟩ := alongside hh g hn hx hp hr hpath hφ hf
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := duoGuard hφ hf hsep hd hb hsmall hv hu h₀ hroof hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) (duoWiden hroof)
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

theorem rejectDuo {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Highway σ φ δ g.d H J I₀ b u₁)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈FourthMotion.roof φ l ⟨a,w,z₀,p₀,2*z₀⟩ (scaleV r₂) (n+1))
    (hW : r₂=2 → DoubleCut.spanIndex 2 H=4 ∧ Banner.width H=6)
    (page : Basics σ b u₁ a w l e)
    (hs : Mixed σ b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1030) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47244*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectDuo hh g hn page.floor hp hr hpath hφ hf ρ h₀ hroof hW page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectDuoF hh g hn page.floor hp hr hpath hφ hf ρ h₀ hroof hW page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆



end Pine71.Swell.Affine
end
end
end UnitDuoSelect

section UnitAspen6x2r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x2r2p2q6m0a0e0 : pageMix ((32,0,false),false) 2 6 345000 131183 1656804 3762 3431 27475734 [⟨4456,27615107⟩,⟨5824,28061061⟩,⟨7192,28657067⟩,⟨9016,29581394⟩,⟨12207,31410012⟩,⟨16463,34218851⟩,⟨17568,34248578⟩,⟨19043,34490684⟩,⟨20517,34918131⟩,⟨22483,35713631⟩,⟨23957,36444225⟩,⟨25923,37560095⟩,⟨27888,38805372⟩,⟨30510,40625532⟩,⟨33950,43222766⟩,⟨35915,44788845⟩,⟨38537,46952271⟩,⟨43124,50896121⟩,⟨45745,53220765⟩,⟨49240,56383385⟩,⟨52004,58926575⟩,⟨55690,62365474⟩,⟨59375,65848226⟩,⟨64290,70549728⟩,⟨70433,76497218⟩,⟨78624,84520416⟩,⟨81081,86943464⟩,⟨84358,90235799⟩,⟨104425,110877723⟩,⟨131183,138415875⟩]=true := by decide +kernel
theorem leaf6x2r2p2q6m0a0e0 : Voucher ((32,0,false),false) 2 6 2 6 345000 131183 32665 56278 1656804 3762 126794673472874571940411 := by
  apply voucher (v:=6) road6x2r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x2r2p2q6m0

section UnitAspen6x3r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x3r2p2q6m0a0e0 : pageMix ((32,0,false),false) 3 6 345000 128830 2364698 5150 2808 22502968 [⟨3648,22616794⟩,⟨4768,22981694⟩,⟨7383,24227068⟩,⟨9997,25725054⟩,⟨13484,28026215⟩,⟨14595,28072041⟩,⟨16078,28372153⟩,⟨17560,28881570⟩,⟨19537,29804449⟩,⟨21019,30635550⟩,⟨22996,31885818⟩,⟨24972,33261659⟩,⟨27608,35246122⟩,⟨31066,38039985⟩,⟨35678,42000723⟩,⟨40290,46144244⟩,⟨42925,48570725⟩,⟨46440,51858847⟩,⟨52925,58042048⟩,⟨56630,61626021⟩,⟨61572,66450356⟩,⟨70219,74982005⟩,⟨75160,79895989⟩,⟨81750,86483062⟩,⟨86691,91441951⟩,⟨93279,98075353⟩,⟨99867,104728900⟩,⟨108652,113626293⟩,⟨114417,119477692⟩,⟨128830,134290843⟩]=true := by decide +kernel
theorem leaf6x3r2p2q6m0a0e0 : Voucher ((32,0,false),false) 3 6 2 6 345000 128830 32079 55928 2364698 5150 118565368218476157265586 := by
  apply voucher (v:=6) road6x3r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x3r2p2q6m0a1e0 : pageMix ((32,0,false),false) 3 6 345000 128830 2364698 4594 2808 22502968 [⟨3648,22616794⟩,⟨4768,22981694⟩,⟨7383,24227068⟩,⟨9997,25725054⟩,⟨13484,28026215⟩,⟨14595,28072041⟩,⟨16078,28372153⟩,⟨17560,28881570⟩,⟨19537,29804449⟩,⟨21019,30635550⟩,⟨22996,31885818⟩,⟨24972,33261659⟩,⟨27608,35246122⟩,⟨31066,38039985⟩,⟨33042,39709599⟩,⟨35678,42000723⟩,⟨40290,46144244⟩,⟨42925,48570725⟩,⟨46440,51858847⟩,⟨50145,55375572⟩,⟨55087,60129602⟩,⟨60028,64938384⟩,⟨66617,71416169⟩,⟨71558,76311282⟩,⟨78146,82876453⟩,⟨84734,89476041⟩,⟨93520,98318421⟩,⟨100725,105596712⟩,⟨103608,108514619⟩,⟨128830,134486602⟩]=true := by decide +kernel
theorem leaf6x3r2p2q6m0a1e0 : Voucher ((32,0,false),false) 3 6 2 6 345000 128830 32079 55928 2364698 4594 118565564359474630205096 := by
  apply voucher (v:=6) road6x3r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x3r2p2q6m0

section UnitAspen6x3r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x3r2p3q6m0a0e0 : pageMix ((32,0,false),false) 3 6 345000 135909 2380247 4809 2850 22847195 [⟨3702,22962326⟩,⟨4839,23332486⟩,⟨7491,24595034⟩,⟨10143,26114412⟩,⟨13681,28455383⟩,⟨14854,28505789⟩,⟨16420,28833503⟩,⟨17986,29387640⟩,⟨20074,30386811⟩,⟨21639,31283470⟩,⟨23727,32628862⟩,⟨25814,34105704⟩,⟨28598,36230822⟩,⟨32251,39216319⟩,⟨34338,40997148⟩,⟨37122,43438066⟩,⟨41993,47846328⟩,⟨44777,50425941⟩,⟨48489,53917319⟩,⟨52402,57649092⟩,⟨57621,62689955⟩,⟨62840,67786768⟩,⟨69799,74648050⟩,⟨75017,79830263⟩,⟨81976,86779798⟩,⟨88935,93763612⟩,⟨98214,103116380⟩,⟨105824,110813734⟩,⟨108869,113903970⟩,⟨135509,141337066⟩,⟨135909,141748993⟩]=true := by decide +kernel
theorem leaf6x3r2p3q6m0a0e0 : Voucher ((32,0,false),false) 3 6 3 6 345000 135909 33742 58437 2380247 4809 140997584755016719168099 := by
  apply voucher (v:=6) road6x3r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x3r2p3q6m0

section UnitAspen6x4r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x4r2p2q6m0a0e0 : pageMix ((32,0,false),false) 4 6 345000 127084 2434320 4916 2841 22757090 [⟨3690,22872371⟩,⟨4823,23241578⟩,⟨7467,24500678⟩,⟨10110,26015087⟩,⟨13636,28341492⟩,⟨14729,28384356⟩,⟨16187,28671431⟩,⟨17645,29161538⟩,⟨19589,30052258⟩,⟨21047,30856940⟩,⟨22991,32069382⟩,⟨24935,33406808⟩,⟨27527,35338252⟩,⟨30929,38063659⟩,⟨35465,41932836⟩,⟨40001,45986180⟩,⟨42593,48362178⟩,⟨46049,51582119⟩,⟨52427,57643065⟩,⟨56072,61159199⟩,⟨60932,65892009⟩,⟨69437,74266896⟩,⟨74297,79092346⟩,⟨80778,85561187⟩,⟨85638,90432666⟩,⟨92118,96950095⟩,⟨98598,103488223⟩,⟨107238,112231416⟩,⟨110073,115105627⟩,⟨127084,132607621⟩]=true := by decide +kernel
theorem leaf6x4r2p2q6m0a0e0 : Voucher ((32,0,false),false) 4 6 2 6 345000 127084 31644 56085 2434320 4916 118802298022587654043388 := by
  apply voucher (v:=6) road6x4r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x4r2p2q6m0a1e0 : pageMix ((32,0,false),false) 4 6 345000 127084 2434320 4385 2841 22757090 [⟨3690,22872371⟩,⟨4823,23241578⟩,⟨5956,23735087⟩,⟨7467,24500678⟩,⟨10110,26015087⟩,⟨13636,28341492⟩,⟨14729,28384356⟩,⟨16187,28671431⟩,⟨17645,29161538⟩,⟨19589,30052258⟩,⟨21047,30856940⟩,⟨22991,32069382⟩,⟨24935,33406808⟩,⟨27527,35338252⟩,⟨30929,38063659⟩,⟨32873,39694371⟩,⟨35465,41932836⟩,⟨40001,45986180⟩,⟨42593,48362178⟩,⟨46049,51582119⟩,⟨49694,55029806⟩,⟨54554,59690969⟩,⟨59414,64408907⟩,⟨65894,70765943⟩,⟨70754,75572074⟩,⟨77234,82019521⟩,⟨83714,88502249⟩,⟨92354,97187876⟩,⟨97315,102192269⟩,⟨127084,132817864⟩]=true := by decide +kernel
theorem leaf6x4r2p2q6m0a1e0 : Voucher ((32,0,false),false) 4 6 2 6 345000 127084 31644 56085 2434320 4385 118807951168914536096788 := by
  apply voucher (v:=6) road6x4r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x4r2p2q6m0

section UnitAspen6x4r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x4r2p3q6m0a0e0 : pageMix ((32,0,false),false) 4 6 345000 134674 2469131 5101 2900 23227971 [⟨3767,23345791⟩,⟨4923,23722562⟩,⟨7622,25007910⟩,⟨10320,26553889⟩,⟨13918,28927980⟩,⟨15081,28977217⟩,⟨16633,29295603⟩,⟨18184,29834611⟩,⟨20254,30809799⟩,⟨21805,31686457⟩,⟨23875,33004515⟩,⟨25944,34453659⟩,⟨28704,36542033⟩,⟨32325,39479929⟩,⟨34394,41234445⟩,⟨37153,43640149⟩,⟨41981,47989349⟩,⟨44740,50535795⟩,⟨48419,53984217⟩,⟨55208,60467975⟩,⟨59087,64225450⟩,⟨64261,69282342⟩,⟨73314,78223397⟩,⟨78487,83372343⟩,⟨85385,90272196⟩,⟨90557,95466158⟩,⟨97455,102415524⟩,⟨106652,111712404⟩,⟨113550,118704079⟩,⟨134674,140430964⟩]=true := by decide +kernel
theorem leaf6x4r2p3q6m0a0e0 : Voucher ((32,0,false),false) 4 6 3 6 345000 134674 33534 57775 2469131 5101 142658680511048439656966 := by
  apply voucher (v:=6) road6x4r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x4r2p3q6m0a1e0 : pageMix ((32,0,false),false) 4 6 345000 134674 2469131 4550 2900 23227971 [⟨3767,23345791⟩,⟨4923,23722562⟩,⟨7622,25007910⟩,⟨10320,26553889⟩,⟨13918,28927980⟩,⟨15081,28977217⟩,⟨16633,29295603⟩,⟨18184,29834611⟩,⟨20254,30809799⟩,⟨21805,31686457⟩,⟨23875,33004515⟩,⟨25944,34453659⟩,⟨28704,36542033⟩,⟨32325,39479929⟩,⟨34394,41234445⟩,⟨37153,43640149⟩,⟨41981,47989349⟩,⟨44740,50535795⟩,⟨48419,53984217⟩,⟨52298,57672498⟩,⟨57471,62656147⟩,⟨62644,67697077⟩,⟨69542,74485838⟩,⟨74714,79614426⟩,⟨81612,86493869⟩,⟨88509,93407593⟩,⟨97707,102669818⟩,⟨100724,105716332⟩,⟨102988,108014414⟩,⟨134674,140641746⟩]=true := by decide +kernel
theorem leaf6x4r2p3q6m0a1e0 : Voucher ((32,0,false),false) 4 6 3 6 345000 134674 33534 57775 2469131 4550 142675074837671163352619 := by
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

theorem road6x5r2p2q6m0a0e0 : pageMix ((32,0,false),false) 5 6 345000 127995 2399509 4951 2977 23851209 [⟨3867,23971893⟩,⟨5054,24358507⟩,⟨7825,25677670⟩,⟨10595,27264494⟩,⟨14290,29702572⟩,⟨15385,29741786⟩,⟨16847,30016878⟩,⟨18308,30490349⟩,⟨20257,31356483⟩,⟨21718,32141939⟩,⟨23666,33329382⟩,⟨25614,34643239⟩,⟨28213,36547277⟩,⟨31622,39240041⟩,⟨36169,43074957⟩,⟨40715,47100720⟩,⟨43313,49463992⟩,⟨46777,52669601⟩,⟨53170,58710784⟩,⟨56823,62218112⟩,⟨61694,66942234⟩,⟨70218,75307612⟩,⟨75089,80130435⟩,⟨81584,86597462⟩,⟨86454,91468546⟩,⟨92949,97988730⟩,⟨99444,104531154⟩,⟨108104,113282027⟩,⟨110945,116158600⟩,⟨127995,133702480⟩]=true := by decide +kernel
theorem leaf6x5r2p2q6m0a0e0 : Voucher ((32,0,false),false) 5 6 2 6 345000 127995 31871 56901 2399509 4951 126012290595262267135854 := by
  apply voucher (v:=6) road6x5r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x5r2p2q6m0a1e0 : pageMix ((32,0,false),false) 5 6 345000 128995 2399509 4416 2977 23895250 [⟨3867,24014432⟩,⟨5054,24399823⟩,⟨6241,24915825⟩,⟨7825,25717339⟩,⟨10595,27303023⟩,⟨14290,29758564⟩,⟨15385,29793715⟩,⟨16847,30064205⟩,⟨18308,30533814⟩,⟨20257,31395670⟩,⟨21718,32178426⟩,⟨23666,33362794⟩,⟨25614,34674051⟩,⟨28213,36575187⟩,⟨31622,39264880⟩,⟨33570,40877800⟩,⟨36169,43096615⟩,⟨40715,47119920⟩,⟨43313,49482023⟩,⟨46777,52686279⟩,⟨50430,56119993⟩,⟨55301,60766752⟩,⟨60172,65473923⟩,⟨66667,71821394⟩,⟨71537,76621798⟩,⟨78032,83066090⟩,⟨84527,89548290⟩,⟨93187,98236427⟩,⟨98159,103243117⟩,⟨127995,133940235⟩,⟨128995,134969945⟩]=true := by decide +kernel
theorem leaf6x5r2p2q6m0a1e0 : Voucher ((32,0,false),false) 5 6 2 6 345000 128995 31871 56901 2399509 4416 128146117931181863518914 := by
  apply voucher (v:=6) road6x5r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x5r2p2q6m0

section UnitAspen6x5r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x5r2p3q6m0a0e0 : pageMix ((32,0,false),false) 5 6 345000 133232 2399509 5064 3007 24080909 [⟨3905,24202939⟩,⟨5104,24593619⟩,⟨7901,25925329⟩,⟨10698,27527695⟩,⟨14428,29988718⟩,⟨15572,30032573⟩,⟨17099,30329939⟩,⟨18626,30838792⟩,⟨20662,31764982⟩,⟨22188,32602012⟩,⟨24224,33865028⟩,⟨26260,35259290⟩,⟨28975,37274447⟩,⟨32537,40118764⟩,⟨34573,41821896⟩,⟨37288,44160819⟩,⟨42038,48396647⟩,⟨44752,50880124⟩,⟨48372,54247671⟩,⟨55051,60586580⟩,⟨58868,64264719⟩,⟨63958,69216925⟩,⟨72864,77980025⟩,⟨77953,83029658⟩,⟨84740,89800211⟩,⟨89829,94898783⟩,⟨96615,101721087⟩,⟨105663,110851022⟩,⟨112449,117718545⟩,⟨133232,139089093⟩]=true := by decide +kernel
theorem leaf6x5r2p3q6m0a0e0 : Voucher ((32,0,false),false) 5 6 3 6 345000 133232 33175 56549 2399509 5064 143871658021488041005680 := by
  apply voucher (v:=6) road6x5r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x5r2p3q6m0a1e0 : pageMix ((32,0,false),false) 5 6 345000 133232 2399509 4517 3007 24080909 [⟨3905,24202939⟩,⟨5104,24593619⟩,⟨7901,25925329⟩,⟨10698,27527695⟩,⟨14428,29988718⟩,⟨15572,30032573⟩,⟨17099,30329939⟩,⟨18626,30838792⟩,⟨20662,31764982⟩,⟨22188,32602012⟩,⟨24224,33865028⟩,⟨26260,35259290⟩,⟨28975,37274447⟩,⟨32537,40118764⟩,⟨34573,41821896⟩,⟨37288,44160819⟩,⟨42038,48396647⟩,⟨44752,50880124⟩,⟨48372,54247671⟩,⟨52188,57852272⟩,⟨57278,62728427⟩,⟨62367,67663866⟩,⟨69153,74315656⟩,⟨74242,79344752⟩,⟨81028,86092618⟩,⟨87814,92878002⟩,⟨96863,101970859⟩,⟨99831,104962262⟩,⟨102058,107219499⟩,⟨133232,139317776⟩]=true := by decide +kernel
theorem leaf6x5r2p3q6m0a1e0 : Voucher ((32,0,false),false) 5 6 3 6 345000 133232 33175 56549 2399509 4517 143888847291142557169990 := by
  apply voucher (v:=6) road6x5r2p3q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x5r2p3q6m0

section UnitAspen6x6r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x6r2p2q6m0a0e0 : pageMix ((32,0,false),false) 6 6 345000 128830 2503942 4819 2988 23931181 [⟨3881,24052499⟩,⟨5072,24440512⟩,⟨7852,25763910⟩,⟨10631,27355745⟩,⟨14338,29801125⟩,⟨15441,29841020⟩,⟨16912,30118846⟩,⟨18383,30596890⟩,⟨20346,31471325⟩,⟨21817,32263797⟩,⟨23779,33461956⟩,⟨25741,34787380⟩,⟨28357,36706501⟩,⟨31790,39421305⟩,⟨33752,41048903⟩,⟨36368,43285910⟩,⟨40946,47343001⟩,⟨43562,49724152⟩,⟨47050,52953777⟩,⟨53487,59039372⟩,⟨57165,62572084⟩,⟨62070,67330808⟩,⟨70653,75756466⟩,⟨75558,80614100⟩,⟨82098,87127275⟩,⟨88637,93672498⟩,⟨97357,102440646⟩,⟨105532,110692925⟩,⟨108802,114003805⟩,⟨128830,134626763⟩]=true := by decide +kernel
theorem leaf6x6r2p2q6m0a0e0 : Voucher ((32,0,false),false) 6 6 2 6 345000 128830 32079 57644 2503942 4819 131866955316991337813232 := by
  apply voucher (v:=6) road6x6r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x6r2p2q6m0a1e0 : pageMix ((32,0,false),false) 6 6 345000 129830 2503942 4299 2988 23976758 [⟨3881,24096523⟩,⟨5072,24483271⟩,⟨6263,25000995⟩,⟨7852,25804964⟩,⟨10631,27395621⟩,⟨14338,29859071⟩,⟨15441,29894746⟩,⟨16912,30167801⟩,⟨18383,30641840⟩,⟨20346,31511837⟩,⟨21817,32301513⟩,⟨23779,33496485⟩,⟨25741,34819216⟩,⟨28357,36735334⟩,⟨31790,39446960⟩,⟨33752,41073037⟩,⟨36368,43308276⟩,⟨40946,47362826⟩,⟨43562,49742768⟩,⟨47050,52970994⟩,⟨50728,56429865⟩,⟨55633,61110991⟩,⟨60537,65851722⟩,⟨67077,72245069⟩,⟨71981,77080216⟩,⟨78521,83570587⟩,⟨85061,90098933⟩,⟨93781,98848668⟩,⟨98788,103941679⟩,⟨128830,134872681⟩,⟨129830,135902375⟩]=true := by decide +kernel
theorem leaf6x6r2p2q6m0a1e0 : Voucher ((32,0,false),false) 6 6 2 6 345000 129830 32079 57644 2503942 4299 134131513519226822142872 := by
  apply voucher (v:=6) road6x6r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x6r2p2q6m0

section UnitAspen6x6r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x6r2p3q6m0a0e0 : pageMix ((32,0,false),false) 6 6 345000 134257 2518045 4932 3027 24245592 [⟨3932,24368505⟩,⟨5139,24761760⟩,⟨7955,26102332⟩,⟨10771,27715384⟩,⟨14526,30192761⟩,⟨15679,30237020⟩,⟨17218,30536976⟩,⟨18756,31049800⟩,⟨20808,31983714⟩,⟨22346,32827703⟩,⟨24398,34101166⟩,⟨26450,35506905⟩,⟨29186,37538307⟩,⟨32776,40405775⟩,⟨34827,42121863⟩,⟨37563,44479369⟩,⟨42350,48748957⟩,⟨45086,51252961⟩,⟨48734,54647041⟩,⟨55466,61037027⟩,⟨59312,64743495⟩,⟨64442,69735070⟩,⟨68288,73506283⟩,⟨73418,78567718⟩,⟨78547,83657369⟩,⟨85386,90480178⟩,⟨94362,99483815⟩,⟨106330,111552339⟩,⟨110319,115587346⟩,⟨134257,140221129⟩]=true := by decide +kernel
theorem leaf6x6r2p3q6m0a0e0 : Voucher ((32,0,false),false) 6 6 3 6 345000 134257 33430 57419 2518045 4932 151574495489556749321449 := by
  apply voucher (v:=6) road6x6r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x6r2p3q6m0a1e0 : pageMix ((32,0,false),false) 6 6 345000 134257 2518045 4400 3027 24245592 [⟨3932,24368505⟩,⟨5139,24761760⟩,⟨6345,25286880⟩,⟨7955,26102332⟩,⟨10771,27715384⟩,⟨14526,30192761⟩,⟨15679,30237020⟩,⟨17218,30536976⟩,⟨18756,31049800⟩,⟨20808,31983714⟩,⟨22346,32827703⟩,⟨24398,34101166⟩,⟨26450,35506905⟩,⟨29186,37538307⟩,⟨32776,40405775⟩,⟨34827,42121863⟩,⟨37563,44479369⟩,⟨42350,48748957⟩,⟨45086,51252961⟩,⟨48734,54647041⟩,⟨52580,58280437⟩,⟨57710,63195454⟩,⟨62839,68170161⟩,⟨69678,74874450⟩,⟨74807,79943432⟩,⟨81646,86744416⟩,⟨90764,95868974⟩,⟨96626,101761902⟩,⟨97604,102746763⟩,⟨134257,140458937⟩]=true := by decide +kernel
theorem leaf6x6r2p3q6m0a1e0 : Voucher ((32,0,false),false) 6 6 3 6 345000 134257 33430 57419 2518045 4400 151603767907682210282104 := by
  apply voucher (v:=6) road6x6r2p3q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x6r2p3q6m0

section UnitAspen6x7r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x7r2p2q6m0a0e0 : pageMix ((32,0,false),false) 7 6 345000 129437 2751331 4395 2705 21664690 [⟨3513,21774439⟩,⟨4592,22125982⟩,⟨7108,23323784⟩,⟨9624,24765019⟩,⟨12980,26979111⟩,⟨14102,27029506⟩,⟨15599,27346723⟩,⟨17095,27880438⟩,⟨19091,28841467⟩,⟨20587,29702896⟩,⟨22583,30994458⟩,⟨24578,32411249⟩,⟨27239,34448580⟩,⟨30731,37309492⟩,⟨32726,39015363⟩,⟨35387,41352717⟩,⟨40043,45572848⟩,⟨42704,48041678⟩,⟨46253,51383539⟩,⟨49994,54954803⟩,⟨54983,59777594⟩,⟨59972,64653287⟩,⟨66624,71215825⟩,⟨71612,76172147⟩,⟨78264,82818024⟩,⟨84916,89496251⟩,⟨93786,98439605⟩,⟨97423,102116860⟩,⟨98879,103590399⟩,⟨129437,135053343⟩]=true := by decide +kernel
theorem leaf6x7r2p2q6m0a0e0 : Voucher ((32,0,false),false) 7 6 2 6 345000 129437 28994 57985 2751331 4395 131878490881538542940122 := by
  apply voucher (v:=6) road6x7r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x7r2p2q6m0a1e0 : pageMix ((32,0,false),false) 7 6 345000 129437 2751331 3920 2705 21664690 [⟨3513,21774439⟩,⟨4592,22125982⟩,⟨7108,23323784⟩,⟨9624,24765019⟩,⟨12980,26979111⟩,⟨14102,27029506⟩,⟨15599,27346723⟩,⟨17095,27880438⟩,⟨19091,28841467⟩,⟨20587,29702896⟩,⟨22583,30994458⟩,⟨24578,32411249⟩,⟨27239,34448580⟩,⟨30731,37309492⟩,⟨32726,39015363⟩,⟨35387,41352717⟩,⟨40043,45572848⟩,⟨42704,48041678⟩,⟨46253,51383539⟩,⟨49058,54057203⟩,⟨52800,57659919⟩,⟨56541,61295192⟩,⟨61531,66185679⟩,⟨65272,69877211⟩,⟨70261,74827172⟩,⟨75250,79802272⟩,⟨81903,86467869⟩,⟨85783,90368657⟩,⟨88693,93314816⟩,⟨129437,135266427⟩]=true := by decide +kernel
theorem leaf6x7r2p2q6m0a1e0 : Voucher ((32,0,false),false) 7 6 2 6 345000 129437 28994 57985 2751331 3920 131913001047703207844356 := by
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

theorem road6x7r2p3q6m0a0e0 : pageMix ((32,0,false),false) 7 6 345000 133650 2751331 4757 2726 21843006 [⟨3541,21953437⟩,⟨4628,22307395⟩,⟨7166,23515506⟩,⟨9703,24968761⟩,⟨13087,27201249⟩,⟨14248,27255830⟩,⟨15798,27592689⟩,⟨17347,28156784⟩,⟨19413,29168599⟩,⟨20962,30073561⟩,⟨23028,31427256⟩,⟨25094,32910320⟩,⟨27849,35038984⟩,⟨31464,38023000⟩,⟨33530,39800920⟩,⟨36285,42234546⟩,⟨41105,46623956⟩,⟨43859,49189253⟩,⟨47533,52660905⟩,⟨50437,55437457⟩,⟨54311,59177432⟩,⟨58184,62949983⟩,⟨63350,68023482⟩,⟨67223,71852221⟩,⟨72388,76985045⟩,⟨77553,82142906⟩,⟨84440,89051357⟩,⟨93478,98159046⟩,⟨105530,110357813⟩,⟨133650,139285384⟩]=true := by decide +kernel
theorem leaf6x7r2p3q6m0a0e0 : Voucher ((32,0,false),false) 7 6 3 6 345000 133650 33279 56341 2751331 4757 150224226843256921687672 := by
  apply voucher (v:=6) road6x7r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x7r2p3q6m0a1e0 : pageMix ((32,0,false),false) 7 6 345000 133650 2751331 4244 2726 21843006 [⟨3541,21953437⟩,⟨4628,22307395⟩,⟨7166,23515506⟩,⟨9703,24968761⟩,⟨13087,27201249⟩,⟨14248,27255830⟩,⟨15798,27592689⟩,⟨17347,28156784⟩,⟨19413,29168599⟩,⟨20962,30073561⟩,⟨23028,31427256⟩,⟨25094,32910320⟩,⟨27849,35038984⟩,⟨31464,38023000⟩,⟨33530,39800920⟩,⟨36285,42234546⟩,⟨41105,46623956⟩,⟨43859,49189253⟩,⟨47533,52660905⟩,⟨54311,59177432⟩,⟨58184,62949983⟩,⟨63350,68023482⟩,⟨67223,71852221⟩,⟨72388,76985045⟩,⟨77553,82142906⟩,⟨84440,89051357⟩,⟨92474,97145353⟩,⟨94195,98883235⟩,⟨98500,103289759⟩,⟨133650,139484518⟩]=true := by decide +kernel
theorem leaf6x7r2p3q6m0a1e0 : Voucher ((32,0,false),false) 7 6 3 6 345000 133650 33279 56341 2751331 4244 150254693524077186506554 := by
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

theorem road6x8r2p2q6m4a0e0 : pageMix ((10,2,true),true) 8 6 345000 130862 4781700 4209 2042 16378109 [⟨3467,16725254⟩,⟨5368,17629795⟩,⟨7268,18717946⟩,⟨9803,20397454⟩,⟨10578,20425369⟩,⟨11612,20624290⟩,⟨12645,20966062⟩,⟨14024,21590235⟩,⟨15057,22154671⟩,⟨16436,23007453⟩,⟨17814,23948695⟩,⟨19652,25310017⟩,⟨21590,26844863⟩,⟨24174,29007896⟩,⟨26758,31268383⟩,⟨30205,34391805⟩,⟨32789,36792699⟩,⟨36235,40052860⟩,⟨39681,43363645⟩,⟨44277,47837494⟩,⟨48153,51649289⟩,⟨53322,56773703⟩,⟨58491,61933561⟩,⟨65383,68853911⟩,⟨70551,74066113⟩,⟨77443,81040143⟩,⟨84335,88034609⟩,⟨93525,97385204⟩,⟨98801,102796944⟩,⟨130462,135404910⟩,⟨130862,135816883⟩]=true := by decide +kernel
theorem leaf6x8r2p2q6m4a0e0 : Voucher ((10,2,true),true) 8 6 2 6 345000 130862 28180 56357 4781700 4209 128646395269326143598000 := by
  apply voucher (v:=6) road6x8r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p2q6m4a0e1 : pageMix ((10,2,false),true) 8 6 345000 130862 4781700 4209 2042 16326297 [⟨3467,16676615⟩,⟨5368,17583027⟩,⟨7268,18672452⟩,⟨9803,20331292⟩,⟨10578,20364148⟩,⟨11612,20568623⟩,⟨12645,20915027⟩,⟨14024,21544306⟩,⟨15057,22111945⟩,⟨16436,22968366⟩,⟨17814,23912673⟩,⟨19652,25277405⟩,⟨21590,26815208⟩,⟨24174,28981436⟩,⟨26758,31244495⟩,⟨30205,34370654⟩,⟨32789,36773220⟩,⟨36235,40035236⟩,⟨39681,43347554⟩,⟨44277,47823072⟩,⟨48153,51636028⟩,⟨53322,56761726⟩,⟨58491,61922641⟩,⟨65383,68844140⟩,⟨70551,74057056⟩,⟨77443,81031891⟩,⟨84335,88027030⟩,⟨93525,97378368⟩,⟨98801,102790185⟩,⟨130462,135398180⟩,⟨130862,135810153⟩]=true := by decide +kernel
theorem leaf6x8r2p2q6m4a0e1 : Voucher ((10,2,false),true) 8 6 2 6 345000 130862 28180 56357 4781700 4209 128646395269326143598000 := by
  apply voucher (v:=6) road6x8r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p2q6m4a0e2 : pageMix ((10,2,false),false) 8 6 345000 130862 4781700 4209 3843 30814792 [⟨4992,30969501⟩,⟨6524,31467187⟩,⟨8056,32133019⟩,⟨10099,33166292⟩,⟨11631,34012968⟩,⟨13674,35211706⟩,⟨15717,36474323⟩,⟨18442,38365690⟩,⟨20020,38432533⟩,⟨20921,38577070⟩,⟨22124,38870553⟩,⟨23025,39155804⟩,⟨24228,39612099⟩,⟨25431,40143408⟩,⟨27035,40951133⟩,⟨29139,42153569⟩,⟨30342,42902093⟩,⟨31946,43958471⟩,⟨33148,44788471⟩,⟨34752,45940705⟩,⟨36355,47136966⟩,⟨38494,48793112⟩,⟨40598,50479227⟩,⟨43404,52801516⟩,⟨46210,55193720⟩,⟨49952,58472073⟩,⟨52758,60984661⟩,⟨56500,64394412⟩,⟨60241,67859052⟩,⟨65231,72550492⟩,⟨65431,72739965⟩]=true := by decide +kernel
theorem leaf6x8r2p2q6m4a0e2 : Voucher ((10,2,false),false) 8 6 2 6 345000 130862 28180 56357 4781700 4209 128646395269326143598000 := by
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

theorem road6x8r2p3q6m3a0e0 : pageMix ((10,3,false),true) 8 6 345000 135509 3982473 4643 2369 18978559 [⟨3077,19074619⟩,⟨4022,19382434⟩,⟨6227,20432136⟩,⟨8431,21694654⟩,⟨11371,23634047⟩,⟨13231,23840326⟩,⟨14294,24160055⟩,⟨15713,24752323⟩,⟨18194,26117910⟩,⟨19612,27035531⟩,⟨21504,28373036⟩,⟨23498,29890732⟩,⟨26157,32043517⟩,⟨28815,34304992⟩,⟨32361,37445250⟩,⟨35019,39867873⟩,⟨38565,43168159⟩,⟨42111,46528270⟩,⟨46839,51077792⟩,⟨50827,54961901⟩,⟨56145,60191067⟩,⟨61462,65462444⟩,⟨68553,72542338⟩,⟨73870,77879314⟩,⟨80961,85025573⟩,⟨88052,92197271⟩,⟨97507,101789822⟩,⟨102935,107308944⟩,⟨107588,112072700⟩,⟨135509,140827990⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a0e0 : Voucher ((10,3,false),true) 8 6 3 6 345000 135509 33742 55889 3982473 4643 155845517857377277249659 := by
  apply voucher (v:=6) road6x8r2p3q6m3a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p3q6m3a0e1 : pageMix ((10,3,false),false) 8 6 345000 135509 3982473 4643 3545 28396368 [⟨4604,28539907⟩,⟨6018,29000118⟩,⟨7431,29614924⟩,⟨9316,30569055⟩,⟨10729,31350481⟩,⟨12613,32456552⟩,⟨14497,33621484⟩,⟨17011,35356235⟩,⟨17744,35358917⟩,⟨18722,35455018⟩,⟨19700,35642469⟩,⟨21005,36012783⟩,⟨21983,36367000⟩,⟨23287,36925718⟩,⟨24591,37568753⟩,⟨26331,38536309⟩,⟨28613,39959476⟩,⟨29917,40837188⟩,⟨31656,42068270⟩,⟨34699,44359550⟩,⟨36438,45733119⟩,⟨38758,47624787⟩,⟨41040,49541159⟩,⟨44083,52167452⟩,⟨47126,54860174⟩,⟨51184,58533707⟩,⟨54227,61338657⟩,⟨58285,65133256⟩,⟨62343,68978465⟩,⟨67754,74168594⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a0e1 : Voucher ((10,3,false),false) 8 6 3 6 345000 135509 33742 55889 3982473 4643 155845517857377277249659 := by
  apply voucher (v:=5) road6x8r2p3q6m3a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p3q6m3a1e0 : pageMix ((10,3,false),true) 8 6 345000 135509 3982473 4142 2369 18978559 [⟨3077,19074619⟩,⟨4022,19382434⟩,⟨6227,20432136⟩,⟨8431,21694654⟩,⟨11371,23634047⟩,⟨12168,23657783⟩,⟨13231,23840326⟩,⟨14294,24160055⟩,⟨15713,24752323⟩,⟨16776,25293656⟩,⟨18194,26117910⟩,⟨19612,27035531⟩,⟨21504,28373036⟩,⟨23498,29890732⟩,⟨26157,32043517⟩,⟨28815,34304992⟩,⟨32361,37445250⟩,⟨35019,39867873⟩,⟨38565,43168159⟩,⟨42111,46528270⟩,⟨46839,51077792⟩,⟨53818,57896861⟩,⟨57806,61833739⟩,⟨63125,67118304⟩,⟨67113,71100749⟩,⟨72431,76432878⟩,⟨77749,81784972⟩,⟨84840,88945975⟩,⟨92078,96278163⟩,⟨135509,140981162⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a1e0 : Voucher ((10,3,false),true) 8 6 3 6 345000 135509 33742 55889 3982473 4142 155877947272728457717334 := by
  apply voucher (v:=6) road6x8r2p3q6m3a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p3q6m3a1e1 : pageMix ((10,3,false),false) 8 6 345000 135509 3982473 4142 3545 28396368 [⟨4604,28539907⟩,⟨6018,29000118⟩,⟨7431,29614924⟩,⟨9316,30569055⟩,⟨10729,31350481⟩,⟨12613,32456552⟩,⟨14497,33621484⟩,⟨17011,35356235⟩,⟨17744,35358917⟩,⟨18722,35455018⟩,⟨19700,35642469⟩,⟨21005,36012783⟩,⟨21983,36367000⟩,⟨23287,36925718⟩,⟨24591,37568753⟩,⟨26331,38536309⟩,⟨28613,39959476⟩,⟨29917,40837188⟩,⟨31656,42068270⟩,⟨34699,44359550⟩,⟨36438,45733119⟩,⟨38758,47624787⟩,⟨41040,49541159⟩,⟨44083,52167452⟩,⟨47126,54860174⟩,⟨51184,58533707⟩,⟨54227,61338657⟩,⟨58285,65133256⟩,⟨62343,68978465⟩,⟨67754,74168594⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a1e1 : Voucher ((10,3,false),false) 8 6 3 6 345000 135509 33742 55889 3982473 4142 155877947272728457717334 := by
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

theorem road6x9r2p2q6m4a0e0 : pageMix ((10,2,true),true) 9 6 345000 132207 4545484 4257 2143 17175653 [⟨2784,17262453⟩,⟨3639,17540882⟩,⟨5635,18491112⟩,⟨7630,19634014⟩,⟨10291,21389609⟩,⟨11074,21417315⟩,⟨12118,21612321⟩,⟨13162,21948544⟩,⟨14556,22564856⟩,⟨15600,23123668⟩,⟨16993,23969554⟩,⟨18385,24905296⟩,⟨20243,26262583⟩,⟨22201,27795152⟩,⟨24812,29959328⟩,⟨27423,32224758⟩,⟨30906,35359528⟩,⟨33517,37771822⟩,⟨36999,41050229⟩,⟨40481,44382063⟩,⟨45124,48886396⟩,⟨49040,52726613⟩,⟨54263,57892184⟩,⟨59486,63095532⟩,⟨66450,70076622⟩,⟨71672,75335980⟩,⟨78636,82374529⟩,⟨85599,89433984⟩,⟨94885,98874355⟩,⟨132207,137292527⟩]=true := by decide +kernel
theorem leaf6x9r2p2q6m4a0e0 : Voucher ((10,2,true),true) 9 6 2 6 345000 132207 28557 57111 4545484 4257 136446691097298838712408 := by
  apply voucher (v:=6) road6x9r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p2q6m4a0e1 : pageMix ((10,2,false),true) 9 6 345000 132207 4545484 4257 2143 17071996 [⟨2784,17162317⟩,⟨3639,17443609⟩,⟨5635,18397684⟩,⟨7630,19543243⟩,⟨10291,21258119⟩,⟨11074,21295304⟩,⟨12118,21501038⟩,⟨13162,21846279⟩,⟨14556,22472599⟩,⟨15600,23037724⟩,⟨16993,23890810⟩,⟨18385,24832641⟩,⟨20243,26196730⟩,⟨22201,27735216⟩,⟨24812,29905805⟩,⟨27423,32176407⟩,⟨30906,35316697⟩,⟨33517,37732365⟩,⟨36999,41014522⟩,⟨40481,44349454⟩,⟨45124,48857165⟩,⟨49040,52699731⟩,⟨54263,57867902⟩,⟨59486,63073391⟩,⟨66450,70056809⟩,⟨71672,75317615⟩,⟨78636,82357795⟩,⟨85599,89418614⟩,⟨94885,98860491⟩,⟨132207,137278836⟩]=true := by decide +kernel
theorem leaf6x9r2p2q6m4a0e1 : Voucher ((10,2,false),true) 9 6 2 6 345000 132207 28557 57111 4545484 4257 136446691097298838712408 := by
  apply voucher (v:=6) road6x9r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p2q6m4a0e2 : pageMix ((10,2,false),false) 9 6 345000 132207 4545484 4257 3963 31749225 [⟨5147,31909450⟩,⟨6727,32423246⟩,⟨8307,33110247⟩,⟨10414,34176148⟩,⟨11994,35049495⟩,⟨14101,36285952⟩,⟨16207,37587654⟩,⟨19017,39526224⟩,⟨20605,39593266⟩,⟨21512,39736362⟩,⟨22723,40026857⟩,⟨23630,40309369⟩,⟨24841,40761645⟩,⟨26051,41288309⟩,⟨27665,42090116⟩,⟨29782,43285191⟩,⟨30992,44029608⟩,⟨32606,45081434⟩,⟨33816,45908794⟩,⟨35430,47057627⟩,⟨37044,48251904⟩,⟨39196,49905156⟩,⟨41313,51589636⟩,⟨44137,53911815⟩,⟨46961,56305520⟩,⟨50727,59588094⟩,⟨53550,62104422⟩,⟨57316,65522044⟩,⟨61081,68996262⟩,⟨66103,73702720⟩]=true := by decide +kernel
theorem leaf6x9r2p2q6m4a0e2 : Voucher ((10,2,false),false) 9 6 2 6 345000 132207 28557 57111 4545484 4257 136446691097298838712408 := by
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

theorem road6x9r2p3q6m3a0e0 : pageMix ((10,3,false),true) 9 6 345000 135509 3849268 4639 2484 19899017 [⟨3226,19999655⟩,⟨4217,20322379⟩,⟨6528,21422336⟩,⟨8839,22745941⟩,⟨11922,24779518⟩,⟨12715,24800433⟩,⟨13774,24972603⟩,⟨14833,25277355⟩,⟨16245,25845036⟩,⟨18715,27163967⟩,⟨20127,28054952⟩,⟨22010,29357277⟩,⟨23995,30840009⟩,⟨26642,32949322⟩,⟨29289,35171670⟩,⟨32819,38263436⟩,⟨35466,40653703⟩,⟨38996,43913072⟩,⟨42525,47234592⟩,⟨47232,51738334⟩,⟨51202,55586502⟩,⟨56496,60771061⟩,⟨61790,66001848⟩,⟨68850,73030937⟩,⟨74144,78332214⟩,⟨81204,85432778⟩,⟨88263,92559815⟩,⟨97676,102095953⟩,⟨103080,107583822⟩,⟨135509,140954689⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a0e0 : Voucher ((10,3,false),true) 9 6 3 6 345000 135509 33269 56068 3849268 4639 160726766386511566149307 := by
  apply voucher (v:=6) road6x9r2p3q6m3a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p3q6m3a0e1 : pageMix ((10,3,false),false) 9 6 345000 135509 3849268 4639 3675 29432726 [⟨4773,29581690⟩,⟨6237,30058088⟩,⟨7701,30694857⟩,⟨9655,31683623⟩,⟨11119,32493046⟩,⟨13072,33639360⟩,⟨15025,34846718⟩,⟨17630,36644564⟩,⟨19320,36734810⟩,⟨20286,36911018⟩,⟨21575,37261532⟩,⟨22541,37598321⟩,⟨23829,38131424⟩,⟨25117,38746992⟩,⟨26836,39676364⟩,⟨29090,41047783⟩,⟨30378,41895712⟩,⟨32096,43087441⟩,⟨33384,44020497⟩,⟨35102,45310702⟩,⟨36820,46646314⟩,⟨39111,48487576⟩,⟨41365,50355951⟩,⟨44371,52920304⟩,⟨47377,55553024⟩,⟨51386,59149596⟩,⟨54392,61898460⟩,⟨58400,65619823⟩,⟨62408,69393966⟩,⟨67754,74493833⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a0e1 : Voucher ((10,3,false),false) 9 6 3 6 345000 135509 33269 56068 3849268 4639 160726766386511566149307 := by
  apply voucher (v:=5) road6x9r2p3q6m3a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p3q6m3a1e0 : pageMix ((10,3,false),true) 9 6 345000 135509 3849268 4138 2484 19899017 [⟨3226,19999655⟩,⟨4217,20322379⟩,⟨6528,21422336⟩,⟨8839,22745941⟩,⟨11922,24779518⟩,⟨12715,24800433⟩,⟨13774,24972603⟩,⟨14833,25277355⟩,⟨16245,25845036⟩,⟨18715,27163967⟩,⟨20127,28054952⟩,⟨22010,29357277⟩,⟨23995,30840009⟩,⟨26642,32949322⟩,⟨29289,35171670⟩,⟨32819,38263436⟩,⟨35466,40653703⟩,⟨38996,43913072⟩,⟨42525,47234592⟩,⟨47232,51738334⟩,⟨50209,54620376⟩,⟨54180,58496445⟩,⟨58151,62401930⟩,⟨63446,67645724⟩,⟨67416,71599082⟩,⟨72711,76895056⟩,⟨78005,82211543⟩,⟨85065,89328026⟩,⟨92271,96616263⟩,⟨135509,141123674⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a1e0 : Voucher ((10,3,false),true) 9 6 3 6 345000 135509 33269 56068 3849268 4138 160762681668596619537073 := by
  apply voucher (v:=6) road6x9r2p3q6m3a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p3q6m3a1e1 : pageMix ((10,3,false),false) 9 6 345000 135509 3849268 4138 3675 29432726 [⟨4773,29581690⟩,⟨6237,30058088⟩,⟨7701,30694857⟩,⟨9655,31683623⟩,⟨11119,32493046⟩,⟨13072,33639360⟩,⟨15025,34846718⟩,⟨17630,36644564⟩,⟨19320,36734810⟩,⟨20286,36911018⟩,⟨21575,37261532⟩,⟨22541,37598321⟩,⟨23829,38131424⟩,⟨25117,38746992⟩,⟨26836,39676364⟩,⟨29090,41047783⟩,⟨30378,41895712⟩,⟨32096,43087441⟩,⟨33384,44020497⟩,⟨35102,45310702⟩,⟨36820,46646314⟩,⟨39111,48487576⟩,⟨41365,50355951⟩,⟨44371,52920304⟩,⟨47377,55553024⟩,⟨51386,59149596⟩,⟨54392,61898460⟩,⟨58400,65619823⟩,⟨62408,69393966⟩,⟨67754,74493833⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a1e1 : Voucher ((10,3,false),false) 9 6 3 6 345000 135509 33269 56068 3849268 4138 160762681668596619537073 := by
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

theorem road6x10r2p2q6m4a0e0 : pageMix ((10,2,true),true) 10 6 345000 134205 4410997 4188 2261 18113980 [⟨2937,18205717⟩,⟨3839,18499564⟩,⟨5943,19501200⟩,⟨8047,20706440⟩,⟨10853,22557485⟩,⟨11645,22583217⟩,⟨12702,22772502⟩,⟨13758,23101139⟩,⟨15168,23706762⟩,⟨16224,24258034⟩,⟨17634,25095711⟩,⟨19043,26025056⟩,⟨20922,27375395⟩,⟨22903,28904486⟩,⟨25545,31068893⟩,⟨28187,33339028⟩,⟨31710,36484470⟩,⟨34352,38909063⟩,⟨37875,42207168⟩,⟨41398,45562022⟩,⟨46096,50101407⟩,⟨53031,56899867⟩,⟨56994,60822701⟩,⟨62279,66085784⟩,⟨71526,75358842⟩,⟨76810,80684999⟩,⟨83857,87811110⟩,⟨92077,96149044⟩,⟨98242,102460471⟩,⟨134205,139497535⟩]=true := by decide +kernel
theorem leaf6x10r2p2q6m4a0e0 : Voucher ((10,2,true),true) 10 6 2 6 345000 134205 28988 57974 4410997 4188 146523745178037579983157 := by
  apply voucher (v:=6) road6x10r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x10r2p2q6m4a0e1 : pageMix ((10,2,false),true) 10 6 345000 134205 4410997 4188 2261 17970664 [⟨2937,18067267⟩,⟨3839,18365083⟩,⟨5943,19372076⟩,⟨8047,20581036⟩,⟨10853,22376074⟩,⟨11645,22414386⟩,⟨12702,22618015⟩,⟨13758,22958778⟩,⟨15168,23577943⟩,⟨16224,24137802⟩,⟨17634,24985322⟩,⟨19043,25923029⟩,⟨20922,27282739⟩,⟨22903,28820018⟩,⟨25545,30993335⟩,⟨28187,33270680⟩,⟨31710,36423837⟩,⟨34352,38853161⟩,⟨37875,42156532⟩,⟨41398,45515743⟩,⟨46096,50059890⟩,⟨53031,56863822⟩,⟨56994,60789180⟩,⟨62279,66055125⟩,⟨71526,75332166⟩,⟨76810,80660166⟩,⟨83857,87788372⟩,⟨92077,96128342⟩,⟨98242,102440131⟩,⟨134205,139477344⟩]=true := by decide +kernel
theorem leaf6x10r2p2q6m4a0e1 : Voucher ((10,2,false),true) 10 6 2 6 345000 134205 28988 57974 4410997 4188 146523745178037579983157 := by
  apply voucher (v:=6) road6x10r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x10r2p2q6m4a0e2 : pageMix ((10,2,false),false) 10 6 345000 134205 4410997 4188 4121 33007913 [⟨5352,33174668⟩,⟨6995,33708984⟩,⟨8637,34422860⟩,⟨10827,35530545⟩,⟨12469,36437983⟩,⟨14659,37722893⟩,⟨16849,39076277⟩,⟨19770,41091036⟩,⟨21366,41154340⟩,⟨22278,41293044⟩,⟨23495,41575892⟩,⟨24407,41851986⟩,⟨25624,42294810⟩,⟨26840,42811611⟩,⟨28463,43600617⟩,⟨30592,44779573⟩,⟨31808,45514736⟩,⟨33431,46555480⟩,⟨36269,48513067⟩,⟨37891,49697831⟩,⟨40055,51340700⟩,⟨42183,53015761⟩,⟨45022,55327663⟩,⟨47860,57712382⟩,⟨51646,60987056⟩,⟨54484,63499455⟩,⟨58270,66914145⟩,⟨62055,70387762⟩,⟨64218,72395560⟩,⟨67102,75094931⟩]=true := by decide +kernel
theorem leaf6x10r2p2q6m4a0e2 : Voucher ((10,2,false),false) 10 6 2 6 345000 134205 28988 57974 4410997 4188 146523745178037579983157 := by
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

theorem road6x10r2p3q6m3a0e0 : pageMix ((10,3,false),true) 10 6 345000 137393 3659115 4335 2584 20695757 [⟨3356,20800606⟩,⟨4386,21136075⟩,⟨6790,22280249⟩,⟨9193,23656474⟩,⟨12399,25771121⟩,⟨13603,25836859⟩,⟨15210,26217056⟩,⟨16816,26843260⟩,⟨18958,27953009⟩,⟨20564,28937017⟩,⟨22706,30399132⟩,⟨24848,31991416⟩,⟨27704,34264225⟩,⟨31451,37432732⟩,⟨33593,39314139⟩,⟨36449,41882768⟩,⟨41447,46502843⟩,⟨44303,49196865⟩,⟨48111,52835020⟩,⟨55138,59652356⟩,⟨59154,63593681⟩,⟨64509,68887123⟩,⟨68524,72878868⟩,⟨73879,78227273⟩,⟨79234,83598377⟩,⟨86374,90787831⟩,⟨94703,99206011⟩,⟨96487,101012731⟩,⟨100950,105585826⟩,⟨137393,143114680⟩]=true := by decide +kernel
theorem leaf6x10r2p3q6m3a0e0 : Voucher ((10,3,false),true) 10 6 3 6 345000 137393 30776 61549 3659115 4335 168708120220766410535071 := by
  apply voucher (v:=6) road6x10r2p3q6m3a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x10r2p3q6m3a0e1 : pageMix ((10,3,false),false) 10 6 345000 137393 3659115 4335 3782 30286866 [⟨4912,30440233⟩,⟨6419,30930636⟩,⟨7925,31585618⟩,⟨9935,32602567⟩,⟨11441,33435072⟩,⟨13451,34614662⟩,⟨15461,35857098⟩,⟨18141,37706420⟩,⟨19846,37794601⟩,⟨20820,37968661⟩,⟨22120,38315920⟩,⟨23094,38650096⟩,⟨24394,39180393⟩,⟨25693,39793097⟩,⟨27426,40718949⟩,⟨29700,42088093⟩,⟨30999,42935231⟩,⟨32732,44126985⟩,⟨34031,45060515⟩,⟨35764,46352386⟩,⟨37496,47689747⟩,⟨39807,49535602⟩,⟨42081,51410035⟩,⟨45113,53983653⟩,⟨48145,56627378⟩,⟨52188,60240338⟩,⟨55219,63002514⟩,⟨59262,66744843⟩,⟨63305,70541618⟩,⟨68696,75672220⟩]=true := by decide +kernel
theorem leaf6x10r2p3q6m3a0e1 : Voucher ((10,3,false),false) 10 6 3 6 345000 137393 30776 61549 3659115 4335 168708120220766410535071 := by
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

theorem road6x11r2p2q6m4a0e0 : pageMix ((10,2,true),true) 11 6 345000 136482 4227027 4113 2360 18913584 [⟨3065,19008954⟩,⟨4007,19315560⟩,⟨6205,20361707⟩,⟨8402,21620106⟩,⟨11332,23552697⟩,⟨12136,23577310⟩,⟨13208,23763730⟩,⟨14280,24089447⟩,⟨15710,24691350⟩,⟨16782,25241232⟩,⟨18212,26077785⟩,⟨19641,27007680⟩,⟨21548,28362250⟩,⟨23558,29898371⟩,⟨26239,32076439⟩,⟨28919,34363207⟩,⟨32494,37536713⟩,⟨35174,39984298⟩,⟨38749,43317290⟩,⟨42323,46708851⟩,⟨47089,51300506⟩,⟨54125,58181931⟩,⟨58146,62154558⟩,⟨63508,67485516⟩,⟨72890,76881401⟩,⟨78251,82279247⟩,⟨85400,89501678⟩,⟨90612,94781281⟩,⟨92697,96896127⟩,⟨136482,141983242⟩]=true := by decide +kernel
theorem leaf6x11r2p2q6m4a0e0 : Voucher ((10,2,true),true) 11 6 2 6 345000 136482 29480 58957 4227027 4113 157966514341331157642500 := by
  apply voucher (v:=6) road6x11r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x11r2p2q6m4a0e1 : pageMix ((10,2,false),true) 11 6 345000 136482 4227027 4113 2360 18738786 [⟨3065,18840089⟩,⟨4007,19151547⟩,⟨6205,20204260⟩,⟨8402,21467227⟩,⟨11332,23335766⟩,⟨12136,23371280⟩,⟨13208,23574777⟩,⟨14280,23915004⟩,⟨15710,24533166⟩,⟨16782,25093406⟩,⟨18212,25941856⟩,⟨19641,26881889⟩,⟨21548,28247860⟩,⟨23558,29793968⟩,⟨26239,31982934⟩,⟨28919,34278539⟩,⟨32494,37461526⟩,⟨35174,39914932⟩,⟨38749,43254417⟩,⟨42323,46651356⟩,⟨47089,51248896⟩,⟨54125,58137092⟩,⟨58146,62112845⟩,⟨63508,67447351⟩,⟨72890,76848178⟩,⟨78251,82248312⟩,⟨85400,89473345⟩,⟨90612,94754584⟩,⟨92697,96870033⟩,⟨136482,141957119⟩]=true := by decide +kernel
theorem leaf6x11r2p2q6m4a0e1 : Voucher ((10,2,false),true) 11 6 2 6 345000 136482 29480 58957 4227027 4113 157966514341331157642500 := by
  apply voucher (v:=6) road6x11r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x11r2p2q6m4a0e2 : pageMix ((10,2,false),false) 11 6 345000 136482 4227027 4113 4254 34070229 [⟨5525,34242490⟩,⟨7220,34793662⟩,⟨8915,35530442⟩,⟨11175,36673329⟩,⟨12870,37609901⟩,⟨15130,38935678⟩,⟨17390,40332115⟩,⟨20405,42411719⟩,⟨22018,42473117⟩,⟨22940,42610106⟩,⟨24170,42890306⟩,⟨25091,43164122⟩,⟨26321,43604298⟩,⟨27551,44119197⟩,⟨29191,44905592⟩,⟨31342,46082194⟩,⟨32571,46816953⟩,⟨34211,47857756⟩,⟨37080,49818517⟩,⟨38719,51005803⟩,⟨40906,52653530⟩,⟨43057,54334982⟩,⟨45926,56656716⟩,⟨48795,59053997⟩,⟨52621,62346865⟩,⟨55489,64874591⟩,⟨59315,68311642⟩,⟨63140,71809541⟩,⟨65326,73832104⟩,⟨68241,76552240⟩]=true := by decide +kernel
theorem leaf6x11r2p2q6m4a0e2 : Voucher ((10,2,false),false) 11 6 2 6 345000 136482 29480 58957 4227027 4113 157966514341331157642500 := by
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
  ∀ h L g, h≤1030 → (131071+h)*b≤L → i≤L → L<j → g≤u →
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
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178315 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  obtain ⟨a,w,z₀,t,l,d₀,c,hchoice,hfund⟩ := hp _ hl hr D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd'
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178315 ≤ 178324)))) (by omega)
  rw [FundsB,Nat.add_sub_of_le hs] at hfund
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoice with ⟨rfl,rfl,p⟩|⟨rfl,p⟩
  · have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (Plane.partial_width hh.full.derivative) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateR hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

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
  ∀ h L g, h≤1030 → (131071+h)*b≤L → i≤L → L<j → g≤u →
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
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178315 := by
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
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178315 ≤ 178324)))) (by omega)
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoice with ⟨⟨rfl,rfl,rfl,rfl,p⟩|⟨rfl,rfl,rfl,p⟩,hfund⟩|⟨⟨rfl,rfl,p⟩,hfund⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateR hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFlex hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr)
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ (DoubleCut.roof_brook φ p.main hroof) p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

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
  ∀ h L g, h≤1030 → (131071+h)*b≤L → i≤L → L<j → g≤u →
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
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178315 := by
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
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178315 ≤ 178324)))) (by omega)
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoose with ⟨a,w,z₀,l,d₀,c,p|⟨hx',htop,p⟩,hfund⟩|⟨a,w,z₀,x,t,s,l,d₀,c,hchoice⟩
  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateShore hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateShore hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    have htop' : endWeight (toE H) ≤ 1 := (DoubleCut.base_top H).le.trans htop
    exact Timber.rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hx' htop' hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  rcases hchoice with ⟨⟨rfl,rfl,rfl,rfl,p⟩|⟨rfl,rfl,rfl,p⟩,hfund⟩|⟨⟨rfl,rfl,p⟩,hfund⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateR hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFlex hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr)
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ (DoubleCut.roof_brook φ p.main hroof) p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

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
  ∀ h L g, h≤1030 → (131071+h)*b≤L → i≤L → L<j → g≤u →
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
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178315 := by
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
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178315 ≤ 178324)))) (by omega)
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoose with ⟨a,w,l,d₀,c,hshape,p,hfund⟩|⟨a,w,z₀,x,t,s,l,d₀,c,hchoice⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    have hh₀ := leadingPole (toE H) hh.full.prime.ne_zero (by
      rw [DoubleCut.base_pair,DoubleCut.base_top];exact hshape)
    exact rejectWillow hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh₀ h₅ hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  rcases hchoice with ⟨⟨rfl,rfl,rfl,rfl,p⟩|⟨rfl,rfl,rfl,p⟩,hfund⟩|⟨⟨rfl,rfl,p⟩,hfund⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateR hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFlex hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr)
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ (DoubleCut.roof_brook φ p.main hroof) p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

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
    (∑ t ∈ range (w+1),incrementR r a w z b u q t*f t)≤c ∧
      ∀ t≤w,Mixed b u a w l e ((q+1)/2) t (f t)

theorem windCard (h : pageMix b u a w l e i x xs=true)
    (ha : fitsTest a w z=true) (ht : fitsTest (a-b) (w-u) (z-r)=true)
    (ok : 1 ≤ r ∧ r ≤ z ∧ u ≤ 2*b ∧ u ≤ w ∧ b ≤ a ∧ 3≤q ∧ q≤u)
    (hc : windCheck a w z b u r q i x c xs=true) :
    Wind b u r q a w z l e c := by
  obtain ⟨hr,hz,hd,hu',hb,hq,hu⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',bdr u ((q+1)/2) i x xs,?_,fun t ht => bdr_mix ha'.positive (by omega) ht hc'⟩
  unfold windCheck at hc
  split at hc
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (rillPlan_sound (fits_sound ha) (fits_sound ht) hu hr hz hd hu' hb hq)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hc)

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
  ∀ h L g, h≤1030 → (131071+h)*b≤L → i≤L → L<j → g≤u →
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
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178315 := by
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
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178315 ≤ 178324)))) (by omega)
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoose with ⟨a,w,z₀,x,l,d₀,c,p,hfund⟩|hchoose
  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFlex hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr)
    exact Harvest.rejectB hh.full table hextra hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ (DoubleCut.roof_brook φ p.main hroof) p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  rcases hchoose with ⟨a,w,l,d₀,c,hshape,p,hfund⟩|⟨a,w,z₀,x,t,s,l,d₀,c,hchoice⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    have hh₀ := leadingPole (toE H) hh.full.prime.ne_zero (by
      rw [DoubleCut.base_pair,DoubleCut.base_top];exact hshape)
    exact rejectWillow hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh₀ h₅ hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  rcases hchoice with ⟨⟨rfl,rfl,rfl,rfl,p⟩|⟨rfl,rfl,rfl,p⟩,hfund⟩|⟨⟨rfl,rfl,p⟩,hfund⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateR hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFlex hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr)
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ (DoubleCut.roof_brook φ p.main hroof) p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

end Pine71.Swell
end
end BrookProof
end UnitHarvestLane

section UnitWillow8x13p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x13p7k0 : List Node := [⟨775,4817358⟩,⟨1014,4894646⟩,⟨1571,5158579⟩,⟨2127,5475897⟩,⟨2870,5946964⟩,⟨2895,5963700⟩,⟨3257,5998075⟩,⟨3478,6054053⟩,⟨3774,6160814⟩,⟨4291,6413553⟩,⟨4586,6586390⟩,⟨4981,6842461⟩,⟨5670,7340130⟩,⟨6063,7645901⟩,⟨6589,8073919⟩,⟨6933,8363317⟩,⟨7796,9215411⟩,⟨8765,10192210⟩,⟨10058,11502876⟩,⟨11350,12817919⟩,⟨13074,14578011⟩,⟨16090,17665883⟩,⟨20112,21792993⟩]
theorem card_Willow8x13p7k0 : Willow 13 8 7 39500 15084 166034 357 38629488074186870782 := by
  have hp : pageMix 13 8 39500 15084 166034 357 597 4793579 ns_Willow8x13p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x13p7k0_0 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 38629488074186870782 1703923 2762857 0 8 :=
  agree (xs:=[⟨35058,532,1970964,57918460711694817,0⟩,⟨35049,515,2034315,58630779658235899,0⟩,⟨35244,516,2097667,59385645962274445,0⟩,⟨35267,503,2161018,60128306471231085,0⟩,⟨35459,504,2224370,60879849192276930,0⟩,⟨35638,504,2287721,61634857588786042,0⟩,⟨35656,492,2351072,62374093133301534,0⟩,⟨35845,493,2414423,63125883391813568,0⟩,⟨35933,493,2446099,63505550045472069,0⟩,⟨35992,491,2477775,63881965795914831,0⟩,⟨35936,481,2509450,64247278582251634,0⟩,⟨36036,482,2541126,64620529422286409,0⟩,⟨36122,482,2572802,64996693267705864,0⟩,⟨36223,483,2604478,65376230496150726,0⟩,⟨36309,483,2636153,65754595416109066,0⟩,⟨36212,471,2667829,66121791395896601,0⟩,⟨36296,471,2699505,66495753995059406,0⟩,⟨36395,472,2731181,66867931087629673,0⟩,⟨36479,472,2762856,67244106717821659,0⟩]) (by decide +kernel)

private theorem pass_Willow8x13p7k0_1 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 38629488074186870782 2762857 3364696 0 8 :=
  agree (xs:=[⟨36579,473,2794532,67622404305429356,0⟩,⟨36664,473,2826207,68005331121479328,0⟩,⟨36569,462,2857883,68371563613564237,0⟩,⟨36651,462,2889558,68743227080273948,0⟩,⟨36733,462,2921234,69117563235701442,0⟩,⟨36832,463,2952910,69493845195593547,0⟩,⟨36915,463,2984586,69875032472952834,0⟩,⟨36842,454,3016261,70243621376657934,0⟩,⟨36906,453,3047937,70617698357196759,0⟩,⟨36986,453,3079613,70988023263311119,0⟩,⟨37067,453,3111289,71365372443112595,0⟩,⟨37166,454,3142964,71745208353800211,0⟩,⟨37246,454,3174640,72120195175268844,0⟩,⟨37127,443,3206316,72491846972117185,0⟩,⟨37224,444,3237992,72864331748388658,0⟩,⟨37303,444,3269667,73237990093570299,0⟩,⟨37382,444,3301343,73614818235516638,0⟩,⟨37480,445,3333019,73992481108946324,0⟩,⟨37559,445,3364695,74370974774662636,0⟩]) (by decide +kernel)

private theorem pass_Willow8x13p7k0_2 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 38629488074186870782 3364696 3744805 0 8 :=
  agree (xs:=[⟨37445,435,3396370,74735875597402921,0⟩,⟨37523,435,3428046,75111907768673013,0⟩,⟨37620,436,3459722,75487264425260264,0⟩,⟨37697,436,3491398,75860730204027054,0⟩,⟨37775,436,3523073,76241202079240970,0⟩,⟨37651,426,3554749,76612688056874130,0⟩,⟨37747,427,3586425,76984929949580421,0⟩,⟨37823,427,3618101,77358528212038320,0⟩,⟨37920,428,3649776,77736588409186597,0⟩,⟨37996,428,3681452,78112459753203228,0⟩,⟨38072,428,3713128,78490559325865906,0⟩,⟨36639,357,3744804,78779614126229835,0⟩]) (by decide +kernel)

theorem edge_Willow8x13p7k0 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 38629488074186870782 1703923 3744805 0 8 :=
  (Coverage.join pass_Willow8x13p7k0_0 (Coverage.join pass_Willow8x13p7k0_1 pass_Willow8x13p7k0_2))
end Pine71.Bevel
end UnitWillow8x13p7

section UnitWillow8x13p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x13p8k0 : List Node := [⟨775,4817358⟩,⟨1014,4894646⟩,⟨1571,5158579⟩,⟨2127,5475897⟩,⟨2870,5946964⟩,⟨2895,5963700⟩,⟨3257,5998075⟩,⟨3478,6054053⟩,⟨3774,6160814⟩,⟨4291,6413553⟩,⟨4586,6586390⟩,⟨4981,6842461⟩,⟨5670,7340130⟩,⟨6063,7645901⟩,⟨6589,8073919⟩,⟨6933,8363317⟩,⟨7796,9215411⟩,⟨8765,10192210⟩,⟨10058,11502876⟩,⟨11350,12817919⟩,⟨13074,14578011⟩,⟨16090,17665883⟩,⟨20112,21792993⟩]
theorem card_Willow8x13p8k0 : Willow 13 8 8 39500 15084 166034 357 37226130826041380026 := by
  have hp : pageMix 13 8 39500 15084 166034 357 597 4793579 ns_Willow8x13p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x13p8k0_0 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 37226130826041380026 1703923 2889559 0 8 :=
  agree (xs:=[⟨35058,532,1970964,57918460711694817,0⟩,⟨35244,516,2097667,59385645962274445,0⟩,⟨35267,503,2161018,60128306471231085,0⟩,⟨35459,504,2224370,60879849192276930,0⟩,⟨35638,504,2287721,61634857588786042,0⟩,⟨35656,492,2351072,62374093133301534,0⟩,⟨35845,493,2414423,63125883391813568,0⟩,⟨36035,494,2477775,63886298547215998,0⟩,⟨36035,482,2509451,64616173215223525,0⟩,⟨36036,482,2541126,64620529422286409,0⟩,⟨36137,483,2572802,65000048364459422,0⟩,⟨36223,483,2604478,65376230496150726,0⟩,⟨36309,483,2636153,65754595416109066,0⟩,⟨36212,471,2667829,66121791395896601,0⟩,⟨36296,471,2699505,66495753995059406,0⟩,⟨36395,472,2731181,66867931087629673,0⟩,⟨36479,472,2762856,67244106717821659,0⟩,⟨36579,473,2794532,67622404305429356,0⟩,⟨36664,473,2826207,68005331121479328,0⟩,⟨36569,462,2857883,68371563613564237,0⟩,⟨36651,462,2889558,68743227080273948,0⟩]) (by decide +kernel)

private theorem pass_Willow8x13p8k0_1 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 37226130826041380026 2889559 3491399 0 8 :=
  agree (xs:=[⟨36733,462,2921234,69117563235701442,0⟩,⟨36832,463,2952910,69493845195593547,0⟩,⟨36915,463,2984586,69875032472952834,0⟩,⟨36842,454,3016261,70243621376657934,0⟩,⟨36906,453,3047937,70617698357196759,0⟩,⟨36986,453,3079613,70988023263311119,0⟩,⟨37067,453,3111289,71365372443112595,0⟩,⟨37166,454,3142964,71745208353800211,0⟩,⟨37246,454,3174640,72120195175268844,0⟩,⟨37127,443,3206316,72491846972117185,0⟩,⟨37224,444,3237992,72864331748388658,0⟩,⟨37303,444,3269667,73237990093570299,0⟩,⟨37382,444,3301343,73614818235516638,0⟩,⟨37480,445,3333019,73992481108946324,0⟩,⟨37559,445,3364695,74370974774662636,0⟩,⟨37445,435,3396370,74735875597402921,0⟩,⟨37523,435,3428046,75111907768673013,0⟩,⟨37620,436,3459722,75487264425260264,0⟩,⟨37697,436,3491398,75860730204027054,0⟩]) (by decide +kernel)

private theorem pass_Willow8x13p8k0_2 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 37226130826041380026 3491399 3744805 0 8 :=
  agree (xs:=[⟨37775,436,3523073,76241202079240970,0⟩,⟨37651,426,3554749,76612688056874130,0⟩,⟨37747,427,3586425,76984929949580421,0⟩,⟨37823,427,3618101,77358528212038320,0⟩,⟨37920,428,3649776,77736588409186597,0⟩,⟨37996,428,3681452,78112459753203228,0⟩,⟨38072,428,3713128,78490559325865906,0⟩,⟨36639,357,3744804,78779614126229835,0⟩]) (by decide +kernel)

theorem edge_Willow8x13p8k0 : Coverage 13 8 39500 15084 15084 15084 8 8 166034 357 37226130826041380026 1703923 3744805 0 8 :=
  (Coverage.join pass_Willow8x13p8k0_0 (Coverage.join pass_Willow8x13p8k0_1 pass_Willow8x13p8k0_2))
end Pine71.Bevel
end UnitWillow8x13p8

section UnitWillow8x14p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x14p7k0 : List Node := [⟨800,4967004⟩,⟨1046,5046644⟩,⟨1620,5318613⟩,⟨2193,5645563⟩,⟨2959,6131115⟩,⟨2985,6149100⟩,⟨3352,6182518⟩,⟨3577,6238767⟩,⟨3877,6345737⟩,⟨4402,6599895⟩,⟨4702,6774223⟩,⟨5102,7031642⟩,⟨5501,7311144⟩,⟨6035,7712826⟩,⟨6635,8193070⟩,⟨6735,8275535⟩,⟨7961,9483920⟩,⟨8945,10473220⟩,⟨10258,11801564⟩,⟨11570,13135034⟩,⟨13321,14920776⟩,⟨16384,18054490⟩,⟨20468,22243321⟩]
theorem card_Willow8x14p7k0 : Willow 14 8 7 39500 15351 162523 353 41808301852160974003 := by
  have hp : pageMix 14 8 39500 15351 162523 353 616 4942273 ns_Willow8x14p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x14p7k0_0 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 41808301852160974003 1834994 3080789 0 8 :=
  agree (xs:=[⟨35070,531,1979137,60009967389747437,0⟩,⟨35445,530,2108860,61645718401140701,0⟩,⟨35389,510,2173655,62406291984556592,0⟩,⟨35575,510,2238450,63212807028882437,0⟩,⟨35774,511,2303245,64026821905519405,0⟩,⟨35797,499,2368041,64814979204569161,0⟩,⟨35979,499,2432836,65623038852419560,0⟩,⟨36175,500,2497631,66438592720293851,0⟩,⟨36181,488,2562426,67222772818817192,0⟩,⟨36374,489,2627222,68034022575528392,0⟩,⟨36396,479,2659620,68822366714709542,0⟩,⟨36398,479,2692017,68831561282774473,0⟩,⟨36557,478,2756812,69633668311017888,0⟩,⟨36747,479,2821607,70444711177751695,0⟩,⟨36639,467,2854005,70837720188539787,0⟩,⟨36724,467,2886403,71236965647825867,0⟩,⟨36909,468,2918801,72034032168664280,0⟩,⟨36911,468,2951198,72043545128516509,0⟩,⟨36996,468,2983595,72448367437037287,0⟩,⟨36978,462,3015993,72849425562065050,0⟩,⟨36993,458,3048390,73246680109982689,0⟩,⟨37076,458,3080788,73644895810683990,0⟩]) (by decide +kernel)

private theorem pass_Willow8x14p7k0_1 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 41808301852160974003 3080789 3696344 0 8 :=
  agree (xs:=[⟨37160,458,3113186,74050847986134372,0⟩,⟨37261,459,3145584,74453847889589527,0⟩,⟨37345,459,3177981,74862622282074853,0⟩,⟨37227,448,3210379,75252870185244233,0⟩,⟨37327,449,3242776,75653792565562174,0⟩,⟨37409,449,3275174,76055640417527028,0⟩,⟨37491,449,3307571,76461273872873774,0⟩,⟨37592,450,3339969,76867925954565259,0⟩,⟨37539,443,3372367,77265551805371089,0⟩,⟨37562,440,3404765,77664054619909319,0⟩,⟨37642,440,3437162,78063430230275949,0⟩,⟨37722,440,3469560,78466236654096214,0⟩,⟨37822,441,3501957,78870386617717814,0⟩,⟨37882,440,3534355,79275410291779414,0⟩,⟨37780,431,3566752,79671145411254733,0⟩,⟨37859,431,3599150,80073641055817382,0⟩,⟨37958,432,3631548,80475278138246200,0⟩,⟨38036,432,3663946,80875425250465169,0⟩,⟨38136,433,3696343,81282749692343259,0⟩]) (by decide +kernel)

private theorem pass_Willow8x14p7k0_2 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 41808301852160974003 3696344 3923129 0 8 :=
  agree (xs:=[⟨38024,424,3728741,81680504380877219,0⟩,⟨38080,423,3761139,82079087111137828,0⟩,⟨38157,423,3793537,82480242477169756,0⟩,⟨38256,424,3825934,82883820240896458,0⟩,⟨38333,424,3858332,83287740244071043,0⟩,⟨38410,424,3890730,83692679128836285,0⟩,⟨36907,353,3923128,84003490030082751,0⟩]) (by decide +kernel)

theorem edge_Willow8x14p7k0 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 41808301852160974003 1834994 3923129 0 8 :=
  (Coverage.join pass_Willow8x14p7k0_0 (Coverage.join pass_Willow8x14p7k0_1 pass_Willow8x14p7k0_2))
end Pine71.Bevel
end UnitWillow8x14p7

section UnitWillow8x14p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x14p8k0 : List Node := [⟨800,4967004⟩,⟨1046,5046644⟩,⟨1620,5318613⟩,⟨2193,5645563⟩,⟨2959,6131115⟩,⟨2985,6149100⟩,⟨3352,6182518⟩,⟨3577,6238767⟩,⟨3877,6345737⟩,⟨4402,6599895⟩,⟨4702,6774223⟩,⟨5102,7031642⟩,⟨5501,7311144⟩,⟨6035,7712826⟩,⟨6635,8193070⟩,⟨6735,8275535⟩,⟨7961,9483920⟩,⟨8945,10473220⟩,⟨10258,11801564⟩,⟨11570,13135034⟩,⟨13321,14920776⟩,⟨16384,18054490⟩,⟨20468,22243321⟩]
theorem card_Willow8x14p8k0 : Willow 14 8 8 39500 15351 162523 353 40331078737248258755 := by
  have hp : pageMix 14 8 39500 15351 162523 353 616 4942273 ns_Willow8x14p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x14p8k0_0 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 40331078737248258755 1834994 3210380 0 8 :=
  agree (xs:=[⟨35457,531,2108860,61649984771724059,0⟩,⟨35389,510,2173655,62406291984556592,0⟩,⟨35575,510,2238450,63212807028882437,0⟩,⟨35774,511,2303245,64026821905519405,0⟩,⟨35797,499,2368041,64814979204569161,0⟩,⟨35979,499,2432836,65623038852419560,0⟩,⟨36175,500,2497631,66438592720293851,0⟩,⟨36181,488,2562426,67222772818817192,0⟩,⟨36374,489,2627222,68034022575528392,0⟩,⟨36398,479,2692017,68831561282774473,0⟩,⟨36557,478,2756812,69633668311017888,0⟩,⟨36747,479,2821607,70444711177751695,0⟩,⟨36724,467,2886403,71236965647825867,0⟩,⟨36911,468,2951198,72043545128516509,0⟩,⟨37097,469,2983596,72849425562065050,0⟩,⟨37099,469,3015993,72858986629038777,0⟩,⟨37076,458,3080788,73644895810683990,0⟩,⟨37261,459,3145584,74453847889589527,0⟩,⟨37345,459,3177981,74862622282074853,0⟩,⟨37227,448,3210379,75252870185244233,0⟩]) (by decide +kernel)

private theorem pass_Willow8x14p8k0_1 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 40331078737248258755 3210380 3858333 0 8 :=
  agree (xs:=[⟨37327,449,3242777,75653792565562174,0⟩,⟨37409,449,3275174,76055640417527028,0⟩,⟨37491,449,3307571,76461273872873774,0⟩,⟨37592,450,3339969,76867925954565259,0⟩,⟨37539,443,3372367,77265551805371089,0⟩,⟨37562,440,3404765,77664054619909319,0⟩,⟨37642,440,3437162,78063430230275949,0⟩,⟨37722,440,3469560,78466236654096214,0⟩,⟨37822,441,3501957,78870386617717814,0⟩,⟨37882,440,3534355,79275410291779414,0⟩,⟨37780,431,3566752,79671145411254733,0⟩,⟨37859,431,3599150,80073641055817382,0⟩,⟨37958,432,3631548,80475278138246200,0⟩,⟨38036,432,3663946,80875425250465169,0⟩,⟨38136,433,3696343,81282749692343259,0⟩,⟨38024,424,3728741,81680504380877219,0⟩,⟨38080,423,3761139,82079087111137828,0⟩,⟨38157,423,3793537,82480242477169756,0⟩,⟨38256,424,3825934,82883820240896458,0⟩,⟨38333,424,3858332,83287740244071043,0⟩]) (by decide +kernel)

private theorem pass_Willow8x14p8k0_2 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 40331078737248258755 3858333 3923129 0 8 :=
  agree (xs:=[⟨38410,424,3890730,83692679128836285,0⟩,⟨36907,353,3923128,84003490030082751,0⟩]) (by decide +kernel)

theorem edge_Willow8x14p8k0 : Coverage 14 8 39500 15351 15351 15351 8 8 162523 353 40331078737248258755 1834994 3923129 0 8 :=
  (Coverage.join pass_Willow8x14p8k0_0 (Coverage.join pass_Willow8x14p8k0_1 pass_Willow8x14p8k0_2))
end Pine71.Bevel
end UnitWillow8x14p8

section UnitWillow8x16p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x16p7k0 : List Node := [⟨779,4839335⟩,⟨1019,4916987⟩,⟨1578,5181815⟩,⟨2137,5500772⟩,⟨2883,5973656⟩,⟨2908,5990480⟩,⟨3293,6029273⟩,⟨3527,6091453⟩,⟨3840,6209015⟩,⟨4387,6485400⟩,⟨4700,6673988⟩,⟨5118,6951727⟩,⟨5665,7349742⟩,⟨6396,7926458⟩,⟨6639,8127072⟩,⟨8100,9584628⟩,⟨9126,10618679⟩,⟨10495,12006282⟩,⟨11864,13399689⟩,⟨13690,15263964⟩,⟨16885,18535231⟩,⟨18710,20407020⟩,⟨21145,22906728⟩]
theorem card_Willow8x16p7k0 : Willow 16 8 7 39500 15859 174783 344 46316286844596660638 := by
  have hp : pageMix 16 8 39500 15859 174783 344 600 4815342 ns_Willow8x16p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x16p7k0_0 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 46316286844596660638 2097136 3670629 0 8 :=
  agree (xs:=[⟨36197,525,2384651,69463386342822350,0⟩,⟨36409,512,2520017,71269651260750371,0⟩,⟨36412,499,2587700,72161187685533471,0⟩,⟨36616,500,2655383,73082616465233928,0⟩,⟨36620,488,2723066,73985669828651121,0⟩,⟨36806,488,2790749,74906169476347938,0⟩,⟨37008,489,2858432,75835643493324607,0⟩,⟨37010,478,2926115,76730074577967084,0⟩,⟨37192,478,2993798,77652496047698717,0⟩,⟨37182,467,3061481,78557689142006541,0⟩,⟨37378,468,3129164,79477890058219120,0⟩,⟨37574,469,3196847,80403582271686506,0⟩,⟨37548,458,3264530,81303268568531840,0⟩,⟨37741,459,3332213,82223129235399197,0⟩,⟨37838,455,3399896,83142695813462876,0⟩,⟨37893,449,3467579,84046258949445945,0⟩,⟨38084,450,3535262,84970884139983027,0⟩,⟨38030,439,3602945,85874421653731925,0⟩,⟨38218,440,3670628,86793841599593300,0⟩]) (by decide +kernel)

private theorem pass_Willow8x16p7k0_1 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 46316286844596660638 3670629 4279777 0 8 :=
  agree (xs:=[⟨38385,440,3738311,87717292761209471,0⟩,⟨38358,431,3805994,88617955834412208,0⟩,⟨38544,432,3873677,89540013725397918,0⟩,⟨38507,423,3941360,90448924989160860,0⟩,⟨38691,424,4009043,91367161328231194,0⟩,⟨38875,425,4076726,92289046867360305,0⟩,⟨38802,415,4144409,93192891052941322,0⟩,⟨38984,416,4212092,94113451122485091,0⟩,⟨39166,417,4279776,95038427480136710,0⟩]) (by decide +kernel)

theorem edge_Willow8x16p7k0 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 46316286844596660638 2097136 4279777 0 8 :=
  (Coverage.join pass_Willow8x16p7k0_0 pass_Willow8x16p7k0_1)
end Pine71.Bevel
end UnitWillow8x16p7

section UnitWillow8x16p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x16p8k0 : List Node := [⟨779,4839335⟩,⟨1019,4916987⟩,⟨1578,5181815⟩,⟨2137,5500772⟩,⟨2883,5973656⟩,⟨2908,5990480⟩,⟨3293,6029273⟩,⟨3527,6091453⟩,⟨3840,6209015⟩,⟨4387,6485400⟩,⟨4700,6673988⟩,⟨5118,6951727⟩,⟨5665,7349742⟩,⟨6396,7926458⟩,⟨6639,8127072⟩,⟨8100,9584628⟩,⟨9126,10618679⟩,⟨10495,12006282⟩,⟨11864,13399689⟩,⟨13690,15263964⟩,⟨16885,18535231⟩,⟨18710,20407020⟩,⟨21145,22906728⟩]
theorem card_Willow8x16p8k0 : Willow 16 8 8 39500 15859 174783 344 44637786213745815972 := by
  have hp : pageMix 16 8 39500 15859 174783 344 600 4815342 ns_Willow8x16p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x16p8k0_0 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 44637786213745815972 2097136 3738312 0 8 :=
  agree (xs:=[⟨36197,525,2384651,69463386342822350,0⟩,⟨36409,512,2520017,71269651260750371,0⟩,⟨36616,500,2655383,73082616465233928,0⟩,⟨36620,488,2723066,73985669828651121,0⟩,⟨36806,488,2790749,74906169476347938,0⟩,⟨37008,489,2858432,75835643493324607,0⟩,⟨37010,478,2926115,76730074577967084,0⟩,⟨37192,478,2993798,77652496047698717,0⟩,⟨37182,467,3061481,78557689142006541,0⟩,⟨37378,468,3129164,79477890058219120,0⟩,⟨37574,469,3196847,80403582271686506,0⟩,⟨37548,458,3264530,81303268568531840,0⟩,⟨37741,459,3332213,82223129235399197,0⟩,⟨37838,455,3399896,83142695813462876,0⟩,⟨37893,449,3467579,84046258949445945,0⟩,⟨38084,450,3535262,84970884139983027,0⟩,⟨38030,439,3602945,85874421653731925,0⟩,⟨38218,440,3670628,86793841599593300,0⟩,⟨38385,440,3738311,87717292761209471,0⟩]) (by decide +kernel)

private theorem pass_Willow8x16p8k0_1 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 44637786213745815972 3738312 4279777 0 8 :=
  agree (xs:=[⟨38358,431,3805994,88617955834412208,0⟩,⟨38544,432,3873677,89540013725397918,0⟩,⟨38507,423,3941360,90448924989160860,0⟩,⟨38691,424,4009043,91367161328231194,0⟩,⟨38875,425,4076726,92289046867360305,0⟩,⟨38802,415,4144409,93192891052941322,0⟩,⟨38984,416,4212092,94113451122485091,0⟩,⟨39166,417,4279776,95038427480136710,0⟩]) (by decide +kernel)

theorem edge_Willow8x16p8k0 : Coverage 16 8 39500 15859 15859 15859 8 8 174783 344 44637786213745815972 2097136 4279777 0 8 :=
  (Coverage.join pass_Willow8x16p8k0_0 pass_Willow8x16p8k0_1)
end Pine71.Bevel
end UnitWillow8x16p8

section UnitWillow8x17p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x17p7k0 : List Node := [⟨802,4980531⟩,⟨1049,5060468⟩,⟨1624,5332842⟩,⟨2199,5660860⟩,⟨2967,6147608⟩,⟨2993,6165580⟩,⟨3384,6203767⟩,⟨3623,6266662⟩,⟨3942,6385548⟩,⟨4499,6665183⟩,⟨4817,6855717⟩,⟨5243,7137374⟩,⟨5800,7540975⟩,⟨6544,8125917⟩,⟨7287,8832190⟩,⟨8279,9823248⟩,⟨9324,10875452⟩,⟨10718,12287403⟩,⟨12111,13704496⟩,⟨13970,15601721⟩,⟨17222,18930461⟩,⟨19081,20836759⟩,⟨21560,23381256⟩]
theorem card_Willow8x17p7k0 : Willow 17 8 7 39500 16170 172111 350 50301898848820459928 := by
  have hp : pageMix 17 8 39500 16170 172111 350 618 4955783 ns_Willow8x17p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x17p7k0_0 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 50301898848820459928 2228207 3905085 0 8 :=
  agree (xs:=[⟨36603,525,2522546,74214458835844293,0⟩,⟨36722,506,2660800,76120734795346694,0⟩,⟨36940,495,2799054,78082608366949883,0⟩,⟨37132,495,2868180,79079223543654463,0⟩,⟨37123,483,2937307,80037647002303579,0⟩,⟨37328,484,3006434,81033709533815379,0⟩,⟨37306,472,3075561,82004358511322828,0⟩,⟨37507,473,3144688,82991715729575319,0⟩,⟨37709,474,3213815,83989744540198464,0⟩,⟨37688,463,3282942,84954759869899680,0⟩,⟨37887,464,3352069,85948488338829779,0⟩,⟨37853,453,3421195,86919515794719567,0⟩,⟨38049,454,3490322,87907333330507993,0⟩,⟨38246,455,3559449,88906794812857243,0⟩,⟨38216,445,3628576,89871185725479380,0⟩,⟨38410,446,3697703,90862747614331728,0⟩,⟨38348,435,3766830,91836555946691945,0⟩,⟨38539,436,3835957,92823390342765468,0⟩,⟨38731,437,3905084,93821256973544316,0⟩]) (by decide +kernel)

private theorem pass_Willow8x17p7k0_1 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 50301898848820459928 3905085 4458101 0 8 :=
  agree (xs:=[⟨38675,427,3974211,94788539155269124,0⟩,⟨38864,428,4043338,95779460079473075,0⟩,⟨38983,426,4112465,96768398819420824,0⟩,⟨39007,420,4181592,97743180338860459,0⟩,⟨39194,421,4250719,98734453484825732,0⟩,⟨39137,412,4319846,99706976005933585,0⟩,⟨39297,412,4388973,100692554359457587,0⟩,⟨39457,412,4458100,101687225174940227,0⟩]) (by decide +kernel)

theorem edge_Willow8x17p7k0 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 50301898848820459928 2228207 4458101 0 8 :=
  (Coverage.join pass_Willow8x17p7k0_0 pass_Willow8x17p7k0_1)
end Pine71.Bevel
end UnitWillow8x17p7

section UnitWillow8x17p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x17p8k0 : List Node := [⟨802,4980531⟩,⟨1049,5060468⟩,⟨1624,5332842⟩,⟨2199,5660860⟩,⟨2967,6147608⟩,⟨2993,6165580⟩,⟨3384,6203767⟩,⟨3623,6266662⟩,⟨3942,6385548⟩,⟨4499,6665183⟩,⟨4817,6855717⟩,⟨5243,7137374⟩,⟨5800,7540975⟩,⟨6544,8125917⟩,⟨7287,8832190⟩,⟨8279,9823248⟩,⟨9324,10875452⟩,⟨10718,12287403⟩,⟨12111,13704496⟩,⟨13970,15601721⟩,⟨17222,18930461⟩,⟨19081,20836759⟩,⟨21560,23381256⟩]
theorem card_Willow8x17p8k0 : Willow 17 8 8 39500 16170 172111 350 48535176760725796458 := by
  have hp : pageMix 17 8 39500 16170 172111 350 618 4955783 ns_Willow8x17p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x17p8k0_0 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 48535176760725796458 2228207 3974212 0 8 :=
  agree (xs:=[⟨36603,525,2522546,74214458835844293,0⟩,⟨36722,506,2660800,76120734795346694,0⟩,⟨36940,495,2799054,78082608366949883,0⟩,⟨36952,484,2868181,79058354555798724,0⟩,⟨37140,484,2937307,80041944568922316,0⟩,⟨37328,484,3006434,81033709533815379,0⟩,⟨37306,472,3075561,82004358511322828,0⟩,⟨37507,473,3144688,82991715729575319,0⟩,⟨37709,474,3213815,83989744540198464,0⟩,⟨37688,463,3282942,84954759869899680,0⟩,⟨37887,464,3352069,85948488338829779,0⟩,⟨37853,453,3421195,86919515794719567,0⟩,⟨38049,454,3490322,87907333330507993,0⟩,⟨38246,455,3559449,88906794812857243,0⟩,⟨38216,445,3628576,89871185725479380,0⟩,⟨38410,446,3697703,90862747614331728,0⟩,⟨38348,435,3766830,91836555946691945,0⟩,⟨38539,436,3835957,92823390342765468,0⟩,⟨38731,437,3905084,93821256973544316,0⟩,⟨38675,427,3974211,94788539155269124,0⟩]) (by decide +kernel)

private theorem pass_Willow8x17p8k0_1 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 48535176760725796458 3974212 4458101 0 8 :=
  agree (xs:=[⟨38864,428,4043338,95779460079473075,0⟩,⟨38983,426,4112465,96768398819420824,0⟩,⟨39007,420,4181592,97743180338860459,0⟩,⟨39194,421,4250719,98734453484825732,0⟩,⟨39137,412,4319846,99706976005933585,0⟩,⟨39297,412,4388973,100692554359457587,0⟩,⟨39457,412,4458100,101687225174940227,0⟩]) (by decide +kernel)

theorem edge_Willow8x17p8k0 : Coverage 17 8 39500 16170 16170 16170 8 8 172111 350 48535176760725796458 2228207 4458101 0 8 :=
  (Coverage.join pass_Willow8x17p8k0_0 pass_Willow8x17p8k0_1)
end Pine71.Bevel
end UnitWillow8x17p8

section UnitWillow8x20p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x20p7k0 : List Node := [⟨929,5769600⟩,⟨1215,5862022⟩,⟨1881,6177150⟩,⟨2547,6556745⟩,⟨3436,7119767⟩,⟨3466,7139960⟩,⟨3685,7148445⟩,⟨4018,7207526⟩,⟨4350,7310005⟩,⟨4794,7499372⟩,⟨5376,7815375⟩,⟨5814,8146178⟩,⟨6396,8670567⟩,⟨7173,9395283⟩,⟨7950,10138663⟩,⟨8986,11148649⟩,⟨10078,12228484⟩,⟨11534,13683779⟩,⟨12990,15150532⟩,⟨14933,17119186⟩,⟨18332,20581439⟩,⟨20274,22565954⟩,⟨22864,25217165⟩]
theorem card_Willow8x20p7k0 : Willow 20 8 7 39500 17148 144645 336 67636540973421166098 := by
  have hp : pageMix 20 8 39500 17148 144645 336 716 5741013 ns_Willow8x20p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x20p7k0_0 : Coverage 20 8 39500 17148 17148 17148 8 8 144645 336 67636540973421166098 2621420 4993073 0 8 :=
  agree (xs:=[⟨37654,515,2936233,90474753784716211,0⟩,⟨37851,502,3083150,92886230087309149,0⟩,⟨38063,491,3230067,95309410551478367,0⟩,⟨38257,480,3376984,97734253840275996,0⟩,⟨38433,469,3523901,100159914413850877,0⟩,⟨38612,459,3670818,102594149991564882,0⟩,⟨39034,461,3817735,105078088117864773,0⟩,⟨39212,452,3964652,107502378130201849,0⟩,⟨39352,442,4111569,109924380292768469,0⟩,⟨39500,433,4258486,112353805437772899,0⟩,⟨39633,424,4405403,114784412965065419,0⟩,⟨39776,416,4552320,117213851696260202,0⟩,⟨40173,418,4699237,119695801267195012,0⟩,⟨40299,410,4846154,122122740658061852,0⟩,⟨40411,402,4993072,124545124993619150,0⟩]) (by decide +kernel)

theorem edge_Willow8x20p7k0 : Coverage 20 8 39500 17148 17148 17148 8 8 144645 336 67636540973421166098 2621420 4993073 0 8 :=
  pass_Willow8x20p7k0_0
end Pine71.Bevel
end UnitWillow8x20p7

section UnitWillow8x20p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x20p8k0 : List Node := [⟨929,5769600⟩,⟨1215,5862022⟩,⟨1881,6177150⟩,⟨2547,6556745⟩,⟨3436,7119767⟩,⟨3466,7139960⟩,⟨3685,7148445⟩,⟨4018,7207526⟩,⟨4350,7310005⟩,⟨4794,7499372⟩,⟨5376,7815375⟩,⟨5814,8146178⟩,⟨6396,8670567⟩,⟨7173,9395283⟩,⟨7950,10138663⟩,⟨8986,11148649⟩,⟨10078,12228484⟩,⟨11534,13683779⟩,⟨12990,15150532⟩,⟨14933,17119186⟩,⟨18332,20581439⟩,⟨20274,22565954⟩,⟨22864,25217165⟩]
theorem card_Willow8x20p8k0 : Willow 20 8 8 39500 17148 144645 336 65538033980760228509 := by
  have hp : pageMix 20 8 39500 17148 144645 336 716 5741013 ns_Willow8x20p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x20p8k0_0 : Coverage 20 8 39500 17148 17148 17148 8 8 144645 336 65538033980760228509 2621420 4993073 0 8 :=
  agree (xs:=[⟨37654,515,2936233,90474753784716211,0⟩,⟨37851,502,3083150,92886230087309149,0⟩,⟨38063,491,3230067,95309410551478367,0⟩,⟨38257,480,3376984,97734253840275996,0⟩,⟨38433,469,3523901,100159914413850877,0⟩,⟨38612,459,3670818,102594149991564882,0⟩,⟨39034,461,3817735,105078088117864773,0⟩,⟨39212,452,3964652,107502378130201849,0⟩,⟨39352,442,4111569,109924380292768469,0⟩,⟨39500,433,4258486,112353805437772899,0⟩,⟨39633,424,4405403,114784412965065419,0⟩,⟨39776,416,4552320,117213851696260202,0⟩,⟨40173,418,4699237,119695801267195012,0⟩,⟨40299,410,4846154,122122740658061852,0⟩,⟨40411,402,4993072,124545124993619150,0⟩]) (by decide +kernel)

theorem edge_Willow8x20p8k0 : Coverage 20 8 39500 17148 17148 17148 8 8 144645 336 65538033980760228509 2621420 4993073 0 8 :=
  pass_Willow8x20p8k0_0
end Pine71.Bevel
end UnitWillow8x20p8

section UnitWillow8x15p7
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x15p7k0 : List Node := [⟨762,4730486⟩,⟨996,4806259⟩,⟨1543,5065483⟩,⟨2089,5377098⟩,⟨2818,5839270⟩,⟨2843,5856580⟩,⟨3222,5894422⟩,⟨3453,5956252⟩,⟨3761,6072656⟩,⟨4300,6346352⟩,⟨4608,6532697⟩,⟨5020,6807436⟩,⟨5328,7028166⟩,⟨5739,7339095⟩,⟨6150,7665279⟩,⟨6698,8119017⟩,⟨7958,9359224⟩,⟨8969,10380141⟩,⟨10318,11749423⟩,⟨11666,13122894⟩,⟨13465,14961022⟩,⟨16612,18184819⟩,⟨20809,22493056⟩]
theorem card_Willow8x15p7k0 : Willow 15 8 7 39500 15607 179725 349 43124691483367768560 := by
  have hp : pageMix 15 8 39500 15607 179725 349 587 4706893 ns_Willow8x15p7k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x15p7k0_0 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 43124691483367768560 1966065 3505299 0 8 :=
  agree (xs:=[⟨35842,529,2246755,65480732911500190,0⟩,⟨36086,518,2379233,67181510077131307,0⟩,⟨36097,505,2445472,68007823341613073,0⟩,⟨36285,505,2511712,68879482778457827,0⟩,⟨36311,494,2577951,69719018188291907,0⟩,⟨36495,494,2644190,70585250498907757,0⟩,⟨36509,483,2710429,71434958531563715,0⟩,⟨36689,483,2776668,72295661884247326,0⟩,⟨36885,484,2842907,73165288127342626,0⟩,⟨36883,473,2909146,74010451081443237,0⟩,⟨37059,473,2975385,74872521504676104,0⟩,⟨37252,474,3041625,75742299763534536,0⟩,⟨37234,463,3107864,76581706957352016,0⟩,⟨37424,464,3174103,77446342533640625,0⟩,⟨37394,453,3240342,78295022491306634,0⟩,⟨37582,454,3306581,79158136365492469,0⟩,⟨37770,455,3372820,80026414453072371,0⟩,⟨37724,444,3439059,80868749832998671,0⟩,⟨37929,446,3505298,81733513942648071,0⟩]) (by decide +kernel)

private theorem pass_Willow8x15p7k0_1 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 43124691483367768560 3505299 4101453 0 8 :=
  agree (xs:=[⟨38095,446,3571538,82601872839003088,0⟩,⟨38055,436,3637777,83445143858183748,0⟩,⟨38238,437,3704016,84309222078776541,0⟩,⟨38187,427,3770255,85160981979754289,0⟩,⟨38368,428,3836495,86022038068063400,0⟩,⟨38549,429,3902734,86887721246389728,0⟩,⟨38506,420,3968973,87734957756319654,0⟩,⟨38685,421,4035212,88596441225106401,0⟩,⟨38842,421,4101452,89465587470259727,0⟩]) (by decide +kernel)

theorem edge_Willow8x15p7k0 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 43124691483367768560 1966065 4101453 0 8 :=
  (Coverage.join pass_Willow8x15p7k0_0 pass_Willow8x15p7k0_1)
end Pine71.Bevel
end UnitWillow8x15p7

section UnitWillow8x15p8
set_option maxRecDepth 38000
set_option maxHeartbeats 46000000
namespace Pine71.Bevel
open Swell
private def ns_Willow8x15p8k0 : List Node := [⟨762,4730486⟩,⟨996,4806259⟩,⟨1543,5065483⟩,⟨2089,5377098⟩,⟨2818,5839270⟩,⟨2843,5856580⟩,⟨3222,5894422⟩,⟨3453,5956252⟩,⟨3761,6072656⟩,⟨4300,6346352⟩,⟨4608,6532697⟩,⟨5020,6807436⟩,⟨5328,7028166⟩,⟨5739,7339095⟩,⟨6150,7665279⟩,⟨6698,8119017⟩,⟨7958,9359224⟩,⟨8969,10380141⟩,⟨10318,11749423⟩,⟨11666,13122894⟩,⟨13465,14961022⟩,⟨16612,18184819⟩,⟨20809,22493056⟩]
theorem card_Willow8x15p8k0 : Willow 15 8 8 39500 15607 179725 349 41526950039623497572 := by
  have hp : pageMix 15 8 39500 15607 179725 349 587 4706893 ns_Willow8x15p8k0=true := by decide +kernel
  exact willowCard hp (by decide) (by decide +kernel)

private theorem pass_Willow8x15p8k0_0 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 41526950039623497572 1966065 3505299 0 8 :=
  agree (xs:=[⟨35842,529,2246755,65480732911500190,0⟩,⟨36086,518,2379233,67181510077131307,0⟩,⟨36097,505,2445472,68007823341613073,0⟩,⟨36285,505,2511712,68879482778457827,0⟩,⟨36311,494,2577951,69719018188291907,0⟩,⟨36495,494,2644190,70585250498907757,0⟩,⟨36509,483,2710429,71434958531563715,0⟩,⟨36689,483,2776668,72295661884247326,0⟩,⟨36885,484,2842907,73165288127342626,0⟩,⟨36883,473,2909146,74010451081443237,0⟩,⟨37059,473,2975385,74872521504676104,0⟩,⟨37252,474,3041625,75742299763534536,0⟩,⟨37234,463,3107864,76581706957352016,0⟩,⟨37424,464,3174103,77446342533640625,0⟩,⟨37394,453,3240342,78295022491306634,0⟩,⟨37582,454,3306581,79158136365492469,0⟩,⟨37770,455,3372820,80026414453072371,0⟩,⟨37724,444,3439059,80868749832998671,0⟩,⟨37929,446,3505298,81733513942648071,0⟩]) (by decide +kernel)

private theorem pass_Willow8x15p8k0_1 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 41526950039623497572 3505299 4101453 0 8 :=
  agree (xs:=[⟨38095,446,3571538,82601872839003088,0⟩,⟨38055,436,3637777,83445143858183748,0⟩,⟨38238,437,3704016,84309222078776541,0⟩,⟨38187,427,3770255,85160981979754289,0⟩,⟨38368,428,3836495,86022038068063400,0⟩,⟨38549,429,3902734,86887721246389728,0⟩,⟨38506,420,3968973,87734957756319654,0⟩,⟨38685,421,4035212,88596441225106401,0⟩,⟨38842,421,4101452,89465587470259727,0⟩]) (by decide +kernel)

theorem edge_Willow8x15p8k0 : Coverage 15 8 39500 15607 15607 15607 8 8 179725 349 41526950039623497572 1966065 4101453 0 8 :=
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
private def ns_Vale6x11k0 : List Node := [⟨1832,8835564⟩,⟨2837,9313504⟩,⟨3842,9888786⟩,⟨5183,10741066⟩,⟨5229,10771740⟩,⟨5618,10791576⟩,⟨6198,10910905⟩,⟨6778,11112938⟩,⟨7553,11478842⟩,⟨8133,11807326⟩,⟨8908,12301694⟩,⟨9682,12844695⟩,⟨10715,13627446⟩,⟨12070,14728188⟩,⟨13877,16286863⟩,⟨15683,17915137⟩,⟨18093,20160803⟩,⟨20633,22587952⟩,⟨24021,25888096⟩,⟨27408,29234372⟩,⟨31925,33744281⟩,⟨35312,37149995⟩,⟨39829,41713965⟩,⟨41334,43238926⟩,⟨50369,52529698⟩]
theorem card_Vale6x11k0 : Card 11 6 104000 50369 785024 1867 2889528446755578986175 := by
  have hp : pageMix 11 6 104000 50369 785024 1867 1079 8652017 ns_Vale6x11k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x11k0_0 : Coverage 11 6 104000 50369 50369 50369 6 6 785024 1867 2889528446755578986175 2103320 2786757 0 6 :=
  agree (xs:=[⟨99033,1867,2109647,4000759720743632651,0⟩,⟨99099,1867,2115975,4007294534892041245,0⟩,⟨99232,1867,2128631,4020476877151522014,0⟩,⟨99364,1867,2141287,4033578173670685273,0⟩,⟨99497,1867,2153944,4046811125338694617,0⟩,⟨99812,1871,2179256,4073388516838190623,0⟩,⟨100116,1874,2204569,4100200050425860681,0⟩,⟨100433,1878,2229881,4127103408971290244,0⟩,⟨100738,1881,2255194,4154180179674735854,0⟩,⟨101378,1889,2305819,4208957956008522570,0⟩,⟨101618,1867,2356444,4262992990104401036,0⟩,⟨102149,1867,2407069,4317818729008369957,0⟩,⟨102679,1867,2457694,4372815239552831007,0⟩,⟨103209,1867,2508319,4428081862085642108,0⟩,⟨103740,1867,2558944,4483719912255139049,0⟩,⟨104270,1867,2609569,4539516135217790644,0⟩,⟨104800,1867,2660194,4595571447712372064,0⟩,⟨105331,1867,2710819,4651988802045435746,0⟩,⟨105596,1867,2736131,4680285223856854359,0⟩,⟨105861,1867,2761444,4708992015334309114,0⟩,⟨106126,1867,2786756,4737761070646123124,0⟩]) (by decide +kernel)

private theorem pass_Vale6x11k0_1 : Coverage 11 6 104000 50369 50369 50369 6 6 785024 1867 2889528446755578986175 2786757 2913320 0 6 :=
  agree (xs:=[⟨106391,1867,2812069,4766591887163535764,0⟩,⟨106657,1867,2837381,4795593110676109775,0⟩,⟨106789,1867,2850037,4810007458349783558,0⟩,⟨106922,1867,2862694,4824546195288107105,0⟩,⟨107054,1867,2875350,4838990633898934088,0⟩,⟨107121,1867,2881678,4846327985075199265,0⟩,⟨107187,1867,2888006,4853559569132171184,0⟩,⟨107253,1867,2894334,4860794863234908407,0⟩,⟨107286,1867,2897498,4864413899266426595,0⟩,⟨107319,1867,2900662,4868033860067992560,0⟩,⟨107353,1867,2903826,4871764482919005747,0⟩,⟨107386,1867,2906990,4875386318484256655,0⟩,⟨107402,1867,2908572,4877142691918072037,0⟩,⟨107419,1867,2910154,4879009076064669835,0⟩,⟨107435,1867,2911736,4880765896209896832,0⟩,⟨107447,1867,2912528,4882083653356227488,0⟩,⟨107452,1867,2913319,4882632754754183535,0⟩]) (by decide +kernel)

theorem edge_Vale6x11k0 : Coverage 11 6 104000 50369 50369 50369 6 6 785024 1867 2889528446755578986175 2103320 2913320 0 6 :=
  (Coverage.join pass_Vale6x11k0_0 pass_Vale6x11k0_1)
private def ns_Vale6x11k1 : List Node := [⟨1853,8933430⟩,⟨2869,9416718⟩,⟨3885,9998351⟩,⟨5241,10860220⟩,⟨5287,10891220⟩,⟨5690,10912003⟩,⟨6290,11038189⟩,⟨6889,11250552⟩,⟨7689,11633716⟩,⟨9087,12492078⟩,⟨9886,13057579⟩,⟨10953,13872185⟩,⟨12351,15014885⟩,⟨14217,16632350⟩,⟨16083,18321278⟩,⟨18571,20646751⟩,⟨20069,22075509⟩,⟨22068,24006446⟩,⟨24066,25957820⟩,⟨26731,28585575⟩,⟨29395,31233696⟩,⟨32949,34790740⟩,⟨36280,38143088⟩,⟨37613,39488544⟩,⟨51896,54189587⟩]
theorem card_Vale6x11k1 : Card 11 6 104000 51896 785024 1685 3157742402332775546777 := by
  have hp : pageMix 11 6 104000 51896 785024 1685 1091 8747552 ns_Vale6x11k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x11k1_0 : Coverage 11 6 104000 51896 51896 51896 6 6 785024 1685 3157742402332775546777 2913320 3031509 0 6 :=
  agree (xs:=[⟨105772,1698,3031508,5304434211849499533,0⟩]) (by decide +kernel)

theorem edge_Vale6x11k1 : Coverage 11 6 104000 51896 51896 51896 6 6 785024 1685 3157742402332775546777 2913320 3031509 0 6 :=
  pass_Vale6x11k1_0
end Pine71.Bevel
end UnitVale6x11

section UnitVale6x12
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x12k0 : List Node := [⟨1900,9161415⟩,⟨2942,9656970⟩,⟨3984,10253414⟩,⟨5374,11136793⟩,⟨5422,11169320⟩,⟨6420,11311042⟩,⟨7017,11517951⟩,⟨7815,11893068⟩,⟨9210,12737233⟩,⟨10007,13294756⟩,⟨11070,14098237⟩,⟨12465,15229122⟩,⟨14325,16830847⟩,⟨16185,18505598⟩,⟨18666,20815030⟩,⟨20160,22235194⟩,⟨22153,24154815⟩,⟨24145,26095601⟩,⟨26803,28711117⟩,⟨31453,33336733⟩,⟨34110,35999951⟩,⟨37654,39568451⟩,⟨39979,41917431⟩,⟨41723,43692740⟩,⟨51896,54168233⟩]
theorem card_Vale6x12k0 : Card 12 6 104000 51896 812822 1824 3282136849167512796049 := by
  have hp : pageMix 12 6 104000 51896 812822 1824 1119 8970949 ns_Vale6x12k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x12k0_0 : Coverage 12 6 104000 51896 51896 51896 6 6 812822 1824 3282136849167512796049 2155440 3143933 0 6 :=
  agree (xs:=[⟨99933,1894,2163676,4317052108916587631,0⟩,⟨100033,1895,2171913,4326372638659175079,0⟩,⟨100233,1897,2188388,4345076907851760814,0⟩,⟨100446,1900,2204863,4363846838999638324,0⟩,⟨100648,1902,2221338,4382818903528724211,0⟩,⟨101064,1907,2254288,4420803867810631898,0⟩,⟨101469,1911,2287238,4459140840057437515,0⟩,⟨100733,1829,2320187,4495102064493096283,0⟩,⟨101139,1834,2353137,4532385135248241754,0⟩,⟨101955,1844,2419037,4607764265249031790,0⟩,⟨102765,1853,2484936,4684492966542030676,0⟩,⟨103028,1824,2550836,4760037644578591405,0⟩,⟨103702,1824,2616735,4836610517638943856,0⟩,⟨104376,1824,2682635,4913640877459453777,0⟩,⟨105051,1824,2748534,4991236210985425721,0⟩,⟨105725,1824,2814434,5069158996054714949,0⟩,⟨106400,1824,2880333,5148289690740260024,0⟩,⟨107074,1824,2946233,5228233446258482937,0⟩,⟨107749,1824,3012132,5308715231011052360,0⟩,⟨108423,1824,3078032,5389488412248005155,0⟩,⟨109098,1824,3143932,5470784752794556437,0⟩]) (by decide +kernel)

private theorem pass_Vale6x12k0_1 : Coverage 12 6 104000 51896 51896 51896 6 6 812822 1824 3282136849167512796049 3143933 3209833 0 6 :=
  agree (xs:=[⟨109435,1824,3176882,5511521362070585600,0⟩,⟨109772,1824,3209832,5552355733678837214,0⟩]) (by decide +kernel)

theorem edge_Vale6x12k0 : Coverage 12 6 104000 51896 51896 51896 6 6 812822 1824 3282136849167512796049 2155440 3209833 0 6 :=
  (Coverage.join pass_Vale6x12k0_0 pass_Vale6x12k0_1)
end Pine71.Bevel
end UnitVale6x12

section UnitVale6x13
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x13k0 : List Node := [⟨1884,9080262⟩,⟨2916,9571044⟩,⟨3948,10161648⟩,⟨5326,11037252⟩,⟨5374,11070440⟩,⟨5729,11084122⟩,⟨6268,11184268⟩,⟨6806,11356848⟩,⟨7525,11673686⟩,⟨8782,12396423⟩,⟨9500,12878136⟩,⟨10459,13577564⟩,⟨11716,14566836⟩,⟨13392,15976245⟩,⟨15068,17457015⟩,⟨17304,19507410⟩,⟨19660,21730626⟩,⟨22803,24762469⟩,⟨25946,27844423⟩,⟨30137,32004709⟩,⟨32531,34399341⟩,⟨35724,37608097⟩,⟨39316,41233417⟩,⟨39915,41839282⟩,⟨47249,49383277⟩]
theorem card_Vale6x13k0 : Card 13 6 104000 47249 785024 1790 2570765784212157534457 := by
  have hp : pageMix 13 6 104000 47249 785024 1790 1110 8891180 ns_Vale6x13k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x13k0_0 : Coverage 13 6 104000 47249 47249 47249 6 6 785024 1790 2570765784212157534457 2177560 2571310 0 6 :=
  agree (xs:=[⟨98953,1798,2184590,3574821103584734269,0⟩,⟨99024,1798,2191621,3581148002862048445,0⟩,⟨99186,1800,2198653,3593323149389511977,0⟩,⟨99191,1800,2205684,3593771110875177071,0⟩,⟨99358,1802,2219746,3606436833277711616,0⟩,⟨99513,1803,2233809,3619165626512736761,0⟩,⟨99681,1805,2247871,3631943870082013395,0⟩,⟨99837,1806,2261934,3644818624428356235,0⟩,⟨100005,1808,2275996,3657629609812436630,0⟩,⟨99912,1790,2290059,3670369729702658733,0⟩,⟨100195,1790,2318184,3695998351771737888,0⟩,⟨100477,1790,2346309,3721613181426851387,0⟩,⟨100760,1790,2374434,3747395539810252085,0⟩,⟨101042,1790,2402559,3773162871981658043,0⟩,⟨101325,1790,2430684,3799097571085340299,0⟩,⟨101607,1790,2458809,3825015996037131716,0⟩,⟨101890,1790,2486934,3851101601985194515,0⟩,⟨102172,1790,2515059,3877169671834874953,0⟩,⟨102313,1790,2529121,3890231531253135896,0⟩,⟨102455,1790,2543184,3903404712469556248,0⟩,⟨102596,1790,2557246,3916503630425932637,0⟩,⟨102737,1790,2571309,3929620941188039832,0⟩]) (by decide +kernel)

private theorem pass_Vale6x13k0_1 : Coverage 13 6 104000 47249 47249 47249 6 6 785024 1790 2570765784212157534457 2571310 2627560 0 6 :=
  agree (xs:=[⟨102878,1790,2585371,3942756597145621967,0⟩,⟨103020,1790,2599434,3956003906069716545,0⟩,⟨103156,1790,2606465,3968708822154855877,0⟩,⟨103161,1790,2613496,3969176237655004096,0⟩,⟨103231,1790,2620527,3975722456752486470,0⟩,⟨103302,1790,2627559,3982366769481327963,0⟩]) (by decide +kernel)

theorem edge_Vale6x13k0 : Coverage 13 6 104000 47249 47249 47249 6 6 785024 1790 2570765784212157534457 2177560 2627560 0 6 :=
  (Coverage.join pass_Vale6x13k0_0 pass_Vale6x13k0_1)
private def ns_Vale6x13k1 : List Node := [⟨1953,9414698⟩,⟨3024,9924069⟩,⟨4095,10537109⟩,⟨5523,11444612⟩,⟨5572,11478320⟩,⟨5969,11495962⟩,⟨6565,11614237⟩,⟨7161,11815886⟩,⟨7956,12182169⟩,⟨9346,13009983⟩,⟨10141,13558921⟩,⟨11201,14351310⟩,⟨12591,15467855⟩,⟨14445,17052743⟩,⟨16299,18712384⟩,⟨18772,21003791⟩,⟨20261,22413857⟩,⟨22248,24321512⟩,⟨24234,26251150⟩,⟨26884,28852800⟩,⟨31519,33455197⟩,⟨34168,36106577⟩,⟨37700,39658671⟩,⟨39728,41726805⟩,⟨51896,54255594⟩]
theorem card_Vale6x13k1 : Card 13 6 104000 51896 785024 1719 3410161914083339155175 := by
  have hp : pageMix 13 6 104000 51896 785024 1719 1150 9218805 ns_Vale6x13k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x13k1_0 : Coverage 13 6 104000 51896 51896 51896 6 6 785024 1719 3410161914083339155175 2627560 3388157 0 6 :=
  agree (xs:=[⟨103170,1720,2722633,4954187922189081864,0⟩,⟨104296,1733,2817708,5063648221252567108,0⟩,⟨104988,1719,2912782,5173775818860135497,0⟩,⟨105905,1719,3007857,5284850835496625349,0⟩,⟨106822,1719,3102931,5396731341703931762,0⟩,⟨107739,1719,3198006,5509395630547357654,0⟩,⟨108656,1719,3293081,5623876996615235425,0⟩,⟨109574,1719,3388156,5739915206165262428,0⟩]) (by decide +kernel)

theorem edge_Vale6x13k1 : Coverage 13 6 104000 51896 51896 51896 6 6 785024 1719 3410161914083339155175 2627560 3388157 0 6 :=
  pass_Vale6x13k1_0
end Pine71.Bevel
end UnitVale6x13

section UnitVale6x14
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x14k0 : List Node := [⟨2013,9701026⟩,⟨3116,10225551⟩,⟨4219,10856771⟩,⟨5690,11791412⟩,⟨5741,11826460⟩,⟨6667,11940897⟩,⟨7225,12115556⟩,⟨7971,12437594⟩,⟨9275,13175151⟩,⟨10020,13668277⟩,⟨11014,14384838⟩,⟨12317,15400344⟩,⟨14056,16851253⟩,⟨15794,18377133⟩,⟨18113,20492966⟩,⟨20557,22790104⟩,⟨23817,25925132⟩,⟨27076,29113198⟩,⟨28939,30952826⟩,⟨31423,33420367⟩,⟨33906,35900304⟩,⟨37217,39223392⟩,⟨40322,42352797⟩,⟨41564,43609231⟩,⟨49171,51441778⟩]
theorem card_Vale6x14k0 : Card 14 6 104000 49171 774409 1842 3018874350579185731599 := by
  have hp : pageMix 14 6 104000 49171 774409 1842 1186 9498991 ns_Vale6x14k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x14k0_0 : Coverage 14 6 104000 49171 49171 49171 6 6 774409 1842 3018874350579185731599 2249680 2540070 0 6 :=
  agree (xs:=[⟨100290,1843,2259522,3959086949650031646,0⟩,⟨100405,1844,2269366,3969072349255024114,0⟩,⟨100520,1845,2279210,3979068808904095434,0⟩,⟨100583,1842,2289054,3989076314234126953,0⟩,⟨100786,1842,2308741,4009026021764713024,0⟩,⟨100990,1842,2328429,4029117904908544086,0⟩,⟨101193,1842,2348116,4049154868325978125,0⟩,⟨101397,1842,2367804,4069334202591944306,0⟩,⟨101600,1842,2387491,4089457952866158603,0⟩,⟨101804,1842,2407179,4109724262615726092,0⟩,⟨102007,1842,2426866,4129934322162843539,0⟩,⟨102210,1842,2446554,4150187249144763226,0⟩,⟨102414,1842,2466241,4170583005843883220,0⟩,⟨102516,1842,2476085,4180797033060765141,0⟩,⟨102617,1842,2485929,4190921510292235191,0⟩,⟨102719,1842,2495772,4201156906584454894,0⟩,⟨102821,1842,2505616,4211403016387377624,0⟩,⟨102923,1842,2515460,4221659823785868028,0⟩,⟨103024,1842,2525304,4231826599344289517,0⟩,⟨103126,1842,2535147,4242104649431689609,0⟩,⟨103177,1842,2540069,4247247669086345221,0⟩]) (by decide +kernel)

private theorem pass_Vale6x14k0_1 : Coverage 14 6 104000 49171 49171 49171 6 6 774409 1842 3018874350579185731599 2540070 2564680 0 6 :=
  agree (xs:=[⟨103228,1842,2544991,4252393349121688138,0⟩,⟨103279,1842,2549913,4257541687512466164,0⟩,⟨103330,1842,2554835,4262692682229204966,0⟩,⟨103375,1842,2557296,4267239881890377019,0⟩,⟨103380,1842,2559757,4267745253797544129,0⟩,⟨103406,1842,2562218,4270373598619154632,0⟩,⟨103431,1842,2564679,4272901503076312300,0⟩]) (by decide +kernel)

theorem edge_Vale6x14k0 : Coverage 14 6 104000 49171 49171 49171 6 6 774409 1842 3018874350579185731599 2249680 2564680 0 6 :=
  (Coverage.join pass_Vale6x14k0_0 pass_Vale6x14k0_1)
private def ns_Vale6x14k1 : List Node := [⟨2056,9910090⟩,⟨3183,10446011⟩,⟨4310,11090990⟩,⟨5813,12046010⟩,⟨5865,12081900⟩,⟨6849,12208375⟩,⟨7441,12399526⟩,⟨8231,12749518⟩,⟨9612,13546774⟩,⟨10401,14077841⟩,⟨11455,14848691⟩,⟨12836,15938045⟩,⟨14679,17490758⟩,⟨16521,19120618⟩,⟨18979,21377261⟩,⟨20459,22768225⟩,⟨22433,24651122⟩,⟨24407,26558533⟩,⟨27040,29131511⟩,⟨29014,31077167⟩,⟨31646,33688465⟩,⟨34278,36315147⟩,⟨37788,39836405⟩,⟨39803,41867050⟩,⟨51896,54317919⟩]
theorem card_Vale6x14k1 : Card 14 6 104000 51896 774409 1769 3556196630506688780922 := by
  have hp : pageMix 14 6 104000 51896 774409 1769 1211 9703853 ns_Vale6x14k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x14k1_0 : Coverage 14 6 104000 51896 51896 51896 6 6 774409 1769 3556196630506688780922 2564680 3509680 0 6 :=
  agree (xs:=[⟨103826,1788,2682804,4913661166893526548,0⟩,⟨104707,1769,2800929,5050772026533177835,0⟩,⟨105880,1769,2919054,5190145501171898094,0⟩,⟨107052,1769,3037179,5330806490266814187,0⟩,⟨108225,1769,3155304,5473845882148693222,0⟩,⟨108811,1769,3214366,5546348110165201193,0⟩,⟨109397,1769,3273429,5619176336387283075,0⟩,⟨109984,1769,3332491,5692450992596529103,0⟩,⟨110570,1769,3391554,5765917863388281273,0⟩,⟨110863,1769,3421085,5802768697972590164,0⟩,⟨111156,1769,3450616,5839697072166557494,0⟩,⟨111303,1769,3465381,5858253318189751354,0⟩,⟨111449,1769,3480147,5876702450295774192,0⟩,⟨111596,1769,3494913,5895297130215031884,0⟩,⟨111669,1769,3502296,5904538355736484427,0⟩,⟨111742,1769,3509679,5913784304055881986,0⟩]) (by decide +kernel)

theorem edge_Vale6x14k1 : Coverage 14 6 104000 51896 51896 51896 6 6 774409 1769 3556196630506688780922 2564680 3509680 0 6 :=
  pass_Vale6x14k1_0
private def ns_Vale6x14k2 : List Node := [⟨2022,9744468⟩,⟨3130,10271428⟩,⟨4238,10905571⟩,⟨5716,11844745⟩,⟨5767,11880020⟩,⟨6160,11895995⟩,⟨6754,12009415⟩,⟨7347,12203872⟩,⟨8139,12559340⟩,⟨8732,12880887⟩,⟨9523,13366669⟩,⟨10314,13903647⟩,⟨11370,14681642⟩,⟨12754,15780036⟩,⟨14601,17343764⟩,⟨16447,18983578⟩,⟨18910,21251857⟩,⟨21506,23709845⟩,⟨22989,25136074⟩,⟨24968,27058198⟩,⟨28430,30459874⟩,⟨30408,32420290⟩,⟨33046,35049244⟩,⟨35738,37796043⟩,⟨51896,54429561⟩]
theorem card_Vale6x14k2 : Card 14 6 104000 51896 748800 1518 3546623806131545468152 := by
  have hp : pageMix 14 6 104000 51896 748800 1518 1191 9541510 ns_Vale6x14k2=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x14k2_0 : Coverage 14 6 104000 51896 51896 51896 6 6 748800 1518 3546623806131545468152 3509680 3566481 0 6 :=
  agree (xs:=[⟨107240,1519,3566480,5916673086704281984,0⟩]) (by decide +kernel)

theorem edge_Vale6x14k2 : Coverage 14 6 104000 51896 51896 51896 6 6 748800 1518 3546623806131545468152 3509680 3566481 0 6 :=
  pass_Vale6x14k2_0
end Pine71.Bevel
end UnitVale6x14

section UnitVale6x15
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x15k0 : List Node := [⟨2113,10188692⟩,⟨3272,10739655⟩,⟨4430,11402248⟩,⟨5976,12384453⟩,⟨6029,12419740⟩,⟨6418,12436047⟩,⟨7008,12543035⟩,⟨7598,12728582⟩,⟨8385,13069644⟩,⟨9762,13850831⟩,⟨10548,14372365⟩,⟨11598,15130882⟩,⟨12975,16205987⟩,⟨14811,17740070⟩,⟨16647,19353889⟩,⟨19096,21590444⟩,⟨20571,22970682⟩,⟨22538,24839888⟩,⟨24505,26734481⟩,⟨27128,29290799⟩,⟨29750,31871931⟩,⟨33248,35344928⟩,⟨36526,38622201⟩,⟨37838,39938742⟩,⟨51896,54402957⟩]
theorem card_Vale6x15k0 : Card 15 6 104000 51896 723191 1705 3688839060697873382008 := by
  have hp : pageMix 15 6 104000 51896 723191 1705 1245 9977030 ns_Vale6x15k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x15k0_0 : Coverage 15 6 104000 51896 51896 51896 6 6 723191 1705 3688839060697873382008 2321800 3744805 0 6 :=
  agree (xs:=[⟨100828,1818,2344033,4527299952215261904,0⟩,⟨101096,1821,2366267,4552611297424999996,0⟩,⟨101619,1826,2410736,4603482751646352102,0⟩,⟨102159,1832,2455205,4654961759051276671,0⟩,⟨101559,1758,2499674,4704408591220738457,0⟩,⟨102614,1770,2588612,4805678982901950568,0⟩,⟨103665,1781,2677550,4909096315457022154,0⟩,⟨103544,1717,2766487,5007841252497981271,0⟩,⟨104580,1728,2855425,5111265432111006428,0⟩,⟨105907,1705,3033301,5317501494973545800,0⟩,⟨107609,1705,3211176,5527593486405662832,0⟩,⟨108460,1705,3300114,5635011054444412463,0⟩,⟨109311,1705,3389052,5743347121881817932,0⟩,⟨110162,1705,3477990,5852373813955429780,0⟩,⟨111013,1705,3566928,5962076801805312256,0⟩,⟨111864,1705,3655866,6072442281038618012,0⟩,⟨112289,1705,3700335,6127804058236197493,0⟩,⟨112715,1705,3744804,6183541020128228915,0⟩]) (by decide +kernel)

theorem edge_Vale6x15k0 : Coverage 15 6 104000 51896 51896 51896 6 6 723191 1705 3688839060697873382008 2321800 3744805 0 6 :=
  pass_Vale6x15k0_0
end Pine71.Bevel
end UnitVale6x15

section UnitVale6x16
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x16k0 : List Node := [⟨2167,10447682⟩,⟨3355,11012333⟩,⟨4543,11691983⟩,⟨6128,12698844⟩,⟨6182,12734920⟩,⟨7112,12843042⟩,⟨7675,13009636⟩,⟨8426,13318817⟩,⟨9739,14033572⟩,⟨10489,14514485⟩,⟨11490,15216523⟩,⟨12803,16216504⟩,⟨14554,17650376⟩,⟨16305,19164681⟩,⟨18640,21269587⟩,⟨20046,22571140⟩,⟨21922,24337363⟩,⟨23798,26130008⟩,⟨26300,28552092⟩,⟨30677,32850492⟩,⟨33178,35331595⟩,⟨36514,38661402⟩,⟨39249,41404865⟩,⟨40344,42515033⟩,⟨49920,52373414⟩]
theorem card_Vale6x16k0 : Card 16 6 104000 49920 708197 1783 3401549151442036119717 := by
  have hp : pageMix 16 6 104000 49920 708197 1783 1276 10230580 ns_Vale6x16k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x16k0_0 : Coverage 16 6 104000 49920 49920 49920 6 6 708197 1783 3401549151442036119717 2353920 2938920 0 6 :=
  agree (xs:=[⟨100654,1784,2372200,4203850369779317272,0⟩,⟨100864,1786,2390481,4222757562096561795,0⟩,⟨101286,1790,2427044,4260905559839741570,0⟩,⟨101709,1794,2463606,4299308890088976377,0⟩,⟨101920,1783,2500169,4337652466512140361,0⟩,⟨102652,1783,2573294,4414996893929007700,0⟩,⟨103383,1783,2646419,4492827409277994271,0⟩,⟨104115,1783,2719544,4571352258430480309,0⟩,⟨104481,1783,2756106,4610833775198245368,0⟩,⟨104847,1783,2792669,4650460537064600220,0⟩,⟨105212,1783,2829231,4690123067417975291,0⟩,⟨105578,1783,2865794,4730038079680116908,0⟩,⟨105761,1783,2884075,4750049398064550456,0⟩,⟨105944,1783,2902356,4770096487979718048,0⟩,⟨106127,1783,2920637,4790179271806799708,0⟩,⟨106218,1783,2929778,4800179056468660844,0⟩,⟨106310,1783,2938919,4810297671814824146,0⟩]) (by decide +kernel)

theorem edge_Vale6x16k0 : Coverage 16 6 104000 49920 49920 49920 6 6 708197 1783 3401549151442036119717 2353920 2938920 0 6 :=
  pass_Vale6x16k0_0
private def ns_Vale6x16k1 : List Node := [⟨2202,10615112⟩,⟨3409,11188861⟩,⟨4616,11879427⟩,⟨6226,12902207⟩,⟨6281,12938860⟩,⟨6665,12953677⟩,⟨7252,13055102⟩,⟨7839,13232641⟩,⟨8622,13561023⟩,⟨9991,14317483⟩,⟨10774,14825857⟩,⟨11818,15566043⟩,⟨13187,16618226⟩,⟨15013,18124633⟩,⟨16839,19713282⟩,⟨19274,21918892⟩,⟨21841,24317839⟩,⟨23308,25713270⟩,⟨25265,27595872⟩,⟨28688,30932730⟩,⟨30644,32858575⟩,⟨33254,35444712⟩,⟨35917,38098751⟩,⟨40482,42774395⟩,⟨51896,54523875⟩]
theorem card_Vale6x16k1 : Card 16 6 104000 51896 708197 1645 3834654779567739533210 := by
  have hp : pageMix 16 6 104000 51896 708197 1645 1297 10394410 ns_Vale6x16k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x16k1_0 : Coverage 16 6 104000 51896 51896 51896 6 6 708197 1645 3834654779567739533210 2938920 3923129 0 6 :=
  agree (xs:=[⟨105692,1677,3061945,5348840306902945698,0⟩,⟨106270,1645,3184971,5489672568650925568,0⟩,⟨107406,1645,3307997,5633604004936887101,0⟩,⟨108541,1645,3431023,5780135146286374567,0⟩,⟨109677,1645,3554049,5928720277477761459,0⟩,⟨110813,1645,3677075,6078544090434960767,0⟩,⟨111948,1645,3800101,6229438862416102023,0⟩,⟨112516,1645,3861614,6305516372629708243,0⟩,⟨113084,1645,3923128,6382817192976445772,0⟩]) (by decide +kernel)

theorem edge_Vale6x16k1 : Coverage 16 6 104000 51896 51896 51896 6 6 708197 1645 3834654779567739533210 2938920 3923129 0 6 :=
  pass_Vale6x16k1_0
end Pine71.Bevel
end UnitVale6x16

section UnitVale6x17
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x17k0 : List Node := [⟨2180,10511122⟩,⟨3375,11079089⟩,⟨4570,11762738⟩,⟨6165,12775959⟩,⟨6220,12813200⟩,⟨7193,12930346⟩,⟨7780,13109580⟩,⟨8564,13440970⟩,⟨9935,14203357⟩,⟨10718,14714390⟩,⟨11764,15459343⟩,⟨13135,16517091⟩,⟨14964,18030676⟩,⟨16792,19625067⟩,⟨19231,21838753⟩,⟨20700,23206354⟩,⟨22659,25059767⟩,⟨24618,26939569⟩,⟨27230,29477094⟩,⟨29189,31398316⟩,⟨31801,33978567⟩,⟨34413,36575627⟩,⟨37896,40058816⟩,⟨39896,42085362⟩,⟨51896,54439027⟩]
theorem card_Vale6x17k0 : Card 17 6 104000 51896 723191 1749 3936930190223074855294 := by
  have hp : pageMix 17 6 104000 51896 723191 1749 1284 10292757 ns_Vale6x17k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x17k0_0 : Coverage 17 6 104000 51896 51896 51896 6 6 723191 1749 3936930190223074855294 2426040 3416040 0 6 :=
  agree (xs:=[⟨102021,1821,2456976,4660477988758315007,0⟩,⟨101314,1749,2487914,4694782613126593939,0⟩,⟨102023,1756,2549789,4764760565710345625,0⟩,⟨103456,1770,2673539,4907879718627199248,0⟩,⟨104350,1749,2797289,5051185486885631483,0⟩,⟨105564,1749,2921039,5196815613155858413,0⟩,⟨106779,1749,3044789,5344279804344390256,0⟩,⟨107993,1749,3168539,5494181439222330726,0⟩,⟨108601,1749,3230414,5570314416100740450,0⟩,⟨109208,1749,3292289,5646726031100750462,0⟩,⟨109511,1749,3323226,5685018788740395100,0⟩,⟨109815,1749,3354164,5723537653825319926,0⟩,⟨110113,1749,3369633,5761392811592839257,0⟩,⟨110119,1749,3385101,5762155974603538592,0⟩,⟨110270,1749,3400570,5781374935279380136,0⟩,⟨110346,1749,3408304,5791057280065113566,0⟩,⟨110422,1749,3416039,5800745793254878060,0⟩]) (by decide +kernel)

theorem edge_Vale6x17k0 : Coverage 17 6 104000 51896 51896 51896 6 6 723191 1749 3936930190223074855294 2426040 3416040 0 6 :=
  pass_Vale6x17k0_0
private def ns_Vale6x17k1 : List Node := [⟨2180,10511122⟩,⟨3375,11079089⟩,⟨4570,11762738⟩,⟨6165,12775959⟩,⟨6220,12813200⟩,⟨6605,12827506⟩,⟨7193,12930346⟩,⟨7780,13109580⟩,⟨8564,13440970⟩,⟨9935,14203357⟩,⟨10718,14714390⟩,⟨11764,15459343⟩,⟨13135,16517091⟩,⟨14964,18030676⟩,⟨16792,19625067⟩,⟨19231,21838753⟩,⟨20700,23206354⟩,⟨22659,25059767⟩,⟨24618,26939569⟩,⟨27230,29477094⟩,⟨30658,32847136⟩,⟨31392,33573320⟩,⟨33230,35450332⟩,⟨41229,43679749⟩,⟨51896,54658814⟩]
theorem card_Vale6x17k1 : Card 17 6 104000 51896 723191 1436 3942510421002491695096 := by
  have hp : pageMix 17 6 104000 51896 723191 1436 1284 10292757 ns_Vale6x17k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x17k1_0 : Coverage 17 6 104000 51896 51896 51896 6 6 723191 1436 3942510421002491695096 3416040 4101453 0 6 :=
  agree (xs:=[⟨107823,1539,3587392,5947391691777299816,0⟩,⟨108428,1498,3758745,6141851485143325823,0⟩,⟨108999,1459,3930098,6336391321240561154,0⟩,⟨109867,1436,4101452,6533399326672032871,0⟩]) (by decide +kernel)

theorem edge_Vale6x17k1 : Coverage 17 6 104000 51896 51896 51896 6 6 723191 1436 3942510421002491695096 3416040 4101453 0 6 :=
  pass_Vale6x17k1_0
end Pine71.Bevel
end UnitVale6x17

section UnitVale7x10
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale7x10k0 : List Node := [⟨1938,9344121⟩,⟨3001,9849373⟩,⟨4063,10456942⟩,⟨5481,11357710⟩,⟨5529,11389740⟩,⟨5920,11408284⟩,⟨6506,11523524⟩,⟨7092,11720292⟩,⟨7874,12078308⟩,⟨8460,12401531⟩,⟨9242,12889028⟩,⟨10023,13426149⟩,⟨11066,14203161⟩,⟨12433,15298140⟩,⟨14257,16853898⟩,⟨16081,18483812⟩,⟨18513,20734115⟩,⟨21077,23170791⟩,⟨24497,26488031⟩,⟨27916,29854929⟩,⟨29870,31795148⟩,⟨32476,34396397⟩,⟨35135,37063290⟩,⟨37415,39389115⟩,⟨51095,53473749⟩]
theorem card_Vale7x10k0 : Card 10 7 104000 43796 684778 1607 2395528640477240597200 := by
  have hp : pageMix 10 7 104000 43796 684778 1607 1142 9149963 ns_Vale7x10k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale7x10k0_0 : Coverage 10 7 104000 43796 43796 43796 7 7 684778 1607 2395528640477240597200 1971200 2177918 0 7 :=
  agree (xs:=[⟨94685,1607,1976120,3135031930079046259,0⟩,⟨94729,1607,1981042,3138600859022098523,0⟩,⟨94818,1607,1990886,3145825609657045620,0⟩,⟨94907,1607,2000730,3153058086997001518,0⟩,⟨94995,1607,2010574,3160216885788525854,0⟩,⟨95084,1607,2020417,3167471983819306543,0⟩,⟨95184,1608,2030261,3174720193119246603,0⟩,⟨95273,1608,2040105,3182028154037507617,0⟩,⟨95374,1609,2049949,3189358952465002929,0⟩,⟨95475,1610,2059792,3196697492758445354,0⟩,⟨95564,1610,2069636,3204043762303734466,0⟩,⟨95761,1612,2079480,3218345656232952362,0⟩,⟨95765,1612,2089324,3218676679977023728,0⟩,⟨95806,1608,2099167,3226045974543347205,0⟩,⟨95883,1607,2109011,3233422947344571314,0⟩,⟨95972,1607,2118855,3240807585414463558,0⟩,⟨96061,1607,2128699,3248199875716210517,0⟩,⟨96149,1607,2138542,3255516617482197346,0⟩,⟨96238,1607,2148386,3262924087243534068,0⟩,⟨96327,1607,2158230,3270339169852021403,0⟩,⟨96416,1607,2168074,3277761851989294783,0⟩,⟨96504,1607,2177917,3285108592015588748,0⟩]) (by decide +kernel)

private theorem pass_Vale7x10k0_1 : Coverage 10 7 104000 43796 43796 43796 7 7 684778 1607 2395528640477240597200 2177918 2283739 0 7 :=
  agree (xs:=[⟨96593,1607,2187761,3292546347961739971,0⟩,⟨96682,1607,2197605,3299991663210495570,0⟩,⟨96771,1607,2207449,3307444524161948225,0⟩,⟨96859,1607,2217292,3314821050716530344,0⟩,⟨96948,1607,2227136,3322288877592713876,0⟩,⟨96993,1607,2232058,3326067602500896121,0⟩,⟨97037,1607,2236980,3329764209103935295,0⟩,⟨97081,1607,2241902,3333462646549991252,0⟩,⟨97126,1607,2246824,3337247031368735955,0⟩,⟨97170,1607,2251745,3340949166959237809,0⟩,⟨97215,1607,2256667,3344737330435076576,0⟩,⟨97259,1607,2261589,3348443157246311894,0⟩,⟨97298,1607,2264050,3351729390879025473,0⟩,⟨97303,1607,2266511,3352150806362396709,0⟩,⟨97325,1607,2268972,3354005313752111443,0⟩,⟨97348,1607,2271433,3355944603353688826,0⟩,⟨97370,1607,2273894,3357800041066770984,0⟩,⟨97392,1607,2276355,3359655933278797313,0⟩,⟨97409,1607,2277586,3361090342964824741,0⟩,⟨97414,1607,2278816,3361512279775445535,0⟩,⟨97425,1607,2280047,3362440623313455643,0⟩,⟨97436,1607,2281277,3363369080342129833,0⟩,⟨97448,1607,2282507,3364382071959296626,0⟩,⟨97459,1607,2283738,3365310766199806419,0⟩]) (by decide +kernel)

private theorem pass_Vale7x10k0_2 : Coverage 10 7 104000 43796 43796 43796 7 7 684778 1607 2395528640477240597200 2283739 2286200 0 7 :=
  agree (xs:=[⟨97465,1607,2284353,3365817374496235748,0⟩,⟨97470,1607,2284968,3366239573847891634,0⟩,⟨97476,1607,2285584,3366746243991655658,0⟩,⟨97481,1607,2286199,3367168494876639202,0⟩]) (by decide +kernel)

theorem edge_Vale7x10k0 : Coverage 10 7 104000 43796 43796 43796 7 7 684778 1607 2395528640477240597200 1971200 2286200 0 7 :=
  (Coverage.join pass_Vale7x10k0_0 (Coverage.join pass_Vale7x10k0_1 pass_Vale7x10k0_2))
private def ns_Vale7x10k1 : List Node := [⟨2008,9681999⟩,⟨3109,10205328⟩,⟨4210,10835248⟩,⟨5679,11768479⟩,⟨5729,11801740⟩,⟨6177,11826234⟩,⟨6841,11968776⟩,⟨7505,12208122⟩,⟨8391,12638400⟩,⟨9054,13022965⟩,⟨9940,13599898⟩,⟨10825,14231838⟩,⟨12007,15141075⟩,⟨13556,16415123⟩,⟨15623,18215755⟩,⟨17690,20094010⟩,⟨20446,22678006⟩,⟨23351,25467345⟩,⟨25011,27082571⟩,⟨27226,29255914⟩,⟨29440,31444634⟩,⟨32392,34382535⟩,⟨35714,37709062⟩,⟨36268,38265520⟩,⟨57366,59978239⟩]
theorem card_Vale7x10k1 : Card 10 7 104000 49171 684778 1636 3336715633125819164445 := by
  have hp : pageMix 10 7 104000 49171 684778 1636 1183 9480839 ns_Vale7x10k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale7x10k1_0 : Coverage 10 7 104000 49171 49171 49171 7 7 684778 1636 3336715633125819164445 2286200 3031509 0 7 :=
  agree (xs:=[⟨98315,1638,2332780,4302824372006821241,0⟩,⟨98797,1642,2379362,4348930525799345853,0⟩,⟨99296,1647,2425944,4395642677050973841,0⟩,⟨99797,1652,2472526,4442775591830093768,0⟩,⟨99998,1636,2519107,4489449282047791318,0⟩,⟨100426,1636,2565689,4536647678054985228,0⟩,⟨100854,1636,2612271,4584039587712374335,0⟩,⟨101281,1636,2658853,4631511145983572814,0⟩,⟨101709,1636,2705434,4679282191704822117,0⟩,⟨102137,1636,2752016,4727239211119419249,0⟩,⟨102564,1636,2798598,4775266907961041854,0⟩,⟨102992,1636,2845180,4823587611918130113,0⟩,⟨103420,1636,2891762,4872086467103636683,0⟩,⟨103847,1636,2938344,4921082299596979029,0⟩,⟨104275,1636,2984926,4970533123095441601,0⟩,⟨104703,1636,3031508,5020157139114879037,0⟩]) (by decide +kernel)

theorem edge_Vale7x10k1 : Coverage 10 7 104000 49171 49171 49171 7 7 684778 1636 3336715633125819164445 2286200 3031509 0 7 :=
  pass_Vale7x10k1_0
end Pine71.Bevel
end UnitVale7x10

section UnitVale7x11
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale7x11k0 : List Node := [⟨2015,9716270⟩,⟨3120,10241324⟩,⟨4225,10873367⟩,⟨5699,11809573⟩,⟨5749,11842940⟩,⟨6149,11861471⟩,⟨6751,11978256⟩,⟨7352,12177887⟩,⟨8155,12542219⟩,⟨8756,12871169⟩,⟨9559,13368413⟩,⟨10361,13916817⟩,⟨11431,14710035⟩,⟨12834,15829269⟩,⟨14706,17420760⟩,⟨16578,19089224⟩,⟨19074,21394005⟩,⟨21705,23890335⟩,⟨25215,27290634⟩,⟨28724,30742845⟩,⟨30729,32732115⟩,⟨33404,35400389⟩,⟨34963,36961639⟩,⟨36133,38151534⟩,⟨52512,55013545⟩]
theorem card_Vale7x11k0 : Card 11 7 104000 45011 658386 1588 2680390142719298537727 := by
  have hp : pageMix 11 7 104000 45011 658386 1588 1187 9514519 ns_Vale7x11k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale7x11k0_0 : Coverage 11 7 104000 45011 45011 45011 7 7 658386 1588 2680390142719298537727 2073320 2444570 0 7 :=
  agree (xs:=[⟨96004,1641,2077537,3391610514495689817,0⟩,⟨96042,1641,2081756,3394922595584004486,0⟩,⟨96081,1641,2085975,3398325931599495698,0⟩,⟨96120,1641,2090194,3401730834952013240,0⟩,⟨96171,1642,2094412,3405137304608309110,0⟩,⟨95560,1588,2098631,3408370530450569300,0⟩,⟨95635,1588,2107069,3414928685205475278,0⟩,⟨95710,1588,2115506,3421492617626487350,0⟩,⟨95786,1588,2123944,3428149955260058826,0⟩,⟨95936,1588,2140819,3441306794821057276,0⟩,⟨96099,1589,2157694,3454574567417830044,0⟩,⟨96262,1590,2174569,3467865576213407942,0⟩,⟨96425,1591,2191444,3481208562345989688,0⟩,⟨96601,1593,2208319,3494605455723525294,0⟩,⟨96928,1595,2242069,3521473723800937818,0⟩,⟨97269,1598,2275819,3548551762545170266,0⟩,⟨97440,1588,2309569,3575631749951508154,0⟩,⟨97740,1588,2343319,3602712235527599254,0⟩,⟨98041,1588,2377069,3629973206497553794,0⟩,⟨98342,1588,2410819,3657323985210609705,0⟩,⟨98638,1588,2427694,3684307462344934536,0⟩,⟨98643,1588,2444569,3684764002342391078,0⟩]) (by decide +kernel)

private theorem pass_Vale7x11k0_1 : Coverage 11 7 104000 45011 45011 45011 7 7 658386 1588 2680390142719298537727 2444570 2613320 0 7 :=
  agree (xs:=[⟨98793,1588,2461444,3698471566258264056,0⟩,⟨98943,1588,2478319,3712201075794188753,0⟩,⟨99094,1588,2495194,3726044207033659527,0⟩,⟨99244,1588,2512069,3739817533236975130,0⟩,⟨99395,1588,2528944,3753704623507161172,0⟩,⟨99545,1588,2545819,3767521467716484350,0⟩,⟨99695,1588,2562694,3781359885706651747,0⟩,⟨99771,1588,2571131,3788379561115909421,0⟩,⟨99846,1588,2579569,3795312273000589653,0⟩,⟨99921,1588,2588006,3802250340127875399,0⟩,⟨99996,1588,2596444,3809193752887403956,0⟩,⟨100066,1588,2600663,3815679085902282108,0⟩,⟨100071,1588,2604881,3816142501633211846,0⟩,⟨100109,1588,2609100,3819665234598165479,0⟩,⟨100146,1588,2613319,3823096576683744978,0⟩]) (by decide +kernel)

theorem edge_Vale7x11k0 : Coverage 11 7 104000 45011 45011 45011 7 7 658386 1588 2680390142719298537727 2073320 2613320 0 7 :=
  (Coverage.join pass_Vale7x11k0_0 pass_Vale7x11k0_1)
private def ns_Vale7x11k1 : List Node := [⟨2112,10182042⟩,⟨3270,10732426⟩,⟨4428,11394903⟩,⟨5972,12375685⟩,⟨6025,12411500⟩,⟨6497,12436586⟩,⟨7199,12587785⟩,⟨7900,12841240⟩,⟨8835,13296428⟩,⟨9536,13703905⟩,⟨10471,14313895⟩,⟨11406,14982621⟩,⟨12654,15943967⟩,⟨14290,17291126⟩,⟨16472,19193682⟩,⟨18654,21177861⟩,⟨21564,23907785⟩,⟨23609,25866030⟩,⟨26337,28514390⟩,⟨29064,31192287⟩,⟨32701,34797982⟩,⟨34973,37065326⟩,⟨36678,38807791⟩,⟨46906,49335662⟩,⟨60545,63378343⟩]
theorem card_Vale7x11k1 : Card 11 7 104000 51896 658386 1587 4050192592436034872784 := by
  have hp : pageMix 11 7 104000 51896 658386 1587 1245 9970429 ns_Vale7x11k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale7x11k1_0 : Coverage 11 7 104000 51896 51896 51896 7 7 658386 1587 4050192592436034872784 2613320 3209833 0 7 :=
  agree (xs:=[⟨101869,1657,2687883,5211324242516741253,0⟩,⟨101680,1601,2762447,5293495746443607448,0⟩,⟨102480,1609,2837011,5379952733960024122,0⟩,⟨102788,1587,2911575,5465402992521558307,0⟩,⟨104116,1587,3060703,5638768587536641551,0⟩,⟨105444,1587,3209832,5814492305476059129,0⟩]) (by decide +kernel)

theorem edge_Vale7x11k1 : Coverage 11 7 104000 51896 51896 51896 7 7 658386 1587 4050192592436034872784 2613320 3209833 0 7 :=
  pass_Vale7x11k1_0
end Pine71.Bevel
end UnitVale7x11

section UnitVale7x12
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale7x12k0 : List Node := [⟨1668,9982846⟩,⟨2099,10127147⟩,⟨2674,10380212⟩,⟨3250,10673723⟩,⟨3825,10992781⟩,⟨4401,11331812⟩,⟨5168,11807299⟩,⟨5936,12306431⟩,⟨5993,12345580⟩,⟨6168,12345580⟩,⟨6401,12362327⟩,⟨6711,12409411⟩,⟨7022,12481026⟩,⟨7332,12573628⟩,⟨7643,12685216⟩,⟨8057,12859070⟩,⟨8471,13057930⟩,⟨8781,13221078⟩,⟨9092,13395605⟩,⟨9506,13642954⟩,⟨9920,13905474⟩,⟨10334,14181327⟩,⟨10748,14468959⟩,⟨11300,14868532⟩,⟨11852,15284088⟩,⟨12576,15849800⟩,⟨13300,16435401⟩,⟨14266,17242415⟩,⟨15232,18073601⟩,⟨16198,18924583⟩,⟨17164,19791980⟩,⟨18452,20969536⟩,⟨19740,22166765⟩,⟨21098,23446350⟩,⟨22456,24740486⟩,⟨23232,25485534⟩,⟨24008,26234120⟩,⟨25043,27237486⟩,⟨26078,28245868⟩,⟨27889,30020666⟩,⟨29700,31806581⟩,⟨31080,33173719⟩,⟨32460,34545498⟩,⟨33495,35577031⟩,⟨34530,36610645⟩,⟨38755,40942821⟩,⟨42981,45292621⟩,⟨48615,51092513⟩,⟨54250,56894112⟩,⟨54308,56953830⟩,⟨54366,57013547⟩]
theorem card_Vale7x12k0 : Card 12 7 104000 46600 649623 1573 3065684933083014722009 := by
  have hp : pageMix 12 7 104000 46600 649623 1573 1237 9917426 ns_Vale7x12k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale7x12k0_0 : Coverage 12 7 104000 46600 46600 46600 7 7 649623 1573 3065684933083014722009 2155440 2796690 0 7 :=
  agree (xs:=[⟨96546,1622,2162118,3709813743485449253,0⟩,⟨96607,1622,2168798,3715615045254417642,0⟩,⟨96754,1624,2182157,3727134681950008164,0⟩,⟨96875,1624,2195516,3738670429237038819,0⟩,⟨97010,1625,2208876,3750317791222074500,0⟩,⟨97144,1626,2222235,3761885794682089000,0⟩,⟨97279,1627,2235595,3773565612841486197,0⟩,⟨97549,1629,2262314,3796973947872054549,0⟩,⟨97819,1631,2289032,3820446985969639405,0⟩,⟨97322,1575,2315751,3842916871406771780,0⟩,⟨97585,1577,2342470,3865871885265171859,0⟩,⟨97848,1579,2369189,3888886671654869662,0⟩,⟨98391,1584,2422626,3935390197778904967,0⟩,⟨98923,1588,2476064,3982429803769482895,0⟩,⟨99182,1573,2529501,4029011990024758704,0⟩,⟨99654,1573,2582939,4076124679423184885,0⟩,⟨100125,1573,2636376,4123367739189952979,0⟩,⟨100597,1573,2689814,4170939359977159912,0⟩,⟨101069,1573,2743251,4218737004951864049,0⟩,⟨101305,1573,2769970,4242719797219546459,0⟩,⟨101541,1573,2796689,4266758141406525902,0⟩]) (by decide +kernel)

private theorem pass_Vale7x12k0_1 : Coverage 12 7 104000 46600 46600 46600 7 7 649623 1573 3065684933083014722009 2796690 3009605 0 7 :=
  agree (xs:=[⟨101776,1573,2823407,4290749504748690244,0⟩,⟨102012,1573,2850126,4314897741426386821,0⟩,⟨102248,1573,2876845,4339100545030535021,0⟩,⟨102484,1573,2903564,4363357579793579872,0⟩,⟨102720,1573,2930282,4387811330907162871,0⟩,⟨102838,1573,2943641,4400111202935188342,0⟩,⟨102956,1573,2957001,4412424561729841733,0⟩,⟨103074,1573,2970360,4424751362313122044,0⟩,⟨103133,1573,2977040,4430919789153605164,0⟩,⟨103191,1573,2983720,4436986925365286566,0⟩,⟨103250,1573,2990399,4443161976931489356,0⟩,⟨103280,1573,2993739,4446303111941849591,0⟩,⟨103309,1573,2997079,4449340360669148196,0⟩,⟨103339,1573,3000419,4452483187811077962,0⟩,⟨103354,1573,3002089,4454054923662411404,0⟩,⟨103368,1573,3003759,4455522070857816127,0⟩,⟨103383,1573,3005429,4457094221764602070,0⟩,⟨103398,1573,3007099,4458666587216804662,0⟩,⟨103405,1573,3007934,4459400431156794548,0⟩,⟨103413,1573,3008769,4460239167119951324,0⟩,⟨103420,1573,3009604,4460973111104700021,0⟩]) (by decide +kernel)

private theorem pass_Vale7x12k0_2 : Coverage 12 7 104000 46600 46600 46600 7 7 649623 1573 3065684933083014722009 3009605 3010440 0 7 :=
  agree (xs:=[⟨103424,1573,3010021,4461392528623008119,0⟩,⟨103427,1573,3010439,4461707101761899488,0⟩]) (by decide +kernel)

theorem edge_Vale7x12k0 : Coverage 12 7 104000 46600 46600 46600 7 7 649623 1573 3065684933083014722009 2155440 3010440 0 7 :=
  (Coverage.join pass_Vale7x12k0_0 (Coverage.join pass_Vale7x12k0_1 pass_Vale7x12k0_2))
private def ns_Vale7x12k1 : List Node := [⟨1668,10344521⟩,⟨2180,10510906⟩,⟨3375,11078702⟩,⟨4570,11762174⟩,⟨6165,12775183⟩,⟨6219,12811140⟩,⟨6688,12835517⟩,⟨7387,12980989⟩,⟨8086,13226798⟩,⟨9018,13670245⟩,⟨9716,14068119⟩,⟨10648,14665940⟩,⟨11580,15322910⟩,⟨12823,16268650⟩,⟨14453,17597273⟩,⟨16628,19478471⟩,⟨18802,21442807⟩,⟨20044,22592092⟩,⟨21702,24149752⟩,⟨23740,26093406⟩,⟨26458,28723166⟩,⟨29176,31384792⟩,⟨32800,34969406⟩,⟨44690,47181560⟩,⟨60545,63503771⟩]
theorem card_Vale7x12k1 : Card 12 7 104000 51896 649623 1508 4205521452586523337696 := by
  have hp : pageMix 12 7 104000 51896 649623 1508 1284 10292610 ns_Vale7x12k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale7x12k1_0 : Coverage 12 7 104000 51896 51896 51896 7 7 649623 1508 4205521452586523337696 3010440 3388157 0 7 :=
  agree (xs:=[⟨103147,1510,3104868,5684308580852066890,0⟩,⟨104148,1521,3199297,5793642415670325778,0⟩,⟨105509,1508,3388156,6012850982127667982,0⟩]) (by decide +kernel)

theorem edge_Vale7x12k1 : Coverage 12 7 104000 51896 51896 51896 7 7 649623 1508 4205521452586523337696 3010440 3388157 0 7 :=
  pass_Vale7x12k1_0
end Pine71.Bevel
end UnitVale7x12

section UnitVale7x13
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale7x13k0 : List Node := [⟨2118,10213033⟩,⟨3280,10764937⟩,⟨4441,11428767⟩,⟨5990,12412283⟩,⟨6043,12448580⟩,⟨6422,12462368⟩,⟨7000,12564664⟩,⟨7577,12742524⟩,⟨8347,13070562⟩,⟨9694,13824274⟩,⟨10464,14329433⟩,⟨11491,15064140⟩,⟨12838,16107275⟩,⟨14635,17598931⟩,⟨16431,19169301⟩,⟨18827,21348302⟩,⟨21353,23716471⟩,⟨22796,25092773⟩,⟨24721,26948964⟩,⟨28089,30238623⟩,⟨30014,32137054⟩,⟨32581,34684225⟩,⟨33703,35802219⟩,⟨35201,37318676⟩,⟨50921,53499293⟩]
theorem card_Vale7x13k0 : Card 13 7 104000 43647 649623 1550 2618053229257875319311 := by
  have hp : pageMix 13 7 104000 43647 649623 1550 1248 10001111 ns_Vale7x13k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale7x13k0_0 : Coverage 13 7 104000 43647 43647 43647 7 7 649623 1550 2618053229257875319311 2207560 2355216 0 7 :=
  agree (xs:=[⟨96186,1556,2214590,3288550041681471167,0⟩,⟨96260,1557,2221621,3293690357992879142,0⟩,⟨96321,1557,2228652,3298834409887381175,0⟩,⟨96396,1558,2235684,3304066615233178672,0⟩,⟨96457,1558,2242715,3309218190040199903,0⟩,⟨96532,1559,2249746,3314461144209428884,0⟩,⟨96593,1559,2256777,3319617120091364645,0⟩,⟨96655,1559,2263809,3324864591922932484,0⟩,⟨96729,1560,2270840,3330031174133650430,0⟩,⟨96791,1560,2277871,3335286259556312527,0⟩,⟨96721,1550,2284902,3340375475402257317,0⟩,⟨96783,1550,2291934,3345638099442347411,0⟩,⟨96844,1550,2298965,3350819576477487899,0⟩,⟨96905,1550,2305996,3356004753925677298,0⟩,⟨96966,1550,2313027,3361193628535499947,0⟩,⟨97027,1550,2320059,3366386197043420974,0⟩,⟨97088,1550,2327090,3371582456173794512,0⟩,⟨97150,1550,2334121,3376867678363943230,0⟩,⟨97211,1550,2341152,3382071369230268305,0⟩,⟨97272,1550,2348184,3387278740765015547,0⟩,⟨97333,1550,2355215,3392489789643875883,0⟩]) (by decide +kernel)

private theorem pass_Vale7x13k0_1 : Coverage 13 7 104000 43647 43647 43647 7 7 649623 1550 2618053229257875319311 2355216 2432560 0 7 :=
  agree (xs:=[⟨97394,1550,2362246,3397704512530429321,0⟩,⟨97455,1550,2369277,3402922906076136551,0⟩,⟨97516,1550,2376309,3408144966920347375,0⟩,⟨97578,1550,2383340,3413456389815043894,0⟩,⟨97639,1550,2390371,3418685835106440160,0⟩,⟨97700,1550,2397402,3423918937485903008,0⟩,⟨97756,1550,2400918,3428726313859403205,0⟩,⟨97761,1550,2404434,3429155693544118927,0⟩,⟨97792,1550,2407949,3431818394907903672,0⟩,⟨97822,1550,2411465,3434396099859663594,0⟩,⟨97853,1550,2414980,3437060654957177028,0⟩,⟨97883,1550,2418496,3439640152998993261,0⟩,⟨97914,1550,2422011,3442306560080680096,0⟩,⟨97945,1550,2425527,3444973907662193988,0⟩,⟨97970,1550,2427285,3447125679179490385,0⟩,⟨97975,1550,2429043,3447556106826597146,0⟩,⟨97990,1550,2430801,3448847536420828715,0⟩,⟨98006,1550,2432559,3450225303741962377,0⟩]) (by decide +kernel)

theorem edge_Vale7x13k0 : Coverage 13 7 104000 43647 43647 43647 7 7 649623 1550 2618053229257875319311 2207560 2432560 0 7 :=
  (Coverage.join pass_Vale7x13k0_0 pass_Vale7x13k0_1)
private def ns_Vale7x13k1 : List Node := [⟨2197,10594193⟩,⟨3402,11166566⟩,⟨4606,11855022⟩,⟨6213,12875419⟩,⟨6268,12912080⟩,⟨6697,12931540⟩,⟨7344,13055211⟩,⟨7990,13267244⟩,⟨8853,13654917⟩,⟨9499,14005487⟩,⟨10362,14535923⟩,⟨11224,15121574⟩,⟨12375,15970182⟩,⟨13884,17168578⟩,⟨15896,18872962⟩,⟨17908,20661072⟩,⟨20592,23133849⟩,⟨23421,25813313⟩,⟨27194,29463409⟩,⟨29349,31575654⟩,⟨32224,34416130⟩,⟨35458,37634839⟩,⟨35998,38174263⟩,⟨44802,47230955⟩,⟨56541,59316091⟩]
theorem card_Vale7x13k1 : Card 13 7 104000 48464 649623 1622 3559017886473354518531 := by
  have hp : pageMix 13 7 104000 48464 649623 1622 1294 10374359 ns_Vale7x13k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale7x13k1_0 : Coverage 13 7 104000 48464 48464 48464 7 7 649623 1622 3559017886473354518531 2432560 2927560 0 7 :=
  agree (xs:=[⟨99670,1629,2494434,4336635215449299016,0⟩,⟨100133,1622,2556309,4397053155929903697,0⟩,⟨100697,1622,2618184,4458152844173601063,0⟩,⟨101260,1622,2680059,4519498899800761040,0⟩,⟨101541,1622,2710996,4550248764879525265,0⟩,⟨101823,1622,2741934,4581195281631432822,0⟩,⟨102105,1622,2772871,4612228649877412967,0⟩,⟨102386,1622,2803809,4643237832322558723,0⟩,⟨102668,1622,2834746,4674442998351310672,0⟩,⟨102949,1622,2865684,4705622297784243092,0⟩,⟨103090,1622,2881152,4721299149679843179,0⟩,⟨103231,1622,2896621,4736997111461700648,0⟩,⟨103372,1622,2912090,4752716116734965469,0⟩,⟨103512,1622,2927559,4768344394631700189,0⟩]) (by decide +kernel)

theorem edge_Vale7x13k1 : Coverage 13 7 104000 48464 48464 48464 7 7 649623 1622 3559017886473354518531 2432560 2927560 0 7 :=
  pass_Vale7x13k1_0
private def ns_Vale7x13k2 : List Node := [⟨2251,10857337⟩,⟨3486,11443923⟩,⟨4721,12150150⟩,⟨6368,13196041⟩,⟨6424,13233440⟩,⟨6890,13256262⟩,⟨7586,13396155⟩,⟨8282,13633992⟩,⟨9210,14065049⟩,⟨9906,14453719⟩,⟨10834,15038473⟩,⟨11762,15682640⟩,⟨13001,16613066⟩,⟨14625,17922582⟩,⟨16792,19780812⟩,⟨18958,21724620⟩,⟨21847,24406847⟩,⟨23877,26334452⟩,⟨26585,28945020⟩,⟨29292,31587897⟩,⟨32903,35150836⟩,⟨34031,36270669⟩,⟨36851,39162184⟩,⟨47005,49611398⟩,⟨60545,63550163⟩]
theorem card_Vale7x13k2 : Card 13 7 104000 51896 649623 1547 4360037629202791130316 := by
  have hp : pageMix 13 7 104000 51896 649623 1547 1326 10632264 ns_Vale7x13k2=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale7x13k2_0 : Coverage 13 7 104000 51896 51896 51896 7 7 649623 1547 4360037629202791130316 2927560 3566481 0 7 :=
  agree (xs:=[⟨103982,1566,3087289,5670750304505484933,0⟩,⟨105035,1547,3247019,5856205776848155191,0⟩,⟨106421,1547,3406749,6045084510730053203,0⟩,⟨107808,1547,3566480,6238044403948860263,0⟩]) (by decide +kernel)

theorem edge_Vale7x13k2 : Coverage 13 7 104000 51896 51896 51896 7 7 649623 1547 4360037629202791130316 2927560 3566481 0 7 :=
  pass_Vale7x13k2_0
end Pine71.Bevel
end UnitVale7x13

section UnitRill6x18p0
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Rill6x18p0k0 : List Node := [⟨122,766127⟩,⟨160,778355⟩,⟨198,794804⟩,⟨249,820548⟩,⟨338,871430⟩,⟨389,902940⟩,⟨457,947020⟩,⟨462,951720⟩,⟨490,951720⟩,⟨535,958905⟩,⟨579,972581⟩,⟨639,998335⟩,⟨683,1021298⟩,⟨743,1056939⟩,⟨803,1096546⟩,⟨883,1154116⟩,⟨987,1235060⟩,⟨1047,1284158⟩,⟨1127,1351756⟩,⟨1266,1473712⟩,⟨1346,1545913⟩,⟨1453,1644258⟩,⟨1583,1765923⟩,⟨1757,1931626⟩,⟨1931,2099785⟩,⟨2030,2196315⟩,⟨2164,2327770⟩,⟨2309,2470879⟩,⟨2418,2581700⟩,⟨3072,3254522⟩,⟨3944,4152048⟩]
theorem card_Rill6x18p0k0 : Card 18 6 8376 3944 37200 106 140538083729849565 := by
  have hp : pageMix 18 6 8376 3944 37200 106 94 762466 ns_Rill6x18p0k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Rill6x18p0k0_0 : Coverage 18 6 8376 3944 3944 3944 6 6 37200 106 140538083729849565 2708160 4279777 0 6 :=
  agree (xs:=[⟨8304,134,2806385,187830355494968,0⟩,⟨8312,130,2904611,191863002590496,0⟩,⟨8385,130,3002837,196013241847218,0⟩,⟨8386,126,3101063,200008314928375,0⟩,⟨8474,127,3199289,204152744267183,0⟩,⟨8470,123,3297515,208190879231946,0⟩,⟨8538,123,3395741,212308335192978,0⟩,⟨8547,120,3493967,216349174276937,0⟩,⟨8617,117,3690419,224478194775979,0⟩,⟨8681,114,3886871,232647300077711,0⟩,⟨8761,112,4083323,240827554288749,0⟩,⟨8813,109,4279776,248988573755275,0⟩]) (by decide +kernel)

theorem edge_Rill6x18p0k0 : Coverage 18 6 8376 3944 3944 3944 6 6 37200 106 140538083729849565 2708160 4279777 0 6 :=
  pass_Rill6x18p0k0_0
end Pine71.Bevel
end UnitRill6x18p0
end PackP16Vale6x11
