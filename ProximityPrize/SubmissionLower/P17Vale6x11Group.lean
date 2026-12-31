import ProximityPrize.SubmissionLower.P16AffineQuick
import ProximityPrize.SubmissionLower.P16BevelQuartic
import ProximityPrize.SubmissionLower.P16CliffWindow
import ProximityPrize.SubmissionLower.P16LinearGraph
import ProximityPrize.SubmissionLower.P16BevelTangent
import ProximityPrize.SubmissionLower.P16BevelRank
import ProximityPrize.SubmissionLower.P17Slateord9_17Group
import ProximityPrize.SubmissionLower.P16AffineQuadratic
import ProximityPrize.SubmissionLower.P17LabelContactGroup

section PartP16Vale6x11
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
    569560000000000*firstCost 16 4 + discard 17 6 ≤ (income 17 6 : ℚ) := by
  have h : 569560000000000*180*(6*16*4^2)+fee 17 6 17 6 ≤
      720*income 17 6+569560000000000*180*(3*4^3) := by decide +kernel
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
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((wage σ b u₁:ℚ)^2) (117820/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_,_,_,_,hv,hs',_⟩ := bounds hp
  have had : 0<height σ u₁ ∧ height σ u₁<lengthX σ b u₁ := by
    simpa [height,lengthX,hσ] using And.intro hv hs'
  obtain ⟨B,hB⟩ := tile had.1 had.2
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1)
      (((wage σ b u₁:ℚ)^2)/(6:ℚ)^2) (117820/(6:ℚ)) := by
    simp only [lengthX,height,hσ,Bool.false_eq_true,ite_false] at hB
    simpa only [wage,hσ,Bool.false_eq_true,ite_false] using tile_rates hh g hp hB ht hr (mass_tick hx (clear_price h g hn hx).1) he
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
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((wage σ b u₁:ℚ)^2) (117820/6) := by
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
    (hd : d≤1069) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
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
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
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
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆



end Pine71.Swell.Affine
end
end
end UnitDuoSelect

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
  ∀ h L g, h≤1069 → (131071+h)*b≤L → i≤L → L<j → g≤u →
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
  have hd : d≤132140 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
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
  ∀ h L g, h≤1069 → (131071+h)*b≤L → i≤L → L<j → g≤u →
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
  have hd : d≤132140 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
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
  ∀ h L g, h≤1069 → (131071+h)*b≤L → i≤L → L<j → g≤u →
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
  have hd : d≤132140 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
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
      Affine.budget σ H.totalDegree (Raw.index H)+1<B.card ∧
      (∀ z ∈ B,eval (jets z) (pd 3 (pd 3 (toE H)))≠0) := by
  let A := hits fam jets H
  have hlo : Affine.extraIncome H.totalDegree (Raw.index H)<A.card := hplus
  obtain ⟨table⟩ := g.table
  let F := pd 3 (pd 3 H)
  have hn : F≠0 := second7_ne htop
  have hw : Raw.index F ≤ 1 := index_lo 3 (index_lo 3 hu')
  let bad := fun z : K => eval (jets z) (toE F)=0
  let B := A.filter bad
  have hbad : B.card ≤ 169999999999999 := by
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
    have Hpay : Below H.totalDegree (Raw.index H) 15 1 169999999999999 := by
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
    refine ⟨σ,A,δ',?_,hA,Nat.lt_of_succ_lt hcard,.inr ⟨hpath,.inl hu₆,hsecond⟩⟩
    rw [Stage,if_neg hm,if_pos hu₆]
    exact ⟨fast,cut,rfl⟩
  rw [hu₇] at hf
  have pick : ∃ (fast : Bool) (δ' : Derivation ℤ Φ Φ), Path (bend7 1 fast) φ δ' table.d (toE H) sz := by
    rcases hw hu₇ with hw|⟨htp,h₁,h₂⟩
    · exact choice7 1 hw hf table hφ hff he hn hl hb
    exact choiceLone 1 h₁ (hp.trans htp) h₂ hf table hφ hff he hn hl hb
  obtain ⟨fast,δ',hpath⟩ := pick
  obtain ⟨A,hA,hcard,hsecond⟩ := sample15 (σ:=bend7 1 fast) g hh hu.1 hu.2 ht hl hb rfl hplus
  refine ⟨bend7 1 fast,A,δ',?_,hA,Nat.lt_of_succ_lt hcard,.inr ⟨hpath,.inr hu₇,hsecond⟩⟩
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
  ∀ h L g, h≤1069 → (131071+h)*b≤L → i≤L → L<j → g≤u →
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
  have hd : d≤132140 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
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
  ∀ h L g, h≤1069 → (131071+h)*b≤L → i≤L → L<j → g≤u →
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
  have hd : d≤132140 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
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

end PackP16RillLane
end PartP16Vale6x11

section PartP16LeadFactors
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option linter.all false
noncomputable section

namespace Pine71.Ladder
open Finset Polynomial Module Pool
open scoped Classical Pointwise
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {f g h : Polynomial Φ} {k l : ℕ}

def bracket (h g : Polynomial Φ) := derivative h*g-h*derivative g

theorem stationary [CharP Φ 2130706433] (hh : h ≠ 0) (hl : h.natDegree<2130706433)
    (he : bracket h g=0) : h ∣ g := by
  by_cases hg : g=0
  · rw [hg];exact dvd_zero _
  obtain ⟨G,A,B,hn,ha,hb,hc,h₁,h₂⟩ := Pine71.coprime_pair hh hg
  have hw : derivative A * B = A*derivative B := by
    unfold bracket at he
    rw [h₁,h₂,derivative_mul,derivative_mul] at he
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination he
  have hd : A ∣ derivative A := hc.dvd_of_dvd_mul_right (hw.symm ▸ dvd_mul_right A (derivative B))
  have hz : A.natDegree = 0 := by
    by_contra hp
    have hu := (natDegree_le_of_dvd (show A ∣ h by rw [h₁];exact dvd_mul_left _ _) hh).trans_lt hl
    have hy : (A.natDegree:Φ)≠0 :=
      (CharP.cast_eq_zero_iff Φ 2130706433 _).not.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) hu)
    have hne : derivative A≠0 := by
      intro hx
      have hy' := coeff_derivative A (A.natDegree-1)
      rw [hx,coeff_zero,←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤A.natDegree)] at hy'
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr ha) hy hy'.symm
    exact (natDegree_derivative_lt hp).not_ge (natDegree_le_of_dvd hd hne)
  have hunit : IsUnit A := by
    rw [eq_C_of_natDegree_eq_zero hz] at ha ⊢
    exact (isUnit_iff_ne_zero.mpr (show A.coeff 0 ≠ 0 by intro h;rw [h,map_zero] at ha;exact ha rfl)).map C
  rw [h₁,h₂]
  exact mul_dvd_mul_left _ hunit.dvd

def missed (test : Polynomial Φ → Prop) (k : ℕ) (h : Polynomial Φ) :=
  (parts h).filter (fun f => test f ∧ f^(k+1) ∣ h)

theorem member {test : Polynomial Φ → Prop} (hh : h≠0) :
    f∈missed test k h ↔ Irreducible f ∧ f.Monic ∧ test f ∧ f^(k+1) ∣ h := by
  rw [missed,mem_filter,parts,Multiset.mem_toFinset,Polynomial.mem_normalizedFactors_iff hh]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,
    (dvd_pow_self _ (Nat.succ_ne_zero k)).trans h.2.2.2⟩,h.2.2⟩⟩

theorem square_bracket (hk : 0<k) (hf : f^(k+1) ∣ h) : f ∣ bracket h g := by
  have h₂ : f^2 ∣ h := (pow_dvd_pow _ (by omega)).trans hf
  obtain ⟨z,rfl⟩ := h₂
  rw [bracket,pow_two,derivative_mul,derivative_mul]
  have h₀ : f ∣ f*f := dvd_mul_right _ _
  have h₁ : f ∣ f*f*z := dvd_mul_of_dvd_left h₀ _
  exact dvd_sub (dvd_mul_of_dvd_left
    (dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)) _)
      (dvd_mul_of_dvd_left h₀ _)) _) (dvd_mul_of_dvd_left h₁ _)

theorem parallel (c : E) (h g : Polynomial Φ) : bracket (h+c • g) g = bracket h g := by
  rw [bracket,bracket,Polynomial.derivative_add,Polynomial.derivative_smul,
     add_mul,add_mul,smul_mul_assoc,smul_mul_assoc]
  rw [mul_comm (derivative g)]
  abel

theorem shared_pencil {c d : E} (hc : f ∣ h+c • g) (hd : f ∣ h+d • g)
    (he : c ≠ d) : f ∣ g := by
  have ht := dvd_sub hc hd
  rw [add_sub_add_left_eq_sub,←sub_smul] at ht
  have hx : f ∣ (c-d)⁻¹ • ((c-d) • g) := by
    obtain ⟨a,ha⟩ := ht
    exact ⟨(c-d)⁻¹ • a,by rw [ha,mul_smul_comm]⟩
  rwa [inv_smul_smul₀ (sub_ne_zero.mpr he)] at hx

theorem common [Infinite E] [CharP Φ 2130706433] (U : Submodule E (Polynomial Φ))
    (test : Polynomial Φ → Prop) (hk : 0<k) (hn : U≠⊥)
    (hl : ∀ h∈U,h.natDegree<2130706433)
    (hb : ∀ h∈U,h≠0 → (missed test k h).Nonempty) :
    ∃ f,Irreducible f ∧ f.Monic ∧ test f ∧ ∀ g∈U,f^(k+1) ∣ g := by
  have hex : ∃ n,∃ h ∈ U,h≠0 ∧ (missed test k h).card=n := by
    obtain ⟨h,hh,he⟩ := (Submodule.ne_bot_iff U).mp hn
    exact ⟨_,h,hh,he,rfl⟩
  obtain ⟨h,hh,he,hc⟩ := Nat.find_spec hex
  obtain ⟨f,hf⟩ := hb h hh he
  obtain ⟨hi,hm,ht,hp⟩ := (member he).mp hf
  refine ⟨f,hi,hm,ht,fun g hg => ?_⟩
  by_cases hw : bracket h g=0
  · exact hp.trans (stationary he (hl _ hh) hw)
  let pick (z : Polynomial Φ) (c : E) := z^(k+1) ∣ h+c • g
  have ex (z : Polynomial Φ) : ∃ c : E,(∃ d : E,pick z d) → pick z c := by
    by_cases h : ∃ d : E,pick z d
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun r => (h r).elim⟩
  choose p hPick using ex
  obtain ⟨c,hc'⟩ := Infinite.exists_notMem_finset ((parts (bracket h g)).image p)
  have ha : h+c • g ≠ 0 := by
    intro hd
    apply hw
    rw [← parallel c h g,hd]
    simp [bracket]
  have hst (z) (hz : z ∈ missed test k (h+c • g)) : z^(k+1) ∣ g := by
    obtain ⟨hi,hm,_,hp⟩ := (member ha).mp hz
    have hd : z ∣ bracket h g := by rw [← parallel c h g];exact square_bracket hk hp
    have hmem : z ∈ parts (bracket h g) :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hw).mpr ⟨hi,hm,hd⟩)
    exact shared_pencil hp (hPick z ⟨c,hp⟩) (fun he => hc' (mem_image.mpr ⟨z,hmem,he.symm⟩))
  have hsub : missed test k (h+c • g) ⊆ missed test k h := by
    intro z hz
    obtain ⟨hi,hm,ht,hp⟩ := (member ha).mp hz
    obtain ⟨b,hb⟩ := hst z hz
    have hd : z^(k+1) ∣ c • g := ⟨c • b,by rw [hb,mul_smul_comm]⟩
    exact (member he).mpr ⟨hi,hm,ht,(dvd_add_left hd).mp hp⟩
  have hle : (missed test k h).card ≤ (missed test k (h+c • g)).card := by
    rw [hc]
    exact Nat.find_min' hex ⟨_,U.add_mem hh (U.smul_mem c hg),ha,rfl⟩
  exact hst f ((eq_of_subset_of_card_le hsub hle).symm ▸ hf)
end Pine71.Ladder
end
end PartP16LeadFactors

section PartP16LeadRank
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option linter.all false
noncomputable section

namespace Pine71.Ladder
open Finset Polynomial Module Pool Banner
open scoped Classical Pointwise
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {f g h : Polynomial Φ} {i j k l n t : ℕ}
  {U V : Submodule E (Polynomial Φ)} {W T : Submodule E Φ}

def cut (U : Submodule E (Polynomial Φ)) (n : ℕ) : Submodule E (Polynomial Φ) where
  carrier := {h | h∈U ∧ ∀ j,n≤j → h.coeff j=0}
  zero_mem' := ⟨U.zero_mem,fun j _ => coeff_zero _⟩
  add_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,g⟩
    exact ⟨U.add_mem ha hb,fun j hj => by rw [coeff_add,h _ hj,g _ hj,add_zero]⟩
  smul_mem' := by
    rintro c a ⟨ha,h⟩
    exact ⟨U.smul_mem c ha,fun j hj => by rw [Polynomial.coeff_smul,h _ hj,smul_zero]⟩

theorem cut_mem : h ∈ cut U n ↔ h∈U ∧ ∀ j,n≤j → h.coeff j=0 := Iff.rfl
theorem cut_zero (U : Submodule E (Polynomial Φ)) : cut U 0=⊥ := by
  apply eq_bot_iff.mpr
  intro h hh
  change h=0
  exact (Polynomial.ext fun i => ((cut_mem.mp hh).2 i (Nat.zero_le _)).trans (coeff_zero _).symm)
theorem cut_succ : h ∈ cut U (n+1) ↔ h∈U ∧ h.natDegree≤n := by
  rw [cut_mem]
  refine and_congr_right fun _ => ⟨fun p => ?_,fun p j hj => coeff_eq_zero_of_natDegree_lt (by omega)⟩
  by_contra ht
  have he := p h.natDegree (by omega)
  have hn : h≠0 := by intro h₀;rw [h₀,natDegree_zero] at ht;omega
  exact leadingCoeff_ne_zero.mpr hn he

theorem cut_le (h : i≤j) : cut U i ≤ cut U j := by
  intro x hx
  obtain ⟨ha,hb⟩ := cut_mem.mp hx
  exact cut_mem.mpr ⟨ha,fun l hl => hb _ (h.trans hl)⟩

def tip (U : Submodule E (Polynomial Φ)) (i : ℕ) :=
  (cut U (i+1)).map ((lcoeff Φ i).restrictScalars E)

theorem tip_mem {x : Φ} : x∈tip U i ↔ ∃ h∈U,h.natDegree≤ i ∧ h.coeff i=x := by
  rw [tip,Submodule.mem_map]
  exact ⟨fun ⟨h,hh,he⟩ => ⟨h,(cut_succ.mp hh).1,(cut_succ.mp hh).2,he⟩,
    fun ⟨h,hh,hd,he⟩ => ⟨h,cut_succ.mpr ⟨hh,hd⟩,he⟩⟩

theorem tip_dim (U : Submodule E (Polynomial Φ)) (i : ℕ) [Module.Finite E (cut U (i+1))] :
    finrank E (tip U i)+finrank E (cut U i)=finrank E (cut U (i+1)) := by
  let L := (lcoeff Φ i).restrictScalars E
  have he : cut U (i+1) ⊓ LinearMap.ker L = cut U i := by
    ext x
    rw [Submodule.mem_inf,LinearMap.mem_ker,cut_mem,cut_mem]
    change (_ ∧ x.coeff i = 0) ↔ _
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,fun j hj => by by_cases h : i=j;exact h ▸ c;exact b j (by omega)⟩,
      fun ⟨a,b⟩ => ⟨⟨a,fun j hj => b j (by omega)⟩,b _ le_rfl⟩⟩
  have hg := (L.domRestrict (cut U (i+1))).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,he] at hg
  exact hg

def multiples (f : Polynomial Φ) (W : Submodule E Φ) : Submodule E (Polynomial Φ) where
  carrier := {h | f ∣ h ∧ ∀ j,h.coeff j ∈ W}
  zero_mem' := ⟨dvd_zero _,fun j => by simp⟩
  add_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,g⟩
    exact ⟨dvd_add ha hb,fun j => by rw [coeff_add];exact W.add_mem (h _) (g _)⟩
  smul_mem' := by
    rintro c a ⟨⟨b,hb⟩,h⟩
    exact ⟨⟨c • b,by rw [hb,mul_smul_comm]⟩,fun j => by rw [Polynomial.coeff_smul];exact W.smul_mem c (h _)⟩

theorem mul_mem : h∈multiples f W ↔ f ∣ h ∧ ∀ j,h.coeff j∈W := Iff.rfl
theorem shade (f : Polynomial Φ) (W : Submodule E Φ) (t : ℕ) :
    cut (multiples f W) (t+1) ≤ Banner.palette t W := by
  intro h hh
  obtain ⟨hx,hd⟩ := cut_succ.mp hh
  exact mem_palette.mpr ⟨hd,(mul_mem.mp hx).2⟩

instance shade_finite (f : Polynomial Φ) (W : Submodule E Φ) [Module.Finite E W] (t : ℕ) :
    Module.Finite E (cut (multiples f W) (t+1)) :=
  Submodule.finiteDimensional_of_le (shade f W t)

theorem tip_growth (i j : ℕ) :
    tip (multiples f W) i ≤ tip (multiples f W) (i+j) := by
  intro x hx
  obtain ⟨h,hh,hd,he⟩ := tip_mem.mp hx
  obtain ⟨hv,hw⟩ := mul_mem.mp hh
  refine tip_mem.mpr ⟨Polynomial.X^j*h,mul_mem.mpr ⟨dvd_mul_of_dvd_right hv _,?_⟩,?_,by rw [coeff_X_pow_mul,he]⟩
  · intro s
    rw [coeff_X_pow_mul']
    split
    · exact hw _
    exact W.zero_mem
  · exact natDegree_mul_le.trans (by rw [natDegree_X_pow];omega)

theorem tip_limit [Module.Finite E W] (hs : T ≤ W)
    (ht : ∀ t,Disjoint (cut (multiples f W) (t+1)) (Banner.palette t T)) (i : ℕ) :
    finrank E (tip (multiples f W) i)+finrank E T ≤ finrank E W := by
  let M := multiples f W
  let d := finrank E (tip M i)
  have h₀ : Module.Finite E T := Submodule.finiteDimensional_of_le hs
  have h₁ (n : ℕ) : n*d ≤ finrank E (cut M (i+n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      haveI : Module.Finite E (tip (multiples f W) (i+n)) :=
        Submodule.finiteDimensional_of_le (show tip (multiples f W) (i+n) ≤ W by
          intro x hx
          obtain ⟨h,hh,_,rfl⟩ := tip_mem.mp hx
          exact (mul_mem.mp hh).2 _)
      have h := Submodule.finrank_mono (tip_growth (f:=f) (W:=W) i n)
      rw [Nat.succ_mul,add_comm,←Nat.add_assoc,←tip_dim]
      exact Nat.add_le_add h ih
  have h₂ (n : ℕ) : finrank E (cut M (n+1))+(n+1)*finrank E T ≤ (n+1)*finrank E W := by
    have hh := Submodule.finrank_sup_add_finrank_inf_eq (cut M (n+1)) (Banner.palette n T)
    rw [show cut M (n+1) ⊓ Banner.palette n T = ⊥ from disjoint_iff.mp (ht n),
      finrank_bot,add_zero,palette_dim] at hh
    have hr := Submodule.finrank_mono (sup_le (shade f W n) (palette_mono le_rfl hs))
    rw [palette_dim] at hr
    rw [←hh];exact hr
  change d + _ ≤ _
  by_contra! h
  let n := i*finrank E W
  have ha := h₁ (n+1)
  have hb := h₂ (i+n)
  have hc := Nat.mul_le_mul_left (n+1) h
  rw [show i+n+1=i+(n+1) by omega,Nat.add_mul,Nat.add_mul i] at hb
  rw [Nat.mul_succ,Nat.mul_add] at hc
  omega

end Pine71.Ladder
end
end PartP16LeadRank

section PartP16LeadDeduct
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option linter.all false
noncomputable section

namespace Pine71.Ladder
open Finset Polynomial Module Pool Banner Gauge
open scoped Classical Pointwise
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {f g h : Polynomial Φ} {i j k l n t : ℕ}
  {U V : Submodule E (Polynomial Φ)} {W T : Submodule E Φ}
  {δ : Derivation ℤ Φ Φ}

def active (E : Type) [Field E] [Algebra E Φ] (δ : Derivation ℤ Φ Φ) (f : Polynomial Φ) :=
  coeffDer δ f=0 ∧ ∃ i,¬IsAlgebraic E (f.coeff i)

theorem powers (hh : h ≠ 0) (hf : f∈parts h) (hd : f^(k+1) ∣ h) :
    k < copies h f := by
  by_contra! hle
  have hc : f^(copies h f)*f ∣ f^(copies h f)*rest h f := by
    rw [←pow_succ,Pool.join hf]
    exact (pow_dvd_pow _ (Nat.succ_le_succ hle)).trans hd
  have hi := (good hh hf).1
  have hs := (mul_dvd_mul_iff_left (pow_ne_zero _ hi.ne_zero)).mp hc
  exact hi.not_isUnit ((coprime_rest hh hf).isUnit_of_dvd hs)

theorem failure (hh : h≠0) (hb : ¬Guarded E δ h k) : (missed (active E δ) k h).Nonempty := by
  unfold Guarded at hb
  push Not at hb
  obtain ⟨f,hf,hd,hk,i,hi⟩ := hb
  refine ⟨f,mem_filter.mpr ⟨hf,⟨hd,i,hi⟩,?_⟩⟩
  have hdiv : f^(copies h f) ∣ h := ⟨_,(Pool.join hf).symm⟩
  exact (pow_dvd_pow _ hk).trans hdiv

theorem untouched (hf : Irreducible f) (hm : f.Monic) (ha : active E δ f)
    (hs : ∀ l,∀ h ∈ Banner.palette l T,h ≠ 0 → Guarded E δ h k) (t : ℕ) :
    Disjoint (cut (multiples (f^(k+1)) W) (t+1)) (Banner.palette t T) := by
  apply Submodule.disjoint_def.mpr
  intro h hh ht
  by_contra hn
  have hp := (mul_mem.mp (cut_succ.mp hh).1).1
  have he : f∈parts h := Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hn).mpr
    ⟨hf,hm,(dvd_pow_self _ (Nat.succ_ne_zero k)).trans hp⟩)
  obtain ⟨hd,i,hx⟩ := ha
  exact hx (hs _ h ht hn f he hd (powers hn he hp) i)

theorem tip_le (h : ∀ p∈U,∀ j,p.coeff j∈W) (i : ℕ) : tip U i ≤ W := by
  intro x hx
  obtain ⟨p,hp,_,rfl⟩ := tip_mem.mp hx
  exact h p hp i

theorem limit [Infinite E] [CharP Φ 2130706433] [Module.Finite E W]
    (hs : T ≤ W) (hw : ∀ p∈U,∀ j,p.coeff j∈W)
    (hi : i<2130706433) (hk : 0<k)
    (hT : ∀ l,∀ p ∈ Banner.palette l T,p ≠ 0 → Guarded E δ p k)
    (hb : ∀ p∈cut U (i+1),p ≠ 0 → ¬Guarded E δ p k) :
    finrank E (tip U i)+finrank E T ≤ finrank E W := by
  by_cases hn : cut U (i+1)=⊥
  · rw [tip,hn,Submodule.map_bot,finrank_bot,zero_add]
    exact Submodule.finrank_mono hs
  obtain ⟨f,hf,hm,ha,hg⟩ := common (cut U (i+1)) (active E δ) hk hn
    (fun p hp => (cut_succ.mp hp).2.trans_lt hi)
    (fun p hp he => failure he (hb p hp he))
  have sub : tip U i ≤ tip (multiples (f^(k+1)) W) i := by
    intro x hx
    obtain ⟨g,hu,hd,rfl⟩ := tip_mem.mp hx
    exact tip_mem.mpr ⟨g,mul_mem.mpr ⟨hg g (cut_succ.mpr ⟨hu,hd⟩),hw g hu⟩,hd,rfl⟩
  haveI : Module.Finite E (tip (multiples (f^(k+1)) W) i) :=
    Submodule.finiteDimensional_of_le (tip_le (W:=W) (fun _ h => (mul_mem.mp h).2) i)
  exact (Nat.add_le_add_right (Submodule.finrank_mono sub) _).trans
    (tip_limit hs (untouched hf hm ha hT) i)

variable {cap : ℕ → Submodule E Φ} {mass : ℕ → ℕ} {rd : ℕ → ℕ → ℕ}
  {r w : ℕ}

def deduction (T W : Submodule E Φ) (U : Submodule E (Polynomial Φ)) (i : ℕ) :=
  finrank E (tip U i)+finrank E T ≤ finrank E W

theorem pay_step (hzero : cap 0=⊥) (hc : Monotone cap) (hf : ∀ t,Module.Finite E (cap t))
    (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+mass t)
    (hu : ∀ p∈U,∀ j,p.coeff j∈cap (w+1))
    (hr : ∀ t≤w,rd i t ≤ r → deduction (cap (t+1)) (cap (w+1)) U i) :
    finrank E (tip U i) ≤ due w mass (rd i) r := by
  haveI := hf (w+1)
  have ht := Submodule.finrank_mono (tip_le hu i)
  have he (n : ℕ) (hn : n≤w+1) :
      finrank E (tip U i)+finrank E (cap n) ≤
        finrank E (cap (w+1)) + ∑ t ∈ range n,if r<rd i t then mass t else 0 := by
    induction n with
    | zero =>
      rw [sum_range_zero,add_zero,hzero,finrank_bot,add_zero]
      exact ht
    | succ n ih =>
      rw [sum_range_succ,hm n (by omega)]
      specialize ih (by omega)
      split
      · omega
      have hh := hr n (by omega) (by omega)
      unfold deduction at hh
      rw [hm n (by omega)] at hh
      omega
  have h := he _ le_rfl
  unfold due
  omega

end Pine71.Ladder
end
end PartP16LeadDeduct

section PartP16LeadSieve
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option linter.all false
noncomputable section

namespace Pine71.Ladder
open Finset Polynomial Module Banner
open scoped Classical Pointwise
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {i j k l n t : ℕ} {U V : Submodule E (Polynomial Φ)}
  {W T : Submodule E Φ}

theorem finiteTip [Module.Finite E W] (hu : U ≤ Banner.palette l W) (i : ℕ) :
    Module.Finite E (tip U i) :=
  Submodule.finiteDimensional_of_le (tip_le (W:=W) (fun _ h => (mem_palette.mp (hu h)).2) i)

theorem split_rank [Module.Finite E W] (hu : U ≤ Banner.palette l W) :
    finrank E U = ∑ i ∈ range (l+1),finrank E (tip U i) := by
  haveI : Module.Finite E U := Submodule.finiteDimensional_of_le hu
  have hh (n : ℕ) : finrank E (cut U n)=∑ i∈range n,finrank E (tip U i) := by
    induction n with
    | zero => rw [cut_zero,finrank_bot,sum_range_zero]
    | succ n ih =>
      haveI : Module.Finite E (cut U (n+1)) :=
        Submodule.finiteDimensional_of_le (show cut U (n+1) ≤ U from fun _ h => (cut_succ.mp h).1)
      rw [sum_range_succ,←ih,add_comm (finrank E (cut U n)),tip_dim]
  have he : cut U (l+1)=U := by
    ext x;rw [cut_succ]
    exact ⟨And.left,fun h => ⟨h,(mem_palette.mp (hu h)).1⟩⟩
  rw [←hh,he]

theorem deduct_sub [Module.Finite E W] (hv : V ≤ Banner.palette l W) (h : U ≤ V)
    (hd : deduction T W V i) : deduction T W U i := by
  haveI := finiteTip hv i
  have htip : tip U i ≤ tip V i := by
    intro x hx
    obtain ⟨p,hp,ha,hb⟩ := tip_mem.mp hx
    exact tip_mem.mpr ⟨p,h hp,ha,hb⟩
  exact (Nat.add_le_add_right (Submodule.finrank_mono htip) _).trans hd

def total (l w : ℕ) (mass : ℕ → ℕ) (rd : ℕ → ℕ → ℕ) (r : ℕ) :=
  ∑ i∈range (l+1),due w mass (rd i) r

theorem total_le (l w m : ℕ) (mass : ℕ → ℕ) (rd : ℕ → ℕ → ℕ) :
    ∑ r∈range m,total l w mass rd r ≤ ∑ i∈range (l+1),∑ t∈range (w+1),mass t*rd i t := by
  unfold total
  rw [sum_comm]
  exact sum_le_sum fun i _ => due_total ..

theorem last (l w : ℕ) (mass : ℕ → ℕ) (rd : ℕ → ℕ → ℕ) :
    ∃ B,total l w mass rd B = 0 := by
  refine ⟨∑ i∈range (l+1),∑ t∈range (w+1),rd i t,?_⟩
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  apply if_neg
  exact (le_trans (single_le_sum (f:=rd i) (fun t _ => Nat.zero_le _) hj)
    (single_le_sum (f:=fun i => ∑ t∈range (w+1),rd i t) (fun _ _ => Nat.zero_le _) hi)).not_gt

end Pine71.Ladder

namespace Pine71.Bevel
open Pine71.Contact Finset Module Banner Ladder
open Layers Raw Census
open scoped Classical Pointwise
variable {k : Type} [Field k] {a b c d e i l n p q r s t u w z q₀ L₀ L₁ t₀ r₀ : ℕ}
  {H : Form k}
local notation "LC" => Polynomial.C (R:=Form k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
variable {Φ : Type} [Field Φ] [Algebra E Φ] {ρ : Labels k → Polynomial Φ}
  {V : Submodule k (Labels k)}
variable {cap : ℕ → Submodule E Φ} {fees : ℕ → ℕ} {rd : ℕ → ℕ → ℕ}

theorem sieveLead [Module.Finite k V] (hz : faithful H E ρ) (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ L₀ d n))
    (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+fees t)
    (hV : ∀ P ∈ V,ρ P ∈ Banner.palette l (cap (w+1)))
    (hg : ∑ i∈range (l+1),∑ t∈range (w+1),fees t*rd i t ≤ (l+1)*c)
    (hp : (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
      (z-t₀) (q₀-r₀) (L₀-L₁) d (n-Raw.altitude d H) < finrank k V) :
    ∃ i≤l,∃ t≤w,¬deduction (cap (t+1)) (cap (w+1))
      (fleet E ρ (Banner.layer V H l a w d n (rd i t))) i := by
  by_contra hx
  let U (r : ℕ) := fleet E ρ (Banner.layer V H l a w d n r)
  have he (r : ℕ) : U r ≤ Banner.palette l (cap (w+1)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨P,hP,rfl⟩
    exact hV P hP.1
  haveI := hf (w+1)
  have hu (r : ℕ) : Module.Finite E (U r) := Submodule.finiteDimensional_of_le (he r)
  have hr (r : ℕ) : finrank E (U r) ≤ Ladder.total l w fees rd r := by
    rw [split_rank (he r)]
    refine sum_le_sum fun i hi => ?_
    apply pay_step h₀ hc hf hm (U:=U r) (fun _ h => (mem_palette.mp (he r h)).2)
    intro t ht hs
    refine deduct_sub (he (rd i t)) (slower hs) ?_
    exact of_not_not fun h => hx ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),t,ht,h⟩
  obtain ⟨B,hB⟩ := Ladder.last l w fees rd
  have hs : ∀ P ∈ Banner.layer V H l a w d n B,LC H ∣ P := by
    have hu' := hr B
    rw [hB,nonpos_iff_eq_zero] at hu'
    have hz' : U B = ⊥ := Submodule.finrank_eq_zero.mp hu'
    intro P hP
    have h : ρ P ∈ U B := enters hP
    rw [hz'] at h
    exact zero_factor hz h
  have hv' : V ≤ physically k l a w d n := hv.trans (palette_mono le_rfl stock_full)
  have hb := layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
    (bill:=Ladder.total l w fees rd) (m:=B) hz (by
      intro r _ t p hp hi
      have hx : Submodule.span E (Set.range fun i => ρ (p i)) ≤ U r := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact enters (hp i)
      have ht := Submodule.finrank_mono hx
      rw [finrank_span_eq_card hi,Fintype.card_fin] at ht
      exact ht.trans (hr r))
  rw [layer_start hv'] at hb
  exact hp.not_ge (hb.trans (Nat.add_le_add ((Ladder.total_le ..).trans hg)
    (layer_stopC htop hp₀ hsl hv hs)))
end Pine71.Bevel
end

section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {rd : ℕ → ℕ → ℕ}
variable [Fintype ι] [CharP k 2130706433]
open Ladder


theorem interpolateLead (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H ≤ t₀) (hz₀ : w-Raw.index H≤z-t₀) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ i∈range (l+1),∑ t ∈ range (w+1),
      increment a w H.totalDegree (Raw.index H) (width (toE H)) t*rd i t ≤ (l+1)*c) :
    ∃ i≤l,∃ t≤w,¬deduction (tailView φ a w (t+1)) (tailView φ a w (w+1))
      (towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (rd i t)) i := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
  have h₁ := archive_surplusC hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := view_increment hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨i,hi,t,hw,hy⟩ := sieveLead (project_faithful hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs store_le
    (view_start φ a w) (view_mono φ a w)
    (fun _ => view_finite) (fun t _ => (hr t).1)
    (fun P hP => project_cap φ (shelf_full (palette_mono le_rfl stock_le (store_le hP)))) ht h₁
  refine ⟨i,hi,t,hw,fun hn => hy (deduct_sub (l:=l) ?_ ?_ hn)⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨P,hP,rfl⟩
    exact project_cap φ (physically_le (archive_le hP.1))
  apply Submodule.span_mono
  apply Set.image_mono
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Pine71.Bevel
end
end PartP16LeadSieve

section PartP16LabelSight
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable {ξ : K→+*E} {J : K→Coord→E}
  {T T₁ T₂ : Finset K} {U : Submodule E (Scroll E)} {p₀ : Scroll E}
  {L L₁ L₂ : JetRing E}
variable {Φ : Type} [Field Φ] [Algebra E Φ] {φ : JetRing E →ₐ[E] Φ}
open Ladder

def sight (φ : JetRing E →ₐ[E] Φ) := (Polynomial.mapAlgHom φ).toLinearMap

theorem sight_coeff (p : Scroll E) (i : ℕ) :
    (sight φ p).coeff i = φ (p.coeff i) := Polynomial.coeff_map (p:=p) φ.toRingHom i

theorem sight_ker (hp : principal φ L) :
    sight φ p₀=0 ↔ Polynomial.C L ∣ p₀ := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    rw [←hp,←sight_coeff,h,Polynomial.coeff_zero]
  intro hv
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_zero,sight_coeff,hp]
  exact hv i

theorem sight_split [Module.Finite E U] (hp : principal φ L) (hL : L≠0) :
    finrank E U = finrank E (U.map (sight φ)) + finrank E (peel L U) := by
  let f := LinearMap.mulLeft E (Polynomial.C L)
  have he : U ⊓ LinearMap.ker (sight φ) = (peel L U).map f := by
    ext p
    rw [Submodule.mem_inf,LinearMap.mem_ker,sight_ker hp]
    constructor
    · rintro ⟨hu,p,rfl⟩
      exact ⟨p,hu,rfl⟩
    rintro ⟨q,hq,rfl⟩
    exact ⟨hq,dvd_mul_right ..⟩
  have hn : Function.Injective f := fun _ _ h => mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hL) h
  have ht := filtered_rank (sight φ) U
  rw [he,inj_map_dim _ hn] at ht
  exact ht.symm

theorem sight_roof (φ : JetRing E →ₐ[E] Φ) (hu : U ≤ Banner.palette l (flat.frame E a w)) :
    U.map (sight φ) ≤ Banner.roof φ l a w (w+1) := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨hl,hh⟩ := mem_palette.mp (hu hp)
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hl,fun i => ?_⟩
  rw [sight_coeff]
  refine ⟨p.coeff i,?_,rfl⟩
  by_cases hn : p.coeff i = 0
  · rw [hn]; exact Submodule.zero_mem _
  obtain ⟨hd,hx⟩ := flat_mem.mp (hh i)
  exact (tail_iff hn).mpr ⟨hd,hx,Nat.lt_succ_of_le ((width_bound _).trans hx)⟩

theorem sight_order (φ : JetRing E →ₐ[E] Φ) (h : course ξ J T a w l r U)
    {p : Polynomial Φ} (hp : p∈U.map (sight φ)) (hz : z∈T) (hij : 1069*i+47234*j≤r) :
    p∈Sprig.touch φ (J z) (algebraMap E Φ (ξ z)) i (j+1) := by
  obtain ⟨p,hp,rfl⟩ := hp
  rw [Sprig.touch_iff]
  refine ⟨_,h.2 _ hp z hz i j hij,?_⟩
  change φ ((Polynomial.taylor (C (ξ z)) p).coeff i) =
    (Polynomial.taylor (algebraMap E Φ (ξ z)) (p.map φ.toRingHom)).coeff i
  have he : φ.toRingHom (C (ξ z)) = algebraMap E Φ (ξ z) := φ.commutes _
  rw [←he,←Polynomial.map_taylor,Polynomial.coeff_map]
  rfl

theorem toll (hp : principal φ L) (hL : L≠0) (hb : L.totalDegree≤a) (hu : idx L≤w)
    (rd : ℕ→ℕ→ℕ)
    (hc : ∑ i∈range (l+1),∑ t∈range (w+1),
        increment a w L.totalDegree (idx L) (width L) t*rd i t ≤ c)
    (hh : ∀{r U},course ξ J T a w l r U → ∀i≤l,∀t≤w,rd i t≤r →
      deduction (tailView φ a w (t+1)) (tailView φ a w (w+1)) (U.map (sight φ)) i) :
    Toll ξ J T L a w l c := by
  intro n V hv
  refine le_trans ?_ (Nat.add_le_add_right ((Ladder.total_le l w n _ rd).trans hc) _)
  rw [←sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  have h := hv r (mem_range.mp hr)
  haveI : Module.Finite E (V r) := Submodule.finiteDimensional_of_le h.1
  have he := sight_roof φ h.1
  rw [sight_split hp hL,split_rank he]
  apply Nat.add_le_add_right
  refine sum_le_sum fun i hi => ?_
  exact pay_step (view_start ..) (view_mono ..) (fun _ => view_finite)
    (fun t _ => (view_increment hp hL hb hu t).1)
    (fun _ hP => (mem_palette.mp (he hP)).2)
    (hh h i (Nat.le_of_lt_succ (mem_range.mp hi)))

end Pine71.Port
end
end PartP16LabelSight

section PartP16LabelSlant
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable {ξ : K→+*E} {J : K→Coord→E}
  {T T₁ T₂ : Finset K} {U : Submodule E (Scroll E)} {p₀ : Scroll E}
  {L L₁ L₂ : JetRing E}
variable {Φ : Type} [Field Φ] [Algebra E Φ] {φ : JetRing E →ₐ[E] Φ}
open Ladder

open Gauge Deck
variable [CharP E 2130706433] [Infinite E]
local notation "ζ" => (RingHom.comp (lifted E) ρ)

theorem direct (hh : Full fam J L b u T) (g : Concrete k fam J)
    (hφ : Banner.principal φ L) (hV : course ξ J T a w l r U)
    (hjt : 1069*i+47234*j≤r) (hq : slice b u a w < ((j:ℚ)+1)*T.card)
    (t : ℕ) (ht : t≤w) :
    deduction (tailView φ a w (t+1)) (tailView φ a w (w+1)) (U.map (sight φ)) i := by
  have he : tip (U.map (sight φ)) i = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    obtain ⟨p,hp,hd,rfl⟩ := tip_mem.mp hx
    by_cases hn : p=0
    · rw [hn,Polynomial.coeff_zero];exact zero_mem _
    obtain ⟨F,hF,hx⟩ := (mem_palette.mp (sight_roof φ hV.1 hp)).2 p.natDegree
    change φ F=p.coeff p.natDegree at hx
    have hne : φ F≠0 := by rw [hx];exact Polynomial.leadingCoeff_ne_zero.mpr hn
    obtain ⟨B,l₀,hg⟩ := origin_gauge hh.low hh.small
    have hm := hh.model hg.toRoom
    have hf : F∈B.frame E a w := by
      rw [cap_eq hg.toRoom.toStandard,flat_mem]
      have h₀ : F≠0 := fun h => hne (by rw [h,map_zero])
      have h₁ := (tail_iff h₀).mp hF
      exact ⟨h₁.1,h₁.2.1⟩
    have ho (z) (hz : z∈T) : F ∈ Ideal.span {L} ⊔ thick (J z) (j+1) := by
      rw [←ker_span hφ]
      apply Sprig.germ_iff.mp
      rw [hx,←show (Polynomial.taylor (algebraMap E Φ (ξ z)) p).coeff p.natDegree =
         p.coeff p.natDegree from Polynomial.coeff_taylor_natDegree ..]
      exact Sprig.touch_iff.mp (sight_order φ hV hp hz (by omega))
    have h := (hh.unit g.toSetup hg).proper (fun hv => hne ((hφ F).mpr
      (Ideal.mem_span_singleton.mp hv))) hf (hm.cost a w) ho
    rw [←hg.convert] at hq
    simp only [mul_one,sum_const,smul_eq_mul,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
    exfalso
    linarith only [hq,h]
  unfold deduction
  rw [he,finrank_bot,zero_add]
  exact Submodule.finrank_mono (view_mono _ _ _ (Nat.succ_le_succ ht))

theorem ticket_eq {B : Box Coord} {l₀ : ℕ}
    (hg : Layers.Gauge B b u l₀ (originRate b u)) (a w : ℕ) :
    ticket B l₀ b u (117820^2) a w = slice b u a w := by
  rw [←hg.convert]
  unfold Deck.ticket Layers.charge
  ring

def risk (i k₀ b u a w : ℕ) (x : ℚ) :=
  Deck.shared i k₀ (1069/47234) x (slice b u a w) (slice b u (b-1) (u-2))

theorem incline {I : ℕ} (hh : Full fam J L b u T) (g : Concrete k fam J)
    (hφ : Banner.principal φ L) (hf : Fractions φ.toRingHom)
    (he : ∀ z∈T,eval (J z) (pderiv 3 L)≠0)
    (hV : course ζ J T a w l r U) (t : ℕ) (ht : t≤w)
    (hsmall : b*a<2130706433) (hi : i≤I) (hI : I<2130706433)
    {k₀ : ℕ} {y : ℚ} (hk : 0<k₀) (hx : Banner.width L*t < 6*1*(k₀+1))
    (hk' : (k₀:ℚ) < y) (hy : y ≤ I) (hr : 1069*y < r+1)
    (hp : risk I k₀ b u a w y < T.card) :
    deduction (tailView φ a w (t+1)) (tailView φ a w (w+1)) (U.map (sight φ)) i := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 L)≠0 := fun he => partial_out hh.derivative
    (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,l₀,hg⟩ := origin_gauge hh.low hh.small
  obtain ⟨v,hSet⟩ := has_setting (A₀:=117820^2) (l₀:=l₀) hφ hf
    (hh.model hg.toRoom) hg.speed.pos (hh.unit g.toSetup hg) he
  have hb : L.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hz : ∀z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hw : ∀p∈U.map (sight φ),∀j,p.coeff j∈tailView φ a w (w+1) :=
    fun p h => (mem_palette.mp (sight_roof φ hV.1 h)).2
  refine Ladder.limit (view_mono φ a w (Nat.succ_le_succ ht)) hw (hi.trans_lt hI) hk
    (fun l h hr h₀ => Plane.guarded hφ hf hsep hd hb hsmall (Plane.single φ δ) hx h₀ (r:=l) hr) ?_
  intro h hU h₀ hguard
  obtain ⟨hp',hl⟩ := cut_succ.mp hU
  have hroof : h∈Banner.roof φ I a w (w+1) := mem_palette.mpr ⟨hl.trans hi,hw h hp'⟩
  have hs : ∀z∈T,slanted φ (J z) (1069/47234) y (algebraMap E Φ (ζ z)) h := by
    intro z hZ s j hij
    apply sight_order φ hV hp' hZ
    have ht : (1069:ℚ)*s+47234*j<r+1 := by linarith only [hij,hr]
    exact Nat.le_of_lt_succ (by exact_mod_cast ht)
  have hlo := hh.low
  have hsum := hSet.combined hf hd (ζ).injective hz
    (fun z hz => g.jets.aligned z (hh.inside hz)) le_rfl (show u-3+1≤u-2 by omega)
    h₀ hroof hI (by norm_num : (0:ℚ)<1069/47234) hk' hy hguard hs
  rw [ticket_eq hg,ticket_eq hg] at hsum
  exact hp.not_ge hsum

def Admits (b u p a w q i t r : ℕ) :=
  (∃ j : ℕ,1069*i+47234*j≤r ∧ slice b u a w < ((j:ℚ)+1)*p) ∨
    (∃ (I k₀ : ℕ) (y : ℚ),i≤I ∧ I<2130706433 ∧ 0<k₀ ∧ q*t<6*(k₀+1) ∧ (k₀:ℚ) < y ∧ y ≤ I ∧
      1069*y < r+1 ∧ risk I k₀ b u a w y < p)

def Estimate (b u p a w l q c : ℕ) :=
  ∃ rd : ℕ→ℕ→ℕ, (∑ i∈range (l+1),∑ t∈range (w+1),
    increment a w b u q t * rd i t ≤ c) ∧
    ∀i≤l,∀t≤w, Admits b u p a w q i t (rd i t)

theorem estimate (hh : Full fam J L b u T) (g : Concrete k fam J)
    (he : ∀z∈T,eval (J z) (pderiv 3 L)≠0)
    (hl : l<2130706433) (ha : b*a<2130706433) (hb : b≤a) (hu : u≤w)
    (hp : p ≤ T.card) (hx : Estimate b u p a w l (Banner.width L) c) (ρ : K→+*k) :
    Toll ζ J T L a w l c := by
  obtain ⟨Φ,f₁,f₂,φ,hφ,hf⟩ := Swell.field hh.prime
  obtain ⟨rd,hc,ho⟩ := hx
  refine toll hφ hh.prime.ne_zero (hh.degree.le.trans hb) (hh.index.le.trans hu) rd ?_ ?_
  · rw [hh.degree,hh.index];exact hc
  intro r U hV i hi t ht hr
  rcases ho i hi t ht with ⟨j,hj,h⟩|⟨I,k₀,y,hi,hI,hk,hx,hk',hy,hr',hrisk⟩
  · exact direct hh g hφ hV (hj.trans hr)
      (h.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp) (by positivity))) t ht
  exact incline hh g hφ hf he hV t ht ha hi hI hk hx hk' hy
    (hr'.trans_le (add_le_add_left (Nat.cast_le.mpr hr) _))
    (hrisk.trans_le (Nat.cast_le.mpr hp))

end Pine71.Port
end
end PartP16LabelSlant

section PartP16LabelMoment
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Tests Swell
variable {α β γ A W I B : ℕ} {x₀ y₀ x₁ y₁ θ : ℚ}

def mass (a w : ℕ) := (Contact.entries a w w).card
def moment (a w : ℕ) := ∑ x ∈ Contact.entries a w w,Banner.tail x

theorem mass_eq (a w : ℕ) : mass a w=flat.count a w := by
  have he : Contact.entries a w w=(flat.region a w).toFinset := by
    ext x
    rw [entry,Set.mem_toFinset,Box.region,Set.mem_ofPred_eq,flat_standard.first,
      flat_standard.second,←Finsupp.degree_eq_weight_one]
    change x.degree ≤ a ∧ ord x ≤ w ∧ x 3 ≤ w ↔ x.degree ≤ a ∧ ord x ≤ w
    rw [ord_eq]
    omega
  rw [mass,he,Box.count,Set.toFinset_card]

theorem row_measure (a : ℕ) (hw : w+q≤W) (f : ℕ→ℕ) :
    (∑ t∈range (W+1),(Banner.row a w q t).card*f t) =
       ∑ x ∈ Contact.entries a w w,f (Banner.tail x+q) := by
  simp only [Banner.row,←smul_eq_mul,←sum_const,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have hi := (entry.mp hx).2.1
  have ht : Banner.tail x+q∈range (W+1) := by
    rw [ord_eq] at hi
    rw [mem_range,Banner.tail_eq];omega
  simp [ht]

theorem row_line (a : ℕ) (hw : w+q≤W) (α β : ℕ) :
    (∑ t∈range (W+1),(Banner.row a w q t).card*(β+α*t)) =
       (β+α*q)*mass a w+α*moment a w := by
  rw [row_measure a hw]
  unfold mass moment
  rw [mul_sum,mul_comm (β+_),←smul_eq_mul,←sum_const,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem inc_line (hf : ∀ t,(Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card)
    (hu : u≤w) (hq : q≤u) (α β : ℕ) :
    (∑ t∈range (w+1),increment a w b u q t*(β+α*t)) +
      ((β+α*q)*mass (a-b) (w-u)+α*moment (a-b) (w-u)) = β*mass a w+α*moment a w := by
  have h := sum_congr (s₁:=range (w+1)) rfl (fun t _ => congrArg (·*(β+α*t))
    (show increment a w b u q t + (Banner.row (a-b) (w-u) q t).card =
      (Banner.row a w 0 t).card from Nat.sub_add_cancel (hf t)))
  simp only [add_mul,sum_add_distrib] at h
  rw [row_line (a-b) (show w-u+q≤w by omega),row_line a (show w+0≤w by omega),
     mul_zero,add_zero] at h
  exact h

end Pine71.Port
end
end PartP16LabelMoment

section PartP16LabelGuard
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Tests Swell
variable {α β γ A W I B : ℕ} {x₀ y₀ x₁ y₁ θ : ℚ}

def Safe (c m n : ℕ) (x y : ℚ) :=
  1 ≤ x ∧ x < y ∧ Swell.Cut c m n (m*47234) x (1069*(y-x)) y y

def guard (c m n k y : ℕ) :=
  1 ≤ k ∧ k < y ∧ 1069*(m+n*k)*(y-k)+m*47234*k < c*k*y*(1069*(y-k))

theorem guard_sound (h : guard c m n b u) : Safe c m n b u := by
  obtain ⟨hb,hu,h⟩ := h
  have hb' : (1:ℚ)≤b := by exact_mod_cast hb
  have hu' : (b:ℚ)<u := by exact_mod_cast hu
  refine ⟨hb',hu',?_⟩
  have h₀ : (0:ℚ)<b := by linarith
  have h₁ : (0:ℚ)<u := h₀.trans hu'
  have h₂ := sub_pos.mpr hu'
  have ht : 1069*((m:ℚ)+n*b)*(u-b)+m*47234*b < (c:ℚ)*b*u*(1069*(u-b)) := by
    rw [←Nat.cast_sub hu.le]
    exact_mod_cast h
  unfold Swell.Cut
  push_cast
  field_simp
  linarith only [ht]

theorem Safe.mix (h : 0≤θ) (h' : θ≤1) (h₀ : Safe c m n x₀ y₀)
    (h₁ : Safe c m n x₁ y₁) :
    Safe c m n (blend θ x₀ x₁) (blend θ y₀ y₁) := by
  obtain ⟨h₀,h₀',hp⟩ := h₀
  obtain ⟨h₁,h₁',hq⟩ := h₁
  have ha : 0<x₀ := zero_lt_one.trans_le h₀
  have hb : 0<x₁ := zero_lt_one.trans_le h₁
  have hc := ha.trans h₀'
  have hd := hb.trans h₁'
  have he : blend θ (1069*(y₀-x₀)) (1069*(y₁-x₁)) =
      1069*(blend θ y₀ y₁-blend θ x₀ x₁) := by unfold Swell.blend;ring
  have hz : blend θ (y₀-x₀) (y₁-x₁)=blend θ y₀ y₁-blend θ x₀ x₁ := by unfold Swell.blend;ring
  refine ⟨(blend.self θ 1).symm.le.trans (blend.mono h h' h₀ h₁),?_,?_⟩
  · have hs := blend.pos h h' (sub_pos.mpr h₀') (sub_pos.mpr h₁')
    rwa [hz,sub_pos] at hs
  rw [←he]
  exact Swell.Cut.interpolate h h' ha hb (by linarith) (by linarith) hc hd hc hd hp hq

theorem fee_mono (ha : a≤A) (hw : w≤W) (b u : ℕ) :
    Tests.fee b u a w ≤ Tests.fee b u A W := by
  unfold Tests.fee Tests.mv
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  let s := originRate b u
  have hs : 33*vRate u ≤ s := le_max_left .. 
  have hx : 220*u*vRate u ≤ 120*b*vRate u+12*u*s := by
    nlinarith only [Nat.mul_le_mul_left u hs,Nat.zero_le (u*vRate u),Nat.zero_le (b*vRate u)]
  have he (y z : ℕ) : 20*vRate u*(6*u*y+6*z*b)+12*u*z*s-220*u*z*vRate u =
      120*vRate u*u*y + (120*b*vRate u+12*u*s-220*u*vRate u)*z := by
    rw [Nat.sub_mul,←Nat.add_sub_assoc (Nat.mul_le_mul_right _ hx)]
    congr 1 <;> ring
  change 20*vRate u*(6*u*a+6*w*b)+12*u*w*s-220*u*w*vRate u ≤
      20*vRate u*(6*u*A+6*W*b)+12*u*W*s-220*u*W*vRate u
  rw [he,he]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hw)

theorem Safe.round (h : Safe c m n x₀ y₀) {k : ℕ} (h₁ : (k:ℚ)≤x₀) (h₂ : x₀<k+1)
    (hm : 2*I*Tests.fee b u a w ≤ m) (hn : I*Tests.fee b u (b-1) (u-2) ≤ n)
    (hc : 720*I+c ≤ 720*p) :
    risk I k b u a w y₀ < p := by
  obtain ⟨hl,hu,hs⟩ := h
  have hx : 0<x₀ := zero_lt_one.trans_le hl
  have hy := hx.trans hu
  have hk := sub_pos.mpr (h₁.trans_lt hu)
  have he := sub_pos.mpr hu
  have h₃ : ((2*I*Tests.fee b u a w:ℕ):ℚ)≤m := Nat.cast_le.mpr hm
  have h₄ : ((I*Tests.fee b u (b-1) (u-2):ℕ):ℚ)≤n := Nat.cast_le.mpr hn
  have h₅ : 720*(I:ℚ)+c ≤ 720*p := by exact_mod_cast hc
  have h₆ : (0:ℚ)<k+1 := by positivity
  have h₇ := div_le_div₀ (Nat.cast_nonneg _) h₃ (by positivity : 0 < x₀*y₀)
    (mul_le_mul_of_nonneg_right h₂.le hy.le)
  have h₈ := div_le_div_of_nonneg_right h₄ hy.le
  have h₉ : 1069*(y₀-x₀)*y₀ ≤ 1069*(y₀-k)*y₀ :=
    mul_le_mul_of_nonneg_right (by linarith only [h₁]) hy.le
  have h₁₀ := div_le_div₀ (by positivity : 0 ≤ (m:ℚ)*47234) (mul_le_mul_of_nonneg_right h₃ (by norm_num : (0:ℚ)≤47234))
    (by positivity : 0<1069*(y₀-x₀)*y₀) h₉
  unfold Swell.Cut at hs
  rw [Nat.cast_mul,Nat.cast_ofNat] at hs
  have h₁₁ := (add_le_add (add_le_add h₇ h₈) h₁₀).trans_lt hs
  rw [Nat.cast_mul,Nat.cast_mul (2:ℕ),Nat.cast_ofNat,Tests.fee_eq,Nat.cast_mul I,Tests.fee_eq] at h₁₁
  have hid : 720 * risk I k b u a w y₀ = 720*(I:ℚ) +
      (2*I*(720*slice b u a w)/(((k:ℚ)+1)*y₀) + I*(720*slice b u (b-1) (u-2))/y₀ +
      2*I*(720*slice b u a w)*47234/(1069*(y₀-k)*y₀)) := by
    unfold risk Deck.shared
    field_simp
    ring
  linarith only [h₅,hid,h₁₁]

structure Line where
  x : ℕ
  y : ℕ
  z : ℕ
  r : ℕ

def Works (c m n W q I α β : ℕ) (f : Line) :=
  guard c m n f.x f.y ∧ guard c m n f.z f.r ∧
  q*W≤6*f.z ∧ f.y≤I ∧ f.r≤I ∧ 1069*f.y≤β ∧ 1069*f.r≤β+α*W

theorem bridge {L : Line} (h : Works c m n W q I α β L)
    (hW : 0<W) (ht : t≤W) (hi : i≤I) (hI : I<2130706433)
    (hm : 2*I*Tests.fee b u a w ≤ m) (hn : I*Tests.fee b u (b-1) (u-2) ≤ n)
    (hc : 720*I+c ≤ 720*p) :
    Admits b u p a w q i t (β+α*t) := by
  obtain ⟨hl,hr,hz,hy,hu,h₀,h₁⟩ := h
  let θ := (t:ℚ)/W
  have hw : (0:ℚ)<W := Nat.cast_pos.mpr hW
  have hθ : 0≤θ := by unfold θ;positivity
  have hθ' : θ≤1 := (div_le_one hw).mpr (Nat.cast_le.mpr ht)
  let x := blend θ L.x L.z
  let y := blend θ L.y L.r
  have hv : Safe c m n x y := (guard_sound hl).mix hθ hθ' (guard_sound hr)
  have he : θ*W=t := div_mul_cancel₀ _ hw.ne'
  have hx : (q:ℚ)*t≤6*x := by
    have H := blend.mono hθ hθ' (show (0:ℚ)≤6*L.x by positivity)
      (show (q:ℚ)*W≤6*L.z by exact_mod_cast hz)
    unfold x
    rw [←he]
    unfold Swell.blend at H ⊢
    linarith only [H]
  have h₃ : y≤I := (blend.mono hθ hθ' (Nat.cast_le.mpr hy) (Nat.cast_le.mpr hu)).trans_eq (blend.self ..)
  have h₄ : 1069*y≤(β:ℚ)+α*t := by
    have H := blend.mono hθ hθ' (show 1069*(L.y:ℚ)≤β by exact_mod_cast h₀)
      (show 1069*(L.r:ℚ)≤(β:ℚ)+α*W by exact_mod_cast h₁)
    unfold y
    rw [←he]
    unfold Swell.blend at H ⊢
    linarith only [H]
  have hf := Nat.floor_le (zero_le_one.trans hv.1)
  have hg := Nat.lt_floor_add_one x
  refine Or.inr ⟨I,⌊x⌋₊,y,hi,hI,Nat.floor_pos.mpr hv.1,?_,hf.trans_lt hv.2.1,h₃,?_,
    hv.round hf hg hm hn hc⟩
  · have hh : (q:ℚ)*t<6*(⌊x⌋₊+1:ℚ) := by linarith only [hg,hx]
    exact_mod_cast hh
  push_cast
  linarith only [h₄]

end Pine71.Port
end
end PartP16LabelGuard

section PartP16LabelTally
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Tests Swell
variable {α β γ A W I B : ℕ} {x₀ y₀ x₁ y₁ θ : ℚ}

def Admitted (b u p a w q α l B : ℕ) :=
  ∃ g : ℕ→ℕ,(∑ i∈range l,g i)≤B ∧ ∀ i<l,∀t≤w,Admits b u p a w q i t (g i+α*t)

theorem initial (b u p a w q α : ℕ) : Admitted b u p a w q α 0 0 :=
  ⟨fun _ => 0,by simp,by simp⟩

theorem Admitted.join (h : Admitted b u p a w q α l B)
    (h₁ : ∀i<l+j,∀t≤w, Admits b u p a w q i t (β+α*t)) :
    Admitted b u p a w q α (l+j) (B+j*β) := by
  obtain ⟨g,hg,hv⟩ := h
  refine ⟨fun i => if i<l then g i else β,?_,?_⟩
  · rw [sum_range_add]
    apply Nat.add_le_add
    · exact (sum_congr rfl fun i hi => if_pos (mem_range.mp hi)).le.trans hg
    simp
  intro i hi t ht
  dsimp only
  split
  · exact hv _ ‹_› t ht
  · exact h₁ i hi t ht

theorem Admitted.tally
    (h : Admitted b u p a w q α (l+1) B)
    (hf : ∀ t,(Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card)
    (hu : u≤w) (hq : q≤u)
    (hc : B*mass a w+(l+1)*α*moment a w ≤ c+
       ((B+(l+1)*α*q)*mass (a-b) (w-u)+(l+1)*α*moment (a-b) (w-u))) :
    Estimate b u p a w l q c := by
  obtain ⟨g,hg,hv⟩ := h
  refine ⟨fun i t => g i+α*t,?_,fun i hi => hv _ (by omega)⟩
  have he := sum_congr (s₁:=range (l+1)) rfl (fun i _ => inc_line hf hu hq α (g i))
  simp only [sum_add_distrib,←sum_mul,sum_const,card_range,smul_eq_mul] at he
  have hd : mass (a-b) (w-u) ≤ mass a w := by
    have H := inc_line hf hu hq 0 1
    simp only [zero_mul,add_zero,one_mul] at H
    omega
  have H := Nat.mul_le_mul_right (mass a w - mass (a-b) (w-u)) hg
  rw [Nat.mul_sub,Nat.mul_sub] at H
  have h₀ := Nat.mul_le_mul_left B hd
  have h₁ := Nat.mul_le_mul_left (∑ i∈range (l+1),g i) hd
  have h₂ : (∑ i∈range (l+1),g i)*mass a w+B*mass (a-b) (w-u) ≤
      B*mass a w+(∑ i∈range (l+1),g i)*mass (a-b) (w-u) := by omega
  linarith only [he,h₂,hc]

theorem Admitted.add_line (h : Admitted b u p a w q α l B)
    {L : Line} (hV : Works c m n W q (l+j) α β L)
    (hW : 0<W) (hw : w≤W) (ha : a≤A) (hI : l+j<2130706433)
    (hm : 2*(l+j)*Tests.fee b u A W ≤ m) (hn : (l+j)*Tests.fee b u (b-1) (u-2) ≤ n)
    (hc : 720*(l+j)+c ≤ 720*p) :
    Admitted b u p a w q α (l+j) (B+j*β) :=
  h.join fun _ hi _ ht => bridge hV hW (ht.trans hw) hi.le hI
    ((Nat.mul_le_mul_left _ (fee_mono ha hw _ _)).trans hm) hn hc

end Pine71.Port
end
end PartP16LabelTally

section PartP16LabelOwes
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable {ξ : K→+*E} {J : K→Coord→E}
  {T T₁ T₂ : Finset K} {U : Submodule E (Scroll E)} {p₀ : Scroll E}
  {L L₁ L₂ : JetRing E}
open Tests Swell
variable {α β γ A W I B : ℕ} {x₀ y₀ x₁ y₁ θ : ℚ}
variable {χ ψ : ℤ}

def Owes (ξ : K→+*E) (J : K→Coord→E) (T : Finset K)
    (L : JetRing E) (b u a w l α : ℕ) (χ : ℤ) :=
  L≠0 ∧ L.totalDegree=b ∧ idx L=u ∧ ∃ c,Toll ξ J T L a w l c ∧
    (c:ℤ)+α*moment (a-b) (w-u) ≤ χ+α*moment a w

def price (b u q B α a w : ℕ) : ℤ :=
  (B:ℤ)*mass a w-(B+α*(q:ℤ))*mass (a-b) (w-u)

theorem owes [CharP E 2130706433] [Infinite E]
    (hh : Full fam J L b u T) (g : Concrete k fam J)
    (he : ∀z∈T,eval (J z) (pderiv 3 L)≠0)
    (hl : l<2130706433) (ha : b*a<2130706433) (hb : b≤a) (hu : u≤w)
    (hp : p ≤ T.card) (hq : q≤Banner.width L)
    (hx : Admitted b u p a w (Banner.width L) α (l+1) B) (ρ : K→+*k) :
    Owes ((lifted E).comp ρ) J T L b u a w l ((l+1)*α) (price b u q B ((l+1)*α) a w) := by
  obtain ⟨Φ,f₁,f₂,φ,hφ,hf⟩ := Swell.field hh.prime
  have hw : Banner.width L≤u := (width_bound _).trans hh.index.le
  have hm := fun t => (view_increment hφ hh.prime.ne_zero (hh.degree.le.trans hb)
      (hh.index.le.trans hu) t).2
  rw [hh.degree,hh.index] at hm
  let c := ∑ t∈range (w+1),increment a w b u (Banner.width L) t*(B+(l+1)*α*t)
  have hc := inc_line hm hu hw ((l+1)*α) B
  refine ⟨hh.prime.ne_zero,hh.degree,hh.index,c,
    estimate hh g he hl ha hb hu hp (hx.tally hm hu hw hc.symm.le) ρ,?_⟩
  have h₀ := Nat.mul_le_mul_right (mass (a-b) (w-u)) (Nat.mul_le_mul_left ((l+1)*α) hq)
  change c + _ = _ at hc
  zify at hc h₀
  unfold price
  push_cast
  linarith only [hc,h₀]

theorem Owes.merge (h : Owes ξ J T₁ L₁ b u a w l α χ)
    (g : Owes ξ J T₂ L₂ e v (a-b) (w-u) l α ψ)
    (h₁ : T₁⊆T) (h₂ : T₂⊆T) (hv : ∀z∈T₂,eval (J z) L₁≠0) :
    Owes ξ J T (L₁*L₂) (b+e) (u+v) a w l α (χ+ψ) := by
  obtain ⟨hL,hb,hu,c,hc,hc'⟩ := h
  obtain ⟨hK,he,hv',d,hd,hd'⟩ := g
  have hB : idx (L₁*L₂)=u+v := by
    rw [←hu,←hv',idx,idx,idx,weight_mul _ hL hK]
  refine ⟨mul_ne_zero hL hK,by rw [totalDegree_mul_of_isDomain hL hK,hb,he],
    hB,c+d,hc.combine (by rwa [hb,hu]) hL h₁ h₂ hv,?_⟩
  rw [Nat.sub_sub,Nat.sub_sub] at hd'
  rw [Nat.cast_add]
  omega

end Pine71.Port
end
end PartP16LabelOwes

section PartP16LabelRate
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Tests Swell
variable {α β γ A W I B : ℕ} {x₀ y₀ x₁ y₁ θ : ℚ}

def fare (p m j : ℕ) := 1069*j+47234*(m/(720*p))
def peak (L : Line) (W α : ℕ) := max (1069*L.y) (1069*L.r-α*W)

def trusted (c m n W q I : ℕ) (f : Line) :=
  guard c m n f.x f.y ∧ guard c m n f.z f.r ∧ q*W≤6*f.z ∧ f.y≤I ∧ f.r≤I

instance (c m n W q I : ℕ) (f : Line) : Decidable (trusted c m n W q I f) := by
  unfold trusted guard; infer_instance

def rate (p m n W q α j I : ℕ) (f : Line) :=
  if j≤I ∧ I<p ∧ I<2130706433 ∧ trusted (720*(p-I)) (2*I*m) (I*n) W q I f then
    min (peak f W α) (fare p m j) else fare p m j

theorem fare_sound (hp : 0<p) (hm : Tests.fee b u a w≤m)
    (hi : i<j) (q t α : ℕ) : Admits b u p a w q i t (fare p m j+α*t) := by
  have h₀ : m < (m/(720*p)+1)*(720*p) := by rw [mul_comm];exact Nat.lt_mul_div_succ m (by omega)
  have he : Tests.fee b u a w < 720*((m/(720*p)+1)*p) := by
    refine (hm.trans_lt h₀).trans_eq ?_
    ring
  refine Or.inl ⟨m/(720*p),by unfold fare;omega,?_⟩
  have hf := Below.sound (show Below b u a w ((m/(720*p)+1)*p) from he)
  push_cast at hf
  exact hf

theorem rate_sound {Q₀ : ℕ} (hW : 0<W) (ht : t≤W) (hp : 0<p) (hq : q≤Q₀)
    (hm : Tests.fee b u a w≤m) (hn : Tests.fee b u (b-1) (u-2)≤n)
    (hi : i<j) (I α : ℕ) (L : Line) :
    Admits b u p a w q i t (rate p m n W Q₀ α j I L+α*t) := by
  have hf := fare_sound hp hm hi q t α
  unfold rate
  split
  · rename_i h
    obtain ⟨hj,hp,hI,h₁,h₂,hq',h₃,h₄⟩ := h
    rcases min_choice (peak L W α) (fare p m j) with he|he <;> rw [he]
    · have hq₀ := (Nat.mul_le_mul_right W hq).trans hq'
      apply bridge (I:=I) (L:=L) _ hW ht (hi.le.trans hj) hI (Nat.mul_le_mul_left _ hm)
        (Nat.mul_le_mul_left _ hn) (c:=720*(p-I)) (by omega)
      exact ⟨h₁,h₂,hq₀,h₃,h₄,le_max_left ..,by unfold peak; omega⟩
    exact hf
  exact hf

def radius (c m n k : ℕ) :=
  let y := 1+(m+n*k)/(c*k)
  (k+y+Nat.sqrt (((k-y)+(y-k))^2+4*47234*m/(1069*c)))/2+2

def chooseLine (p m n W q I : ℕ) : Line :=
  let c := 720*(p-I)
  let x := 2*I*m
  let y := I*n
  let k := Nat.sqrt (x/c)+1
  let r := max k ((q*W+5)/6)
  ⟨k,radius c x y k,r,radius c x y r⟩

def blockPrice (p m n W q α j : ℕ) :=
  let i := max j ((q*W+5)/6 + max 1500 (q*W/45))
  let L := chooseLine p m n W q i
  if L.r ≤ i then rate p m n W q α j i L else
    let I := L.r*105/100+4
    rate p m n W q α j I (chooseLine p m n W q I)

def premium (p m n W q α j : ℕ) : ℕ→ℕ
  | 0 => 0
  | r+1 => premium p m n W q α j r + j*blockPrice p m n W q α (r*j+j)

def payout (b u p A W q α j r : ℕ) :=
  premium p (Tests.fee b u A W) (Tests.fee b u (b-1) (u-2)) W q α j r

theorem payout_sound {Q₀ : ℕ} (hW : 0<W) (ha : a≤A) (hw : w≤W)
    (hp : 0<p) (hq : q≤Q₀) (b u α j r : ℕ) :
    Admitted b u p a w q α (r*j) (payout b u p A W Q₀ α j r) := by
  unfold payout
  induction r with
  | zero => rw [zero_mul];exact initial ..
  | succ r ih =>
    rw [premium,Nat.succ_mul]
    apply ih.join
    intro i hi t ht
    dsimp only [blockPrice]
    split <;> exact rate_sound hW (ht.trans hw) hp hq (fee_mono ha hw _ _) le_rfl hi _ α _

end Pine71.Port
end
end PartP16LabelRate

section PartP16LabelSlopes
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable {ξ : K→+*E} {J : K→Coord→E}
  {T T₁ T₂ : Finset K} {U : Submodule E (Scroll E)} {p₀ : Scroll E}
  {L L₁ L₂ : JetRing E}
open Tests Swell
variable {α β γ A W I B : ℕ} {x₀ y₀ x₁ y₁ θ : ℚ}
variable {χ ψ : ℤ}

namespace Flex

/-- Separate affine bounds for the successive ranges of label degrees. -/
def Bills (b u p a w q l B α : ℕ) :=
  ∃ g f : ℕ → ℕ,(∑ i∈range l,g i)=B ∧ (∑ i∈range l,f i)=α ∧
    ∀i<l,∀t≤w,Admits b u p a w q i t (g i+f i*t)

theorem Bills.add (h : Bills b u p a w q l B α)
    (h₁ : ∀i<l+j,∀t≤w,Admits b u p a w q i t (c+β*t)) :
    Bills b u p a w q (l+j) (B+j*c) (α+j*β) := by
  obtain ⟨g,f,hg,hf,hs⟩ := h
  refine ⟨fun i => if i<l then g i else c, fun i => if i<l then f i else β,?_,?_,?_⟩
  · rw [sum_range_add,sum_congr rfl (fun i hi => if_pos (show i<l from mem_range.mp hi)),hg]
    simp
  · rw [sum_range_add,sum_congr rfl (fun i hi => if_pos (show i<l from mem_range.mp hi)),hf]
    simp
  intro i hi t ht
  dsimp only
  split
  · exact hs i ‹_› t ht
  exact h₁ _ hi _ ht

theorem Bills.tally (h : Bills b u p a w q (l+1) B α)
    (hf : ∀ t,(Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card)
    (hu : u≤w) (hq : q≤u)
    (hc : B*mass a w+α*moment a w ≤ c+
       ((B+α*q)*mass (a-b) (w-u)+α*moment (a-b) (w-u))) :
    Estimate b u p a w l q c := by
  obtain ⟨g,f,hg,hf₀,hv⟩ := h
  refine ⟨fun i t => g i+f i*t,?_,fun i hi => hv _ (by omega)⟩
  have he := sum_congr (s₁:=range (l+1)) rfl (fun i _ => inc_line hf hu hq (f i) (g i))
  simp only [sum_add_distrib,←sum_mul,hg,hf₀] at he
  dsimp only
  omega

theorem Bills.owes [CharP E 2130706433] [Infinite E]
    (hh : Full fam J L b u T) (g : Concrete k fam J)
    (he : ∀z∈T,eval (J z) (pderiv 3 L)≠0)
    (hl : l<2130706433) (ha : b*a<2130706433) (hb : b≤a) (hu : u≤w)
    (hp : p ≤ T.card) (hq : q≤Banner.width L)
    (hx : Bills b u p a w (Banner.width L) (l+1) B α) (ρ : K→+*k) :
    Owes ((lifted E).comp ρ) J T L b u a w l α (price b u q B α a w) := by
  obtain ⟨Φ,f₁,f₂,φ,hφ,hf⟩ := Swell.field hh.prime
  have hw : Banner.width L≤u := (width_bound _).trans hh.index.le
  have hm := fun t => (view_increment hφ hh.prime.ne_zero (hh.degree.le.trans hb)
      (hh.index.le.trans hu) t).2
  rw [hh.degree,hh.index] at hm
  let c := ∑ t∈range (w+1),increment a w b u (Banner.width L) t*(B+α*t)
  have hc := inc_line hm hu hw α B
  refine ⟨hh.prime.ne_zero,hh.degree,hh.index,c,
    estimate hh g he hl ha hb hu hp (hx.tally hm hu hw hc.symm.le) ρ,?_⟩
  have h₀ := Nat.mul_le_mul_right (mass (a-b) (w-u)) (Nat.mul_le_mul_left α hq)
  change c + _ = _ at hc
  zify at hc h₀
  unfold price
  push_cast
  linarith only [hc,h₀]


end Flex

end Pine71.Port
end
end PartP16LabelSlopes

section PartP16LabelCharges
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.optR (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable {ξ : K→+*E} {J : K→Coord→E}
  {T T₁ T₂ : Finset K} {U : Submodule E (Scroll E)} {p₀ : Scroll E}
  {L L₁ L₂ : JetRing E}
open Tests Swell
variable {α β γ A W I B : ℕ} {x₀ y₀ x₁ y₁ θ : ℚ}
variable {χ ψ : ℤ}

namespace Flex

/-- For each block either use a constant bill or the line through the two end prices. -/
def factor (p m n w q j I C D : ℕ) (f : Line) :=
  let α := (1069*(f.r-f.y)+w-1)/w
  if 1069*f.y*C+α*D < fare p m j*C then
    (rate p m n w q α j I f,α)
  else
    (rate p m n w q 0 j I f,0)

def optionRate (p m n w q j C D : ℕ) :=
  let i := max j ((q*w+5)/6 + max 1500 (q*w/45))
  let L := chooseLine p m n w q i
  if L.r ≤ i then factor p m n w q j i C D L else
    let I := L.r*105/100+4
    factor p m n w q j I C D (chooseLine p m n w q I)

def addBlock (j : ℕ) (t₁ t₂ : ℕ × ℕ) :=
  (t₁.1+j*t₂.1,t₁.2+j*t₂.2)

def charges (p m n w q C D j : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | r+1 => addBlock j (charges p m n w q C D j r)
    (optionRate p m n w q (r*j+j) C D)

def chooseRate (b u p a w q C D j r : ℕ) :=
  charges p (Tests.fee b u a w) (Tests.fee b u (b-1) (u-2)) w q C D j r

theorem optionRate_ok {Q₀ C D : ℕ} (hW : 0<W) (ht : t≤W) (hp : 0<p) (hq : q≤Q₀)
    (hm : Tests.fee b u a w≤m) (hn : Tests.fee b u (b-1) (u-2)≤n) (hi : i<j) :
    let x := optionRate p m n W Q₀ j C D
    Admits b u p a w q i t (x.1+x.2*t) := by
  dsimp only [optionRate]
  split <;> dsimp only [factor] <;> split <;>
    exact rate_sound hW ht hp hq hm hn hi _ _ _

theorem charges_ok {Q₀ : ℕ} (hW : 0<W) (ha : a≤A) (hw : w≤W)
    (hp : 0<p) (hq : q≤Q₀) (b u C D j r : ℕ) :
    let optR := chooseRate b u p A W Q₀ C D j r
    Bills b u p a w q (r*j) optR.1 optR.2 := by
  dsimp only [chooseRate]
  induction r with
  | zero =>
    rw [zero_mul,charges]
    exact ⟨fun _ => 0, fun _ => 0, by simp, by simp, by simp⟩
  | succ r ih =>
    rw [charges,Nat.succ_mul]
    exact ih.add fun _ hi _ ht =>
      optionRate_ok hW (ht.trans hw) hp hq (fee_mono ha hw _ _) le_rfl hi

end Flex

end Pine71.Port
end
end PartP16LabelCharges
