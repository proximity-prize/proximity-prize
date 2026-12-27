import ProximityPrize.SubmissionLower.AffineCore
import ProximityPrize.SubmissionLower.AffineLinear
set_option linter.all false
set_option Elab.async false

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

theorem Flow.linear_case [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (hg : G.degreeOf 3 = 1)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (ha : active A₀ 0) (ha' : φ A₀ ≠ 0)
    (hb : active B₁ 2) (hb' : B₁.weightedTotalDegree Fin.val ≤ 3)
    (hΔ : active Δ 2) (hw : Δ.weightedTotalDegree Fin.val ≤ 6)
    (h₁ : (φ G)^2 = φ Δ) (h₂ : G = A₀*TT + B₁)
    (hdeg : Δ.degreeOf 2 = 1) :
    pd 2 Δ ∣ (pd 1 (pd 2 Δ))^10 := by
  obtain ⟨hl,hm,he⟩ := short_decompose hΔ hdeg.le
  let F := pd 2 Δ
  let U := Δ-SS*F
  have hn : φ F ≠ 0 := low_ne hp hH (hl.weaken (by decide)) (partial_drop (by omega) (by omega))
  have hs₀ : (φ G)^2 = φ U + axis φ 2 * φ F := by
    rw [h₁];exact (congrArg φ he).trans (by rw [map_add,map_mul];rfl)
  let L := IntermediateField.adjoin (base φ 2) ({φ G} : Set Φ)
  have hg₀ : φ G ∈ L := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have hs' : axis φ 2 ∈ L := by
    have hh : axis φ 2 = ((φ G)^2-φ U)/φ F := (eq_div_iff hn).mpr (by rw [hs₀];ring)
    have hh₁ : φ U ∈ L := L.algebraMap_mem ⟨_,short_base φ hm⟩
    have hh₂ : φ F ∈ L := L.algebraMap_mem ⟨_,short_base φ hl⟩
    rw [hh]
    exact div_mem (sub_mem (pow_mem hg₀ 2) hh₁) hh₂
  have hv : floorRing φ ≤ L.toSubalgebra := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hs')
  have ht' : axis φ 3 ∈ L := by
    have he : axis φ 3 = (φ G-φ B₁)/φ A₀ := by
      rw [eq_div_iff ha',h₂,map_add,map_mul,add_sub_cancel_right,mul_comm];rfl
    rw [he];exact div_mem (sub_mem hg₀ (hv (floor_active φ hb)))
      (hv (floor_active φ (ha.weaken (by decide))))
  have hB := val_bound B₁
  obtain ⟨h₃,h₄,h₅⟩ := short_decompose hb (by omega)
  have hv' : φ G = φ A₀*D₀ (axis φ 2) + (φ (B₁-SS*pd 2 B₁)+axis φ 2 * φ (pd 2 B₁)) := by
    rw [show D₀ (axis φ 2) = φ TT from hf.next 2 (by decide),h₂,map_add,map_mul,map_sub,map_mul];unfold axis;ring
  have hx : WeightCap Fin.val 6 Δ := Finset.sup_le_iff.mp hw
  have hx₀ : WeightCap Fin.val 4 F := hx.pd 2
  have hx₁ : WeightCap Fin.val 6 U := hx.sub ((WeightCap.var 2).mul hx₀)
  have ht₀ : F.degreeOf 1 ≤ 4 := by simpa using (val_axis F 1).trans (show F.weightedTotalDegree Fin.val ≤ 4 from Finset.sup_le_iff.mpr hx₀)
  have ht₁ : U.degreeOf 1 ≤ 6 := by simpa using (val_axis U 1).trans (show U.weightedTotalDegree Fin.val ≤ 6 from Finset.sup_le_iff.mpr hx₁)
  exact hf.linear_restriction hp hφ hH hd hg hz ht hs (full_field hφ hs' ht' z) ha
    (short_base φ h₄) (short_base φ h₃) hl hm ha' hn ht₀ ht₁ hs₀ hv'

theorem low_two (h : active P 1) : P.degreeOf 2 = 0 := by
  by_contra hn
  have hh := h 2 (mem_vars_iff_degreeOf_ne_zero.mpr hn)
  contradiction

theorem Flow.slope_price [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (hg : G.degreeOf 3 = 1)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (ha : active A₀ 0) (ha' : φ A₀ ≠ 0)
    (hb : active B₁ 2) (hb' : B₁.weightedTotalDegree Fin.val ≤ 3)
    (hΔ : active Δ 2) (hw : Δ.weightedTotalDegree Fin.val ≤ 6)
    (h₁ : (φ G)^2 = φ Δ) (h₂ : G = A₀*TT + B₁)
    (hΔ' : Δ=P*Q) (hn : Δ ≠ 0)
    (hh : P.degreeOf 2 < Q.degreeOf 2) (hsq : Squarefree P) :
    P.weightedTotalDegree Fin.val ≤ 2 := by
  have hdg : Δ.degreeOf 2 = P.degreeOf 2 + Q.degreeOf 2 := by
    rw [hΔ'] at hn ⊢
    exact degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  by_cases hu : 2 ≤ Δ.degreeOf 2
  · rw [hΔ'] at hn hu hw
    exact (affine_small hn hh hu hw).1
  have he : Δ.degreeOf 2=1 := by omega
  have hD := hf.linear_case hp hφ hH hd hg hz ht hs ha ha' hb hb' hΔ hw h₁ h₂ he
  have h₀ : active P 1 := low_shorten
    (low_factor (by rwa [←hΔ']) (by rwa [←hΔ'] : P*Q ≠ 0)).1 (by omega)
  have he' : pd 2 Δ = P * pd 2 Q := by
    rw [hΔ',pderiv_mul,h₀.silent (show (1:Coord)<2 by decide),zero_mul,zero_add]
  have hx : pd 2 Δ ≠ 0 := partial_drop (by omega) (by omega)
  have hy : (pd 2 Δ).degreeOf 1 ≤ 4 := by
    have hh₀ : WeightCap Fin.val 6 Δ := Finset.sup_le_iff.mp hw
    have hh₁ : WeightCap Fin.val 4 (pd 2 Δ) := hh₀.pd 2
    simpa using (val_axis (pd 2 Δ) 1).trans
      (show (pd 2 Δ).weightedTotalDegree Fin.val ≤ 4 from Finset.sup_le_iff.mpr hh₁)
  rw [he'] at hD hx hy
  exact (affine_weight h₀).trans (short_factor hsq hx hy hD)

def transportD (d : Derivation ℤ E E) (A B : MvPolynomial Coord E) :
    Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E) :=
  A • pathD d - B • (pd 2).restrictScalars ℤ

theorem transportD_apply (d : Derivation ℤ E E) (A B F : MvPolynomial Coord E) :
    transportD d A B F = A*pathD d F - B*pd 2 F := rfl

theorem Flow.clear_transport (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hH : φ (pd 3 H) ≠ 0) (hf : Flow φ d₀ D₀) (hz : D₀ z=0)
    (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (ha : active A₀ 0) (hb : active B₁ 2) (hΔ : active Δ 2)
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

theorem Flow.quotients [CharP Φ 2130706433] [CharP E 2130706433]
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
      0<Q.degreeOf 2 ∧ P.weightedTotalDegree Fin.val ≤ 2 ∧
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
  refine ⟨R,P,Q,U,V,hr,he.symm,?_,hw',hu,hv⟩
  have hz' : R.degreeOf 2=0 := by
    obtain ⟨T,hT⟩ := hr
    have hh := low_two (ha.weaken (by decide))
    rw [hT] at hh h₀
    rw [degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at hh
    omega
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hrq) (right_ne_zero_of_mul hrq),hz'] at htop
  omega

end Aster71.Plane
end
end

