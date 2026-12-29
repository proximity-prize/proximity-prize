import ProximityPrize.SubmissionLower.AffineCore
import ProximityPrize.SubmissionLower.AffineLinear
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

variable {U₂ V₂ J₂ : MvPolynomial Coord E}

def headRise (d : Derivation ℤ E E) (A B : MvPolynomial Coord E) :=
  pathD d A * TT + (pathD d B + TT * pd 2 B)

def numerator (d : Derivation ℤ E E) (A B R P U V : MvPolynomial Coord E) :=
  R*U*TT + V - 2*(P*R)*headRise d A B

theorem numerator_formula (he : Δ=P*(R*Q))
    (hu : U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
    (hv : Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁) :
    Q*numerator d₀ A₀ B₁ R P U₂ V₂ =
      pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁) - 2*Δ*headRise d₀ A₀ B₁ := by
  unfold numerator
  linear_combination TT*hu + hv + 2*headRise d₀ A₀ B₁*he

theorem Flow.velocity (hf : Flow φ d₀ D₀)
    (ha : active A₀ 0) (hA : φ A₀ ≠ 0) (hb : active B₁ 2) (hΔ : active Δ 2)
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
      hf.short_chain (ha.weaken (by decide)),hf.short_chain hb,ha.silent (show (0:Coord)<2 by decide)]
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

def swift (d : Derivation ℤ E E) (R S : MvPolynomial Coord E) : Motion E Coord where
  D := R
  R := dr d 1 (after 3) R
  v := fun i => if i=3 then S else R * after 3 i
  value := 0

theorem swift_small (d : Derivation ℤ E E) (hD : WeightCap w₁ a R)
    (hV : WeightCap w₁ (w₁ 3 + s) V₂) (h : a+t ≤ s)
    (hc : w₁ 0 ≤ s)
    (hw : ∀ i, WeightCap w₁ (w₁ i+t) (after 3 i : MvPolynomial Coord E)) :
    (swift d R V₂).Small w₁ s := by
  refine ⟨hD.mono (by omega),(dr_cap d 1 (after 3)
    (WeightCap.one.mono (Nat.zero_le _)) hw hD).mono h,?_,hc⟩
  intro i
  simp only [swift]
  split
  · subst i;exact hV
  exact (hD.mul (hw i)).mono (by omega)

theorem weight_cancel (hq : Q ≠ 0) (hh : WeightCap w₁ (Q.weightedTotalDegree w₁+n) (Q*P)) :
    WeightCap w₁ n P := by
  by_cases hp : P=0
  · rw [hp]; exact WeightCap.zero
  have he : (Q*P).weightedTotalDegree w₁ ≤ Q.weightedTotalDegree w₁+n :=
    Finset.sup_le_iff.mpr hh
  rw [weightedTotalDegree_mul _ _ _ hq hp] at he
  exact Finset.sup_le_iff.mp (Nat.le_of_add_le_add_left he : P.weightedTotalDegree w₁ ≤ n)

theorem fast_size
    (he : Δ=P*(R*Q)) (hn : Δ ≠ 0)
    (hu : U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
    (hv : Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁)
    (ha : WeightCap w₁ (b-2*w₁ 3) A₀) (hb : WeightCap w₁ (b-w₁ 3) B₁)
    (hc : WeightCap w₁ b C₁)
    (hpr : WeightCap w₁ a (P*R)) (h₀ : 2*w₁ 3≤b) (h₁ : w₁ 2 + t = w₁ 3)
    (h₂ : a+(b-2*w₁ 3)+t ≤ s) (h₃ : w₁ 0 ≤ s)
    (h₄ : w₁ 2 ≤ Δ.weightedTotalDegree w₁)
    (hw : ∀ i,WeightCap w₁ (w₁ i+t) (after 3 i : MvPolynomial Coord E)) :
    (swift d₀ (2*A₀*(P*R)) (numerator d₀ A₀ B₁ R P U₂ V₂)).Small w₁ s := by
  let k := Δ.weightedTotalDegree w₁
  have hD : WeightCap w₁ k Δ := Finset.sup_le_iff.mp le_rfl
  have next (i : Coord) : WeightCap w₁ (w₁ i+t) (after 2 i : MvPolynomial Coord E) := by
    by_cases h : i<2
    · simpa only [after,dite_eq_left h,dite_eq_left (show i<3 by omega)] using hw i
    simp only [after,dite_eq_right h]; exact WeightCap.zero
  have hS {n} {F : MvPolynomial Coord E} (h : WeightCap w₁ n F) :
      WeightCap w₁ (n+t) (pathD d₀ F) := dr_cap d₀ _ _ (WeightCap.one.mono (Nat.zero_le _)) next h
  have htwo : WeightCap w₁ 0 (2 : MvPolynomial Coord E) := by
    simpa only [map_ofNat] using WeightCap.const (w:=w₁) (2:E)
  have he' : Δ=P*R*Q := by rw [he,mul_assoc]
  have hm : P*R*Q ≠ 0 := he' ▸ hn
  have hq := right_ne_zero_of_mul hm
  have hk : k ≤ Q.weightedTotalDegree w₁+a := by
    unfold k
    rw [he',weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hm) hq,add_comm]
    exact Nat.add_le_add_left (show (P*R).weightedTotalDegree w₁ ≤ a from Finset.sup_le_iff.mpr hpr) _
  have hx : WeightCap w₁ (w₁ 3) TT := WeightCap.var 3
  have hkg : w₁ 2 ≤ k := h₄
  have hr : WeightCap w₁ (b-w₁ 2) (headRise d₀ A₀ B₁) :=
    (((hS ha).mul hx).mono (by omega)).add (((hS hb).mono (by omega)).add
      ((hx.mul (hb.pd 2)).mono (by omega)))
  refine swift_small d₀ (((htwo.mul ha).mul hpr).mono (show 0+(b-2*w₁ 3)+a≤a+(b-2*w₁ 3) by omega))
    (weight_cancel hq ?_) h₂ h₃ hw
  rw [numerator_formula he hu hv]
  exact ((((hS hD).mul (((ha.mul hx).mono (by omega)).add hb)).mono (by omega)).sub
    (((hD.pd 2).mul (((hb.mul hx).mono (by omega)).add hc)).mono (by omega))).sub
      (((htwo.mul hD).mul hr).mono (by omega))

structure Rapid (d : Derivation ℤ E E) (H : MvPolynomial Coord E) (b : ℕ)
    (R V : MvPolynomial Coord E) : Prop where
  lower : active R 2
  first : (swift d R V).Small (fun _ => 1) (3*b-5)
  second : (swift d R V).Small Fin.val 3
  regular : ∀ x : Coord → E, eval x H=0 → eval x (pd 3 H)≠0 → eval x (pd 3 (pd 3 H))≠0 → eval x R≠0
  contact : H ∣ pd 3 H * V + R * dr d 1 (after 3) H

theorem end_formula (d : Derivation ℤ E E) (P : MvPolynomial Coord E) :
    dr d 1 (after 3) P = pathD d P + TT*pd 2 P := by
  simp only [pathD,dr_apply,next_after (i:=2) (a:=3) (by decide)]
  simp [add_mul,Finset.sum_add_distrib,ite_mul]
  <;> ring

theorem rapid_contact (hp : Banner.principal φ H) (hH : φ (pd 3 H) ≠ 0)
    (hf : Flow φ d₀ D₀) (hv : φ V₂ = φ R * D₀ (φ TT)) :
    H ∣ pd 3 H * V₂ + R * dr d₀ 1 (after 3) H := by
  apply (hp _).mp
  have he : φ H=0 := (hp _).mpr dvd_rfl
  have hh := hf.chain H
  rw [he,map_zero] at hh
  rw [map_add,map_mul,map_mul,hv,end_formula,map_add,map_mul]
  linear_combination -φ R * hh

theorem rapid_nonzero [CharP E 2130706433]
    (he : Δ=P*(R*Q)) (h : Δ=(pd 3 H)^2 - pd 3 (pd 3 H)*(H+H))
    (x : Coord → E) (h₁ : eval x H=0) (h₂ : eval x (pd 3 H)≠0)
    (h₃ : eval x (pd 3 (pd 3 H))≠0) :
    eval x (2*pd 3 (pd 3 H)*(P*R))≠0 := by
  have hv := congrArg (eval x) (h.symm.trans he)
  rw [map_sub,map_pow,map_mul,map_add,h₁,add_zero,mul_zero,sub_zero,
    ←mul_assoc P,map_mul] at hv
  have hn := left_ne_zero_of_mul (show eval x (P*R)*eval x Q ≠ 0 from hv ▸ pow_ne_zero 2 h₂)
  have htwo : (2:E)≠0 := by
    simpa only [Nat.cast_ofNat] using (show (↑(2:ℕ):E)≠0 by
      rw [Ne,CharP.cast_eq_zero_iff E 2130706433];decide)
  rw [map_mul,map_mul,map_ofNat];exact mul_ne_zero (mul_ne_zero htwo h₃) hn

theorem weighed_singleton (P : MvPolynomial Coord E) :
    P.weightedTotalDegree (fun _ => 1) = P.totalDegree := by
  apply le_antisymm
  · exact Finset.sup_le_iff.mpr (WeightCap.of_total le_rfl)
  exact total_of_cap (Finset.sup_le_iff.mp le_rfl)

theorem quad_active17 [CharP E 2130706433] (hw : WeightCap Fin.val 6 H) (hb : H.totalDegree ≤ 17) :
    active (pd 3 (pd 3 H)) 0 ∧ active (middle H) 2 ∧ active (rootPart H) 2 := by
  obtain ⟨h₁,h₂,h₃⟩ := quad_ranges hw (by decide)
  obtain ⟨h₄,h₅,h₆⟩ := quad_ranges (WeightCap.of_total hb) (by decide)
  have ha : active (pd 3 (pd 3 H)) 0 := active_of_cap h₁
  have hb' : active (middle H) 2 := by
    apply derivative_axis (lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₅)) (by decide))
    rw [middle,map_sub,pderiv_mul,ha.silent (show (0:Coord)<3 by decide)]
    simp
  refine ⟨ha,hb',derivative_axis (lt_of_le_of_lt
    ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₆)) (by decide)) ?_⟩
  simp only [rootPart,map_sub,map_add,pderiv_mul,hb'.silent (show (2:Coord)<3 by decide),
    ha.silent (show (0:Coord)<3 by decide),pderiv_X_self]
  unfold middle
  ring

theorem Flow.rapid [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (ha₀ : pd 3 (pd 3 H) ≠ 0)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (hw : WeightCap Fin.val 6 H) (hb : H.totalDegree ≤ b) (hbl : 8 ≤ b) (hbh : b ≤ 17) :
    ∃ R V, Rapid d₀ H b R V := by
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
  obtain ⟨hA,hB,hC⟩ := quad_active17 hw (hb.trans (by omega))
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
  obtain ⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hu,hv⟩ := hf.quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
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
  exact fast_size hf₁ hn hu hv ha hb' hc hpr (by decide) (by decide : (2:Coord).val+1=(3:Coord).val)
    (by decide) (by decide) (by have := val_bound Δ;change 2≤_;omega) (after_index 3)

end Aster71.Plane
end
end
