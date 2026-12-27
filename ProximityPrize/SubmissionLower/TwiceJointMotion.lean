import ProximityPrize.SubmissionLower.TwiceShadowSeed
import ProximityPrize.SubmissionLower.TwiceJointLayers
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

namespace Iris71.Motion
open Finset

/-- The residual pair comes from one layer. The mode records the lens
used for the motion estimate, and the first pane supplies the pressure. -/
inductive Alignment {R : ℚ} (P : Residual4 R) : ℕ → Residual3 R → Prop
  | base (U : Residual3 R) (h : R ≤ min 1 (4*P.r₁-3*U.r₁)*U.r₃) : Alignment P 3 U
  | left : Alignment P 4 P.toResidual3
  | right (U : Residual4 R) (h : R ≤ min 1 (1+4*P.r₁-4*U.r₁)*U.r₄) :
      Alignment P 5 U.toResidual3

structure Linked (κ : Type*) (F : Motion) (mode : ℕ) {m : ℚ}
    (L : Layers m) {ι : Type*} (I : Finset ι) (weight t N : ι → ℚ) (t₀ s b Q : ℚ) : Prop where
  nonneg : ∀ i ∈ I, 0 ≤ weight i
  time : ∀ i ∈ I, 0 ≤ t i
  price : ∀ i ∈ I, F.f*weight i ≤ N i
  layer : ∀ J ⊆ I, 0 < (∑ i ∈ J, weight i) → ∀ i < L.n, 0 < L.R i →
    ∃ (P : Residual4 (L.R i)) (U : Residual3 (L.R i)),
      (t₀ < L.level i → P.pressureAt (L.level i-t₀) s b Q) ∧
      P.r₁ ≤ 1 - Certificate.shadowRate s*(L.level i-Certificate.shadowGate) ∧
      Alignment P mode U ∧
      F.FixedLayer κ J weight t N (L.R i) (L.level i) U.r₁ U.r₂

variable {ι κ : Type*} {F : Motion} {mode : ℕ} {m t₀ s b Q : ℚ}
variable {L : Layers m} {I : Finset ι} {weight t N : ι → ℚ}
theorem Linked.source (h : F.Linked κ mode L I weight t N t₀ s b Q) :
    F.Source κ L I weight t N := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro J hJ hp i hi hR
  obtain ⟨_,_,_,_,_,h⟩ := h.layer J hJ hp i hi hR
  exact h.layer

end Iris71.Motion

namespace Iris71.Dual
open Certificate Finset
structure LinkedSources (κ : Type*) {ι : Type*} (p : Parameters) (P : Phase) (D : Catalog)
    (I : Finset ι) (r : ι → Entry) (L : Layers (val p.mass)) (Q : ℚ) : Prop
    extends Sources κ p P D I r L Q where
  moveG : Motion.Linked κ p.G 3 L I (fun i => (r i).sG) (fun i => (r i).t) (fun i => (r i).N)
    (val 250000) (val p.gap) (val 205000) Q
  moveH : Motion.Linked κ p.H 4 L I (fun i => (r i).sH) (fun i => (r i).t) (fun i => (r i).N)
    (val 250000) (val p.gap) (val 205000) Q
  moveJ : Motion.Linked κ p.H 5 L I (fun i => (r i).sJ) (fun i => (r i).t) (fun i => (r i).N)
    (val 250000) (val p.gap) (val 205000) Q
  weakG : Motion.Linked κ p.g 3 L I (fun i => (r i).g) (fun i => (r i).t) (fun i => (r i).N)
    (val 250000) (val p.gap) (val 205000) Q
  weakH : Motion.Linked κ p.h 4 L I (fun i => (r i).h) (fun i => (r i).t) (fun i => (r i).N)
    (val 250000) (val p.gap) (val 205000) Q
end Iris71.Dual

noncomputable section
namespace Iris71.Geo.Pane
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor
local instance : Infinite (Generic 1) :=
  Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective

theorem focus_pressure (p : Pane) {N : Net Ω (Fin 5)} {C : ℕ} {μ : ℚ} {rows : Layers μ}
    {ι : Type} {U : Finset ι} {L : ι → Ideal (MvPolynomial (Fin 4) (Generic 1))}
    {q ℓ : ι → ℚ} {k : ι → ℕ} {«Z» s B₀ : ℚ}
    (hf : Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows) (hs : 0 < s) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ i ∈ U, ∀ a, Site N p.π p.D (unitC C) p.W 4 (L i)
      (baseTime «Z» B₀ (k i)) (q i) (k i) (childFloor a «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ childCap s) :
    p.FixedPressure N C rows «Z» s B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
  intro i hi hR j d hj he hd hu
  refine hf.clock.child_layer_fixed (L:=L) (q:=q) (k:=k) (ℓ:=ℓ) hj hd he hu hs hb hn ?_ hk hl hr
  intro j hj
  rw [hd.volume]
  exact hh j hj _

end Iris71.Geo.Pane
end
end Twice
