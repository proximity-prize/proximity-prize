import ProximityPrize.SubmissionLower.Sky103
import ProximityPrize.SubmissionLower.ZoomMass
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false

/- AtlasWide71 -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Zoom
open Koala7000.Plucker
open Koala6971.Order2 (Source2)
open Koala7000.FloorBeforeFrob (Poly5 sourceToPoly5)
open Koala7000.IsolatedJet22J (BaseField)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Module Finset
variable {h i j : ℕ} {U : Submodule L Source2}
variable {A₀ B₀ : ℕ}
def layer (A₀ B₀ : ℕ) (U : Submodule L Source2) (h i : ℕ) : Submodule L Source2 :=
  TriWeightedAmbient 880210 289350 289350 (289350/2) A₀ B₀ (131071+h) (horizon h - i) ⊓ U
instance finite_layer (A₀ B₀ : ℕ) (U : Submodule L Source2) (h i : ℕ) : Module.Finite L (layer A₀ B₀ U h i) := by
  unfold layer
  have hf : Module.Finite L (TriWeightedAmbient 880210 289350 289350 (289350/2) A₀
    B₀ (131071+h) (horizon h - i)) := (triWeightedAmbient_finite_and_finrank 880210 289350 289350 (289350/2) A₀
    B₀ (131071+h) (horizon h - i)).1
  exact Submodule.finiteDimensional_of_le (K:=L) (V:=Source2)
    (S₂:=TriWeightedAmbient 880210 289350 289350 (289350/2) A₀ B₀ (131071+h) (horizon h-i)) inf_le_left
theorem layer_le (hij : i ≤ j) : layer A₀ B₀ U h j ≤ layer A₀ B₀ U h i := by
  exact inf_le_inf_right _ (down_amb (Nat.sub_le_sub_left hij _))
theorem vanish (U : Submodule L Source2) (h : ℕ) : layer A₀ B₀ U h (horizon h) = ⊥ := by
  apply le_bot_iff.mp
  intro P hp
  apply (Submodule.mem_bot _).mpr
  have ht := hp.1
  rw [Nat.sub_self] at ht
  exact empty_amb (by omega) ht
def drop (A₀ B₀ : ℕ) (U : Submodule L Source2) (h i : ℕ) :=
  finrank L (layer A₀ B₀ U h i) - finrank L (layer A₀ B₀ U h (i+1))
theorem drops (U : Submodule L Source2) (h n : ℕ) :
    (∑ i ∈ range n, drop A₀ B₀ U h i) + finrank L (layer A₀ B₀ U h n) = finrank L (layer A₀ B₀ U h 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc,drop,Nat.sub_add_cancel,ih]
    exact Submodule.finrank_mono (layer_le (Nat.le_succ _))
theorem full_sum (U : Submodule L Source2) (h : ℕ) :
    ∑ i ∈ range (horizon h), drop A₀ B₀ U h i = finrank L (layer A₀ B₀ U h 0) := by
  have hx := drops (A₀:=A₀) (B₀:=B₀) U h (horizon h)
  rw [vanish, finrank_bot,add_zero] at hx
  exact hx
theorem choose_layer (hi : i < horizon h) :
    ∃ f : Fin (drop A₀ B₀ U h i) → Source2, (∀ a, f a ∈ layer A₀ B₀ U h i) ∧
      LinearIndependent BaseField (fun a (j l : ℕ) => slice (f a) j l) := by
  let W := horizon h - (i+1)
  let T := Amb 880210 289350 A₀ B₀ (131071+h)
  have le : layer A₀ B₀ U h i ≤ T (W+1) := by
    rw [show W+1 = horizon h-i by unfold W; omega]
    exact inf_le_left
  obtain ⟨n,f,hn,hf,ht⟩ := split_basis (E:=L) (M:=Source2) (layer A₀ B₀ U h i) (T W)
  have li := free_layer (fun a => le (hf a)) ht
  have eq : layer A₀ B₀ U h i ⊓ T W = layer A₀ B₀ U h (i+1) := by
    apply le_antisymm
    · exact fun _ h => ⟨h.2,h.1.2⟩
    · exact le_inf (layer_le (Nat.le_succ _)) inf_le_left
  rw [eq] at hn
  rw [show drop A₀ B₀ U h i = n by unfold drop; omega]
  exact ⟨f,hf,li⟩
open MvPolynomial (mem_restrictSupport_iff)
open Iris71.Geo (slots)
open Koala7000.FloorBeforeFrob (sourceToPoly5_caps)
variable {P : Source2}
theorem entry_box (hp : P ∈ layer A₀ B₀ U h i) :
    entry P ∈ boxSpace slots BaseField 880210 289350 ![A₀,B₀] := by
  have hh := sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hp.1)
  apply (mem_restrictSupport_iff _).mpr
  intro r hr
  obtain ⟨hd,_,hw,ha,hb⟩ := box5 (d:=880210) (w:=289350) (t:=289350)
    (u:=289350/2) (a:=A₀) (b:=B₀) hh hr
  refine ⟨hd,hw,?_⟩
  intro j; fin_cases j
  · exact ha
  · exact hb
end Atlas71.Physical.Zoom
end
end

/- AtlasWideSupply71 -/
section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Zoom
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_13 (OrderAt)
open Koala7054.Contact (two_order specialize mixed)
open Module Finset
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K}
variable {a h : ℕ} {w : K} {U : Submodule L Source2}
variable {A₀ B₀ : ℕ}
-- Include the gain from omitting terms near the boundary of the ambient support.
def allowed {h : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (word : I → L) : Submodule L Source2 :=
  impose Crt word 644951 880210 289350 0 0
def fund (A₀ B₀ h : ℕ) : ℤ :=
  balance h 644951 178363 (131071+h) 880210 289350 289350 (289350/2) 0 0 A₀ B₀ +
    ((A₀:ℤ)+1)*(B₀+1)*(71607199367676877820685-32570449769889943065*h)
theorem crop_value (h : ℕ) (hi : h ≤ 5433) :
    Atlas71.Crop.rebate 644951 880210 289350 48509 (131071+h-2*h) (644951*178363) 0 =
    36 * (71607199367676877820685-32570449769889943065*(h:ℤ)) := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  unfold Atlas71.Crop.rebate Atlas71.Crop.locBase Atlas71.Crop.ambBase
  rw [hc]
  push_cast [Nat.cast_sub (show 2*h ≤ 131071+h by omega)]
  ring
end Atlas71.Physical.Zoom
end
end
/- AtlasWideTotal71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Zoom
open Atlas71.Multi Iris71.Geo
open Koala7054.Columns Koala7000.Plucker
open Koala6971.Order2 (Source2)
open K1 (I K p)
open K1_14 (L)
open Koala73.Slices Koala73.Slices.Orbit
open Module Finset
open scoped Classical
variable {A B h i : ℕ} {U : Submodule L Source2}
variable {g : Decoders} {w : K} {t : Finset K}
def estimate (h A B : ℕ) : ℤ :=
  A * (B:ℤ)*(7820285358790797655315*h-2190699885043200200177871) -
    ((A:ℤ)+B)*h*1528045743130407229922844789
theorem earned (h A B : ℕ) :
    estimate h (A+1) (B+1) ≤ fund A B h := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  unfold estimate fund balance
  rw [units,count,degree,income,rank,hc]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left loss
    (show 0 ≤ ((A:ℤ)+1+(B+1))*h by positivity)]
theorem estimate_rat (hh : 0 < h) (ha : 0 < A) (hb : 0 < B) :
    ((57708446/100000000:ℚ) - 161658919/(1000000*h) -
      (12810523/100000000)*(880210/A+880210/B)) * (h*880210) * (A*B*15395610651067136) ≤
       (estimate h A B:ℚ) := by
  unfold estimate
  push_cast
  field_simp
  <;> ring_nf
  <;> linarith only [show 0 ≤ (A:ℚ) * B * h by positivity,show 0 ≤ (A:ℚ) * B by positivity,
      show 0 ≤ (A:ℚ) * h by positivity,show 0 ≤ (B:ℚ) * h by positivity]
end Atlas71.Physical.Zoom
end
end
