import ProximityPrize.SubmissionLower.ZoomShiftRank
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Atlas71.Physical.Zoom
open Atlas71.Lift Iris71.Geo
open Koala6971.Order2 (Source2)
open K1_14 (L)
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Module Finset

variable {A B h τ C : ℕ} {U : Submodule L Source2}
variable {g : Decoders} {w : K} {t : Finset K}

/-- Use a full box up to a fixed level, then the actual vanishing conditions. -/
def hybrid (V : System) (g : Decoders) (w : K) (t : Finset K)
    (h A B i τ C : ℕ) : System :=
  if i < 18000*h then V else zoomLayers g w t h A B i τ C

theorem hybrid_grade (V : System) (hv : finrank Ω V = A*B*15395610651067136)
    (s : LiftDonor (A-1) (B-1) g w t h τ C U) :
    finrank L (layer (A-1) (B-1) U h (18000*h)) +
        (18000*h)*(A*B*15395610651067136) ≤
      ∑ i ∈ range (horizon h), finrank Ω (hybrid V g w t h A B i τ C) := by
  have hk : 18000*h ≤ horizon h := by unfold horizon; omega
  have h₀ := full_sum (A₀:=A-1) (B₀:=B-1) U h
  have h₁ := drops (A₀:=A-1) (B₀:=B-1) U h (18000*h)
  rw [← Nat.add_sub_of_le hk, sum_range_add] at h₀ ⊢
  have ht : finrank L (layer (A-1) (B-1) U h (18000*h)) =
      ∑ i ∈ range (horizon h-18000*h), drop (A-1) (B-1) U h (18000*h+i) := by omega
  rw [add_comm, ht]
  apply Nat.add_le_add
  · rw [← hv]
    have he : ∑ i ∈ range (18000*h), finrank Ω (hybrid V g w t h A B i τ C) =
        ∑ _i ∈ range (18000*h), finrank Ω V := by
      refine sum_congr rfl (fun i hi => ?_)
      rw [hybrid, if_pos (mem_range.mp hi)]
    rw [he]
    simp
  exact sum_le_sum fun i hi => by
    rw [hybrid, if_neg (by omega : ¬18000*h+i < 18000*h)]
    have := mem_range.mp hi
    exact s.grade (by omega)

theorem hybrid_supply (V : System) (hv : finrank Ω V = A*B*15395610651067136)
    (pk : Packet g w t h) (hlift : HasLift g w t h τ C) (h60 : 60 ≤ C) (lo : 400 ≤ h) (hi : h ≤ 5433)
    (ha : 0 < A) (hb : 0 < B) :
    ((57713500/100000000:ℚ) - 161658919/(1000000*h) -
      (12810523/100000000)*(880210/A+880210/B)) * (h*880210) * (A*B*15395610651067136) ≤
      ∑ i ∈ range (horizon h), (finrank Ω (hybrid V g w t h A B i τ C) : ℚ) := by
  obtain ⟨r,B₁,V₁,F,a,c,hc,he,_⟩ := pk
  obtain ⟨U,s,hs⟩ := obtain_active (A-1) (B-1) c hc he hlift h60 lo hi
  have hx := activeEarned h (A-1) (B-1)
  rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at hx
  have hA : ((A-1:ℕ):ℤ) + 1 = A := by omega
  have hB : ((B-1:ℕ):ℤ) + 1 = B := by omega
  rw [hA,hB] at hs
  have he' := hx.trans hs
  have he'' := Int.cast_le (R:=ℚ) |>.mpr he'
  have hu := Nat.cast_le (α:=ℚ) |>.mpr (hybrid_grade V hv s)
  push_cast at he'' hu
  refine (activeEstimate_rat (by omega : 0 < h) ha hb).trans ?_
  linarith only [he'',hu]
end Atlas71.Physical.Zoom
end
