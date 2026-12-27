import ProximityPrize.SubmissionLower.ZoomShift
import ProximityPrize.SubmissionLower.ZoomSupply
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false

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
def activeFund (A₀ B₀ h : ℕ) : ℤ :=
  balance h 644951 178363 (131071+h) 880210 289350 289350 (289350/2) 0 0 A₀ B₀ +
    ((A₀:ℤ)+1)*(B₀+1)*(71607199367676877820685-31885521527875003065*h)
theorem active_crop (h : ℕ) (hi : h ≤ 5433) :
    Atlas71.Crop.rebate 644951 880210 289350 48509 (131071+h-2*h) (644951*178363-18000*h) 0 =
    36 * (71607199367676877820685-31885521527875003065*(h:ℤ)) := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  unfold Atlas71.Crop.rebate Atlas71.Crop.locBase Atlas71.Crop.ambBase
  rw [hc]
  push_cast [Nat.cast_sub (show 2*h ≤ 131071+h by omega),
    Nat.cast_sub (show 18000*h ≤ 644951*178363 by omega)]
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
def activeEstimate (h A B : ℕ) : ℤ :=
  A * (B:ℤ)*(7820970287032812595315*h-2190699885043200200177871) -
    ((A:ℤ)+B)*h*1528045743130407229922844789
theorem activeEarned (h A B : ℕ) :
    activeEstimate h (A+1) (B+1) ≤ activeFund A B h := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  unfold activeEstimate activeFund balance
  rw [units,count,degree,income,rank,hc]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left loss
    (show 0 ≤ ((A:ℤ)+1+(B+1))*h by positivity)]
theorem activeEstimate_rat (hh : 0 < h) (ha : 0 < A) (hb : 0 < B) :
    ((57713500/100000000:ℚ) - 161658919/(1000000*h) -
      (12810523/100000000)*(880210/A+880210/B)) * (h*880210) * (A*B*15395610651067136) ≤
       (activeEstimate h A B:ℚ) := by
  unfold activeEstimate
  push_cast
  field_simp
  <;> ring_nf
  <;> linarith only [show 0 ≤ (A:ℚ) * B * h by positivity,show 0 ≤ (A:ℚ) * B by positivity,
      show 0 ≤ (A:ℚ) * h by positivity,show 0 ≤ (B:ℚ) * h by positivity]
end Atlas71.Physical.Zoom
end
end
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Atlas71.Physical.Zoom
open Atlas71.Lift
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_13 (OrderAt)
open Koala7054.Contact (specialize mixed)
open Module Finset
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K}
variable {a h τ C : ℕ} {w : K} {U : Submodule L Source2}
variable {A₀ B₀ : ℕ}

theorem obtain_active (A₀ B₀ : ℕ) (c : Chord r g t B V F a w)
    (agree : ∀ z ∈ t, 178363 ≤ (marks r (g z)).card)
    (he : a+h = B.natDegree) (hlift : HasLift g w t h τ C)
    (h60 : 60 ≤ C) (lo : 400 ≤ h) (hi : h ≤ 5433) :
    ∃ U, LiftDonor A₀ B₀ g w t h τ C U ∧
      activeFund A₀ B₀ h ≤ (finrank L (layer A₀ B₀ U h (18000*h)) : ℤ) +
        (18000:ℤ)*h*((A₀:ℤ)+1)*(B₀+1)*15395610651067136 := by
  obtain ⟨hlo,hcap,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hsplit⟩ := hlift
  obtain ⟨m₀⟩ := (hsplit 0).motion
  obtain ⟨m₁⟩ := (hsplit 1).motion
  let word : I → L := fun i => algebraMap K L (r i)
  refine ⟨allowed Crt word,⟨h60,hcap,hi,?_,?_⟩,?_⟩
  · have hbound := Atlas71.Crop.Diag.physical_rank_up (by omega : 0 < h)
      (by change h < 2130706433; omega) Dpole Crt word 644951 178363 (131071+h)
      880210 289350 0 0 A₀ B₀ 48509
      (by decide) (by decide) (by decide) (by omega) (by omega)
    have hr := crop_value h hi
    rw [hr] at hbound
    change fund A₀ B₀ h ≤ (finrank L (layer A₀ B₀ (allowed Crt word) h 0) : ℤ)
    unfold fund layer allowed horizon
    rw [Nat.sub_zero]
    linarith only [hbound,show 0 ≤ ((A₀:ℤ)+1)*(B₀+1) by positivity]
  · intro i ih P hP z hz u v m hm
    have hdeg : (liftPoly (g z)).natDegree ≤ 131071+h := by
      rw [liftPoly,Polynomial.natDegree_map]
      have hh := c.degree z hz
      omega
    have hit : ∀ j ∈ marks r (g z), (liftPoly (g z)).eval (nodeL j) = word j := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      dsimp only [liftPoly,nodeL,word]
      rw [Polynomial.eval_map_apply,hj']
    obtain ⟨ha,⟨hp,h₀⟩,h₁⟩ := hP
    exact zoom_order m₀ m₁ ha (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz)
      hit (hres z hz) hnode h₀ h₁ hsize h60 hcap (ih.trans (small_height hi))
      (Nat.sub_add_cancel ih.le).le hm

  · have hbound := Atlas71.Crop.Diag.physical_rank_shift (by omega : 0 < h)
      (by change h < 2130706433; omega) Dpole Crt word 644951 178363 (131071+h)
      880210 289350 0 0 A₀ B₀ 48509 (644951*178363-18000*h)
      (by decide) (by decide) (by decide) (by omega) (by omega)
    rw [active_crop h hi,count,
        Nat.cast_sub (show 18000*h ≤ 644951*178363 by omega)] at hbound
    push_cast at hbound
    unfold activeFund layer allowed horizon
    rw [show 644951*178363+2*h*(880210+289350)-18000*h =
      644951*178363-18000*h+2*h*(880210+289350) by omega]
    linarith only [hbound]

end Atlas71.Physical.Zoom
end
