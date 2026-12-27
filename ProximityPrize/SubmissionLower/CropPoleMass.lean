import ProximityPrize.SubmissionLower.DiagPhysical
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop
noncomputable section
open K1 (I)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Atlas71.Physical (denominator layer allowed horizon budget)

def gain (h : ℕ) : ℤ :=
  6758129780906306221077120000000 - 2970463929157435677120000000 * h

def mass (h : ℕ) : ℤ := Atlas71.Physical.mass h + gain h

theorem gain_eq (h : ℕ) (hi : h ≤ 5433) :
    (((3611999 : ℕ) : ℤ)+1)*(((277199 : ℕ) : ℤ)+1) *
      rebate 64489 88021 28892 4700 (131071+h-2*h) (64489*178363) 0 = 36 * gain h := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  unfold gain rebate locBase ambBase
  rw [hc]
  push_cast [Nat.cast_sub (show 2*h ≤ 131071+h by omega)]
  ring

theorem layer_rank {h : ℕ} (lo : 980 ≤ h) (hi : h ≤ 5433)
    {Dpole : PoleData h} (Crt : CRTLift Dpole) (word : I → L) :
    mass h ≤ (Module.finrank L (layer (allowed Crt word) h 0) : ℤ) := by
  have hlo : 0 < h := by omega
  have hhi : h < K1.p := by change h < 2130706433; omega
  have hbound := Diag.physical_rank_up hlo hhi Dpole Crt word
    64489 178363 (131071+h) 88021 28892 0 0 3611999 277199 4700
    (by decide) (by decide) (by decide) (by omega) (by omega)
  have hgain := gain_eq h hi
  rw [hgain] at hbound
  unfold mass layer allowed horizon
  rw [Nat.sub_zero]
  linarith only [hbound,budget h]

theorem level880 {h N : ℕ} (lo : 980 ≤ h) (hn : mass h ≤ N) :
    (12238600:ℕ)*denominator*(3*h*88024) ≤ 100000000*6*N := by
  unfold mass Atlas71.Physical.mass gain at hn
  unfold denominator
  omega

theorem level1080 {h N : ℕ} (lo : 1515 ≤ h) (hn : mass h ≤ N) :
    (14194000:ℕ)*denominator*(3*h*88024) ≤ 100000000*6*N := by
  unfold mass Atlas71.Physical.mass gain at hn
  unfold denominator
  omega

end
end Atlas71.Crop
