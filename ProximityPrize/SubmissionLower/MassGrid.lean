import ProximityPrize.SubmissionLower.MassFlight
import ProximityPrize.SubmissionLower.PeakSchedule7114
import ProximityPrize.SubmissionLower.PeakLedger7114
import ProximityPrize.SubmissionLower.QuinticRows
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option autoImplicit false

namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual
open Ribbon.Store (Cards)

variable {ι : Type} {I : Finset ι} {w t : ι → ℚ} {r : ι → Entry} {z : ι → ℚ}
variable {a : Lot} {i : Bin} {c : Cards} {d : DualRate} {s : Supply} {u : Times}

/-- The first bound is for the total weight. The lot must be after the last clock. -/
theorem poolFull {J : Rows} {T₀ : ℕ} (hs : a.slot = 1)
    (late : i.stop ≤ a.stop)
    (hm : Mass I (fun x => (r x).h) (fun x => (r x).t) (value 215000) (value i.stop))
    (lower : 0 < (∑ x ∈ I, (r x).h) →
      value T₀ ≤ mean I (fun x => (r x).h) (fun x => (r x).t))
    (hg : J.Ready 100000000 T₀ i.stop {()} (block I (fun x => (r x).h))
      (Iris71.clock I (fun x => (r x).h) (fun x => (r x).t)))
    (ha : a.affords J = true) : a.Full I (fun x => row (r x) (z x) a.slot) := by
  have hrow (x : ι) : a.pay (row (r x) (z x) a.slot) =
      (r x).h * max 0 (value a.stop - (r x).t) := by
    unfold Lot.pay
    rw [hs]; rfl
  constructor
  · intro x hx
    rw [hrow]
    exact mul_nonneg (hm.nonneg x hx) (le_max_left ..)
  simp only [hrow]
  have hs' (x : ι) (hx : x ∈ I) : max 0 (value a.stop - (r x).t) =
      value a.stop - (r x).t :=
    max_eq_right (sub_nonneg.mpr ((hm.hi x hx).trans (val_le.mpr late)))
  rcases lt_or_ge 0 (∑ x ∈ I, (r x).h) with hp|hp
  · let weight := fun x => (r x).h
    let time := fun x => (r x).t
    have hMb : Mass {()} (block I weight) (Iris71.clock I weight time) (value T₀) (value i.stop) :=
      ⟨fun _ _ => hp.le,fun _ _ => lower hp,fun _ _ => mean_le hm.nonneg hm.hi hp⟩
    have ha' := Grid.moment (U:=value a.stop) hg hMb
      (show 0 ≤ budget a.denom by unfold budget; positivity) (Lot.cost ha)
    simp only [sum_singleton,block,Iris71.clock] at ha'
    calc
      _ = ∑ x ∈ I, (r x).h * (value a.stop - (r x).t) := by
        exact sum_congr rfl fun x hx => by rw [hs' x hx]
      _ = (∑ x ∈ I, (r x).h) * (value a.stop-mean I weight time) := by
        simp only [mul_sub,sum_sub_distrib,← sum_mul,show weight = _ from rfl]
        rw [mean_mul (t:=time) hp]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (le_max_right ..) hp.le).trans ha'
  · have h0 : (∑ x ∈ I, (r x).h) = 0 :=
      le_antisymm hp (sum_nonneg hm.nonneg)
    rw [sum_eq_zero (fun x hx => mul_eq_zero_of_left
      ((sum_eq_zero_iff_of_nonneg hm.nonneg).mp h0 x hx) _)]
    unfold budget
    positivity

theorem blockReady (go : u.goal i s 1 c d = true)
    (size : (∑ x ∈ I, w x) ≤ 1532)
    (outer : ∀ {v W j}, s.has v W 1 j = true → AtMass I w t (value W) (value v))
    (paid : ∀ {v W j}, c.supports d v W j = true →
       AtMass {()} (block I w) (Iris71.clock I w t) (value W) (value v)) :
    u.ranges.Ready 100000000 215000 i.stop {()} (block I w) (Iris71.clock I w t) := by
  apply Rows.ready (by decide) go
  intro j hj hg
  dsimp only at hg
  split at hg
  · rename_i big
    apply block_mass
    intro _ hw
    have H := rat_lt (by decide : 0 < 100000000) big
    exact (H.not_ge (hw.trans (size.trans (by norm_num [rat])))).elim
  split at hg
  · exact (outer hg).blocked
  exact paid hg

/-- A short suffix of the ordinary plane table covers large total weights.
    At the first index we certify the lower endpoint itself. -/
def Times.suffix (u : Times) (i : Bin) (c : Cards) (d : DualRate) (W start : ℕ) :=
  c.supports d (u.ranges.z 0) W start &&
  u.ranges.check (u.ranges.z 0) i.stop fun j =>
    c.supports d (u.ranges.z (j+1)) (u.ranges.w j) (u.dart j)

theorem suffixFull {W start : ℕ} (hs : a.slot = 1) (late : i.stop ≤ a.stop)
    (hm : Mass I (fun x => (r x).h) (fun x => (r x).t) (value 215000) (value i.stop))
    (hw : value W ≤ ∑ x ∈ I, (r x).h)
    (paid : ∀ {v A j}, c.supports d v A j = true →
      AtMass I (fun x => (r x).h) (fun x => (r x).t) (value A) (value v))
    (go : u.suffix i c d W start = true) (ha : a.affords u.ranges = true) :
    a.Full I (fun x => row (r x) (z x) a.slot) := by
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp go
  apply poolFull hs late hm (T₀:=u.ranges.z 0) _ _ ha
  · exact fun hp => paid h₀ I (Subset.refl _) hp hw
  · exact Rows.ready (by decide) h₁ (fun _ _ h => (paid h).blocked)

theorem blockFull (hs : a.slot = 1) (late : i.stop ≤ a.stop)
    (hm : Mass I (fun x => (r x).h) (fun x => (r x).t) (value 215000) (value i.stop))
    (size : (∑ x ∈ I, (r x).h) ≤ 1532)
    (outer : ∀ {v W j}, s.has v W 1 j = true →
      AtMass I (fun x => (r x).h) (fun x => (r x).t) (value W) (value v))
    (paid : ∀ {v W j}, c.supports d v W j = true →
      AtMass {()} (block I (fun x => (r x).h))
        (Iris71.clock I (fun x => (r x).h) (fun x => (r x).t)) (value W) (value v))
    (go : u.goal i s 1 c d = true) (ha : a.affords u.ranges = true) :
    a.Full I (fun x => row (r x) (z x) a.slot) :=
  poolFull hs late hm (le_mean hm.nonneg hm.lo) (blockReady go size outer paid) ha
end Iris71.Certificate.Corridor.Auction.Peak
