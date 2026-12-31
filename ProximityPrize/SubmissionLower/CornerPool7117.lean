import ProximityPrize.SubmissionLower.CornerJet16
import ProximityPrize.SubmissionLower.MassGrid
set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Geo Iris71.Certificate.Data Interval Ribbon.Store Finset Iris71.Dual

def poolRate (g : ℕ) : DualRate :=
  if g = 1066 then dhCorner1066 else if g = 1074 then dhCorner1074 else dhCorner1085
def poolMotion (g : ℕ) : Motion :=
  if g = 1066 then mhCorner1066 else if g = 1074 then mhCorner1074 else mhCorner1085

def lateSlot (i : Bin) (a : Lot) := decide (a.slot = 1 ∧ i.stop ≤ a.stop)
def skipLate (i : Bin) (p : Sheet) : Sheet :=
  {p with rate := {p.rate with lots := p.rate.lots.filter fun a => !lateSlot i a}}
def latePayable (i : Bin) (p : Sheet) (late : Times) : Bool :=
  p.rate.lots.all fun a => if lateSlot i a then a.affords late.ranges else true
structure PooledStamp (D : MultiBand) (m : MManifest) (g0 : MTrail) (i : Bin) (p : Sheet)
    (extra : MultiTable) (late : Times) (g : ℕ) : Prop where
  plain : StampedCorner D m g0 i (skipLate i p)
  lateCards : extra.validOn D (config i 3) r4 p4 (maxClock i m.widths) = true
  lateRows : late.goalM i m.outer 1 extra (poolRate g) = true
  fees : latePayable i p late = true

def poolTerms (g : ℕ) : Terms (14977/1000) where
  g := mgCorner
  h := poolMotion g
  gl := dgCorner
  hl := poolRate g
  gc := billCorner.gc
  gm := billCorner.gm
  gv := billCorner.gv
  hc := by
    unfold poolMotion
    split_ifs <;> constructor <;> norm_num [mhCorner1066,mhCorner1074,mhCorner1085,Projection.lens,topRate,Dual.V]
  hm := by
    unfold poolMotion
    split_ifs <;> norm_num [mhCorner1066,mhCorner1074,mhCorner1085,Projection.lens]
  limits := by unfold poolMotion; split_ifs <;> rfl
  amount := by unfold poolMotion; split_ifs <;> rfl
  hv := by
    unfold poolMotion poolRate
    split_ifs
    · convert okhCorner1066 using 1
      norm_num [Lens.cutoff,Projection.lens,topRate,mhCorner1066]
    · convert okhCorner1074 using 1
      norm_num [Lens.cutoff,Projection.lens,topRate,mhCorner1074]
    convert okhCorner1085 using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mhCorner1085]

variable {ι : Type} {I : Finset ι} {w t : ι → ℚ} {r : ι → Entry} {z : ι → ℚ}
variable {a : Lot} {i : Bin} {c : MultiTable} {d : DualRate} {s : Supply} {u : Times}

theorem blockReadyM (go : u.goalM i s 1 c d = true)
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

theorem blockFullM (hs : a.slot = 1) (late : i.stop ≤ a.stop)
    (hm : Mass I (fun x => (r x).h) (fun x => (r x).t) (value 215000) (value i.stop))
    (size : (∑ x ∈ I, (r x).h) ≤ 1532)
    (outer : ∀ {v W j}, s.has v W 1 j = true →
      AtMass I (fun x => (r x).h) (fun x => (r x).t) (value W) (value v))
    (paid : ∀ {v W j}, c.supports d v W j = true →
      AtMass {()} (block I (fun x => (r x).h))
        (Iris71.clock I (fun x => (r x).h) (fun x => (r x).t)) (value W) (value v))
    (go : u.goalM i s 1 c d = true) (ha : a.affords u.ranges = true) :
    a.Full I (fun x => row (r x) (z x) a.slot) :=
  poolFull hs late hm (le_mean hm.nonneg hm.lo) (blockReadyM go size outer paid) ha
end Iris71.Certificate.Corridor.Auction.Peak

end
