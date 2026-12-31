import ProximityPrize.SubmissionLower.Clerk7117
import ProximityPrize.SubmissionLower.TierLane7117
import ProximityPrize.SubmissionLower.LateCharge7117
import ProximityPrize.SubmissionLower.TierReady7117
import ProximityPrize.SubmissionLower.RangeBand7117
import ProximityPrize.SubmissionLower.FifthBalance7117
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 6000000
noncomputable section
namespace Iris71.Certificate.Corridor
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Geo.DivisorBox
open Iris71.Certificate.Ribbon.Store
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C h b₀ : ℕ}
local notation "unitC" => Atlas71.Physical.factor
def tightCorner (i : Bin) : Bool := decide (6700000 ≤ i.gap)
def tierRange (i : Bin) : ℕ × ℕ :=
  if i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.lo = 0 ∧ i.hi = 2200 then (0,11130545) else
  if i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.lo = 2200 ∧ i.hi = 3800 then (0,11130545) else
  if i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.lo = 3800 ∧ i.hi = 4600 then (0,11130545) else
  if i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.lo = 4600 ∧ i.hi = 5050 then (0,4445000) else
  if i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.lo = 5050 ∧ i.hi = 5350 then (0,4380000) else
  if i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.lo = 5350 ∧ i.hi = 5600 then (0,4380000) else
  if i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.lo = 5600 ∧ i.hi = 5800 then (0,4380000) else
  if i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.lo = 5800 ∧ i.hi = 5960 then (0,4380000) else
  if i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.lo = 5960 ∧ i.hi = 6120 then (0,4380000) else
  if i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.lo = 6120 ∧ i.hi = 6430 then (0,4380000) else
  if i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.lo = 6430 ∧ i.hi = 6915 then (0,4380000) else
  if i.gap = 6700000 ∧ i.stop = 4940000 ∧ i.lo = 6915 ∧ i.hi = 7731 then (0,4380000) else
  if i.gap = 6787516 then (4380000,4445000) else
  if i.gap = 7047516 ∧ i.stop = 4940000 ∧ i.lo = 4600 ∧ i.hi = 5050 then (4445000,11130545) else
  if i.gap = 7047516 ∧ i.stop = 5050000 ∧ i.lo = 5050 ∧ i.hi = 5600 then (4445000,4490000) else
  if i.gap = 7047516 ∧ i.stop = 5050000 ∧ i.lo = 5600 ∧ i.hi = 5800 then (4445000,4490000) else
  if i.gap = 7047516 ∧ i.stop = 5050000 ∧ i.lo = 5800 ∧ i.hi = 5960 then (4445000,4490000) else
  if i.gap = 7047516 ∧ i.stop = 5050000 ∧ i.lo = 5960 ∧ i.hi = 6120 then (4445000,4490000) else
  if i.gap = 7047516 ∧ i.stop = 5050000 ∧ i.lo = 6120 ∧ i.hi = 6320 then (4445000,4490000) else
  if i.gap = 7047516 ∧ i.stop = 5050000 ∧ i.lo = 6320 ∧ i.hi = 6660 then (4445000,4490000) else
  if i.gap = 7047516 ∧ i.stop = 5050000 ∧ i.lo = 6660 ∧ i.hi = 6915 then (4445000,4490000) else
  if i.gap = 7047516 ∧ i.stop = 5050000 ∧ i.lo = 6915 ∧ i.hi = 7220 then (4445000,4490000) else
  if i.gap = 7047516 ∧ i.stop = 5050000 ∧ i.lo = 7220 ∧ i.hi = 7707 then (4445000,4490000) else
  if i.gap = 7227516 then (4490000,4560000) else
  if i.gap = 7507516 then (4560000,4630000) else
  if i.gap = 7787516 then (4630000,11130545) else
  (0,11130545)

def CornerBands (i : Bin) {M : ℕ} (L : Layers (value M)) : Prop :=
  if tightCorner i then (MultiBand.slice M 2048 (tierRange i).1 (tierRange i).2).Covers L
  else ¬ Ticketed L (available feesNarrow5) 6700000
def cornerPaths (tight : Bool) : List (List Bin) :=
  if tight then [cby0U::tierTail0,cby0U::tierTail1,cby0U::tierTail2,cby0U::tierTail3,cby0U::tierTail4,cby0U::tierTail5] else [cb0::tailNeg]
theorem locateMore {L : Layers (value 11130545)} {i j : Bin} {fees : ℕ → ℕ → Prop} {l : List Bin}
    (a : Located N C L fees l i j)
    (sub : ∀ b ∈ l, b ∈ cb0::cornerLane) :
    Located N C L (Prices 3000000 (cb0::cornerLane)) (cb0::cornerLane) i j := by
  refine ⟨sub _ a.row,sub _ a.chosen,a.valid,a.valid',a.gap,a.stop,a.adjacent,a.lower,?_,a.upper⟩
  have hj := of_decide_eq_true (List.all_eq_true.mp
    (show (cb0::cornerLane).all (fun b => decide (b.gap+215100+3000000 ≤ 11130545)) = true from by decide +kernel)
    j (sub j a.chosen))
  refine ⟨1024,3000000,Or.inl ⟨rfl,rfl⟩,?_⟩
  exact start (r:={j with lo:=0}) L (by unfold Bin.first; exact decide_eq_true ⟨rfl,hj⟩)

structure CornerEvidence (N : Net Ω (Fin 5)) (C : ℕ) (L : Layers (value 11130545)) (i j : Bin) : Prop where
  located : Located N C L (Prices 3000000 (cb0::cornerLane)) (cb0::cornerLane) i j
  track : ∃ l ∈ cornerPaths (tightCorner i), i ∈ l ∧ j ∈ l
  band : CornerBands i L
  narrow : NarrowWhen (tightCorner i) N C j


variable {a b : ℕ} {L : Layers (value 11130545)}
def fitsTier (a b : ℕ) (i : Bin) : Bool :=
  tightCorner i && decide ((tierRange i).1 ≤ a ∧ b ≤ (tierRange i).2 ∧
    (i.gap+215100)*88024 < 7099*100000000 ∧
    (i.gap = 6700000 ∨ (53775 ≤ a ∧ a ≤ 11130545 ∧ 254*(i.gap+215100)+1024*2608804 ≤ 254*(4*a))))

theorem chargeTier {i : Bin} (valid : fitsTier a b i = true)
    (hr : Ticketed L (available feesNarrow5) 6700000)
    (ha : a ≠ 0 → Reserve L 256 (a-53775) 0) :
    Ticketed L (available feesNarrow5) i.gap ∧
      (i.gap = 6700000 ∨ Ticketed L (available feesLater) i.gap) := by
  simp only [fitsTier,Bool.and_eq_true,decide_eq_true_eq] at valid
  rcases valid.2.2.2.2 with he|⟨h₀,h₁,h₂⟩
  · exact ⟨he.symm ▸ hr, .inl he⟩
  have r := ha (by omega)
  exact ⟨(selectorYes h₀ h₁ h₂ r).1,.inr ⟨254,2608804,by unfold available; decide,ticketFrom256 r h₂⟩⟩

theorem bandTier {i : Bin} (valid : fitsTier a b i = true)
    (ha : (Band.mk 0 2048 a).Covers L) (hb : (Band.mk 2048 8192 (11130545-b)).Covers L) :
    tightCorner i = true ∧ CornerBands i L := by
  simp only [fitsTier,Bool.and_eq_true,decide_eq_true_eq] at valid
  refine ⟨valid.1, ?_⟩
  rw [CornerBands,valid.1,if_pos rfl]
  apply MultiBand.coversSlice.mpr
  exact ⟨Band.mono (b:=Band.mk 0 2048 a) rfl rfl valid.2.1 ha,Band.mono (b:=Band.mk 2048 8192 (11130545-b)) rfl rfl (Nat.sub_le_sub_left valid.2.2.1 _) hb⟩

theorem boundsTier {r : Bin} {l : List Bin} {L : Layers (value 11130545)}
    (m : Meter N h b₀ L) (pr : Presented N (3*h*b₀)) (hd : G ≤ b₀*(47*h)) (q : Weigh N G (3*h*b₀))
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
    (hr : Ticketed L (available feesNarrow5) 6700000)
    (head : r.lo = 0) (route : TierRoute 11130545 256 b r l)
    (paid : a ≠ 0 → Reserve L 256 (a-53775) 0)
    (low : (Band.mk 0 2048 a).Covers L) (high : (Band.mk 2048 8192 (11130545-b)).Covers L)
    (bound : b ≠ 11130545 → PrefixAtMost L 256 b)
    (ok : (r::l).all (fitsTier a b) = true)
    (part : (r::l).Sublist (cb0::cornerLane))
    (mem : r::l ∈ cornerPaths true) :
    ∃ i j, CornerEvidence N (3*h*b₀) L i j ∧
      Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  have hw : 3*h*b₀ ≤ b₀*(3*h) := by rw [Nat.mul_comm b₀]

  have pays (i) (hi : i ∈ r::l) := chargeTier (List.all_eq_true.mp ok i hi) hr paid
  obtain ⟨i,j,u⟩ := locateTier head (fun i hi => (pays i hi).1) route bound hL hR
  have ht := u.good
  have good := narrow5_peak ht
  obtain ⟨same,bands⟩ := bandTier (List.all_eq_true.mp ok i u.row) low high
  refine ⟨i,j,⟨locateMore u (fun _ h => part.subset h),?_,bands,?_⟩,?_⟩
  · rw [same]
    exact ⟨_,mem,u.row,u.chosen⟩
  · rw [same]
    intro F hf
    have cut := m.exclude good hw hf certifiedPeak_16
    rcases (pays j u.chosen).2 with he|later
    · have hs : value (j.gap+215100)*88024 < 6499 := by rw [he]; norm_num [value,rat]
      exact m.enhanced_exclude pr hs ht hf certifiedNarrow5 cut (by decide) (by decide)
    have hs := late_gate u.chosen (List.all_eq_true.mpr fun k hk => by
      have e := List.all_eq_true.mp ok k hk
      simp only [fitsTier,Bool.and_eq_true,decide_eq_true_eq] at e
      exact decide_eq_true e.2.2.2.1)
    exact m.late_exclude pr hs later hf lateNarrow5 cut (by decide) (by decide)
  rcases (pays j u.chosen).2 with he|later
  · have hs : value (j.gap+215100)*88024 < 6499 := by rw [he]; norm_num [value,rat]
    exact m.enhanced_bounded pr hs good hd chargesPeak q
  have hs := late_gate u.chosen (List.all_eq_true.mpr fun k hk => by
    have e := List.all_eq_true.mp ok k hk
    simp only [fitsTier,Bool.and_eq_true,decide_eq_true_eq] at e
    exact decide_eq_true e.2.2.2.1)
  exact m.late_bounded pr hs good later hd chargesPeak q

private theorem part0 : (cby0U::tierTail0).Sublist (cb0::cornerLane) :=
  .cons cb0 <| .cons cb1 <| .cons cb2 <| .cons cb3 <| .cons cb4 <| .cons cb5 <| .cons cb6 <| .cons cb7 <| .cons cb8 <| .cons cb9 <| .cons cb10 <| .cons cb11 <| .cons cb12 <| .cons cb13 <| .cons cb14 <| .cons cb15 <| .cons cb16 <| .cons_cons cby0U <| .cons_cons cby1U <| .cons_cons cby2A <| .cons_cons cby3_0U <| .cons cby3_2A <| .cons_cons cby4_0A <| .cons cby4_1A <| .cons cby4_2A <| .cons cby4_3A <| .cons cbm4_4A <| .cons cby4_5U <| .cons_cons cby5_0A <| .cons cby5_1A <| .cons_cons cby6_0A <| .cons cby6_1A <| .cons cby6_2A <| .cons cbm6_3A <| .cons_cons cby7_0A <| .cons cby7_1A <| .cons cby7_2A <| .cons_cons cby8_0A <| .cons cby8_1A <| .cons cby8_2A <| .cons cbl8_4A <| .cons cby9_1A <| .cons cby9_2A <| .cons cby9_3A <| .cons_cons cbm9_0A <| .cons cby9_5U <| .cons cby10_1A <| .cons cby11_1A <| .cons cbm11_3A <| .cons cbm11_2A <| .cons cbm11_4A <| .cons cby12_1A <| .cons cby12_5U <| .cons_cons cbm12_0U <| .cons cby13_1A <| .cons cby13_3A <| .cons cbm14_3A <| .cons cbm14_1A <| .cons cby14_2A <| .cons cbm14_4A <| .cons cby15_3A <| .cons cby15_5U <| .cons cbz30A <| .cons cbz60A <| .cons cbz40U <| .cons cbz10U <| .cons cbz20A <| .cons_cons cbz00U <| .cons cbz31A <| .cons cbz61A <| .cons cbz41U <| .cons cbz32A <| .cons cbz62A <| .cons cbz42U <| .cons cbz21U <| .cons cbz11U <| .cons cbz63U <| .cons cbz33U <| .slnil
private theorem certPath0 : (cby0U::tierTail0).all (fitsTier 0 4380000) = true := by decide +kernel
private theorem part1 : (cby0U::tierTail1).Sublist (cb0::cornerLane) :=
  .cons cb0 <| .cons cb1 <| .cons cb2 <| .cons cb3 <| .cons cb4 <| .cons cb5 <| .cons cb6 <| .cons cb7 <| .cons cb8 <| .cons cb9 <| .cons cb10 <| .cons cb11 <| .cons cb12 <| .cons cb13 <| .cons cb14 <| .cons cb15 <| .cons cb16 <| .cons_cons cby0U <| .cons_cons cby1U <| .cons_cons cby2A <| .cons_cons cby3_0U <| .cons cby3_2A <| .cons cby4_0A <| .cons_cons cby4_1A <| .cons cby4_2A <| .cons cby4_3A <| .cons cbm4_4A <| .cons cby4_5U <| .cons cby5_0A <| .cons_cons cby5_1A <| .cons cby6_0A <| .cons_cons cby6_1A <| .cons cby6_2A <| .cons cbm6_3A <| .cons cby7_0A <| .cons_cons cby7_1A <| .cons cby7_2A <| .cons cby8_0A <| .cons_cons cby8_1A <| .cons cby8_2A <| .cons cbl8_4A <| .cons_cons cby9_1A <| .cons cby9_2A <| .cons cby9_3A <| .cons cbm9_0A <| .cons cby9_5U <| .cons_cons cby10_1A <| .cons_cons cby11_1A <| .cons cbm11_3A <| .cons cbm11_2A <| .cons cbm11_4A <| .cons_cons cby12_1A <| .cons cby12_5U <| .cons cbm12_0U <| .cons_cons cby13_1A <| .cons cby13_3A <| .cons cbm14_3A <| .cons_cons cbm14_1A <| .cons cby14_2A <| .cons cbm14_4A <| .cons cby15_3A <| .cons cby15_5U <| .cons cbz30A <| .cons cbz60A <| .cons cbz40U <| .cons_cons cbz10U <| .cons cbz20A <| .cons cbz00U <| .cons cbz31A <| .cons cbz61A <| .cons cbz41U <| .cons cbz32A <| .cons cbz62A <| .cons cbz42U <| .cons cbz21U <| .cons_cons cbz11U <| .cons cbz63U <| .cons cbz33U <| .slnil
private theorem certPath1 : (cby0U::tierTail1).all (fitsTier 4380000 4445000) = true := by decide +kernel
private theorem part2 : (cby0U::tierTail2).Sublist (cb0::cornerLane) :=
  .cons cb0 <| .cons cb1 <| .cons cb2 <| .cons cb3 <| .cons cb4 <| .cons cb5 <| .cons cb6 <| .cons cb7 <| .cons cb8 <| .cons cb9 <| .cons cb10 <| .cons cb11 <| .cons cb12 <| .cons cb13 <| .cons cb14 <| .cons cb15 <| .cons cb16 <| .cons_cons cby0U <| .cons_cons cby1U <| .cons_cons cby2A <| .cons cby3_0U <| .cons_cons cby3_2A <| .cons cby4_0A <| .cons cby4_1A <| .cons_cons cby4_2A <| .cons cby4_3A <| .cons cbm4_4A <| .cons cby4_5U <| .cons cby5_0A <| .cons cby5_1A <| .cons cby6_0A <| .cons cby6_1A <| .cons_cons cby6_2A <| .cons cbm6_3A <| .cons cby7_0A <| .cons cby7_1A <| .cons_cons cby7_2A <| .cons cby8_0A <| .cons cby8_1A <| .cons_cons cby8_2A <| .cons cbl8_4A <| .cons cby9_1A <| .cons_cons cby9_2A <| .cons cby9_3A <| .cons cbm9_0A <| .cons cby9_5U <| .cons cby10_1A <| .cons cby11_1A <| .cons cbm11_3A <| .cons_cons cbm11_2A <| .cons cbm11_4A <| .cons cby12_1A <| .cons cby12_5U <| .cons cbm12_0U <| .cons cby13_1A <| .cons cby13_3A <| .cons cbm14_3A <| .cons cbm14_1A <| .cons_cons cby14_2A <| .cons cbm14_4A <| .cons cby15_3A <| .cons cby15_5U <| .cons cbz30A <| .cons cbz60A <| .cons cbz40U <| .cons cbz10U <| .cons_cons cbz20A <| .cons cbz00U <| .cons cbz31A <| .cons cbz61A <| .cons cbz41U <| .cons cbz32A <| .cons cbz62A <| .cons cbz42U <| .cons_cons cbz21U <| .cons cbz11U <| .cons cbz63U <| .cons cbz33U <| .slnil
private theorem certPath2 : (cby0U::tierTail2).all (fitsTier 4445000 4490000) = true := by decide +kernel
private theorem part3 : (cby0U::tierTail3).Sublist (cb0::cornerLane) :=
  .cons cb0 <| .cons cb1 <| .cons cb2 <| .cons cb3 <| .cons cb4 <| .cons cb5 <| .cons cb6 <| .cons cb7 <| .cons cb8 <| .cons cb9 <| .cons cb10 <| .cons cb11 <| .cons cb12 <| .cons cb13 <| .cons cb14 <| .cons cb15 <| .cons cb16 <| .cons_cons cby0U <| .cons_cons cby1U <| .cons_cons cby2A <| .cons cby3_0U <| .cons_cons cby3_2A <| .cons cby4_0A <| .cons cby4_1A <| .cons cby4_2A <| .cons_cons cby4_3A <| .cons cbm4_4A <| .cons cby4_5U <| .cons cby5_0A <| .cons cby5_1A <| .cons cby6_0A <| .cons cby6_1A <| .cons cby6_2A <| .cons_cons cbm6_3A <| .cons cby7_0A <| .cons cby7_1A <| .cons cby7_2A <| .cons cby8_0A <| .cons cby8_1A <| .cons cby8_2A <| .cons cbl8_4A <| .cons cby9_1A <| .cons cby9_2A <| .cons_cons cby9_3A <| .cons cbm9_0A <| .cons cby9_5U <| .cons cby10_1A <| .cons cby11_1A <| .cons_cons cbm11_3A <| .cons cbm11_2A <| .cons cbm11_4A <| .cons cby12_1A <| .cons cby12_5U <| .cons cbm12_0U <| .cons cby13_1A <| .cons_cons cby13_3A <| .cons_cons cbm14_3A <| .cons cbm14_1A <| .cons cby14_2A <| .cons cbm14_4A <| .cons_cons cby15_3A <| .cons cby15_5U <| .cons_cons cbz30A <| .cons cbz60A <| .cons cbz40U <| .cons cbz10U <| .cons cbz20A <| .cons cbz00U <| .cons_cons cbz31A <| .cons cbz61A <| .cons cbz41U <| .cons_cons cbz32A <| .cons cbz62A <| .cons cbz42U <| .cons cbz21U <| .cons cbz11U <| .cons cbz63U <| .cons_cons cbz33U <| .slnil
private theorem certPath3 : (cby0U::tierTail3).all (fitsTier 4490000 4560000) = true := by decide +kernel
private theorem part4 : (cby0U::tierTail4).Sublist (cb0::cornerLane) :=
  .cons cb0 <| .cons cb1 <| .cons cb2 <| .cons cb3 <| .cons cb4 <| .cons cb5 <| .cons cb6 <| .cons cb7 <| .cons cb8 <| .cons cb9 <| .cons cb10 <| .cons cb11 <| .cons cb12 <| .cons cb13 <| .cons cb14 <| .cons cb15 <| .cons cb16 <| .cons_cons cby0U <| .cons_cons cby1U <| .cons_cons cby2A <| .cons cby3_0U <| .cons_cons cby3_2A <| .cons cby4_0A <| .cons cby4_1A <| .cons cby4_2A <| .cons cby4_3A <| .cons_cons cbm4_4A <| .cons cby4_5U <| .cons cby5_0A <| .cons cby5_1A <| .cons cby6_0A <| .cons cby6_1A <| .cons cby6_2A <| .cons cbm6_3A <| .cons cby7_0A <| .cons cby7_1A <| .cons cby7_2A <| .cons cby8_0A <| .cons cby8_1A <| .cons cby8_2A <| .cons_cons cbl8_4A <| .cons cby9_1A <| .cons cby9_2A <| .cons cby9_3A <| .cons cbm9_0A <| .cons cby9_5U <| .cons cby10_1A <| .cons cby11_1A <| .cons cbm11_3A <| .cons cbm11_2A <| .cons_cons cbm11_4A <| .cons cby12_1A <| .cons cby12_5U <| .cons cbm12_0U <| .cons cby13_1A <| .cons cby13_3A <| .cons cbm14_3A <| .cons cbm14_1A <| .cons cby14_2A <| .cons_cons cbm14_4A <| .cons cby15_3A <| .cons cby15_5U <| .cons cbz30A <| .cons_cons cbz60A <| .cons cbz40U <| .cons cbz10U <| .cons cbz20A <| .cons cbz00U <| .cons cbz31A <| .cons_cons cbz61A <| .cons cbz41U <| .cons cbz32A <| .cons_cons cbz62A <| .cons cbz42U <| .cons cbz21U <| .cons cbz11U <| .cons_cons cbz63U <| .cons cbz33U <| .slnil
private theorem certPath4 : (cby0U::tierTail4).all (fitsTier 4560000 4630000) = true := by decide +kernel
private theorem part5 : (cby0U::tierTail5).Sublist (cb0::cornerLane) :=
  .cons cb0 <| .cons cb1 <| .cons cb2 <| .cons cb3 <| .cons cb4 <| .cons cb5 <| .cons cb6 <| .cons cb7 <| .cons cb8 <| .cons cb9 <| .cons cb10 <| .cons cb11 <| .cons cb12 <| .cons cb13 <| .cons cb14 <| .cons cb15 <| .cons cb16 <| .cons_cons cby0U <| .cons_cons cby1U <| .cons_cons cby2A <| .cons cby3_0U <| .cons_cons cby3_2A <| .cons cby4_0A <| .cons cby4_1A <| .cons cby4_2A <| .cons cby4_3A <| .cons cbm4_4A <| .cons_cons cby4_5U <| .cons cby5_0A <| .cons cby5_1A <| .cons cby6_0A <| .cons cby6_1A <| .cons cby6_2A <| .cons cbm6_3A <| .cons cby7_0A <| .cons cby7_1A <| .cons cby7_2A <| .cons cby8_0A <| .cons cby8_1A <| .cons cby8_2A <| .cons cbl8_4A <| .cons cby9_1A <| .cons cby9_2A <| .cons cby9_3A <| .cons cbm9_0A <| .cons_cons cby9_5U <| .cons cby10_1A <| .cons cby11_1A <| .cons cbm11_3A <| .cons cbm11_2A <| .cons cbm11_4A <| .cons cby12_1A <| .cons_cons cby12_5U <| .cons cbm12_0U <| .cons cby13_1A <| .cons cby13_3A <| .cons cbm14_3A <| .cons cbm14_1A <| .cons cby14_2A <| .cons cbm14_4A <| .cons cby15_3A <| .cons_cons cby15_5U <| .cons cbz30A <| .cons cbz60A <| .cons_cons cbz40U <| .cons cbz10U <| .cons cbz20A <| .cons cbz00U <| .cons cbz31A <| .cons cbz61A <| .cons_cons cbz41U <| .cons cbz32A <| .cons cbz62A <| .cons_cons cbz42U <| .cons cbz21U <| .cons cbz11U <| .cons cbz63U <| .cons cbz33U <| .slnil
private theorem certPath5 : (cby0U::tierTail5).all (fitsTier 4630000 11130545) = true := by decide +kernel
private theorem partNeg : (cb0::tailNeg).Sublist (cb0::cornerLane) :=
  .cons_cons cb0 <| .cons_cons cb1 <| .cons_cons cb2 <| .cons_cons cb3 <| .cons_cons cb4 <| .cons_cons cb5 <| .cons_cons cb6 <| .cons_cons cb7 <| .cons_cons cb8 <| .cons_cons cb9 <| .cons_cons cb10 <| .cons_cons cb11 <| .cons_cons cb12 <| .cons_cons cb13 <| .cons_cons cb14 <| .cons_cons cb15 <| .cons_cons cb16 <| .cons cby0U <| .cons cby1U <| .cons cby2A <| .cons cby3_0U <| .cons cby3_2A <| .cons cby4_0A <| .cons cby4_1A <| .cons cby4_2A <| .cons cby4_3A <| .cons cbm4_4A <| .cons cby4_5U <| .cons cby5_0A <| .cons cby5_1A <| .cons cby6_0A <| .cons cby6_1A <| .cons cby6_2A <| .cons cbm6_3A <| .cons cby7_0A <| .cons cby7_1A <| .cons cby7_2A <| .cons cby8_0A <| .cons cby8_1A <| .cons cby8_2A <| .cons cbl8_4A <| .cons cby9_1A <| .cons cby9_2A <| .cons cby9_3A <| .cons cbm9_0A <| .cons cby9_5U <| .cons cby10_1A <| .cons cby11_1A <| .cons cbm11_3A <| .cons cbm11_2A <| .cons cbm11_4A <| .cons cby12_1A <| .cons cby12_5U <| .cons cbm12_0U <| .cons cby13_1A <| .cons cby13_3A <| .cons cbm14_3A <| .cons cbm14_1A <| .cons cby14_2A <| .cons cbm14_4A <| .cons cby15_3A <| .cons cby15_5U <| .cons cbz30A <| .cons cbz60A <| .cons cbz40U <| .cons cbz10U <| .cons cbz20A <| .cons cbz00U <| .cons cbz31A <| .cons cbz61A <| .cons cbz41U <| .cons cbz32A <| .cons cbz62A <| .cons cbz42U <| .cons cbz21U <| .cons cbz11U <| .cons cbz63U <| .cons cbz33U <| .slnil
theorem boundsCorner {L : Layers (value 11130545)}
    (m : Meter N h b₀ L) (pr : Presented N (3*h*b₀)) (hd : G ≤ b₀*(47*h)) (q : Weigh N G (3*h*b₀))
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L) :
    ∃ i j, CornerEvidence N (3*h*b₀) L i j ∧
      Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  have hw : 3*h*b₀ ≤ b₀*(3*h) := by rw [Nat.mul_comm b₀]
  by_cases hr : Ticketed L (available feesNarrow5) 6700000
  · have clean := MultiBand.coversSlice.mp (MultiBand.startSlice L (show 2048 ≤ 8192 by decide))
    by_cases left1 : Reserve L 256 (4380000-53775) 0
    case neg =>
      obtain ⟨upper,ceil⟩ := selectorNo (m:=4380000) (by decide) (by decide) left1
      exact boundsTier m pr hd q hL hR hr rfl pathTier0 (fun h => False.elim (h rfl)) clean.1 ceil (fun _ => upper)
        certPath0 part0 (List.Mem.head _)
    have floor1 : (Band.mk 0 2048 4380000).Covers L :=
      (selectorYes (m:=4380000) (g:=6787516) (by decide) (by decide) (by decide) left1).2
    by_cases left2 : Reserve L 256 (4445000-53775) 0
    case neg =>
      obtain ⟨upper,ceil⟩ := selectorNo (m:=4445000) (by decide) (by decide) left2
      exact boundsTier m pr hd q hL hR hr rfl pathTier1 (fun _ => left1) floor1 ceil (fun _ => upper)
        certPath1 part1 (List.Mem.tail _ (List.Mem.head _))
    have floor2 : (Band.mk 0 2048 4445000).Covers L :=
      (selectorYes (m:=4445000) (g:=7047516) (by decide) (by decide) (by decide) left2).2
    by_cases left3 : Reserve L 256 (4490000-53775) 0
    case neg =>
      obtain ⟨upper,ceil⟩ := selectorNo (m:=4490000) (by decide) (by decide) left3
      exact boundsTier m pr hd q hL hR hr rfl pathTier2 (fun _ => left2) floor2 ceil (fun _ => upper)
        certPath2 part2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have floor3 : (Band.mk 0 2048 4490000).Covers L :=
      (selectorYes (m:=4490000) (g:=7227516) (by decide) (by decide) (by decide) left3).2
    by_cases left4 : Reserve L 256 (4560000-53775) 0
    case neg =>
      obtain ⟨upper,ceil⟩ := selectorNo (m:=4560000) (by decide) (by decide) left4
      exact boundsTier m pr hd q hL hR hr rfl pathTier3 (fun _ => left3) floor3 ceil (fun _ => upper)
        certPath3 part3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have floor4 : (Band.mk 0 2048 4560000).Covers L :=
      (selectorYes (m:=4560000) (g:=7507516) (by decide) (by decide) (by decide) left4).2
    by_cases left5 : Reserve L 256 (4630000-53775) 0
    case neg =>
      obtain ⟨upper,ceil⟩ := selectorNo (m:=4630000) (by decide) (by decide) left5
      exact boundsTier m pr hd q hL hR hr rfl pathTier4 (fun _ => left4) floor4 ceil (fun _ => upper)
        certPath4 part4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    have floor5 : (Band.mk 0 2048 4630000).Covers L :=
      (selectorYes (m:=4630000) (g:=7787516) (by decide) (by decide) (by decide) left5).2
    exact boundsTier m pr hd q hL hR hr rfl pathTier5 (fun _ => left5) floor5 clean.2
      (fun h => False.elim (h rfl)) certPath5 part5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  obtain ⟨i,j,a⟩ := locate firstCorner routeNeg hL hR
  have ht : Ticketed L (available feesNarrow) j.gap :=
    from_prices (by decide +kernel) (by decide +kernel) a.good
  have good : Ticketed L (available feesPeak) j.gap :=
    from_prices (by decide +kernel) (by decide +kernel) a.good
  have hs := gate_of_chosen a.chosen (by decide +kernel)
  have same : tightCorner i = false := of_decide_eq_true (List.all_eq_true.mp
    (show (cb0::tailNeg).all (fun r => decide (tightCorner r = false)) = true from by decide +kernel) i a.row)
  refine ⟨i,j,⟨locateMore a (fun _ h => partNeg.subset h),?_,?_,?_⟩,
      m.enhanced_bounded pr hs good hd chargesPeak q⟩
  · rw [same]
    exact ⟨_,List.Mem.head _,a.row,a.chosen⟩
  · simpa only [CornerBands,same,if_true,if_false,Bool.false_eq_true] using hr
  rw [same]
  intro F hf
  have cut := m.exclude good hw hf certifiedPeak_16
  exact m.enhanced_exclude pr hs ht hf certifiedNarrow cut (by decide) (by decide)
end Iris71.Certificate.Corridor
end
