import ProximityPrize.SubmissionLower.CornerLines16
import ProximityPrize.SubmissionLower.CornerFence16
import ProximityPrize.SubmissionLower.PeakSupport7114
import ProximityPrize.SubmissionLower.CornerBooks0
import ProximityPrize.SubmissionLower.CornerBooks1
import ProximityPrize.SubmissionLower.CornerBooks2
import ProximityPrize.SubmissionLower.CornerBooks3
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical

open Iris71.Census Iris71.Link Iris71.Dual
def venueCorner (i : Bin) : Concert :=
  if i.lo = 0 then cellC0 else
  if i.lo = 2200 then cellC1 else
  if i.lo = 3800 then cellC2 else
  if i.lo = 4600 then cellC3 else
  if i.lo = 5050 then cellC4 else
  if i.lo = 5350 then cellC5 else
  if i.lo = 5600 then cellC6 else
  if i.lo = 5800 then cellC7 else
  if i.lo = 5960 then cellC8 else
  if i.lo = 6120 then cellC9 else
  if i.lo = 6320 then cellC10 else
  if i.lo = 6540 then cellC11 else
  if i.lo = 6780 then cellC12 else
  if i.lo = 7050 then cellC13 else
  cellC14
def saleCorner (i : Bin) : Scheme :=
  if i.lo = 0 then lotsC0 else
  if i.lo = 2200 then lotsC1 else
  if i.lo = 3800 then lotsC2 else
  if i.lo = 4600 then lotsC3 else
  if i.lo = 5050 then lotsC4 else
  if i.lo = 5350 then lotsC5 else
  if i.lo = 5600 then lotsC6 else
  if i.lo = 5800 then lotsC7 else
  if i.lo = 5960 then lotsC8 else
  if i.lo = 6120 then lotsC9 else
  if i.lo = 6320 then lotsC10 else
  if i.lo = 6540 then lotsC11 else
  if i.lo = 6780 then lotsC12 else
  if i.lo = 7050 then lotsC13 else
  lotsC14
structure ReadyCorner (i : Bin) : Prop where
  good : Certified (venueCorner i)
  sale_eq : (venueCorner i).core.sheet.rate = saleCorner i
  high : (venueCorner i).core.sheet.law.hi = i.hi
  stop : (venueCorner i).stop = i.stop

structure TermsCheckedCorner (b : QuotePanel) : Prop where
  ok : b.well = true
  lines : CornerLines.Ready b.sheet.law (14974/1000)
  frame : Sheets.GoodFrame b.sheet.law.phase (14974/1000)
  upper : b.sheet.law.hi ≤ 8420
  initial : 11026 ≤ b.sheet.law.phase.L₀
  side : 30932 ≤ b.sheet.law.phase.L
  base : 2*(59900+11026) ≤ b.sheet.law.phase.L₂

def SpecsCorner (i : Bin) := Numbers72 (venueCorner i).core.sheet.law ∧ Ends72 (venueCorner i).panel
def LastCorner (i : Bin) : Prop :=
  let s := (venueCorner i).core.sheet
  (s.row s.n).C ≤ 1200*unit ∧ (s.row s.n).G ≤ 620*unit ∧
  (s.row s.n).H ≤ 595*unit ∧ (s.row s.n).J ≤ 595*unit
def EnrolledCorner (i : Bin) : Prop := ∃ m g0, StampedCorner m g0 i (venueCorner i).core.sheet
private theorem prependCorner {F : Bin → Prop} {i : Bin} {l : List Bin}
    (h : F i) (t : ∀ j ∈ l, F j) : ∀ j ∈ i::l, F j := by
  intro j hj
  rcases List.mem_cons.mp hj with hj|hj
  · exact hj.symm ▸ h
  exact t j hj
theorem all_readyCorner : ∀ i ∈ cb0 :: cornerLane, ReadyCorner i := by
  exact
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb0) ⟨sealC0,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb1) ⟨sealC1,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb2) ⟨sealC2,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb3) ⟨sealC3,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb4) ⟨sealC4,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb5) ⟨sealC5,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb6) ⟨sealC6,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb7) ⟨sealC7,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb8) ⟨sealC8,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb9) ⟨sealC9,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb10) ⟨sealC10,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb11) ⟨sealC11,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb12) ⟨sealC12,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb13) ⟨sealC13,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb14) ⟨sealC14,rfl,rfl,rfl⟩ <|
    fun _ h => by simp at h
theorem all_termsCorner : ∀ i ∈ cb0 :: cornerLane, TermsCheckedCorner (venueCorner i).panel := by
  exact
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb0) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb1) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb2) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb3) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb4) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb5) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb6) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb7) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb8) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb9) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb10) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb11) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb12) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb13) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb14) (by constructor <;> decide +kernel) <|
    fun _ h => by simp at h
theorem specsCorner : ∀ i ∈ cb0 :: cornerLane, SpecsCorner i := by
  exact
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb0) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb1) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb2) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb3) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb4) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb5) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb6) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb7) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb8) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb9) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb10) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb11) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb12) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb13) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb14) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    fun _ h => by simp at h
theorem lastCorner : ∀ i ∈ cb0 :: cornerLane, LastCorner i := by
  exact
    prependCorner (F:=fun i => LastCorner i) (i:=cb0) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb1) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb2) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb3) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb4) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb5) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb6) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb7) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb8) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb9) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb10) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb11) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb12) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb13) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb14) (by unfold LastCorner;dsimp only;decide +kernel) <|
    fun _ h => by simp at h
theorem layoutsCorner : ∀ i ∈ cb0 :: cornerLane, CornerLayout (venueCorner i) := by
  exact
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb0) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb1) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb2) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb3) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb4) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb5) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb6) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb7) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb8) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb9) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb10) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb11) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb12) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb13) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb14) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    fun _ h => by simp at h
theorem enrolledCorner : ∀ i ∈ cb0 :: cornerLane, EnrolledCorner i := by
  exact
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb0) ⟨pkgC0,g0C0,verifiedC0⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb1) ⟨pkgC1,g0C1,verifiedC1⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb2) ⟨pkgC2,g0C2,verifiedC2⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb3) ⟨pkgC3,g0C3,verifiedC3⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb4) ⟨pkgC4,g0C4,verifiedC4⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb5) ⟨pkgC5,g0C5,verifiedC5⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb6) ⟨pkgC6,g0C6,verifiedC6⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb7) ⟨pkgC7,g0C7,verifiedC7⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb8) ⟨pkgC8,g0C8,verifiedC8⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb9) ⟨pkgC9,g0C9,verifiedC9⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb10) ⟨pkgC10,g0C10,verifiedC10⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb11) ⟨pkgC11,g0C11,verifiedC11⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb12) ⟨pkgC12,g0C12,verifiedC12⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb13) ⟨pkgC13,g0C13,verifiedC13⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb14) ⟨pkgC14,g0C14,verifiedC14⟩ <|
    fun _ h => by simp at h
theorem physicalCorner : ∀ i ∈ cb0 :: cornerLane, Edge72.Pass 0 (venueCorner i).panel := by
  exact
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb0) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb1) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb2) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb3) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb4) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb5) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb6) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb7) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb8) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb9) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb10) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb11) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb12) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb13) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb14) (by decide +kernel) <|
    fun _ h => by simp at h
theorem auctionOkCorner : (cb0::cornerLane).all (fun i => legal (saleCorner i) i.hi (Settlement.cornerCost i)) = true := by decide +kernel
theorem quotesCorner {i : Bin} (hi : i ∈ cb0::cornerLane) {e : Entry} {z : ℚ}
    (h : Classified (venueCorner i) e z) :
    ∃ x : Quote, Applies x e z ∧ 10000000000000000 ≤ score x (saleCorner i) := by
  rw [← (all_readyCorner i hi).sale_eq]
  exact (all_readyCorner i hi).good.award h
variable {N : Net Ω (Fin 5)} {G C h : ℕ} {L : Layers (value 11360328)}
variable {g : Decoders} {w : K} {t : Finset K} {i j : Bin}

theorem serviceCorner (pk : Packet72 g w t h) (lo : 1031 ≤ h) (hi : h ≤ 1165)
    (s : Selection N G C (14974/1000) L 5135242 (cb0::cornerLane) i j) :
    Service g w t N C i j (14974/1000) (venueCorner i).panel := by
  let p := (venueCorner i).panel
  have u : TermsCheckedCorner p := all_termsCorner i s.located.row
  have hh : p.sheet.law.hi = i.hi := (all_readyCorner i s.located.row).high
  have hj : jetCeiling71 h = 11026 := by simp [jetCeiling71,hi]
  have tune : Tuning72 p.sheet.law.phase h := by
    have := u.base
    refine ⟨by omega,by omega,?_,?_,by omega⟩
    · rw [hj];exact u.initial
    simpa only [jetFrame72,if_pos hi] using u.side
  refine ⟨CornerLines.pricedList pk (by omega) (by omega) s hh u.lines,?_⟩
  intro c J hj hd Γ hg hon e r hr he
  unfold Children.samples Children.loss
  rw [if_pos hd]
  exact Sheets.surfacePayPeak s c hj hd (hh.symm.trans_le u.upper) (by decide) hr he pk tune
    (Sheets.frame u.frame) hg hon
theorem TermsCheckedCorner.tuning {p : QuotePanel} {h : ℕ} (u : TermsCheckedCorner p)
    (lo : 1031 ≤ h) (hi : h ≤ 1165) : Tuning72 p.sheet.law.phase h := by
  have hj : jetCeiling71 h = 11026 := by simp [jetCeiling71,hi]
  have := u.base
  refine ⟨by omega,by omega,?_,?_,by omega⟩
  · rw [hj];exact u.initial
  simpa only [jetFrame72,if_pos hi] using u.side
end Iris71.Certificate.Corridor.Auction.Peak
end
end
