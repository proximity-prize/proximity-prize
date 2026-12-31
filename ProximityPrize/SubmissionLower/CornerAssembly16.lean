import ProximityPrize.SubmissionLower.CornerLines16
import ProximityPrize.SubmissionLower.PeakRedeem7114
import ProximityPrize.SubmissionLower.CornerBooks1
import ProximityPrize.SubmissionLower.CornerBooks3
import ProximityPrize.SubmissionLower.PeakLegacy7114

section PackCornerVenues16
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
  initial : 11084 ≤ b.sheet.law.phase.L₀
  side : 30932 ≤ b.sheet.law.phase.L
  base : 2*(59868+11084) ≤ b.sheet.law.phase.L₂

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
private theorem weightCorner : ((30932:ℕ):ℚ) ≤ ((267816:ℕ):ℚ)*Plane.a θ :=
  (by norm_num : ((30932:ℕ):ℚ) ≤ ((30996:ℕ):ℚ)).trans weightPeak
theorem specsCorner : ∀ i ∈ cb0 :: cornerLane, SpecsCorner i := by
  exact
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb0) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightCorner⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb1) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightCorner⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb2) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightCorner⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb3) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightCorner⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb4) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightCorner⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb5) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightCorner⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb6) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightCorner⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb7) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightCorner⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb8) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightCorner⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb9) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightCorner⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb10) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightCorner⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb11) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightCorner⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb12) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightCorner⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb13) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightCorner⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb14) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightCorner⟩,by decide +kernel⟩ <|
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

theorem serviceCorner (pk : Packet72 g w t h) (lo : 1070 ≤ h) (hi : h ≤ 1081)
    (s : Selection N G C (14974/1000) L 5135242 (cb0::cornerLane) i j) :
    Service g w t N C i j (14974/1000) (venueCorner i).panel := by
  let p := (venueCorner i).panel
  have u : TermsCheckedCorner p := all_termsCorner i s.located.row
  have hh : p.sheet.law.hi = i.hi := (all_readyCorner i s.located.row).high
  have hj : jetCeiling71 h = 11084 := by simp [jetCeiling71, show h ≤ 1208 by omega]
  have tune : Tuning72 p.sheet.law.phase h := by
    have := u.base
    refine ⟨by omega,by omega,?_,?_,by omega⟩
    · rw [hj];exact u.initial
    simpa only [jetFrame72,if_pos hi] using u.side
  refine ⟨CornerLines.pricedList pk (by omega) (by omega) s hh u.lines,?_⟩
  intro c J hj hd Γ hg hon e r hr he
  unfold Children.samples Children.loss
  rw [if_pos hd]
  exact Sheets.surfacePay s c hj hd (hh.symm.trans_le u.upper) (by decide) hr he pk tune
    (Sheets.frame u.frame) hg hon
theorem TermsCheckedCorner.tuning {p : QuotePanel} {h : ℕ} (u : TermsCheckedCorner p)
    (lo : 1070 ≤ h) (hi : h ≤ 1081) : Tuning72 p.sheet.law.phase h := by
  have hj : jetCeiling71 h = 11084 := by simp [jetCeiling71, show h ≤ 1208 by omega]
  have := u.base
  refine ⟨by omega,by omega,?_,?_,by omega⟩
  · rw [hj];exact u.initial
  simpa only [jetFrame72,if_pos hi] using u.side
end Iris71.Certificate.Corridor.Auction.Peak
end
end
end PackCornerVenues16

section PackCornerAssembly16
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling.Tuned
open MvPolynomial (degreeOf)
open scoped Classical
variable {N : Net Ω (Fin 5)} {C h : ℕ} {g : Decoders} {w : K}
variable {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin} {F : R} {Q : Motion}

private theorem linear_shape16 (hy : Q.Y = halfTop) (hg : Q.gain ≤ 1039/1000)
    (h₂ : degreeOf 2 F ≠ 0) (hs : firstProjection.lens.magnitude F / Q.Y < Q.gain) :
    wt (jetF slots) F ≤ 1 ∧ wt (idxF slots) F = 2 ∧ wt (seedF slots 1) F ≤ 1 := by
  have h := (div_lt_iff₀ Q.degree).mp (hs.trans_le hg)
  rw [hy] at h
  change 3/4 * intrinsic F +
    (wt (seedF slots 1) F:ℚ)*88024/(4*((276799:ℕ)+1:ℚ)) < 1039/1000 * halfTop at h
  norm_num [halfTop] at h
  have ht := (mul_le_mul_of_nonneg_left
    (show (1:ℚ) ≤ degreeOf 2 F by exact_mod_cast Nat.pos_of_ne_zero h₂)
    (show (0:ℚ) ≤ topRate by norm_num [topRate])).trans (high_factor F)
  unfold topRate at ht
  have hb : (0:ℚ) ≤ wt (seedF slots 1) F := Nat.cast_nonneg _
  have hx := Lens.linear_jet h₂ (show intrinsic F < 109/100 * topRate by
    unfold topRate
    linarith only [hb,h])
  refine ⟨hx, le_antisymm ?_ ?_, ?_⟩
  · apply Finset.sup_le
    intro d hd
    have hu := (Finset.le_sup (f:=jetF slots) hd).trans hx
    change d 0 + d 1 + d 2 ≤ 1 at hu
    change d 1 + 2*d 2 ≤ 2
    omega
  · have ha := Nat.pos_of_ne_zero h₂
    obtain ⟨d,hd,he⟩ := Finset.exists_mem_eq_sup F.support
      (show F.support.Nonempty from by
        by_contra hz
        rw [Finset.not_nonempty_iff_eq_empty] at hz
        simp [MvPolynomial.degreeOf_eq_sup,hz] at h₂) (fun d => d 2)
    rw [MvPolynomial.degreeOf_eq_sup,he] at ha
    refine le_trans ?_ (Finset.le_sup (f:=idxF slots) hd)
    change 2 ≤ d 1 + 2*d 2
    omega
  · by_contra! hc
    have hf : (2:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast Nat.succ_le_of_lt hc
    linarith only [ht,hf,h]

private theorem linear_size16 (p : Agreement g w Γ h) (hu : h ≤ 1229)
    (hm : ¬ Fixed F) (hf : SmallFactor F)
    (hx : wt (jetF slots) F ≤ 1) (hy : wt (idxF slots) F = 2)
    (hb : wt (seedF slots 1) F ≤ 1) (hsub : Δ ⊆ Γ)
    (hz : ∀ z ∈ Δ, MvPolynomial.aeval (point g w z) F = 0) :
    Δ.card ≤ 1002000000000000 := by
  obtain ⟨r,U,V,F₀,a,hc,hw,hd⟩ := p
  have ha := ((box_mem slots).mp hf).2.2 0
  change wt (seedF slots 0) F ≤ 3611999 at ha
  have he : 0 < wt (seedF slots 0) F + 2130706433 * wt (seedF slots 1) F := by
    rw [seed_wt,seed_wt]
    change 0 < degreeOf 3 F + 2130706433*degreeOf 4 F
    unfold Iris71.Geo.Fixed at hm
    omega
  have hg : ∀ z ∈ Δ, (g z).natDegree ≤ 132300 := by
    intro z h
    have := hc.degree z (hsub h)
    omega
  have hs := Iris71.Geo.linear_card Δ r g w F (wt (seedF slots 0) F)
    (wt (seedF slots 1) F) le_rfl le_rfl (by omega) he hx hy hz
    (hc.inj.mono (show (Δ : Set K) ⊆ Γ from fun _ h => hsub h))
    hg (fun z h => by have := hw z (hsub h); omega)
  omega

/-- Sponsors sharing a linear equation are charged once for the union of their labels. -/
theorem Regular.linear_rebate16 (q : Regular N C i j g w Γ Δ cut)
    (p : Agreement g w Γ h) (hu : h ≤ 1229)
    (hy : Q.Y = halfTop) (hg : Q.gain ≤ 1039/1000)
    (he : 14974/1000 ≤ Q.E) (hv : Q.V = Dual.V)
    (E : ℚ) (pick : Ideal R → Dual.Family) (weights : Ideal R → ℚ)
    (U : Finset (Ideal R)) (hU : U ⊆ sponsors N C i Δ cut)
    (cost : ∀ P ∈ U, 303/10000 * weights P ≤ (registerRow N C i E Δ cut pick P).N) :
    ∀ F : R, Prime F → ¬Fixed F → SmallFactor F → degreeOf 2 F ≠ 0 →
      Q.Y ≤ firstProjection.lens.magnitude F →
      firstProjection.lens.magnitude F / Q.Y < Q.gain →
      firstProjection.lens.magnitude F / Q.Y < firstProjection.lens.cutoff Q →
      ∀ I ⊆ U, (∀ P ∈ I, F ∈ id P ∧ weights P ≠ 0) →
      (∑ P ∈ I, weights P) ≤ 2 * Q.E * Q.V * Q.Y ^ 2 := by
  intro F _ hm hf h₂ _ hq _ I hI hi
  obtain ⟨hx,ho,ht⟩ := linear_shape16 hy hg h₂ hq
  let map₀ := home N C i cut
  let B := I.biUnion (fiber Δ map₀)
  have hb : B ⊆ Γ := by
    intro x hx
    obtain ⟨_,_,he⟩ := mem_biUnion.mp hx
    exact q.sub (fiber_mem.mp he).1
  have hz : ∀ x ∈ B, MvPolynomial.aeval (point g w x) F = 0 := by
    intro x hx
    obtain ⟨P,hP,he⟩ := mem_biUnion.mp hx
    exact q.sponsors_on (P:=P) x he F (hi P hP).1
  have hsize := linear_size16 p hu hm hf hx ho ht hb hz
  have size : (∑ P ∈ I, (registerRow N C i E Δ cut pick P).N) ≤ (B.card:ℚ)/Settlement.scale := by
    unfold B map₀
    rw [card_biUnion (fiber_disjoint _ _ _),Nat.cast_sum,Finset.sum_div]
    exact sum_le_sum fun _ _ => netSamples_le _ _
  have lower : (303/10000:ℚ)*(∑ P ∈ I, weights P) ≤ (B.card:ℚ)/Settlement.scale := by
    rw [Finset.mul_sum]
    exact le_trans (sum_le_sum fun P hp => cost P (hI hp)) size
  have upper : (B.card:ℚ) ≤ 1002000000000000 := by exact_mod_cast hsize
  rw [hv,hy]
  unfold Dual.V halfTop
  unfold Settlement.scale at lower
  linarith only [he,lower,upper]

end Iris71.Certificate.Corridor.Section
end

noncomputable section

namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling.Tuned
open MvPolynomial (degreeOf)
open scoped Classical
variable {N : Net Ω (Fin 5)} {C h : ℕ} {g : Decoders} {w : K}
variable {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin} {P : Ideal R} {Q : Motion}
theorem Regular.full_rebate16 (q : Regular N C i j g w Γ Δ cut)
    (p : Agreement g w Γ h) (hu : h ≤ 1229)
    (hy : Q.Y = halfTop) (hg : Q.gain ≤ 1039/1000)
    (he : 14974/1000 ≤ Q.E) (hv : Q.V = Dual.V)
    (E : ℚ) (pick : Ideal R → Dual.Family) (weights : Ideal R → ℚ)
    (hp : P ∈ sponsors N C i Δ cut)
    (cost : 303/10000 * weights P ≤ (registerRow N C i E Δ cut pick P).N)
    (cls : Iris71.Geo.Classified .full P) :
    firstProjection.lens.Rebates Q {P} id weights := by
  intro F prime hm hb hlo hq hc I hI hi
  by_cases h₂ : degreeOf 2 F = 0
  · rcases I.eq_empty_or_nonempty with h | ⟨A,ha⟩
    · rw [h,sum_empty]
      have h₁ := zero_lt_one.trans Q.heavy
      have h₂ := Q.volume
      positivity
    have ha' : A = P := mem_singleton.mp (hI ha)
    subst A
    have lower := full_magnitude cls prime.ne_zero (hi P ha).1 h₂
    exact (((div_lt_iff₀ Q.degree).mp (hq.trans_le hg)).not_ge (by rw [hy];exact lower)).elim
  exact q.linear_rebate16 p hu hy hg he hv E pick weights {P}
    (singleton_subset_iff.mpr hp) (by intro P' hp'; rw [Finset.mem_singleton] at hp'; subst P'; exact cost)
    F prime hm hb h₂ hlo hq hc I hI hi
end Iris71.Certificate.Corridor.Section
end

set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}


theorem corner_screen : checkList (cb0::cornerLane) 11360328 14974 = true := by decide +kernel
structure CornerReport (N : Net Ω (Fin 5)) (C : ℕ) (L : Layers (value 11360328))
    (i : Bin) (Γ : Finset K) (cut : K → Ideal R) where
  kept : Finset K
  sub : kept ⊆ keepOnly N C i Γ cut
  pick : Ideal R → Dual.Family
  active : Ideal R → Bool
  z : Ideal R → ℚ
  debit : remain (940/1000) N C i Γ cut (∑ P ∈ sponsors N C i kept cut, (registerRow N C i (14974/1000) kept cut pick P).N)
  reg : Register N C (14974/1000) i (sponsors N C i kept cut) active (registerRow N C i (14974/1000) kept cut pick)
  src : FourSources Interval.billCorner N C L i (sponsors N C i kept cut) (registerRow N C i (14974/1000) kept cut pick)
  grid : ∀ a ∈ (Peak.saleCorner i).lots, GridBound (sponsors N C i kept cut)
    (fun P => Peak.row (registerRow N C i (14974/1000) kept cut pick P) (z P) a.slot) a
  classified : ∀ P ∈ sponsors N C i kept cut, Peak.Classified (Peak.venueCorner i)
    (registerRow N C i (14974/1000) kept cut pick P) (z P)
end Iris71.Certificate.Corridor.Section
end

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
def CornerReported : Prop :=
  ∀ {g w t h m}, Ruling.Tuned.Agreement g w t h → 264940000000000000 = t.card →
    1070 ≤ h → h ≤ 1081 → 719 ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {c : ℕ} {N : Net Ω (Fin 5)} {tab : Layers (value 11360328)} {i j : Bin},
    Selection N (c*14974) (c*1000) (14974/1000) tab 5135242 (cb0::cornerLane) i j →
    (Settlement.mkFrame 11360328 14974 i j).safe (Settlement.cornerCost i) →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    ∀ cut, Assignment N (c*1000) (gateTime j) g w t cut → Nonempty (CornerReport N (c*1000) tab i t cut)

end Atlas71.Physical.Mixed.Numeric
end
end
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}


structure CornerAllocation (N : Net Ω (Fin 5)) (C : ℕ) (L : Layers (value 11360328))
    (i : Bin) (Γ : Finset K) (cut : K → Ideal R) where
  kept : Finset K
  full : kept = keepOnly N C i Γ cut
  pick : Ideal R → Dual.Family
  z : Ideal R → ℚ
  dirs : ActiveDirections Interval.billCorner (sponsors N C i kept cut) (registerRow N C i (14974/1000) kept cut pick)
  sites : ∀ P ∈ sponsors N C i kept cut,
    (registerRow N C i (14974/1000) kept cut pick P).g ≠ 0 →
      Weak.Site baseProjection Interval.billCorner.g P
  fifth : Peak.FifthCorner L i (sponsors N C i kept cut) (registerRow N C i (14974/1000) kept cut pick) z
  zbound : ∀ P ∈ sponsors N C i kept cut, z P ≤ 2*(registerRow N C i (14974/1000) kept cut pick P).H
  classified : ∀ P ∈ sponsors N C i kept cut, Peak.Classified (Peak.venueCorner i)
    (registerRow N C i (14974/1000) kept cut pick P) (z P)


theorem CornerAllocation.report {tab : Layers (value 11360328)}
    (r : CornerAllocation N C tab i Γ cut) (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C (14974/1000) tab 5135242 (cb0::cornerLane) i j)
    (hs : (mkFrame 11360328 14974 i j).safe (cornerCost i))
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hu : h ≤ 1081) (hn : 264940000000000000 = Γ.card) :
    Nonempty (CornerReport N C tab i Γ cut) := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=mid by norm_num [median,mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have sub := r.full.subset
  have q : Regular N C i j g w₀ Γ r.kept cut :=
    ⟨sel,ht,sub.trans keep.sub,fun z hz => keep.ok z (sub hz)⟩
  have inv := q.invoices u hn hh (d:=76142) (.inl ⟨by omega,rfl⟩) Interval.mgCorner
    (by norm_num [Interval.mgCorner])
    (by norm_num [Ruling.Tuned.trimRate,Dual.V,Interval.mgCorner,Settlement.scale])
    (14974/1000) r.pick
  have reg := q.register (14974/1000) r.pick s.located.gap
  have sg : baseProjection.Rebates Interval.billCorner.g (sponsors N C i r.kept cut) id
      (fun P => (registerRow N C i (14974/1000) r.kept cut r.pick P).g) := by
    apply Weak.rebates_g (ax:=isAxis)
      (by norm_num [Interval.billCorner,Interval.mgCorner,topRate]) rfl
      (by norm_num [Interval.billCorner,Interval.mgCorner,Dual.V])
    intro P hp hw
    have hn : P ≠ ⊥ := by
      intro he
      apply hw
      rw [Dual.Entry.g,(reg.idle P hp he).1]
      rfl
    refine ⟨reg.parent P hp hn,?_,r.sites P hp hw⟩
    unfold Dual.Entry.g at hw ⊢
    split_ifs at hw ⊢
    · exact reg.jet P hp hn
    contradiction
  have src := reg.sources s.survey s.located
    (show Screening Interval.billCorner _ _ from ⟨inv,r.dirs.base,r.dirs.projected⟩) sg
    (firstProjection.lens.rebate_free (by norm_num [Interval.billCorner,Interval.mhCorner]))
  have paid := q.corner_net_total s corner_limits hs.2.1 r.pick
  have debit : remain (940/1000) N C i Γ cut (∑ P ∈ sponsors N C i r.kept cut,
      (registerRow N C i (14974/1000) r.kept cut r.pick P).N) := by
    unfold remain jobs
    rw [r.full] at paid ⊢
    exact paid
  obtain ⟨m,g0,st⟩ := Peak.enrolledCorner i s.located.row
  refine ⟨⟨r.kept,sub,r.pick,_,r.z,debit,reg,src,?_,r.classified⟩⟩
  rw [← (Peak.all_readyCorner i s.located.row).sale_eq]
  exact st.receipt s src reg r.fifth r.zbound
end Iris71.Certificate.Corridor.Section
end

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
def CornerAllocated : Prop :=
  ∀ {g w t h m}, Ruling.Tuned.Agreement g w t h → 264940000000000000 = t.card →
    1070 ≤ h → h ≤ 1081 → 719 ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {c : ℕ} {N : Net Ω (Fin 5)} {tab : Layers (value 11360328)} {i j : Bin},
    Selection N (c*14974) (c*1000) (14974/1000) tab 5135242 (cb0::cornerLane) i j →
    (Settlement.mkFrame 11360328 14974 i j).safe (Settlement.cornerCost i) →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    ∀ cut, Assignment N (c*1000) (gateTime j) g w t cut → Nonempty (CornerAllocation N (c*1000) tab i t cut)


theorem corner_by_allocated (alloc : CornerAllocated) : CornerReported := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift c N tab i j s safe hits cut chosen
  obtain ⟨r⟩ := alloc u hn hl hu hs hm h5 h6 lift s safe hits cut chosen
  exact r.report chosen s safe u ⟨by omega,by omega⟩ hu hn
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}



open Iris71.Certificate.Interval Iris71.Dual
theorem allocateCorner {tab : Layers (value 11360328)}
    (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C (14974/1000) tab 5135242 (cb0::cornerLane) i j)
    (hs : (mkFrame 11360328 14974 i j).safe (cornerCost i))
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hl : 1070 ≤ h) (hu : h ≤ 1081) (hn : 264940000000000000 = Γ.card)
    (handle : ∀ P ∈ sponsors N C i (keepOnly N C i Γ cut) cut, P ≠ ⊥ →
      let a := postedRow N C i billCorner (keepOnly N C i Γ cut) cut P
      OpenGroup (Peak.venueCorner i).panel a → CornerChoiceAt (Peak.venueCorner i) P a) :
    Nonempty (CornerAllocation N C tab i Γ cut) := by
  let keepers := keepOnly N C i Γ cut
  let b := (Peak.venueCorner i).panel
  let pool := sponsors N C i keepers cut
  let r := postedRow N C i billCorner keepers cut
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=mid by norm_num [median,mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w₀ Γ keepers cut := ⟨sel,ht,keep.sub,keep.ok⟩
  have pay := Peak.serviceCorner (g:=g) (w:=w₀) (t:=Γ) (h:=h) u hl hu s
  have tb := Peak.all_termsCorner i s.located.row
  have pe := Peak.all_readyCorner i s.located.row
  have stop : b.stop = i.stop := pe.stop
  have each (P : Ideal R) : ∃ v z, P ∈ pool →
      CornerValueAt (Peak.venueCorner i) P (registerRow N C i (14974/1000) keepers cut (fun _ => v) P) z := by
    by_cases hp : P ∈ pool
    · have meas : Measured b (r P) := q.measured (D:=billCorner) s hn stop pe.high hp pay
      have real : (r P).t < val b.stop → P ≠ ⊥ := by
        intro h he
        change closeTime i N C P < value b.stop at h
        rw [closeTime,if_pos he,stop] at h
        exact (lt_irrefl _ h).elim
      have side : val b.sheet.law.tax.s ≤ Lines.V*(14974/1000) := tb.frame.2.2.1
      obtain ⟨v,z,hv,hz⟩ := meas.chooseCorner (c:=Peak.venueCorner i) (P:=P) tb.ok
        (fun h => q.control (D:=billCorner) s hp (real h) side)
        (fun o => handle P hp (real o.2.1) o)
      refine ⟨v,z,fun _ => ?_⟩
      have eq : registerRow N C i (14974/1000) keepers cut (fun _ => v) P =
          WithGrade (r P) v := by
        by_cases he : P = ⊥
        · simp [WithGrade,r,postedRow,registerRow,he,hv he]
        simp only [WithGrade,r,postedRow,registerRow,ite_eq_right he]
      rw [eq]
      exact hz
    exact ⟨.base,0,fun h => (hp h).elim⟩
  choose pick weights spec using each
  have got (P) (hp : P ∈ pool) : CornerValueAt (Peak.venueCorner i) P
      (registerRow N C i (14974/1000) keepers cut pick P) (weights P) := spec P hp
  have reg := q.register (14974/1000) pick s.located.gap
  have inv := q.invoices u hn ⟨by omega,by omega⟩ (d:=76142) (.inl ⟨by omega,rfl⟩) mgCorner
    (by norm_num [mgCorner])
    (by norm_num [Ruling.Tuned.trimRate,Dual.V,mgCorner,Settlement.scale])
    (14974/1000) pick
  exact ⟨⟨keepers,rfl,pick,weights,⟨fun P hp => (got P hp).grade.1,fun P hp => (got P hp).grade.2⟩,
    fun P hp => (got P hp).site,
    accumulatedCorner s reg inv (fun P hp => (got P hp).extra),
    fun P hp => (got P hp).bounded,fun P hp => (got P hp).route⟩⟩

end Iris71.Certificate.Corridor.Section
end

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
def CornerGroups : Prop :=
  ∀ {g w t h m}, Ruling.Tuned.Agreement g w t h → 264940000000000000 = t.card →
    1070 ≤ h → h ≤ 1081 → 719 ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {c : ℕ} {N : Net Ω (Fin 5)} {tab : Layers (value 11360328)} {i j : Bin},
    Selection N (c*14974) (c*1000) (14974/1000) tab 5135242 (cb0::cornerLane) i j →
    (Settlement.mkFrame 11360328 14974 i j).safe (Settlement.cornerCost i) →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    ∀ cut, Assignment N (c*1000) (gateTime j) g w t cut → ∀ P ∈ sponsors N (c*1000) i (keepOnly N (c*1000) i t cut) cut, P ≠ ⊥ →
      let a := postedRow N (c*1000) i Iris71.Certificate.Interval.billCorner (keepOnly N (c*1000) i t cut) cut P
      OpenGroup (Peak.venueCorner i).panel a → CornerChoiceAt (Peak.venueCorner i) P a



theorem corner_of_groups (f : CornerGroups) : CornerAllocated := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift c N tab i j s safe hits cut chosen
  exact allocateCorner chosen s safe u (by omega) hu hn (f u hn hl hu hs hm h5 h6 lift s safe hits cut chosen)
end Atlas71.Physical.Mixed.Numeric
end
end
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}



open Iris71.Certificate.Interval Iris71.Dual Live72
variable {R₀ : Entry} {v : Family} {c : Peak.Concert}
theorem ordinaryCorner {tab : Layers (value 11360328)}
    (s : Selection N G C (14974/1000) tab 5135242 (cb0::cornerLane) i j)
    (q : Regular N C i j g w₀ Γ Δ cut) (u : Ruling.Tuned.Agreement g w₀ Γ h)
    (hl : 1070 ≤ h) (hu : h ≤ 1081) (hn : 264940000000000000 = Γ.card)
    (hp : P ∈ sponsors N C i Δ cut) (hne : P ≠ ⊥) (axis : isAxis P = false)
    (o : OpenGroup (Peak.venueCorner i).panel (postedRow N C i billCorner Δ cut P))
    (meas : Measured (Peak.venueCorner i).panel (postedRow N C i billCorner Δ cut P))
    (live : Live72 g w₀ Γ (fiber Δ (home N C i cut) P) h P (postedRow N C i billCorner Δ cut P))
    (caps : AllGrades72 (Peak.venueCorner i).panel P (postedRow N C i billCorner Δ cut P)) :
    CornerChoiceAt (Peak.venueCorner i) P (postedRow N C i billCorner Δ cut P) := by
  let panel := ordinaryPanelCorner (Peak.venueCorner i)
  have terms := Peak.all_termsCorner i s.located.row
  have prices := Peak.specsCorner i s.located.row
  have tune := terms.tuning hl hu
  obtain ⟨v,hv,hb,cert⟩ := live.ordinaryRoute (b:=panel) axis hn (lids prices.2 o caps) prices.1 tune
  have pay := Peak.serviceCorner (g:=g) (w:=w₀) (t:=Γ) (h:=h) u hl hu s
  have paid : Service g w₀ Γ N C i j (14974/1000) panel := ⟨pay.lines,pay.face⟩
  have hi := (Peak.all_readyCorner i s.located.row).high.symm.trans_le terms.upper
  have it := q.cornerItem (p:=panel) (D:=billCorner) (v:=v) s hp hne
    (Sheets.frame terms.frame) tune u hi (by decide) paid corner_limits live.right cert
  have ctr := q.control (D:=billCorner) s hp hne terms.frame.2.2.1
  exact noAxisCaseCorner hne o meas hv terms.ok (fullObservationCorner meas ctr caps ⟨hv,hb⟩) it

end Iris71.Certificate.Corridor.Section
end
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open Iris71.Certificate.Corridor.Section.Live72
def CornerAxes : Prop :=
  ∀ {g w t h m}, Ruling.Tuned.Agreement g w t h → 264940000000000000 = t.card →
    1070 ≤ h → h ≤ 1081 → 719 ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {c : ℕ} {N : Net Ω (Fin 5)} {tab : Layers (value 11360328)} {i j : Bin},
    Selection N (c*14974) (c*1000) (14974/1000) tab 5135242 (cb0::cornerLane) i j →
    (Settlement.mkFrame 11360328 14974 i j).safe (Settlement.cornerCost i) →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    ∀ cut, Assignment N (c*1000) (gateTime j) g w t cut → ∀ P ∈ sponsors N (c*1000) i (keepOnly N (c*1000) i t cut) cut, P ≠ ⊥ →
      let a := postedRow N (c*1000) i Iris71.Certificate.Interval.billCorner (keepOnly N (c*1000) i t cut) cut P
      OpenGroup (Peak.venueCorner i).panel a → isAxis P = true →
      Measured (Peak.venueCorner i).panel a →
      Live72 g w t (fiber (keepOnly N (c*1000) i t cut) (home N (c*1000) i cut) P) h P a →
      AllGrades72 (Peak.venueCorner i).panel P a → CornerChoiceAt (Peak.venueCorner i) P a




open Iris71.Certificate.Interval
theorem corner_groups_of_axes (f : CornerAxes) : CornerGroups := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift c N tab i j s safe hits cut chosen P hp hne r o
  let C := c*1000
  let Δ := keepOnly N C i t cut
  let pick := choose N C i billCorner Δ cut
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) safe.2.2.1
  have keep := chosen.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨chosen,ht,keep.sub,keep.ok⟩
  have ready := Peak.all_readyCorner i s.located.row
  have reg := q.register (14974/1000) pick s.located.gap
  have inv := q.invoices u hn ⟨by omega,by omega⟩ (d:=76142) (.inl ⟨by omega,rfl⟩) mgCorner
    (by norm_num [mgCorner])
    (by norm_num [Ruling.Tuned.trimRate,Iris71.Dual.V,mgCorner,Settlement.scale])
    (14974/1000) pick
  have pay := Peak.serviceCorner (g:=g) (w:=w) (t:=t) (h:=h) u (by omega) hu s
  have meas : Measured (Peak.venueCorner i).panel r := q.measured (D:=billCorner) s hn ready.stop ready.high hp pay
  obtain ⟨d,g0,ok⟩ := Peak.enrolledCorner i s.located.row
  have tc := corner_book ok s.located.valid
  have coins := Peak.expandedCorner s.survey s.located ok.clock
  have caps : AllGrades72 (Peak.venueCorner i).panel P r := by
    intro v hv hb
    have sH : v = .full → firstProjection.lens.Rebates strongCorner.h {P} id
        (fun J => (registerRow N C i (14974/1000) Δ cut pick J).H) := by
      intro heq
      have hhigh := o.2.2.1
      norm_num [Dual.val,Dual.unit,Iris71.Certificate.rat] at hhigh
      apply q.full_rebate16 u (by omega) (by norm_num [strongCorner,mHCorner,halfTop]) (by norm_num [strongCorner,mHCorner])
        (by norm_num [strongCorner,mHCorner]) strongCorner.hc.volume (14974/1000) pick _ hp
      · change 303/10000 * r.H ≤ r.N
        linarith only [hhigh,meas.height]
      · subst v
        exact hv
    exact reg.tick hp hne s tc coins inv corner_gates0 rfl rfl ⟨hv,hb⟩ o meas.low
      (fun _ => baseProjection.rebate_free (by norm_num [strongCorner,mGCorner])) sH
      (fun _ => .inl (baseProjection.rebate_free (by norm_num [billCorner0,mgCorner0])))
      (fun _ => firstProjection.lens.rebate_free (by norm_num [billCorner0,mhCorner]))
  have lastCap : r.H ≤ 1460 ∧ r.J ≤ 1460 := by
    have ht' := o.2.1.le.trans (Iris71.Dual.val_le.mpr (Peak.specsCorner i s.located.row).2.1)
    obtain ⟨hc,_⟩ := Peak.lastCorner i s.located.row
    have v := caps .base trivial (by simp) _ le_rfl ht'
    have lim := (Iris71.Dual.val_le.mpr hc).trans
      (show Iris71.Dual.val (1200*Iris71.Dual.unit) ≤ 1460 by
        norm_num [Iris71.Dual.val,Iris71.Dual.unit,Iris71.Certificate.rat])
    exact ⟨v.2.2.2.2.2.1.trans lim,v.2.2.2.2.2.2.trans lim⟩
  have live := q.liveCorner s corner_limits u ⟨by omega,by omega⟩ (by norm_num) hp hne o lastCap
  cases he : isAxis P with
  | false => exact ordinaryCorner s q u (by omega) hu hn hp hne he o meas live caps
  | true => exact f u hn hl hu hs hm h5 h6 lift s safe hits cut chosen P hp hne o he meas live caps
end Atlas71.Physical.Mixed.Numeric
end
section
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open Iris71.Certificate.Corridor.Section.Live72
open Iris71.Dual Iris71.Certificate.Interval Iris71.Geo.Ruling Iris71.Geo.Flow
theorem cornerAxes : CornerAxes := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift c N tab i j s safe hits cut chosen P hp hne r o axis meas live caps
  let C := c*1000
  let Δ := keepOnly N C i t cut
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) safe.2.2.1
  have keep := chosen.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨chosen,ht,keep.sub,keep.ok⟩
  have loc := s.located.row
  have terms := Peak.all_termsCorner i loc
  have prices := Peak.specsCorner i loc
  have cfg := Peak.physicalCorner i loc
  have tune := terms.tuning hl hu
  have ctr := q.control (D:=billCorner) s hp hne terms.frame.2.2.1
  have lid := lids prices.2 o caps
  obtain ⟨left,right,full,hfront,hback⟩ := CornerFence.endpoints (c:=Peak.venueCorner i) (Peak.lastCorner i loc) prices.2 o caps
  have f : CornerFence r P (14974/1000) := by
    refine ⟨?_,by norm_num,?_,?_,?_,left,right,le_rfl,full,hfront,hback⟩
    · simpa only [axis] using live.parent
    · simp only [r,postedRow,registerRow,ite_eq_right hne,axis]
      rfl
    · simp only [r,postedRow,registerRow,ite_eq_right hne,axis]
      change 14974/1000*degreeI P = 4*Lines.B*(14974/1000*(degreeG P/2+degreeI P/(4*Lines.B))-14974/1000*degreeG P/2)
      norm_num [Lines.B];ring
    simp only [r,postedRow,registerRow,ite_eq_right hne,axis]
    change 14974/1000*degreeJ P = 4*Lines.A*(14974/1000*(degreeG P/2+degreeJ P/(4*Lines.A))-14974/1000*degreeG P/2)
    norm_num [Lines.A];ring
  have pay : Physical72 (Peak.venueCorner i).panel P r := by
    intro F d p hy b hx hz
    have hi := (live.budgetCorner hn).1
    have high := (Peak.all_readyCorner i loc).high.symm.trans_le terms.upper
    have srv := Peak.serviceCorner (g:=g) (w:=w) (t:=t) (h:=h) u hl hu s
    apply (q.batch (D:=billCorner) s hp).payCorner s (Sheets.frame terms.frame) tune u high
      (by decide) srv cfg.1 hi _ p hy hx hz
    intro J hj
    exact ((Finset.mem_filter.mp hj).2 : seating N C i J = P) ▸ (seated N C i J).cover
  obtain ⟨hv,F,d,p⟩ := live.plane
  have hc := live.cuts hv p
  obtain ⟨hy,hx⟩ := hc.2.2.2.2.2.1 axis
  have hx₀ : planeX F < p7000 := by
    exact_mod_cast (hc.1.trans (mul_le_mul_of_nonneg_left live.degrees.2.1 (by norm_num))).trans_lt
      (show (4:ℚ)*2920 < p7000 by norm_num [p7000])
  rcases p.branch f.par.prime (p.xy.trans_lt hx₀) with hn|⟨H,v⟩
  · obtain ⟨v,hv,small⟩ := f.byProbe live hv p hy hx hn cfg tune
    have hn : v ≠ .weak := by
      intro he
      subst v
      cases small with
      | front hf _ => contradiction
      | back hf _ => contradiction
      | proper hf _ => rcases hf with hf|hf <;> contradiction
    exact chooseFromCorner hne o meas hv.1 (fun h => (hn h).elim) (z:=0) (fun h => (h rfl).elim)
      (Peak.cornerSmall (fullObservationCorner meas ctr caps hv) terms.ok small)
  have he := p.degree_one f.par.prime f.par.size ((v.lift.fits p.free).polar p.xy hy) v.graph.law v.graph.live
  subst d
  exact cornerClosed (Peak.layoutsCorner i loc) terms.ok live f hne o meas ctr caps pay hv p hy hx v
    (live.cornerGraphRoute f hl (by omega) hs hm hn h5 h6 lift hv p hy hx v)
end Atlas71.Physical.Mixed.Numeric
end
end

namespace Atlas71.Physical.Mixed.Numeric
theorem corner_report : CornerReported :=
  corner_by_allocated (corner_of_groups (corner_groups_of_axes cornerAxes))
end Atlas71.Physical.Mixed.Numeric
end PackCornerAssembly16
