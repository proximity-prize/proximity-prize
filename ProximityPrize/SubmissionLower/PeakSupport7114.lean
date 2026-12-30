import ProximityPrize.SubmissionLower.PeakJourney7114
import ProximityPrize.SubmissionLower.PeakRoutes5
import ProximityPrize.SubmissionLower.PeakRoutes11
import ProximityPrize.SubmissionLower.PeakCeiling7114
import ProximityPrize.SubmissionLower.RibbonParents
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Dual
def venue (i : Bin) : Concert :=
  if i.lo = 0 then cell0 else
  if i.lo = 1250 then cell1 else
  if i.lo = 2602 then cell2 else
  if i.lo = 4072 then cell3 else
  if i.lo = 4832 then cell4 else
  if i.lo = 5067 then cell5 else
  if i.lo = 5190 then cell6 else
  if i.lo = 5294 then cell7 else
  if i.lo = 5408 then cell8 else
  if i.lo = 5504 then cell9 else
  if i.lo = 5544 then cell10 else
  if i.lo = 5591 then cell11 else
  if i.lo = 5640 then cell12 else
  if i.lo = 5693 then cell13 else
  if i.lo = 5738 then cell14 else
  if i.lo = 5788 then cell15 else
  if i.lo = 5830 then cell16 else
  if i.lo = 5878 then cell17 else
  if i.lo = 5936 then cell18 else
  if i.lo = 5997 then cell19 else
  if i.lo = 6066 then cell20 else
  if i.lo = 6137 then cell21 else
  if i.lo = 6216 then cell22 else
  if i.lo = 6270 then cell23 else
  if i.lo = 6297 then cell24 else
  if i.lo = 6313 then cell25 else
  if i.lo = 6323 then cell26 else
  if i.lo = 6331 then cell27 else
  if i.lo = 6351 then cell28 else
  if i.lo = 6369 then cell29 else
  if i.lo = 6375 then cell30 else
  if i.lo = 6379 then cell31 else
  if i.lo = 6394 then cell32 else
  if i.lo = 6404 then cell33 else
  if i.lo = 6409 then cell34 else
  if i.lo = 6415 then cell35 else
  if i.lo = 6424 then cell36 else
  if i.lo = 6463 then cell37 else
  if i.lo = 6554 then cell38 else
  if i.lo = 6658 then cell39 else
  if i.lo = 6769 then cell40 else
  if i.lo = 6883 then cell41 else
  if i.lo = 6999 then cell42 else
  if i.lo = 7115 then cell43 else
  if i.lo = 7240 then cell44 else
  if i.lo = 7293 then cell45 else
  if i.lo = 7351 then cell46 else
  if i.lo = 7411 then cell47 else
  if i.lo = 7443 then cell48 else
  if i.lo = 7478 then cell49 else
  if i.lo = 7507 then cell50 else
  if i.lo = 7519 then cell51 else
  if i.lo = 7529 then cell52 else
  if i.lo = 7537 then cell53 else
  if i.lo = 7549 then cell54 else
  if i.lo = 7645 then cell55 else
  cell56

structure Ready (i : Bin) : Prop where
  good : Certified (venue i)
  sale_eq : (venue i).core.sheet.rate = sale i
  high : (venue i).core.sheet.law.hi = i.hi
  stop : (venue i).stop = i.stop

private theorem prepend_ready {i : Bin} {l : List Bin} (h : Ready i) (t : ∀ j ∈ l, Ready j) :
    ∀ j ∈ i::l, Ready j := by
  intro j hj
  rcases List.mem_cons.mp hj with hj|hj
  · exact hj.symm ▸ h
  exact t j hj

theorem all_ready : ∀ i ∈ bp0 :: peakLane, Ready i := by
  exact
    prepend_ready (i := bp0) ⟨seal0,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp1) ⟨seal1,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp2) ⟨seal2,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp3) ⟨seal3,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp4) ⟨seal4,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp5) ⟨seal5,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp6) ⟨seal6,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp7) ⟨seal7,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp8) ⟨seal8,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp9) ⟨seal9,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp10) ⟨seal10,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp11) ⟨seal11,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp12) ⟨seal12,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp13) ⟨seal13,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp14) ⟨seal14,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp15) ⟨seal15,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp16) ⟨seal16,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp17) ⟨seal17,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp18) ⟨seal18,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp19) ⟨seal19,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp20) ⟨seal20,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp21) ⟨seal21,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp22) ⟨seal22,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp23) ⟨seal23,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp24) ⟨seal24,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp25) ⟨seal25,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp26) ⟨seal26,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp27) ⟨seal27,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp28) ⟨seal28,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp29) ⟨seal29,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp30) ⟨seal30,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp31) ⟨seal31,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp32) ⟨seal32,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp33) ⟨seal33,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp34) ⟨seal34,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp35) ⟨seal35,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp36) ⟨seal36,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp37) ⟨seal37,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp38) ⟨seal38,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp39) ⟨seal39,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp40) ⟨seal40,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp41) ⟨seal41,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp42) ⟨seal42,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp43) ⟨seal43,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp44) ⟨seal44,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp45) ⟨seal45,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp46) ⟨seal46,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp47) ⟨seal47,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp48) ⟨seal48,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp49) ⟨seal49,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp50) ⟨seal50,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp51) ⟨seal51,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp52) ⟨seal52,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp53) ⟨seal53,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp54) ⟨seal54,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp55) ⟨seal55,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp56) ⟨seal56,rfl,rfl,rfl⟩ <|
    fun j hj => by simp at hj

theorem quotes {i : Bin} (hi : i ∈ bp0::peakLane) {e : Entry} {z : ℚ}
    (h : Classified (venue i) e z) :
    ∃ x : Quote, Applies x e z ∧ 10000000000000000 ≤ score x (sale i) := by
  rw [← (all_ready i hi).sale_eq]
  exact (all_ready i hi).good.award h
end Iris71.Certificate.Corridor.Auction.Peak
end

section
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

def Concert.panel (c : Concert) : QuotePanel := ⟨c.core.sheet,c.stop,c.scripts⟩

structure TermsChecked (b : QuotePanel) : Prop where
  ok : b.well = true
  lines : Lines.Ready b.sheet.law (15480/1000)
  frame : Sheets.GoodFrame b.sheet.law.phase (15480/1000)
  upper : b.sheet.law.hi ≤ 8420
  initial : 11026 ≤ b.sheet.law.phase.L₀
  side : 30932 ≤ b.sheet.law.phase.L
  base : 2*(59868+11026) ≤ b.sheet.law.phase.L₂

private theorem add_panel {i : Bin} {l : List Bin}
    (h : TermsChecked (venue i).panel) (t : ∀ j ∈ l, TermsChecked (venue j).panel) :
    ∀ j ∈ i::l, TermsChecked (venue j).panel := by
  intro j hj
  rcases List.mem_cons.mp hj with hj|hj
  · exact hj.symm ▸ h
  exact t j hj

theorem all_terms : ∀ i ∈ bp0 :: peakLane, TermsChecked (venue i).panel := by
  exact
    add_panel (i:=bp0) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp1) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp2) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp3) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp4) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp5) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp6) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp7) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp8) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp9) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp10) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp11) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp12) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp13) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp14) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp15) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp16) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp17) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp18) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp19) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp20) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp21) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp22) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp23) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp24) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp25) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp26) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp27) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp28) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp29) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp30) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp31) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp32) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp33) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp34) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp35) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp36) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp37) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp38) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp39) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp40) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp41) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp42) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp43) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp44) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp45) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp46) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp47) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp48) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp49) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp50) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp51) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp52) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp53) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp54) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp55) (by constructor <;> decide +kernel) <|
    add_panel (i:=bp56) (by constructor <;> decide +kernel) <|
    fun _ h => by simp at h

variable {N : Net Ω (Fin 5)} {G C h : ℕ} {L : Layers (value 11431922)}
variable {g : Decoders} {w : K} {t : Finset K} {i j : Bin}

theorem service (pk : Packet72 g w t h) (lo : 1031 ≤ h) (hi : h ≤ 1165)
    (s : Selection N G C (15480/1000) L 5135242 (bp0::peakLane) i j) :
    Service g w t N C i j (15480/1000) (venue i).panel := by
  let p := (venue i).panel
  have u : TermsChecked p := all_terms i s.located.row
  have hh : p.sheet.law.hi = i.hi := (all_ready i s.located.row).high
  have hj : jetCeiling71 h = 11026 := by simp [jetCeiling71,hi]
  have tune : Tuning72 p.sheet.law.phase h := by
    have := u.base
    refine ⟨by omega,by omega,?_,?_,by omega⟩
    · rw [hj];exact u.initial
    simpa only [jetFrame72,if_pos hi] using u.side
  refine ⟨Lines.pricedList pk (by omega) (by omega) s hh u.lines,?_⟩
  intro c J hj hd Γ hg hon e r hr he
  unfold Children.samples Children.loss
  rw [if_pos hd]
  exact Sheets.surfacePay s c hj hd (hh.symm.trans_le u.upper) (by decide) hr he pk tune
    (Sheets.frame u.frame) hg hon
end Iris71.Certificate.Corridor.Auction.Peak
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Geo Iris71.Census Iris71.Link Iris71.Dual
theorem balancePeak : 2*max (59868+((11026:ℕ):ℚ)) ((510+((11026:ℕ):ℚ))/θ) ≤ ((267816:ℕ):ℚ) := by norm_num [θ]
theorem weightPeak : ((30932:ℕ):ℚ) ≤ ((267816:ℕ):ℚ)*Plane.a θ := by norm_num [Plane.a,θ]
def Specs (i : Bin) := Numbers72 (venue i).core.sheet.law ∧ Ends72 (venue i).panel
private theorem add_specs {i : Bin} {l : List Bin}
    (h : Specs i) (t : ∀ j ∈ l, Specs j) : ∀ j ∈ i::l, Specs j := by
  intro j hj
  rcases List.mem_cons.mp hj with hj|hj
  · exact hj.symm ▸ h
  exact t j hj

theorem specs : ∀ i ∈ bp0 :: peakLane, Specs i := by
  exact
    add_specs (i:=bp0) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp1) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp2) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp3) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp4) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp5) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp6) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp7) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp8) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp9) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp10) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp11) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp12) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp13) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp14) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp15) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp16) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp17) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp18) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp19) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp20) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp21) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp22) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp23) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp24) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp25) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp26) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp27) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp28) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp29) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp30) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp31) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp32) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp33) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp34) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp35) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp36) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp37) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp38) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp39) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp40) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp41) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp42) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp43) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp44) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp45) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp46) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp47) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp48) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp49) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp50) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp51) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp52) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp53) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp54) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp55) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    add_specs (i:=bp56) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    fun _ h => by simp at h

theorem TermsChecked.tuning {p : QuotePanel} {h : ℕ} (u : TermsChecked p)
    (lo : 1031 ≤ h) (hi : h ≤ 1165) : Tuning72 p.sheet.law.phase h := by
  have hj : jetCeiling71 h = 11026 := by simp [jetCeiling71,hi]
  have := u.base
  refine ⟨by omega,by omega,?_,?_,by omega⟩
  · rw [hj];exact u.initial
  simpa only [jetFrame72,if_pos hi] using u.side
end Iris71.Certificate.Corridor.Auction.Peak
end

noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
set_option maxHeartbeats 3300000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
variable {M G C f h height : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {J : Ideal R} {τ E r : ℚ} {g : Decoders} {w : K} {t Γ : Finset K}
variable {e : Dual.Entry} {c : Children N C i j}

theorem Batch.peakPanel (u : Batch c g w t E e) (s : Selection N G C E L f (bp0::peakLane) i j)
    (frame : Sheets.Frame p.sheet.law.phase E) (tune : Tuning72 p.sheet.law.phase h)
    (pk : Packet72 g w t h) (he : i.hi ≤ 8420) (hM : 5411000 ≤ M)
    (hj : J ∈ u.nodes) (hd : c.dim J = 1) (ht : value 900000 < e.t) :
    Panel72 J p.sheet.law.phase g w (u.fibre J) := by
  have h₀ := c.valid J (u.some hj)
  rw [hd] at h₀
  have hp : Surface J := (h₀.resolve_left (by simp)).2
  have hz := u.time J hj
  obtain ⟨hH,hn⟩ := Sheets.sizes s c (u.some hj) hd hp he frame.slope ht hz
  have cart := Sheets.cartesian s c (u.some hj) hd hp he hM ht hz pk tune frame (u.subset J hj) (u.onCurve J hj)
  refine ⟨hp.prime,hp.size,hp.seeds,hH,hn,u.onCurve J hj,⟨t,h,pk,tune,u.subset J hj⟩,frame.bound,?_⟩
  apply cart.1.mono
  rw [show Dual.val 101000000 = 101/100 by norm_num [Dual.val,rat,Dual.unit]]
  exact cartesian_size72 frame.slope ht

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable {N : Net Ω (Fin 5)} {C G M k f θ h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A P : Ideal R} {E : ℚ} {p : QuotePanel}
variable {v : Dual.Family} {D : Certificate.Interval.Terms E}
variable {base : Scheme} {top : ℕ}

theorem Regular.limitsPeak (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (bp0::peakLane) i j)
    (z : PeakLimits M D) (hp : P ∈ sponsors N C i Δ cut) :
    let e := postedRow N C i D Δ cut P
    e.H ≤ 1532 ∧ e.J ≤ 1532 ∧ e.G ≤ 3064 := by
  let pick := choose N C i D Δ cut
  let r := postedRow N C i D Δ cut
  have reg := q.register E pick s.located.gap
  have h := reg.outer s.survey s.located.valid firstProjection Dual.Entry.H s.survey.left
    reg.first (fun P hp he => (reg.idle P hp he).2.1)
  have a := reg.outer s.survey s.located.valid secondProjection Dual.Entry.J s.survey.right
    reg.second (fun P hp he => (reg.idle P hp he).2.2)
  have small : (r P).H ≤ 1532 :=
    (single_le_sum h.nonneg hp).trans (z.bound s.located.row h reg.stop)
  refine ⟨small,(single_le_sum a.nonneg hp).trans (z.bound s.located.row a reg.stop),?_⟩
  have hh : (r P).G/2 ≤ (r P).H := by
    by_cases he : P = ⊥
    · simp [r,postedRow,registerRow,he]
    simp only [r,postedRow,registerRow,ite_eq_right he]
    exact first_half P _ s.survey.scale.large (reg.parent P hp he)
  change (r P).G ≤ 3064
  linarith only [hh,small]

theorem Regular.peakItem (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (bp0::peakLane) i j) (hp : P ∈ sponsors N C i Δ cut) (hn : P ≠ ⊥)
    (frame : Sheets.Frame p.sheet.law.phase E) (tune : Tuning72 p.sheet.law.phase h)
    (pk : Packet72 g w Γ h) (limit : i.hi ≤ 8420) (hM : 5411000 ≤ M)
    (srv : Service g w Γ N C i j E p) (cz : PeakLimits M D)
    (boundJ : (postedRow N C i D Δ cut P).J ≤ 1460)
    (a : ParentCase p (WithGrade (postedRow N C i D Δ cut P) v) P) :
    Item p (WithGrade (postedRow N C i D Δ cut P) v) := by
  cases a with
  | small hs => exact .small hs
  | axis hk hu route bound => exact .axis hk hu route bound
  | @curve k b =>
    let e := WithGrade (postedRow N C i D Δ cut P) v
    let B := (q.batch (D:=D) s hp).graded v
    have ep : 0 < e.G := (Dual.val_pos (by decide : 0 < 15000000)).trans_le b.minDegree
    have he := s.survey.scale.large
    have par := (q.sponsor hp hn).1
    rw [b.ordinary] at par
    have hdeg : degreeG P = e.G := by
      simp [e,WithGrade,postedRow,registerRow,hn,b.ordinary,multiplier]
    have hs : Screen B p := ⟨srv,frame,
      fun J hj hd => B.peakPanel s frame tune pk limit hM hj hd,ep,by
        simp only [e,WithGrade,postedRow,registerRow,ite_eq_right hn,b.ordinary]
        exact first_half P _ he par⟩
    have hv : Incident B N G C M P L := by
      refine ⟨s.survey,par,ep,hdeg,?_,?_⟩
      · intro J hj
        exact ((mem_filter.mp hj).2 : seating N C i J = P) ▸ (seated N C i J).cover
      intro r hr
      have hlo : value 215000 < closeTime i N C P :=
        (show value 215000 < value 900000 by norm_num [value,rat]).trans hr.1
      have ht : r ≤ closeTime i N C P - value 215000 := hr.2.2
      rw [closeTime,if_neg hn] at hlo ht
      rcases lt_max_iff.mp hlo with u|u
      · exact (lt_irrefl _ u).elim
      rw [max_eq_right u.le] at ht
      linarith only [ht]
    have hw : Widths P e := by
      refine ⟨b.view,?_,?_,(boundJ.trans (by norm_num))⟩
      · simp only [e,WithGrade,postedRow,registerRow,ite_eq_right hn,b.ordinary]
        change degreeI P ≤ 4*Lines.B*(1*(degreeG P/2 + degreeI P/(4*Lines.B)))
        rw [one_mul,mul_add,mul_div_cancel₀ _ (show 4*Lines.B ≠ 0 by norm_num [Lines.B])]
        exact le_add_of_nonneg_left (mul_nonneg (by norm_num [Lines.B])
          (div_nonneg (degreeG_nn par) (by norm_num)))
      · simp only [e,WithGrade,postedRow,registerRow,ite_eq_right hn,b.ordinary]
        change degreeJ P ≤ 4*Lines.A*(1*(degreeG P/2 + degreeJ P/(4*Lines.A)))
        rw [one_mul,mul_add,mul_div_cancel₀ _ (show 4*Lines.A ≠ 0 by norm_num [Lines.A])]
        exact le_add_of_nonneg_left (mul_nonneg (by norm_num [Lines.A])
          (div_nonneg (degreeG_nn par) (by norm_num)))
    apply Item.curve (b.profile hv hs hw _)
    simp only [e,WithGrade,postedRow,registerRow,ite_eq_right hn,b.ordinary]
    exact second_half P _ he par

end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ Δ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable {N : Net Ω (Fin 5)} {G C M f k : ℕ} {E : ℚ} {D : Interval.Terms E}
variable {L : Layers (value M)} {i j : Bin} {cut : K → Ideal R} {b : QuotePanel}

theorem Regular.allowancePeak (q : Regular N C i j g w t Δ cut)
    (s : Selection N G C E L f (bp0::peakLane) i j)
    (hp : P ∈ sponsors N C i Δ cut) (hn : P ≠ ⊥)
    (o : OpenGroup b (postedRow N C i D Δ cut P)) :
    let y := postedRow N C i D Δ cut P
    y.N*Settlement.scale+586300000000*y.H+41700000000*y.J ≤ (fiber Δ (home N C i cut) P).card := by
  let y := postedRow N C i D Δ cut P
  have ha : 0 ≤ ∑ A ∈ mine (kids Δ cut) (seating N C i) P, adjustment N C i A := by
    apply sum_nonneg
    intro A hA
    have hc := q.kid (mem_filter.mp hA).1
    unfold adjustment
    split
    · exact surfaceLoss_nn hc.2.2.1
    next hn =>
      have hd := (hc.2.2.2.resolve_right (fun h => hn h.1)).2.size
      have h₁ : 0 ≤ lineR A := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hd.le
      have h₂ := lineN_nn hd.le
      have h₃ := lineH_nn hd.le
      have h₄ : 0 ≤ timeL (closeTime i N C (seating N C i A)) := by
        have h₅ := (seated N C i A).low q.time hc.1 hc.2.2.1
        norm_num [timeL,lastAt,value,rat] at h₅ ⊢
        linarith only [h₅]
      unfold lineError
      positivity
  have hb : 0 ≤ y.H := by
    simp only [y,postedRow,registerRow,ite_eq_right hn]
    exact firstProjection.actual_nn s.survey.scale.large (q.sponsor hp hn).1
  have hy : 0 < y.N := (mul_nonneg (Dual.val_nn _) hb).trans_lt o.2.2.1
  have hv : reserveAt E P = 586300000000*y.H + 41700000000*y.J := by
    simp only [y,postedRow,registerRow,reserveAt,posted,ite_eq_right hn]
  have hc : 586300000000*y.H + 41700000000*y.J ≤ max 0 (chargedAt N C i E Δ cut P) :=
    hv.ge.trans ((le_add_of_nonneg_right ha).trans (le_max_right ..))
  dsimp only
  rw [add_assoc]
  apply (add_le_add le_rfl hc).trans
  unfold y at hy
  unfold postedRow registerRow at hy ⊢
  simp only at hy ⊢
  unfold netSamples at hy ⊢
  rw [max_eq_right ((lt_max_iff.mp hy).resolve_left (lt_irrefl _)).le]
  rw [div_mul_cancel₀ _ Settlement.Frame.scale_pos.ne',sub_add_cancel]

theorem Regular.livePeak (q : Regular N C i j g w t Δ cut)
    (s : Selection N G C E L f (bp0::peakLane) i j) (d : PeakLimits M D)
    (ha : Tuned.Agreement g w t h) (hs : Span72 h) (he : 10751/1000 ≤ E)
    (hp : P ∈ sponsors N C i Δ cut) (hn : P ≠ ⊥)
    (o : OpenGroup b (postedRow N C i D Δ cut P)) :
    ((postedRow N C i D Δ cut P).H ≤ 1460 ∧ (postedRow N C i D Δ cut P).J ≤ 1460) →
    Live72 g w t (fiber Δ (home N C i cut) P) h P (postedRow N C i D Δ cut P) := by
  have p := (q.sponsor hp hn).1
  intro hl
  have h₀ := s.survey.scale.large
  have h₁ := degreeG_nn p
  have hm : 1 ≤ multiplier (isAxis P) E := by unfold multiplier;split <;> first | exact le_rfl | linarith only [he]
  have h₂ : 0 ≤ degreeI P := by
    change 0 ≤ firstProjection.I P
    exact div_nonneg (mixed_nonneg ((repeat_pair jet_good firstProjection.gu).cons jet_good) p.size.le) (by norm_num)
  have h₃ : 0 ≤ degreeJ P := by
    change 0 ≤ secondProjection.I P
    exact div_nonneg (mixed_nonneg ((repeat_pair jet_good secondProjection.gu).cons jet_good) p.size.le) (by norm_num)
  refine ⟨p,q.sponsors_on,fun z hz => q.sub (fiber_mem.mp hz).1,ha,hs,?_,q.allowancePeak s hp hn o,?_,?_,?_,?_,?_,?_,
    hl.1,hl.2,o.2.2.1,o.2.2.2,?_⟩
  · exact (le_div_iff₀ Settlement.Frame.scale_pos).mp (netSamples_le _ _)
  · simp only [postedRow,registerRow,ite_eq_right hn]
    exact le_mul_of_one_le_left h₁ hm
  · simp only [postedRow,registerRow,ite_eq_right hn]
    let u := multiplier (isAxis P) E
    change degreeI P ≤ 4*Lines.B*(u*(degreeG P/2+degreeI P/(4*Lines.B))-u*degreeG P/2)
    apply (le_mul_of_one_le_left h₂ hm).trans_eq
    change u*degreeI P = _
    norm_num [Lines.B];ring
  · simp only [postedRow,registerRow,ite_eq_right hn]
    let u := multiplier (isAxis P) E
    change degreeJ P ≤ 4*Lines.A*(u*(degreeG P/2+degreeJ P/(4*Lines.A))-u*degreeG P/2)
    apply (le_mul_of_one_le_left h₃ hm).trans_eq
    change u*degreeJ P = _
    norm_num [Lines.A];ring
  · simp only [postedRow,registerRow,ite_eq_right hn]
    intro ax
    have ht : 10751/1000 ≤ multiplier (isAxis P) E := by rw [multiplier,if_pos ax];exact he
    let u := multiplier (isAxis P) E
    refine ⟨mul_le_mul_of_nonneg_right ht h₁,?_,?_⟩
    · change _ ≤ 4*Lines.B*(u*(degreeG P/2+degreeI P/(4*Lines.B))-u*degreeG P/2)
      apply (mul_le_mul_of_nonneg_right ht h₂).trans_eq
      change u*degreeI P = _
      norm_num [Lines.B];ring
    change _ ≤ 4*Lines.A*(u*(degreeG P/2+degreeJ P/(4*Lines.A))-u*degreeG P/2)
    apply (mul_le_mul_of_nonneg_right ht h₃).trans_eq
    change u*degreeJ P = _
    norm_num [Lines.A];ring
  · simp only [postedRow,registerRow,ite_eq_right hn]
    exact first_half P _ h₀ p
  · simp only [postedRow,registerRow,ite_eq_right hn]
    exact second_half P _ h₀ p
  intro no
  simp only [postedRow,registerRow,ite_eq_right hn,no]
  refine ⟨(one_mul _).symm,?_,?_⟩
  · change degreeI P = 4*Lines.B*(1*(degreeG P/2+degreeI P/(4*Lines.B))-1*degreeG P/2)
    norm_num [Lines.B];ring
  change degreeJ P = 4*Lines.A*(1*(degreeG P/2+degreeJ P/(4*Lines.A))-1*degreeG P/2)
  norm_num [Lines.A];ring
end Iris71.Certificate.Corridor.Section
end
end
end
