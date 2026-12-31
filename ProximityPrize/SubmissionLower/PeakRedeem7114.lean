import ProximityPrize.SubmissionLower.RevisedKids
import ProximityPrize.SubmissionLower.RevisedService
import ProximityPrize.SubmissionLower.RibbonParents
import ProximityPrize.SubmissionLower.PeakJet7114
import ProximityPrize.SubmissionLower.PeakJourney7114
import ProximityPrize.SubmissionLower.RevisedScreen
import ProximityPrize.SubmissionLower.PeakSchedule7114
import ProximityPrize.SubmissionLower.RibbonCases

section PackPeakSupport7114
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

def Concert.panel (c : Concert) : QuotePanel := ⟨c.core.sheet,c.stop,c.scripts⟩

structure TermsChecked (b : QuotePanel) : Prop where
  ok : b.well = true
  lines : Lines.Ready b.sheet.law (15480/1000)
  frame : Sheets.GoodFrame b.sheet.law.phase (15480/1000)
  upper : b.sheet.law.hi ≤ 8420
  initial : 11084 ≤ b.sheet.law.phase.L₀
  side : 30996 ≤ b.sheet.law.phase.L
  base : 2*(59868+11084) ≤ b.sheet.law.phase.L₂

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

theorem service (pk : Packet72 g w t h) (lo : 1070 ≤ h) (hi : h ≤ 1208)
    (s : Selection N G C (15480/1000) L 5135242 (bp0::peakLane) i j) :
    Service g w t N C i j (15480/1000) (venue i).panel := by
  let p := (venue i).panel
  have u : TermsChecked p := all_terms i s.located.row
  have hh : p.sheet.law.hi = i.hi := (all_ready i s.located.row).high
  have hj : jetCeiling71 h = 11084 := by simp [jetCeiling71,hi]
  have tune : Tuning72 p.sheet.law.phase h := by
    have := u.base
    refine ⟨by omega,by omega,?_,?_,by omega⟩
    · rw [hj];exact u.initial
    exact (show jetFrame72 h ≤ 30996 by unfold jetFrame72;split_ifs <;> omega).trans u.side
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
theorem balancePeak : 2*max (59875+((11084:ℕ):ℚ)) ((510+((11084:ℕ):ℚ))/θ) ≤ ((267816:ℕ):ℚ) := by norm_num [θ]
theorem weightPeak : ((30996:ℕ):ℚ) ≤ ((267816:ℕ):ℚ)*Plane.a θ := by norm_num [Plane.a,θ]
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
    (lo : 1070 ≤ h) (hi : h ≤ 1208) : Tuning72 p.sheet.law.phase h := by
  have hj : jetCeiling71 h = 11084 := by simp [jetCeiling71,hi]
  have := u.base
  refine ⟨by omega,by omega,?_,?_,by omega⟩
  · rw [hj];exact u.initial
  exact (show jetFrame72 h ≤ 30996 by unfold jetFrame72;split_ifs <;> omega).trans u.side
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
end PackPeakSupport7114

section PackPeakCap7114
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual
def capped (a : Lot) (n : ℕ) :=
  if a.steps < 100 then squeeze a n
  else if 100*n ≤ (200-a.steps)*a.denom then ceiling (a.weight*100000000*n) a.denom
  else a.price
def reduced (f : ℕ → ℕ) (a : Lot) :=
  if a.slot = 0 ∧ 0 < f a.stop then min a.price (capped a (f a.stop)) else a.price
variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {z : ι → ℚ} {a : Lot} {s : Scheme}
variable {n : ℕ} {f : ℕ → ℕ}

theorem cap_bound (h : a.Full I r) (hd : 0 < a.denom) (ht : a.steps ≤ 150)
    (hi : (∑ i ∈ I, a.pay (r i)) ≤ budget n) :
    ∑ i ∈ I, collect a (r i) ≤ budget (capped a n) := by
  by_cases hs : a.steps < 100
  · simpa only [capped,collect,if_pos hs] using shrink h hd hi
  rw [capped,if_neg hs]
  split
  case isFalse => exact total h hd ht
  rename_i he
  have hm : 100*budget n ≤ (100-(↑(a.steps-100 : ℕ) : ℚ))*budget a.denom := by
    have hu := Nat.cast_le (α:=ℚ) |>.mpr he
    have h₀ : 100 ≤ a.steps := by omega
    have h₁ : a.steps ≤ 200 := by omega
    unfold budget
    push_cast [Nat.cast_sub h₀,Nat.cast_sub h₁] at hu ⊢
    linarith only [hu]
  have bound : ∑ i ∈ I, credit (↑(a.steps-100 : ℕ)) (budget a.denom) (a.pay (r i)) ≤ budget n := by
    apply le_trans _ hi
    apply sum_le_sum
    intro i ii
    have hp : a.pay (r i) ≤ budget n := (single_le_sum h.1 ii).trans hi
    rw [credit,if_neg (by linarith only [hm,hp])]
    split
    · exact le_rfl
    exact h.1 i ii
  simp only [collect,if_neg hs,← sum_div,← mul_sum]
  apply (div_le_iff₀ (by unfold budget;positivity : 0 < budget a.denom)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left bound (Dual.val_nn a.weight))
  have hq := Nat.cast_le (α:=ℚ) |>.mpr (ceil_ge (a.weight*100000000*n) a.denom hd)
  change value a.weight * budget n ≤ _
  unfold budget value rat
  push_cast at hq ⊢
  linarith only [hq]

def Trim (f : ℕ → ℕ) (a : Lot) (I : Finset ι) (r : ι → Entry) : Prop :=
  a.slot = 0 → 0 < f a.stop → (∑ i ∈ I, a.pay (r i)) ≤ budget (f a.stop)
theorem trim_bound (h : a.Full I r) (hd : 0 < a.denom) (ht : a.steps ≤ 150) (hr : Trim f a I r) :
    ∑ i ∈ I, collect a (r i) ≤ budget (reduced f a) := by
  unfold reduced
  split
  · rename_i hp
    rcases le_total a.price (capped a (f a.stop)) with hy|hy
    · rw [min_eq_left hy]
      exact total h hd ht
    rw [min_eq_right hy]
    exact cap_bound h hd ht (hr hp.1 hp.2)
  exact total h hd ht

theorem reduce_all {l : List Lot}
    (h : ∀ a ∈ l, a.Full I (fun v => row (r v) (z v) a.slot))
    (ok : ∀ a ∈ l, 0 < a.denom ∧ a.steps ≤ 150)
    (ht : ∀ a ∈ l, Trim f a I r) :
    ∑ i ∈ I, (l.map (fun a => collect a (row (r i) (z i) a.slot))).sum ≤
      budget (l.map (reduced f)).sum := by
  induction l with
  | nil => simp [budget]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    rw [show budget (reduced f a+(l.map (reduced f)).sum) =
      budget (reduced f a)+budget (l.map (reduced f)).sum by unfold budget;push_cast;ring]
    have ha := ok a (by simp)
    apply add_le_add _ (ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      (fun j hj => ok j (List.mem_cons_of_mem _ hj)) (fun j hj => ht j (List.mem_cons_of_mem _ hj)))
    apply trim_bound (h a (by simp)) ha.1 ha.2
    intro he hp
    have hh := ht a (by simp) he hp
    simp only [he,row,show (0:ℕ) ≠ 4 by decide,if_neg] at *
    exact hh

theorem combined {upper n : ℕ} {x : ℚ}
    (hc : ∀ i ∈ I, (r i).N ≤ charge s (r i) (z i))
    (h₀ : 1 ≤ value s.main) (hx : 0 ≤ x)
    (hq : (∑ i ∈ I, (r i).Q)+x ≤ rat 200 upper)
    (hl : (∑ i ∈ I, (s.lots.map (fun a => collect a (row (r i) (z i) a.slot))).sum) ≤ budget n) :
    (∑ i ∈ I, (r i).N) + x ≤ budget (s.main*upper*500000 + n) := by
  have hu := sum_le_sum hc
  unfold charge at hu
  rw [sum_add_distrib,←mul_sum] at hu
  have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ value s.main from Dual.val_nn s.main)
  have he := mul_le_mul_of_nonneg_right h₀ hx
  have hy : value s.main * rat 200 upper + budget n = budget (s.main * upper * 500000 + n) := by
    unfold budget value rat;push_cast;ring
  rw [←hy]
  linarith only [hu,hh,he,hl]
end Iris71.Certificate.Corridor.Auction.Peak
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual Settlement ExtraJet
structure Plan where
  range : ExtraJet.Range
  root : ℕ → ℕ
  table : Rows
  quota : ℕ → ℕ
  proof : PeakComplete range 11431922 root table
/-- Each window pays the full price of its lots in both regimes. -/
def selectPlan (_ : Bin) : Option Plan := none
def tax : Option Plan → ℕ → ℕ
  | some p => p.quota
  | none => fun _ => 0
def fits (c : ExtraJet.Range) (i j : Bin) :=
  0 < c.n ∧ 0 < c.q ∧ 215000 < c.top ∧ c.top-215000 ≤ c.first ∧
  i.stop ≤ c.top ∧ c.q ≤ i.lo ∧ c.first ≤ i.gap ∧ j.gap ≤ c.gap
instance (c : ExtraJet.Range) (i j : Bin) : Decidable (fits c i j) := by unfold fits;infer_instance
def ready (i j : Bin) : Option Plan → Bool
  | none => true
  | some p => decide (fits p.range i j) && (sale i).lots.all
      (fun a => if a.slot=0 ∧ 0 < p.quota a.stop then
          pulse p.table a.stop (p.quota a.stop) else true)
def totalDue (i : Bin) := (sale i).main * i.hi * 500000 +
  ((sale i).lots.map (reduced (tax (selectPlan i)))).sum
def ceilingOk (i j : Bin) := budget (totalDue i) + wide (mkFrame 11431922 15480 i j) < 26494/100
instance (i j : Bin) : Decidable (ceilingOk i j) := by unfold ceilingOk;infer_instance
def approved (i j : Bin) :=
  ready i j (selectPlan i) && decide (100000000 ≤ (sale i).main ∧ ceilingOk i j)
def allApproved := (bp0::peakLane).all fun i => (bp0::peakLane).all fun j =>
  if i.lo = j.lo ∨ i.hi = j.lo then approved i j else true
theorem ok : allApproved = true := by decide +kernel

variable {i j : Bin}
theorem lookup (hi : i ∈ bp0::peakLane) (hj : j ∈ bp0::peakLane)
    (adj : i=j ∨ i.hi=j.lo) :
    ready i j (selectPlan i) = true ∧ 100000000 ≤ (sale i).main ∧ ceilingOk i j := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
  have he : i.lo=j.lo ∨ i.hi=j.lo := adj.imp (fun h => congrArg Bin.lo h) id
  simpa only [ite_eq_left he,approved,Bool.and_eq_true,decide_eq_true_eq] using h

open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Module Iris71.Geo
variable {N : Net Ω (Fin 5)} {G C : ℕ} {L : Layers (value 11431922)}
variable {pool : Finset (Ideal R)} {r : Ideal R → Entry} {b : Ideal R → Bool}
variable {fees : ℕ → ℕ → Prop}
theorem shadow (reg : Register N C (15480/1000) i pool b r)
    (sv : WindowSurvey N G C (15480/1000) L)
    (loc : Located N C L fees (bp0::peakLane) i j)
    (src : FourSources Interval.billPeak N C L i pool r)
    (t : TagShadow N C (value (j.gap+215100)) (304/100)) :
    ∀ a ∈ (sale i).lots, Trim (tax (selectPlan i)) a pool r := by
  have ha := (lookup loc.row loc.chosen loc.adjacent).1
  cases he : selectPlan i with
  | none =>
    intro a _ _ h
    exact (Nat.lt_irrefl _ h).elim
  | some p =>
    rw [he] at ha
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ha
    have base : PeakSource N C L pool (fun P => (r P).g) (fun P => (r P).t) (fun P => (r P).N)
        (value i.gap) (value (i.stop-215000)) (rat 200 i.lo) (value (j.gap+215100)) Interval.mgPeak :=
      ⟨src.g,loc.lower,t,Interval.billPeak.gv⟩
    have times : Mass pool (fun P => (r P).g) (fun P => (r P).t) (value 215000) (value p.range.top) :=
      ⟨src.g.nonneg,reg.time,fun P hp => (reg.stop P hp).trans (Dual.val_le.mpr ha.1.2.2.2.2.1)⟩
    have valid : Valid p.range (value i.gap) (value (i.stop-215000)) (rat 200 i.lo) (value (j.gap+215100)) := by
      obtain ⟨hn,hq,hl,he',ht,hlo,hg,hj⟩ := ha.1
      exact ⟨hn,hq,hl,he',(clock_range loc.valid).2.1,
        Dual.val_le.mpr (Nat.sub_le_sub_right ht _),(rat_le (by decide : 0 < 200)).mpr hlo,
        Dual.val_le.mpr hg,Dual.val_le.mpr (loc.gap.trans hj),Dual.val_le.mpr (Nat.add_le_add_right hj _)⟩
    intro a hm h₀ hp
    change 0 < p.quota a.stop at hp
    have h := List.all_eq_true.mp ha.2 a hm
    simp only [h₀,hp,true_and,if_true] at h
    unfold Lot.pay
    simp only [h₀,coord]
    exact p.proof.moment sv valid base times h
end Iris71.Certificate.Corridor.Auction.Peak
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Settlement Iris71.Dual
variable {ι : Type} {I : Finset ι} {r : ι → Dual.Entry} {z : ι → ℚ}

theorem weighted {i j : Bin} {card : ℕ} {x : ℚ}
    (hi : i ∈ bp0::peakLane) (hj : j ∈ bp0::peakLane) (hadj : i=j ∨ i.hi=j.lo)
    (hs : (mkFrame 11431922 15480 i j).safe (peakCost i))
    (hgrid : ∀ a ∈ (sale i).lots, a.Full I (fun v => row (r v) (z v) a.slot))
    (hrow : ∀ a ∈ I, ∃ x : Quote, Applies x (r a) (z a) ∧ 10000000000000000 ≤ score x (sale i))
    (hx : 0 ≤ x) (hq : (∑ a ∈ I, (r a).Q)+x ≤ rat 200 i.hi)
    (loss : (card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + (mkFrame 11431922 15480 i j).bill ∨
      ((card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + wide (mkFrame 11431922 15480 i j)) ∧
      (∀ b ∈ (sale i).lots, Trim (tax (selectPlan i)) b I r)) :
    card < 264940000000000000 := by
  have hv := List.all_eq_true.mp auctionOk i hi
  change legal (sale i) i.hi (peakCost i) = true at hv
  simp only [legal,Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
  have ok : ∀ a ∈ (sale i).lots, 0 < a.denom ∧ a.steps ≤ 150 :=
    fun a ha => ⟨hv.1.2 a ha,hv.2 a ha⟩
  have hc : ∀ a ∈ I, (r a).N ≤ charge (sale i) (r a) (z a) := by
    intro a ha
    obtain ⟨x,u,h⟩ := hrow a ha
    exact cover u ok h
  obtain ⟨_,spare,hw⟩ := lookup hi hj hadj
  have h₀ := (show (1:ℚ) ≤ value 100000000 by norm_num [value,rat]).trans (Dual.val_le.mpr spare)
  have hu (y : ℕ) := combined (n:=y) hc h₀ hx hq
  apply (Nat.cast_lt (α:=ℚ)).mp
  push_cast
  rcases loss with he|⟨he,ht⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hs
    have hr : (∑ a ∈ I, (r a).N) + x ≤ budget (peakCost i) := by
      rw [← hv.1.1]
      exact hu _ (collect_all hgrid ok)
    unfold budget at hr
    unfold Settlement.scale at he
    linarith only [hr,hb,he]
  have hr : (∑ a ∈ I, (r a).N) + x ≤ budget (totalDue i) := hu _ (reduce_all hgrid ok ht)
  unfold ceilingOk at hw
  unfold Settlement.scale at he
  linarith only [hr,he,hw]
end Iris71.Certificate.Corridor.Auction.Peak
end
end PackPeakCap7114

section PackPeakRedeem7114
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Geo Iris71.Motion Finset Iris71.Certificate.Data Interval
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry
open Ribbon.Store (Cards)
variable {G C k : ℕ} {E : ℚ} {L : Layers (value 11431922)} {i j : Bin}
variable {F : Motion} {mode d factor : ℕ} {rt pt : ℕ → ℕ} {cut : ℚ} {cfg : DualRate}
variable {ι : Type} {I : Finset ι} {w t N' u : ι → ℚ} {m : Manifest} {a : Times} {c : Cards} {p : Sheet}
variable {W z h : ℕ}
theorem expandedPeak {N : Net Ω (Fin 5)} {cost : ℕ → ℕ → Prop} {l : List Bin}
    (sv : WindowSurvey N G C E L) (loc : Located N C L cost l i j)
    (hc : m.clock i = true) : PayTable L 8192 100000000 (maxClock i m.widths) := by
  have hq : ClockPressure L (value 215000) (value i.gap) (value (i.stop-215000))
      (value 170000) (rat 200 i.lo) :=
    fun a ha hr hz => EitherPane.row loc.lower sv.left sv.right a ha hr hz
  obtain ⟨hs,hδ,hδs⟩ := span_limits loc.valid
  unfold Manifest.clock at hc
  unfold maxClock
  by_cases hlo : i.lo = 0
  · rw [ite_eq_left hlo] at hc ⊢
    have ha : 11431922 ≤ 100000000 := by decide
    apply PayTable.free (by decide) (by decide)
    exact (Dual.val_le.mpr ha).trans (by norm_num [Dual.val,Dual.unit,rat])
  simp only [hlo,if_false] at hc ⊢
  have hc := unpackClock hc
  apply Ribbon.Store.stretch_table
  · simp only [clockTable,Bool.and_eq_true] at hc
    exact hc.1
  intro a ha
  have e := clockTable.sound fourthRoots twoThirdsValid hs hδ hδs
    (by decide) (by decide) hc ha
  have w := hq.width (rat_nonneg _ _) (rat_pos (by decide) hs)
    (rat_pos (by decide) hδ) ((rat_le (by decide)).mpr hδs) (rat_pos (by decide) (by decide))
    (rat_pos (by decide) (Nat.pos_of_ne_zero hlo)) le_rfl (strip_nonneg _ _) e
  rw [add_sub_cancel] at w
  exact w


theorem reduce_coarse {s v : ℚ} (hc : CoarseSource L (value 215000) s v I u t)
    (hn : ∀ x ∈ I, 0 ≤ w x) (hu : ∀ x ∈ I, w x ≤ u x) :
    CoarseSource L (value 215000) s v I w t := by
  refine ⟨hn,hc.start,hc.gap,?_⟩
  intro J sub pos i hi hr ht
  obtain ⟨q,hq⟩ := hc.layer J sub (pos.trans_le (sum_le_sum fun x hx => hu x (sub hx))) i hi hr ht
  refine ⟨q,le_trans ?_ hq⟩
  unfold parentDebit
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hu x (sub hx))
    (mul_nonneg (le_max_left ..) (le_max_left ..))

theorem scaled_limit (hf : 0 < factor) (ha : factor*h ≤ W)
    (mc : AtMass I (fun x => w x/factor) t (value h) (value z)) :
    AtMass I w t (value W) (value z) := by
  intro J sub hp hw
  have hf' : 0 < (factor:ℚ) := by exact_mod_cast hf
  have ht : 0 < ∑ x ∈ J,w x/factor := by rw [← sum_div]; exact div_pos hp hf'
  have hv : value h ≤ ∑ x ∈ J,w x/factor := by
    rw [← sum_div,le_div_iff₀ hf']
    apply le_trans _ hw
    convert (Dual.val_le.mpr ha) using 1 <;> try rfl
    unfold value Dual.val Dual.unit rat
    push_cast
    ring
  have goal := mc J sub ht hv
  have eq : mean J (fun x => w x/factor) t = mean J w t := by
    unfold mean
    simp only [div_mul_eq_mul_div,←sum_div]
    field_simp
  rwa [eq] at goal

def OuterSource (L : Layers (value 11431922)) (i : Bin) (I : Finset ι) (w t : ι → ℚ) :=
  CoarseSource L (value 215000) (value i.gap) ((15480/1000)*Dual.V) I w t

theorem Stamped.boundary (ok : Stamped m i p)
    (hx : PayTable L 8192 100000000 (maxClock i m.widths))
    (hc : OuterSource L i I w t) (hs : m.outer.has z W 1 h = true) :
    AtMass I w t (value W) (value z) := by
  obtain ⟨hl,hz,hw⟩ := of_decide_eq_true hs
  rw [one_mul] at hw
  unfold OuterSource at hc
  rw [←billPeak.hc.heavy,←billPeak.hc.volume] at hc
  have pay := Ribbon.Store.payOuter (F:=mgPeak) hc Ribbon.Store.average hx okgPeak
    (allN_eq.mp ok.outer h hl)
  exact pay.mono (Dual.val_le.mpr hw) (Dual.val_le.mpr hz)

theorem Stamped.wide (ok : Stamped m i p)
    (hx : PayTable L 8192 100000000 (maxClock i m.widths))
    (hc : OuterSource L i I u t) (hf : 0 < factor)
    (hn : ∀ x ∈ I, 0 ≤ w x) (hu : ∀ x ∈ I, w x ≤ factor*u x)
    (hs : m.outer.has z W factor h = true) :
    AtMass I w t (value W) (value z) := by
  obtain ⟨hl,hz,hw⟩ := of_decide_eq_true hs
  have hf' : 0 < (factor:ℚ) := by exact_mod_cast hf
  apply scaled_limit hf hw
  refine ok.boundary hx (reduce_coarse hc (fun x tx => div_nonneg (hn x tx) hf'.le)
    (fun x tx => (div_le_iff₀ hf').mpr (by rw [mul_comm]; exact hu x tx))) (h:=h) ?_
  exact decide_eq_true ⟨hl,hz,by simp⟩

def Charges (c : Cards) (d : DualRate) (I : Finset ι) (w t : ι → ℚ) :=
  ∀ {z W h}, c.supports d z W h = true → AtMass I w t (value W) (value z)

theorem issued (H : F.Timed cut mode L I w t N' (value 215000) (value i.gap)
    (value (i.stop-215000)) (value 170000) (rat 200 i.lo))
    (hd : d = if mode = 3 then 2 else 3)
    (hR : Roots 8192 100000000 (d+1) rt pt)
    (hX : PayTable L 8192 100000000 (maxClock i m.widths))
    (hi : i.check = true) (hC : cfg.Valid F 100000000 cut)
    (audit : c.ok (config i d) 11431922 rt pt (maxClock i m.widths) = true) :
    Charges c cfg I w t := by
  obtain ⟨hs,hδ,hδs⟩ := span_limits hi
  intro z W h hit
  exact Ribbon.Store.pay (m:=config i d) H hd hs hδ hδs hR hX hC audit hit

theorem Stamped.ranges (ok : Stamped m i p)
    (hx : PayTable L 8192 100000000 (maxClock i m.widths))
    (hc : OuterSource L i I u t) (hf : 0 < factor)
    (hn : ∀ x ∈ I, 0 ≤ w x) (hu : ∀ x ∈ I, w x ≤ factor*u x)
    (cap : (∑ x ∈ I,u x) ≤ 1532)
    (made : Charges c cfg I w t) (go : a.goal i m.outer factor c cfg = true) :
    a.ranges.Ready 100000000 215000 i.stop I w t := by
  apply Rows.ready (by decide) go
  intro j hj hg
  dsimp only at hg
  split at hg
  · rename_i big
    intro J sub _ hw
    have ub : (∑ x ∈ J,w x) ≤ factor*1532 := by
      apply le_trans (sum_le_sum fun x tx => hu x (sub tx))
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg sub (fun x tx _ => hc.nonneg x tx)).trans cap)
        (Nat.cast_nonneg _)
    have lt := rat_lt (by decide : 0 < 100000000) big
    have eq : rat 100000000 (factor*153200000000) = (factor:ℚ)*1532 := by
      norm_num [rat]; ring
    exact (lt.not_ge ((hw.trans ub).trans eq.ge)).elim
  split at hg
  · exact ok.wide hx hc hf hn hu hg
  exact made hg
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
open Iris71.Geo Iris71.Motion Finset Iris71.Certificate.Data Interval
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry
open Ribbon.Store (Cards)
variable {G C : ℕ} {L : Layers (value 11431922)} {i j : Bin} {N : Net Ω (Fin 5)}
variable {pool : Finset (Ideal R)} {r : Ideal R → Dual.Entry} {b : Ideal R → Bool}
variable {m : Manifest} {p : Sheet} {z : Ideal R → ℚ}

def Fifth (L : Layers (value 11431922)) (i : Bin) (pool : Finset (Ideal R))
    (r : Ideal R → Dual.Entry) (z : Ideal R → ℚ) :=
  mZPeak.Timed (baseProjection.cutoff mZPeak) 3 L pool z
    (fun P => (r P).t) (fun P => (r P).N)
    (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo)

theorem Stamped.receipt (ok : Stamped m i p)
    (s : Selection N G C (15480/1000) L 5135242 (bp0::peakLane) i j)
    (src : FourSources billPeak N C L i pool r) (reg : Register N C (15480/1000) i pool b r)
    (fifth : Fifth L i pool r z) (hz : ∀ P ∈ pool, z P ≤ 2*(r P).H)
    (a : Lot) (ha : a ∈ p.rate.lots) :
    GridBound pool (fun P => row (r P) (z P) a.slot) a := by
  have sv := s.survey
  have hx := expandedPeak sv s.located ok.clock
  have base := peak_limits.bound s.located.row src.B reg.stop
  have capJ := peak_limits.bound s.located.row src.J reg.stop
  have hg : ∀ P ∈ pool, (r P).g ≤ 2 * (r P).H := by
      intro P hp
      have h₀ : 0 ≤ (r P).H := src.B.nonneg P hp
      unfold Dual.Entry.g
      split
      · rename_i h
        by_cases he : P = ⊥
        · rw [(reg.idle P hp he).1] at h
          contradiction
        have hhalf := first_half P _ sv.scale.large (reg.parent P hp he)
        rw [reg.jet P hp he,reg.first P hp he]
        linarith only [hhalf]
      exact mul_nonneg (by norm_num) h₀
  have hh : ∀ P ∈ pool, (r P).h ≤ (r P).H := by
    intro P hp
    unfold Dual.Entry.h
    split
    · exact le_rfl
    exact src.B.nonneg P hp

  have cg : Charges m.g.cards dgPeak pool (fun P => (r P).g) (fun P => (r P).t) := issued src.jet rfl Ribbon.Store.cubic hx s.located.valid billPeak.gv
    (Bool.and_eq_true_iff.mp ok.base).1
  have ch : Charges m.h.cards dhPeak pool (fun P => (r P).h) (fun P => (r P).t) := issued src.plane rfl Ribbon.Store.quartic hx s.located.valid billPeak.hv
    (Bool.and_eq_true_iff.mp ok.front).1
  have cz : Charges m.z dZPeak pool z (fun P => (r P).t) := issued fifth rfl Ribbon.Store.cubic hx s.located.valid okZPeak ok.fifth
  have rg := ok.ranges hx src.B (by decide : 0 < 2) src.jet.nonneg
    (by simpa only [Nat.cast_ofNat] using hg) base cg ok.g
  have rh := ok.ranges hx src.B (by decide : 0 < 1) src.plane.nonneg
    (by simpa only [Nat.cast_one,one_mul] using hh) base ch ok.h
  have rz := ok.ranges hx src.B (by decide : 0 < 2) fifth.nonneg
    (by simpa only [Nat.cast_ofNat] using hz) base cz ok.z
  have rb := ok.ranges hx src.B (by decide : 0 < 1) src.B.nonneg
    (by simp) base (c:=[]) (cfg:=dgPeak) (by intro _ _ _ h; simp [Ribbon.Store.Cards.supports] at h) ok.side
  have rj := ok.ranges hx src.J (by decide : 0 < 1) src.J.nonneg
    (by simp) capJ (c:=[]) (cfg:=dgPeak) (by intro _ _ _ h; simp [Ribbon.Store.Cards.supports] at h) ok.side
  obtain ⟨hs,good⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.fees a ha)
  have lim : a.slot ≤ 4 := of_decide_eq_true hs
  let u := (m.choose a.slot).ranges
  refine ⟨u.last,fun j => value (u.w j), fun j => value (u.z j),
    value 215000,value i.stop,?_,⟨?_,reg.time,reg.stop⟩,Lot.cost good⟩
  · unfold u
    match he : a.slot with
    | 0 => exact rg
    | 1 => exact rh
    | 2 => exact rb
    | 3 => exact rj
    | 4 => exact rz
    | _+5 => omega
  match he : a.slot with
  | 0 => exact src.jet.nonneg
  | 1 => exact src.plane.nonneg
  | 2 => exact src.B.nonneg
  | 3 => exact src.J.nonneg
  | 4 => exact fifth.nonneg
  | _+5 => omega
end Iris71.Certificate.Corridor.Auction.Peak
end
end
end PackPeakRedeem7114
