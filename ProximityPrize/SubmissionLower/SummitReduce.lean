import ProximityPrize.SubmissionLower.RevisedBases
import ProximityPrize.SubmissionLower.SummitWindow7114
import ProximityPrize.SubmissionLower.SexticBooks
import ProximityPrize.SubmissionLower.PeakBooks0
import ProximityPrize.SubmissionLower.PeakBooks1
import ProximityPrize.SubmissionLower.PeakBooks2
import ProximityPrize.SubmissionLower.PeakBooks3
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical

variable {g f : Decoders} {w : K} {t : Finset K} {r : I → K}
variable {B V : Polynomial K} {a h m : ℕ}


theorem peakPricing : Catalog.PeakLane7116 1008 1165 827 0 :=
  ⟨Catalog.Ridge.col0_0,Catalog.Ridge.col1_0,Catalog.Ridge.col2_0,Catalog.Ridge.col3_0⟩

def Peak7114 : Prop :=
  ∃ (g : Decoders) (w : K) (t : Finset K) (h m : ℕ),
    Iris71.Geo.Ruling.Tuned.Agreement g w t h ∧ 264940000000000000 = t.card ∧
    1033 ≤ h ∧ h ≤ 1165 ∧ 827 ≤ m ∧ m ≤ h ∧
    Catalog.Tight5 g w t h m ∧ Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m ∧
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) ∧
    View.PeakPicked g w t h peak7114


theorem reduce_peak (hcol : Reported72) (c : Chord r g t B V f a w)
    (hn : 264940000000000000 = t.card)
    (agree : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card)
    (lo : a + 1033 ≤ B.natDegree) (hi : B.natDegree ≤ a + 1165) : Peak7114 := by
  let h := B.natDegree-a
  have hl : 1033 ≤ h := by unfold h;omega
  have hu : h ≤ 5516 := by unfold h;omega
  have ht : h ≤ 1165 := by unfold h;omega
  have he : a+h=B.natDegree := by unfold h;omega
  obtain ⟨m,hm,pr,lf⟩ := quintic_prices hl hu c agree he
  by_cases hs : 827 ≤ m
  · have h5 : Catalog.Tight5 g w t h m := peakPricing.components hl ht hm hs c agree he lf
    have h6 : Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m := Iris71.Geo.Radial.Sextic.Uniform.Catalog.schedule.components hl ht hm hs c agree he lf
    have ok : peak7114.matches h m := by simp [Panel.matches,peak7114]; omega
    obtain ⟨U,u⟩ := Panel.obtain_layer peak_valid ok hm c agree he lf
    have view : View peak7114 h m := ⟨peak_valid,ok,Donor.hi u⟩
    exact ⟨g,w,t,h,m,⟨r,B,V,f,a,c,agree,he⟩,hn,hl,ht,hs,hm,h5,h6,lf, view.selectPeak u⟩
  have clear : 1166 ≤ h ∨ m < 827 := by omega
  obtain ⟨ok,hh⟩ := selection hl hu hm clear
  obtain ⟨U,u⟩ := Panel.obtain_layer ok hh hm c agree he lf
  have hd : Five g w t h m := by
    have v : View (panel h m) h m := ⟨ok,hh,Donor.hi u⟩
    clear ok hh
    unfold Five
    unfold panel at v u
    split_ifs at v u ⊢ <;> first | omega | exact v.select1 u | exact v.select2 u
  obtain ⟨hk,N,L,i,j,hw,hf,hz⟩ := open_five hd
  have scene : Scene g w t h m N L i j :=
    ⟨⟨r,B,V,f,a,c,agree,he⟩,hn,by omega,hu,hm,⟨pr clear,clear,lf⟩,hw,hz⟩
  obtain ⟨cut,sel⟩ := scene.assignment
  obtain ⟨ledger⟩ := hcol scene cut sel
  exfalso
  exact ledger.bound sel hw hf (certified h m) hk (adjusted h m (by omega)) scene.data ⟨by omega,hu⟩ hn
end Atlas71.Physical.Mixed.Numeric
end
