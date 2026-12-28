import ProximityPrize.SubmissionLower.RevisedPick
import ProximityPrize.SubmissionLower.RevisedPlan
import ProximityPrize.SubmissionLower.RevisedWave
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def AllRows (k M : ℕ) :=
  ∀ i ∈ Settlement.lane k, (book72 k i).Complete k M i

structure Pressure72 : Prop where
  first : AllRows 0 11912438
  second : AllRows 1 12176043
  third : AllRows 2 12559854
  fourth : AllRows 3 12087628
  last : AllRows 4 13895017

theorem Pressure72.applies (u : Pressure72) (h m : ℕ) :
    AllRows (band h m) (panel h m).mass := by
  unfold Atlas71.Physical.Mixed.Numeric.panel Atlas71.Physical.Mixed.Numeric.band
  split_ifs
  · exact u.first
  · exact u.second
  · exact u.third
  · exact u.fourth
  exact u.last

def Prices72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut, (venue (band h m) i).Assessed (postedRow N C i plan.terms Δ cut P)

theorem assembled (u : Pressure72) (p : Prices72) : Allocated72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  let pick := choose N C i plan.terms Δ cut
  refine ⟨⟨Δ,rfl,pick,postings_active N C i plan.terms Δ cut,p s cut sel,?_⟩⟩
  intro src a ha hs
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  have loc := s.sel.located
  have reg := q.register ((panel h m).slope/1000) pick loc.gap
  exact (u.applies h m i loc.row).receipt (plan.ordered i loc.row) plan.limits loc.row
    s.sel.survey loc src reg a ha hs
end Atlas71.Physical.Mixed.Numeric
end
end
