import ProximityPrize.SubmissionLower.RevisedAward
import ProximityPrize.SubmissionLower.RevisedSpot
import ProximityPrize.SubmissionLower.Fare7112
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
theorem audited {k : ℕ} {i : Bin} (hk : k ≤ 4) (hi : i ∈ Settlement.lane k) :
    Surveyed (venue k i) := by
  interval_cases k
  · exact survey0 i hi
  · exact survey1 i hi
  · exact survey2 i hi
  · exact survey3 i hi
  exact survey4 i hi
end Iris71.Certificate.Corridor.Auction
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def Field72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      0 < r.N → Witness (venue (band h m) i) r

theorem prices72 (f : Field72) : Prices72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have hs := quoted_at hk s.sel.located.row
  have hc := audited hk s.sel.located.row
  intro _ _ _ P hp
  exact q.spot (D:=plan.terms) s.sel s.count hs.stop hs.ceiling hc.1 hc.2.1 hc.2.2 hp (f s cut sel P hp)
end Atlas71.Physical.Mixed.Numeric
end
end
