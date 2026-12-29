import ProximityPrize.SubmissionLower.RevisedAward
import ProximityPrize.SubmissionLower.RevisedSpot
import ProximityPrize.SubmissionLower.Fare7112
set_option linter.all false

set_option Elab.async false
-- Source module RevisedField
section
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
end

-- Source module RevisedAccord
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 10000000
set_option maxRecDepth 48000
namespace Iris71.Certificate.Corridor.Auction
def Enables (p : QuotePanel) (slope cap : ℕ) : Prop :=
  Qualified p ((slope:ℚ)/1000) cap ∧ Lines.Ready p.sheet.law ((slope:ℚ)/1000)
theorem morePanels {k slope cap : ℕ} {l : List Bin} {i : Bin}
    (h : Enables (venue k i) slope cap)
    (next : ∀ j ∈ l, Enables (venue k j) slope cap) :
    ∀ j ∈ i::l, Enables (venue k j) slope cap := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|u
  · exact h
  exact next j u
theorem enablesBand0 : ∀ i ∈ Settlement.lane 0, Enables (venue 0 i) 15959 1165 :=
  fun _ h => by simp [Settlement.lane] at h
theorem enables67 : Enables panel67 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables93 : Enables panel93 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables16 : Enables panel16 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables42 : Enables panel42 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables68 : Enables panel68 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables94 : Enables panel94 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables17 : Enables panel17 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables43 : Enables panel43 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables69 : Enables panel69 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables95 : Enables panel95 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables18 : Enables panel18 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables44 : Enables panel44 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables70 : Enables panel70 16374 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand1 : ∀ i ∈ Settlement.lane 1, Enables (venue 1 i) 16374 1165 :=
  morePanels (i:=b1_0) enables67 <|
  morePanels (i:=b1_1) enables93 <|
  morePanels (i:=b1_2) enables16 <|
  morePanels (i:=b1_3) enables42 <|
  morePanels (i:=b1_4) enables68 <|
  morePanels (i:=b1_5) enables94 <|
  morePanels (i:=b1_6) enables17 <|
  morePanels (i:=b1_7) enables43 <|
  morePanels (i:=b1_8) enables69 <|
  morePanels (i:=b1_9) enables95 <|
  morePanels (i:=b1_10) enables18 <|
  morePanels (i:=b1_11) enables44 <|
  morePanels (i:=b1_12) enables70 <|
  (by simp [Iris71.Certificate.Corridor.lane4])
theorem enables96 : Enables panel96 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables19 : Enables panel19 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables45 : Enables panel45 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables71 : Enables panel71 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables97 : Enables panel97 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables20 : Enables panel20 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables46 : Enables panel46 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables72 : Enables panel72 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables98 : Enables panel98 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables21 : Enables panel21 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables47 : Enables panel47 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand2 : ∀ i ∈ Settlement.lane 2, Enables (venue 2 i) 17555 1165 :=
  morePanels (i:=b2_0) enables96 <|
  morePanels (i:=b2_1) enables19 <|
  morePanels (i:=b2_2) enables45 <|
  morePanels (i:=b2_3) enables71 <|
  morePanels (i:=b2_4) enables97 <|
  morePanels (i:=b2_5) enables20 <|
  morePanels (i:=b2_6) enables46 <|
  morePanels (i:=b2_7) enables72 <|
  morePanels (i:=b2_8) enables98 <|
  morePanels (i:=b2_9) enables21 <|
  morePanels (i:=b2_10) enables47 <|
  (by simp [Iris71.Certificate.Corridor.lane4])
theorem enables73 : Enables panel73 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables99 : Enables panel99 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables22 : Enables panel22 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables48 : Enables panel48 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables74 : Enables panel74 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables100 : Enables panel100 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables23 : Enables panel23 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables49 : Enables panel49 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables75 : Enables panel75 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables101 : Enables panel101 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables24 : Enables panel24 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables50 : Enables panel50 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables76 : Enables panel76 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand3 : ∀ i ∈ Settlement.lane 3, Enables (venue 3 i) 16095 1626 :=
  morePanels (i:=b3_0) enables73 <|
  morePanels (i:=b3_1) enables99 <|
  morePanels (i:=b3_2) enables22 <|
  morePanels (i:=b3_3) enables48 <|
  morePanels (i:=b3_4) enables74 <|
  morePanels (i:=b3_5) enables100 <|
  morePanels (i:=b3_6) enables23 <|
  morePanels (i:=b3_7) enables49 <|
  morePanels (i:=b3_8) enables75 <|
  morePanels (i:=b3_9) enables101 <|
  morePanels (i:=b3_10) enables24 <|
  morePanels (i:=b3_11) enables50 <|
  morePanels (i:=b3_12) enables76 <|
  (by simp [Iris71.Certificate.Corridor.lane4])
theorem enables102 : Enables panel102 10751 5505 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand4 : ∀ i ∈ Settlement.lane 4, Enables (venue 4 i) 10751 5505 :=
  morePanels (i:=b4_0) enables102 <|
  (by simp [Iris71.Certificate.Corridor.lane4])
end Iris71.Certificate.Corridor.Auction
end

section
set_option maxHeartbeats 3500000
set_option maxRecDepth 33000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

theorem bandService (h m : ℕ) (hi : h ≤ 5505) :
    5411000 ≤ (panel h m).mass ∧ ∃ cap, h ≤ cap ∧
      ∀ i ∈ Settlement.lane (band h m), Enables (venue (band h m) i) (panel h m).slope cap := by
  unfold Atlas71.Physical.Mixed.Numeric.panel Atlas71.Physical.Mixed.Numeric.band
  split_ifs
  · exact ⟨by decide,1165,by omega,enablesBand0⟩
  · exact ⟨by decide,1165,by omega,enablesBand1⟩
  · exact ⟨by decide,1165,by omega,enablesBand2⟩
  · exact ⟨by decide,1626,by omega,enablesBand3⟩
  · exact ⟨by decide,5505,by omega,enablesBand4⟩
theorem Scene.service {g w t h m N rows i j} (s : Scene g w t h m N rows i j) :
    Service g w t N ((panel h m).cost h*1000) i j ((panel h m).slope/1000)
      (venue (band h m) i) := by
  obtain ⟨hm,c,hc,ready⟩ := bandService h m s.high
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have hq := quoted_at hk s.sel.located.row
  have a := audited hk s.sel.located.row
  have v := ready i s.sel.located.row
  exact v.1.service (by have := s.low;omega) s.high hc s.data s.sel
    ⟨hq.ceiling,hq.sheet,hq.stop,a.1,a.2.1,a.2.2,v.2,hq.verified⟩ hm
end Atlas71.Physical.Mixed.Numeric
end
end
end
