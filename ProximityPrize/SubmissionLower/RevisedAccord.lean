import ProximityPrize.SubmissionLower.RevisedService
import ProximityPrize.SubmissionLower.RevisedField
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
theorem enables0 : Enables panel0 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables26 : Enables panel26 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables52 : Enables panel52 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables78 : Enables panel78 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables1 : Enables panel1 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables27 : Enables panel27 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables53 : Enables panel53 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables79 : Enables panel79 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables2 : Enables panel2 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables28 : Enables panel28 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables54 : Enables panel54 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables80 : Enables panel80 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables3 : Enables panel3 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables29 : Enables panel29 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables55 : Enables panel55 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables81 : Enables panel81 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables4 : Enables panel4 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables30 : Enables panel30 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables56 : Enables panel56 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables82 : Enables panel82 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables5 : Enables panel5 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables31 : Enables panel31 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables57 : Enables panel57 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables83 : Enables panel83 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables6 : Enables panel6 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables32 : Enables panel32 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables58 : Enables panel58 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables84 : Enables panel84 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables7 : Enables panel7 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables33 : Enables panel33 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables59 : Enables panel59 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables85 : Enables panel85 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables8 : Enables panel8 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables34 : Enables panel34 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables60 : Enables panel60 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables86 : Enables panel86 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables9 : Enables panel9 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables35 : Enables panel35 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables61 : Enables panel61 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables87 : Enables panel87 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables10 : Enables panel10 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables36 : Enables panel36 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables62 : Enables panel62 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables88 : Enables panel88 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables11 : Enables panel11 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables37 : Enables panel37 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables63 : Enables panel63 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables89 : Enables panel89 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables12 : Enables panel12 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables38 : Enables panel38 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables64 : Enables panel64 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables90 : Enables panel90 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables13 : Enables panel13 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables39 : Enables panel39 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables65 : Enables panel65 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables91 : Enables panel91 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables14 : Enables panel14 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables40 : Enables panel40 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables66 : Enables panel66 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables92 : Enables panel92 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables15 : Enables panel15 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables41 : Enables panel41 15959 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand0 : ∀ i ∈ Settlement.lane 0, Enables (venue 0 i) 15959 999 :=
  morePanels (i:=b0_0) enables0 <|
  morePanels (i:=b0_1) enables26 <|
  morePanels (i:=b0_2) enables52 <|
  morePanels (i:=b0_3) enables78 <|
  morePanels (i:=b0_4) enables1 <|
  morePanels (i:=b0_5) enables27 <|
  morePanels (i:=b0_6) enables53 <|
  morePanels (i:=b0_7) enables79 <|
  morePanels (i:=b0_8) enables2 <|
  morePanels (i:=b0_9) enables28 <|
  morePanels (i:=b0_10) enables54 <|
  morePanels (i:=b0_11) enables80 <|
  morePanels (i:=b0_12) enables3 <|
  morePanels (i:=b0_13) enables29 <|
  morePanels (i:=b0_14) enables55 <|
  morePanels (i:=b0_15) enables81 <|
  morePanels (i:=b0_16) enables4 <|
  morePanels (i:=b0_17) enables30 <|
  morePanels (i:=b0_18) enables56 <|
  morePanels (i:=b0_19) enables82 <|
  morePanels (i:=b0_20) enables5 <|
  morePanels (i:=b0_21) enables31 <|
  morePanels (i:=b0_22) enables57 <|
  morePanels (i:=b0_23) enables83 <|
  morePanels (i:=b0_24) enables6 <|
  morePanels (i:=b0_25) enables32 <|
  morePanels (i:=b0_26) enables58 <|
  morePanels (i:=b0_27) enables84 <|
  morePanels (i:=b0_28) enables7 <|
  morePanels (i:=b0_29) enables33 <|
  morePanels (i:=b0_30) enables59 <|
  morePanels (i:=b0_31) enables85 <|
  morePanels (i:=b0_32) enables8 <|
  morePanels (i:=b0_33) enables34 <|
  morePanels (i:=b0_34) enables60 <|
  morePanels (i:=b0_35) enables86 <|
  morePanels (i:=b0_36) enables9 <|
  morePanels (i:=b0_37) enables35 <|
  morePanels (i:=b0_38) enables61 <|
  morePanels (i:=b0_39) enables87 <|
  morePanels (i:=b0_40) enables10 <|
  morePanels (i:=b0_41) enables36 <|
  morePanels (i:=b0_42) enables62 <|
  morePanels (i:=b0_43) enables88 <|
  morePanels (i:=b0_44) enables11 <|
  morePanels (i:=b0_45) enables37 <|
  morePanels (i:=b0_46) enables63 <|
  morePanels (i:=b0_47) enables89 <|
  morePanels (i:=b0_48) enables12 <|
  morePanels (i:=b0_49) enables38 <|
  morePanels (i:=b0_50) enables64 <|
  morePanels (i:=b0_51) enables90 <|
  morePanels (i:=b0_52) enables13 <|
  morePanels (i:=b0_53) enables39 <|
  morePanels (i:=b0_54) enables65 <|
  morePanels (i:=b0_55) enables91 <|
  morePanels (i:=b0_56) enables14 <|
  morePanels (i:=b0_57) enables40 <|
  morePanels (i:=b0_58) enables66 <|
  morePanels (i:=b0_59) enables92 <|
  morePanels (i:=b0_60) enables15 <|
  morePanels (i:=b0_61) enables41 <|
  (by simp)
theorem enables67 : Enables panel67 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables93 : Enables panel93 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables16 : Enables panel16 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables42 : Enables panel42 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables68 : Enables panel68 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables94 : Enables panel94 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables17 : Enables panel17 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables43 : Enables panel43 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables69 : Enables panel69 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables95 : Enables panel95 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables18 : Enables panel18 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables44 : Enables panel44 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables70 : Enables panel70 16374 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand1 : ∀ i ∈ Settlement.lane 1, Enables (venue 1 i) 16374 999 :=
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
  (by simp)
theorem enables96 : Enables panel96 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables19 : Enables panel19 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables45 : Enables panel45 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables71 : Enables panel71 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables97 : Enables panel97 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables20 : Enables panel20 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables46 : Enables panel46 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables72 : Enables panel72 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables98 : Enables panel98 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables21 : Enables panel21 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables47 : Enables panel47 17484 999 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand2 : ∀ i ∈ Settlement.lane 2, Enables (venue 2 i) 17484 999 :=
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
  (by simp)
theorem enables73 : Enables panel73 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables99 : Enables panel99 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables22 : Enables panel22 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables48 : Enables panel48 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables74 : Enables panel74 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables100 : Enables panel100 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables23 : Enables panel23 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables49 : Enables panel49 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables75 : Enables panel75 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables101 : Enables panel101 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables24 : Enables panel24 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables50 : Enables panel50 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables76 : Enables panel76 16095 1467 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand3 : ∀ i ∈ Settlement.lane 3, Enables (venue 3 i) 16095 1467 :=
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
  (by simp)
theorem enables102 : Enables panel102 11070 5460 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables25 : Enables panel25 11070 5460 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables51 : Enables panel51 11070 5460 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables77 : Enables panel77 11070 5460 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables103 : Enables panel103 11070 5460 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand4 : ∀ i ∈ Settlement.lane 4, Enables (venue 4 i) 11070 5460 :=
  morePanels (i:=b4_0) enables102 <|
  morePanels (i:=b4_1) enables25 <|
  morePanels (i:=b4_2) enables51 <|
  morePanels (i:=b4_3) enables77 <|
  morePanels (i:=b4_4) enables103 <|
  (by simp)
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

theorem bandService (h m : ℕ) (hi : h ≤ 5460) :
    5411000 ≤ (panel h m).mass ∧ ∃ cap, h ≤ cap ∧
      ∀ i ∈ Settlement.lane (band h m), Enables (venue (band h m) i) (panel h m).slope cap := by
  unfold Atlas71.Physical.Mixed.Numeric.panel Atlas71.Physical.Mixed.Numeric.band
  split_ifs
  · exact ⟨by decide,999,by omega,enablesBand0⟩
  · exact ⟨by decide,999,by omega,enablesBand1⟩
  · exact ⟨by decide,999,by omega,enablesBand2⟩
  · exact ⟨by decide,1467,by omega,enablesBand3⟩
  · exact ⟨by decide,5460,by omega,enablesBand4⟩
theorem Scene.service {g w t h m N rows i j} (s : Scene g w t h m N rows i j) :
    Service g w t N ((panel h m).cost h*1000) i j ((panel h m).slope/1000)
      (venue (band h m) i) := by
  obtain ⟨hm,c,hc,ready⟩ := bandService h m s.high
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have hq := quoted_at hk s.sel.located.row
  have a := audited hk s.sel.located.row
  have v := ready i s.sel.located.row
  exact v.1.service s.low s.high hc s.data s.sel
    ⟨hq.ceiling,hq.sheet,hq.stop,a.1,a.2.1,a.2.2,v.2,hq.verified⟩ hm
end Atlas71.Physical.Mixed.Numeric
end
end
