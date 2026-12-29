import ProximityPrize.SubmissionLower.P16EarlyStep7
import ProximityPrize.SubmissionLower.P16HingeBundle
import ProximityPrize.SubmissionLower.P16RoseNotesS3
import ProximityPrize.SubmissionLower.P16TaxChoice

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
def roseId (t : ℕ) : Third :=
  (if Nat.ble t 12 then (if Nat.ble t 5 then (if Nat.ble t 2 then (if Nat.ble t 0 then pickroseEnd0 else (if Nat.ble t 1 then pickroseEnd1 else pickroseEnd2)) else (if Nat.ble t 3 then pickroseEnd3 else (if Nat.ble t 4 then pickroseEnd4 else pickroseEnd5))) else (if Nat.ble t 8 then (if Nat.ble t 6 then pickroseEnd6 else (if Nat.ble t 7 then pickroseEnd7 else pickroseEnd8)) else (if Nat.ble t 10 then (if Nat.ble t 9 then pickroseEnd9 else pickroseEnd10) else (if Nat.ble t 11 then pickroseEnd11 else pickroseEnd12)))) else (if Nat.ble t 19 then (if Nat.ble t 15 then (if Nat.ble t 13 then pickroseEnd13 else (if Nat.ble t 14 then pickroseEnd14 else pickroseEnd15)) else (if Nat.ble t 17 then (if Nat.ble t 16 then pickroseEnd16 else pickroseEnd17) else (if Nat.ble t 18 then pickroseEnd18 else pickroseEnd19))) else (if Nat.ble t 22 then (if Nat.ble t 20 then pickroseEnd20 else (if Nat.ble t 21 then pickroseEnd21 else pickroseEnd22)) else (if Nat.ble t 24 then (if Nat.ble t 23 then pickroseEnd23 else pickroseEnd24) else (if Nat.ble t 25 then pickroseEnd25 else pickroseEnd26)))))
def roseAt (t : ℕ) : Relay :=
  (if Nat.ble t 12 then (if Nat.ble t 5 then (if Nat.ble t 2 then (if Nat.ble t 0 then pickroseEnd0.relay else (if Nat.ble t 1 then pickroseEnd1.relay else pickroseEnd2.relay)) else (if Nat.ble t 3 then pickroseEnd3.relay else (if Nat.ble t 4 then pickroseEnd4.relay else pickroseEnd5.relay))) else (if Nat.ble t 8 then (if Nat.ble t 6 then pickroseEnd6.relay else (if Nat.ble t 7 then pickroseEnd7.relay else pickroseEnd8.relay)) else (if Nat.ble t 10 then (if Nat.ble t 9 then pickroseEnd9.relay else pickroseEnd10.relay) else (if Nat.ble t 11 then pickroseEnd11.relay else pickroseEnd12.relay)))) else (if Nat.ble t 19 then (if Nat.ble t 15 then (if Nat.ble t 13 then pickroseEnd13.relay else (if Nat.ble t 14 then pickroseEnd14.relay else pickroseEnd15.relay)) else (if Nat.ble t 17 then (if Nat.ble t 16 then pickroseEnd16.relay else pickroseEnd17.relay) else (if Nat.ble t 18 then pickroseEnd18.relay else pickroseEnd19.relay))) else (if Nat.ble t 22 then (if Nat.ble t 20 then pickroseEnd20.relay else (if Nat.ble t 21 then pickroseEnd21.relay else pickroseEnd22.relay)) else (if Nat.ble t 24 then (if Nat.ble t 23 then pickroseEnd23.relay else pickroseEnd24.relay) else (if Nat.ble t 25 then pickroseEnd25.relay else pickroseEnd26.relay)))))
def rosePath (xs : List ℕ) (e v : ℕ) : Relay := roseAt (indexKey xs e v)

theorem issue6x17p214000 : OpenBill 17 6 220800000000000000 214000000000000000 := by
  refine ⟨start6_17_214000,117,47,[⟨4,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_4_624⟩,
    ⟨5,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_5_624⟩,
    ⟨6,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_6_624⟩,
    ⟨7,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_7_624⟩,
    ⟨8,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_8_624⟩,
    ⟨9,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_9_624⟩,
    ⟨10,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_10_624⟩,
    ⟨11,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_11_624⟩,
    ⟨12,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_12_624⟩,
    ⟨13,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_13_624⟩,
    ⟨14,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_14_624⟩,
    ⟨15,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_15_624⟩,
    ⟨16,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_16_624⟩,
    ⟨17,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_17_624⟩,
    ⟨18,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_18_624⟩,
    ⟨19,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_19_624⟩,
    ⟨20,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_20_624⟩,
    ⟨21,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_21_624⟩,
    ⟨22,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_22_624⟩,
    ⟨23,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_23_624⟩,
    ⟨24,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_24_624⟩,
    ⟨25,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_25_624⟩,
    ⟨26,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_26_624⟩,
    ⟨27,3,1872000000000000,Or.inl Swell.owed6_17_214000_3_27_624⟩,
    ⟨2,4,2496000000000000,Or.inl Swell.owed6_17_214000_4_2_624⟩,
    ⟨3,4,2496000000000000,Or.inl Swell.owed6_17_214000_4_3_624⟩,
    ⟨4,4,2496000000000000,Or.inl Swell.owed6_17_214000_4_4_624⟩,
    ⟨5,4,2496000000000000,Or.inl Swell.owed6_17_214000_4_5_624⟩,
    ⟨6,4,2496000000000000,Or.inl Swell.owed6_17_214000_4_6_624⟩,
    ⟨7,4,2496000000000000,Or.inl Swell.owed6_17_214000_4_7_624⟩,
    ⟨8,4,2496000000000000,Or.inl Swell.owed6_17_214000_4_8_624⟩,
    ⟨9,4,2496000000000000,Or.inl Swell.owed6_17_214000_4_9_624⟩,
    ⟨10,4,2496000000000000,Or.inl Swell.owed6_17_214000_4_10_624⟩,
    ⟨11,4,3916000000000000,Or.inl Swell.owed6_17_214000_4_11_979⟩,
    ⟨12,4,15008000000000000,Or.inl Swell.owed6_17_214000_4_12_3752⟩,
    ⟨13,4,10544000000000000,Or.inl Swell.owed6_17_214000_4_13_2636⟩,
    ⟨14,4,9056000000000000,Or.inl Swell.owed6_17_214000_4_14_2264⟩,
    ⟨15,4,8576000000000000,Or.inl Swell.owed6_17_214000_4_15_2144⟩,
    ⟨16,4,8208000000000000,Or.inl Swell.owed6_17_214000_4_16_2052⟩,
    ⟨17,4,7708000000000000,Or.inl Swell.owed6_17_214000_4_17_1927⟩,
    ⟨18,4,7604000000000000,Or.inl Swell.owed6_17_214000_4_18_1901⟩,
    ⟨19,4,7664000000000000,Or.inl Swell.owed6_17_214000_4_19_1916⟩,
    ⟨20,4,7588000000000000,Or.inl Swell.owed6_17_214000_4_20_1897⟩,
    ⟨21,4,7504000000000000,Or.inl Swell.owed6_17_214000_4_21_1876⟩,
    ⟨22,4,7560000000000000,Or.inl Swell.owed6_17_214000_4_22_1890⟩,
    ⟨23,4,7724000000000000,Or.inl Swell.owed6_17_214000_4_23_1931⟩,
    ⟨24,4,7740000000000000,Or.inl Swell.owed6_17_214000_4_24_1935⟩,
    ⟨2,5,3120000000000000,Or.inl Swell.owed6_17_214000_5_2_624⟩,
    ⟨3,5,3120000000000000,Or.inl Swell.owed6_17_214000_5_3_624⟩,
    ⟨4,5,3120000000000000,Or.inl Swell.owed6_17_214000_5_4_624⟩,
    ⟨5,5,3120000000000000,Or.inl Swell.owed6_17_214000_5_5_624⟩,
    ⟨6,5,3120000000000000,Or.inl Swell.owed6_17_214000_5_6_624⟩,
    ⟨7,5,3180000000000000,Or.inl Swell.owed6_17_214000_5_7_636⟩,
    ⟨8,5,3745000000000000,Or.inl Swell.owed6_17_214000_5_8_749⟩,
    ⟨9,5,4315000000000000,Or.inl Swell.owed6_17_214000_5_9_863⟩,
    ⟨10,5,4800000000000000,Or.inl Swell.owed6_17_214000_5_10_960⟩,
    ⟨11,5,7265000000000000,Or.inl Swell.owed6_17_214000_5_11_1453⟩,
    ⟨12,5,4785000000000000,Or.inl Swell.owed6_17_214000_5_12_957⟩,
    ⟨13,5,15080000000000000,Or.inl Swell.owed6_17_214000_5_13_3016⟩,
    ⟨14,5,8220000000000000,Or.inl Swell.owed6_17_214000_5_14_1644⟩,
    ⟨15,5,19890000000000000,Or.inl Swell.owed6_17_214000_5_15_3978⟩,
    ⟨16,5,20175000000000000,Or.inl Swell.owed6_17_214000_5_16_4035⟩,
    ⟨17,5,16525000000000000,Or.inl Swell.owed6_17_214000_5_17_3305⟩,
    ⟨18,5,15385000000000000,Or.inl Swell.owed6_17_214000_5_18_3077⟩,
    ⟨19,5,13895000000000000,Or.inl Swell.owed6_17_214000_5_19_2779⟩,
    ⟨20,5,12780000000000000,Or.inl Swell.owed6_17_214000_5_20_2556⟩,
    ⟨21,5,10160000000000000,Or.inl Swell.owed6_17_214000_5_21_2032⟩,
    ⟨22,5,9090000000000000,Or.inl Swell.owed6_17_214000_5_22_1818⟩,
    ⟨2,6,11244000000000000,Or.inl Swell.owed6_17_214000_6_2_1874⟩,
    ⟨3,6,14082000000000000,Or.inl Swell.owed6_17_214000_6_3_2347⟩,
    ⟨4,6,18636000000000000,Or.inl Swell.owed6_17_214000_6_4_3106⟩,
    ⟨5,6,15204000000000000,Or.inl Swell.owed6_17_214000_6_5_2534⟩,
    ⟨6,6,18594000000000000,Or.inl Swell.owed6_17_214000_6_6_3099⟩,
    ⟨7,6,13416000000000000,Or.inl Swell.owed6_17_214000_6_7_2236⟩,
    ⟨8,6,18354000000000000,Or.inl Swell.owed6_17_214000_6_8_3059⟩,
    ⟨9,6,17664000000000000,Or.inl Swell.owed6_17_214000_6_9_2944⟩,
    ⟨10,6,9750000000000000,Or.inl Swell.owed6_17_214000_6_10_1625⟩,
    ⟨11,6,11136000000000000,Or.inl Swell.owed6_17_214000_6_11_1856⟩,
    ⟨12,6,12204000000000000,Or.inl Swell.owed6_17_214000_6_12_2034⟩,
    ⟨13,6,12804000000000000,Or.inl Swell.owed6_17_214000_6_13_2134⟩,
    ⟨14,6,13812000000000000,Or.inl Swell.owed6_17_214000_6_14_2302⟩,
    ⟨15,6,15258000000000000,Or.inl Swell.owed6_17_214000_6_15_2543⟩,
    ⟨16,6,15996000000000000,Or.inl Swell.owed6_17_214000_6_16_2666⟩,
    ⟨17,6,16788000000000000,Or.inl Swell.owed6_17_214000_6_17_2798⟩,
    ⟨18,6,18018000000000000,Or.inl Swell.owed6_17_214000_6_18_3003⟩,
    ⟨3,7,19348000000000000,Or.inl Swell.owed6_17_214000_7_3_2764⟩,
    ⟨4,7,16751000000000000,Or.inl Swell.owed6_17_214000_7_4_2393⟩,
    ⟨5,7,19908000000000000,Or.inl Swell.owed6_17_214000_7_5_2844⟩,
    ⟨6,7,17521000000000000,Or.inl Swell.owed6_17_214000_7_6_2503⟩,
    ⟨7,7,19866000000000000,Or.inl Swell.owed6_17_214000_7_7_2838⟩,
    ⟨8,7,20545000000000000,Or.inl Swell.owed6_17_214000_7_8_2935⟩,
    ⟨9,7,20846000000000000,Or.inl Swell.owed6_17_214000_7_9_2978⟩,
    ⟨10,7,20867000000000000,Or.inl Swell.owed6_17_214000_7_10_2981⟩,
    ⟨11,7,18662000000000000,Or.inl Swell.owed6_17_214000_7_11_2666⟩,
    ⟨12,7,20797000000000000,Or.inl Swell.owed6_17_214000_7_12_2971⟩,
    ⟨13,7,20531000000000000,Or.inl Swell.owed6_17_214000_7_13_2933⟩,
    ⟨3,8,20128000000000000,Or.inl Swell.owed6_17_214000_8_3_2516⟩,
    ⟨4,8,20568000000000000,Or.inl Swell.owed6_17_214000_8_4_2571⟩,
    ⟨5,8,20296000000000000,Or.inl Swell.owed6_17_214000_8_5_2537⟩,
    ⟨6,8,20872000000000000,Or.inl Swell.owed6_17_214000_8_6_2609⟩,
    ⟨7,8,21048000000000000,Or.inl Swell.owed6_17_214000_8_7_2631⟩,
    ⟨8,8,20864000000000000,Or.inl Swell.owed6_17_214000_8_8_2608⟩],
    rosePath [0,133837151590688106790865522636274221587628032,57910180689570370334115657355826415493688963651584152929680395044524407128064,51434574685498106825147316723052695039947994523246490493677568,423790415256867119029854596798775096669896704,309546417885357361221074944],⟨by decide,by decide,Or.inr launchstart6_17_214000⟩,Passstart6_17_214000.valid,?_⟩
  decide +kernel

end Pine71.Tests
end
