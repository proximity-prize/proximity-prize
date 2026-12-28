import ProximityPrize.SubmissionLower.TaxChoice
import ProximityPrize.SubmissionLower.DoubleSeed6
import ProximityPrize.SubmissionLower.Firm6List0
import ProximityPrize.SubmissionLower.Firm6List1
import ProximityPrize.SubmissionLower.Firm6List2
import ProximityPrize.SubmissionLower.Firm6List3
import ProximityPrize.SubmissionLower.HingeGross
import ProximityPrize.SubmissionLower.DebitHigh
import ProximityPrize.SubmissionLower.DebitEnd
import ProximityPrize.SubmissionLower.DebitTen
import ProximityPrize.SubmissionLower.DebitEleven
import ProximityPrize.SubmissionLower.DebitExtra
import ProximityPrize.SubmissionLower.FirmTop
import ProximityPrize.SubmissionLower.DebitTop
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem paid6x2 : Funded 2 6 := by
  refine ⟨64000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x2,175,73,[⟨28,3,7662000000000000,Or.inr Biv.owed6_2_3_28⟩,
    ⟨29,3,7662000000000000,Or.inr Biv.owed6_2_3_29⟩,
    ⟨15,5,12770000000000000,Or.inl Swell.owed6_2_5_15⟩,
    ⟨16,5,12770000000000000,Or.inl Swell.owed6_2_5_16⟩,
    ⟨17,5,12770000000000000,Or.inl Swell.owed6_2_5_17⟩,
    ⟨18,5,12770000000000000,Or.inl Swell.owed6_2_5_18⟩,
    ⟨19,5,12770000000000000,Or.inl Swell.owed6_2_5_19⟩,
    ⟨20,5,12770000000000000,Or.inl Swell.owed6_2_5_20⟩],
    finalPath [43269140487790230237607534526464, 0, 46232264924725248, 4503599627370496],⟨by decide, by decide, Biv.reduced_6_2⟩, Passfirm6x2.valid, ?_⟩
  decide +kernel

theorem paid6x3 : Funded 3 6 := by
  refine ⟨76000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x3,175,73,[⟨28,3,7170000000000000,Or.inr Biv.owed6_3_3_28⟩,
    ⟨14,5,11950000000000000,Or.inl Swell.owed6_3_5_14⟩,
    ⟨15,5,11950000000000000,Or.inl Swell.owed6_3_5_15⟩,
    ⟨16,5,11950000000000000,Or.inl Swell.owed6_3_5_16⟩,
    ⟨17,5,11950000000000000,Or.inl Swell.owed6_3_5_17⟩,
    ⟨18,5,11950000000000000,Or.inl Swell.owed6_3_5_18⟩,
    ⟨19,5,11950000000000000,Or.inl Swell.owed6_3_5_19⟩],
    finalPath [43269140487790230237744973479936, 0, 1200666697531392, 281474976710656],⟨by decide, by decide, Biv.reduced_6_3⟩, Passfirm6x3.valid, ?_⟩
  decide +kernel

theorem paid6x4 : Funded 4 6 := by
  refine ⟨103600000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x4,175,73,[⟨12,5,10060000000000000,Or.inl Swell.owed6_4_5_12⟩,
    ⟨13,5,10060000000000000,Or.inl Swell.owed6_4_5_13⟩,
    ⟨14,5,10060000000000000,Or.inl Swell.owed6_4_5_14⟩,
    ⟨15,5,10060000000000000,Or.inl Swell.owed6_4_5_15⟩,
    ⟨16,5,10060000000000000,Or.inl Swell.owed6_4_5_16⟩,
    ⟨17,5,10060000000000000,Or.inl Swell.owed6_4_5_17⟩,
    ⟨18,5,10060000000000000,Or.inl Swell.owed6_4_5_18⟩],
    finalPath [43269140487790230237753563414528, 0, 4690104287232, 18691697676288],⟨by decide, by decide, Biv.reduced_6_4⟩, Passfirm6x4.valid, ?_⟩
  decide +kernel

theorem paid6x5 : Funded 5 6 := by
  refine ⟨111000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x5,175,73,[⟨12,5,9550000000000000,Or.inl Swell.owed6_5_5_12⟩,
    ⟨13,5,9550000000000000,Or.inl Swell.owed6_5_5_13⟩,
    ⟨14,5,9550000000000000,Or.inl Swell.owed6_5_5_14⟩,
    ⟨15,5,9550000000000000,Or.inl Swell.owed6_5_5_15⟩,
    ⟨16,5,9550000000000000,Or.inl Swell.owed6_5_5_16⟩,
    ⟨17,5,9550000000000000,Or.inl Swell.owed6_5_5_17⟩],
    finalPath [8112963841460668094518334062592, 0, 11288247795712, 1168231174400],⟨by decide, by decide, Biv.reduced_6_5⟩, Passfirm6x5.valid, ?_⟩
  decide +kernel

theorem paid6x6 : Funded 6 6 := by
  refine ⟨123800000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x6,175,73,[⟨11,5,8675000000000000,Or.inl Swell.owed6_6_5_11⟩,
    ⟨12,5,8675000000000000,Or.inl Swell.owed6_6_5_12⟩,
    ⟨13,5,8675000000000000,Or.inl Swell.owed6_6_5_13⟩,
    ⟨14,5,8675000000000000,Or.inl Swell.owed6_6_5_14⟩,
    ⟨15,5,8675000000000000,Or.inl Swell.owed6_6_5_15⟩,
    ⟨16,5,8675000000000000,Or.inl Swell.owed6_6_5_16⟩,
    ⟨5,6,10410000000000000,Or.inr Biv.owed6_6_6_5⟩,
    ⟨6,6,10410000000000000,Or.inr Biv.owed6_6_6_6⟩],
    finalPath [507060240091291760598573907968, 0, 705515487232, 68719489296, 256],⟨by decide, by decide, Biv.reduced_6_6⟩, Passfirm6x6.valid, ?_⟩
  decide +kernel

theorem paid6x7 : Funded 7 6 := by
  refine ⟨137800000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x7,175,73,[⟨10,5,7715000000000000,Or.inl Swell.owed6_7_5_10⟩,
    ⟨11,5,7715000000000000,Or.inl Swell.owed6_7_5_11⟩,
    ⟨12,5,7715000000000000,Or.inl Swell.owed6_7_5_12⟩,
    ⟨13,5,7715000000000000,Or.inl Swell.owed6_7_5_13⟩,
    ⟨14,5,7715000000000000,Or.inl Swell.owed6_7_5_14⟩,
    ⟨15,5,7715000000000000,Or.inl Swell.owed6_7_5_15⟩,
    ⟨4,6,9258000000000000,Or.inr Biv.owed6_7_6_4⟩,
    ⟨5,6,9258000000000000,Or.inr Biv.owed6_7_6_5⟩,
    ⟨6,6,9258000000000000,Or.inr Biv.owed6_7_6_6⟩,
    ⟨7,6,9258000000000000,Or.inr Biv.owed6_7_6_7⟩],
    finalPath [31691265005705735037410869248, 483569866677249827143680, 44094717952, 4294967568],⟨by decide, by decide, Biv.reduced_6_7⟩, Passfirm6x7.valid, ?_⟩
  decide +kernel

theorem paid6x8 : Funded 8 6 := by
  refine ⟨158800000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x8,175,73,[⟨8,5,6280000000000000,Or.inl Swell.owed6_8_5_8⟩,
    ⟨9,5,6280000000000000,Or.inl Swell.owed6_8_5_9⟩,
    ⟨10,5,6280000000000000,Or.inl Swell.owed6_8_5_10⟩,
    ⟨11,5,6280000000000000,Or.inl Swell.owed6_8_5_11⟩,
    ⟨12,5,6280000000000000,Or.inl Swell.owed6_8_5_12⟩,
    ⟨13,5,6280000000000000,Or.inl Swell.owed6_8_5_13⟩,
    ⟨14,5,6280000000000000,Or.inl Swell.owed6_8_5_14⟩,
    ⟨15,5,6280000000000000,Or.inl Swell.owed6_8_5_15⟩,
    ⟨3,6,7536000000000000,Or.inr Biv.owed6_8_6_3⟩,
    ⟨4,6,7536000000000000,Or.inr Biv.owed6_8_6_4⟩,
    ⟨5,6,7536000000000000,Or.inr Biv.owed6_8_6_5⟩,
    ⟨6,6,7536000000000000,Or.inr Biv.owed6_8_6_6⟩,
    ⟨7,6,7536000000000000,Or.inr Biv.owed6_8_6_7⟩,
    ⟨8,6,7536000000000000,Or.inr Biv.owed6_8_6_8⟩],
    finalPath [1980704062856608439838179328, 30223145490364011380736, 71565312, 16],⟨by decide, by decide, Biv.reduced_6_8⟩, Passfirm6x8.valid, ?_⟩
  decide +kernel

theorem paid6x9 : Funded 9 6 := by
  refine ⟨162200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x9,175,73,[⟨8,5,6045000000000000,Or.inl Swell.owed6_9_5_8⟩,
    ⟨9,5,6045000000000000,Or.inl Swell.owed6_9_5_9⟩,
    ⟨10,5,6045000000000000,Or.inl Swell.owed6_9_5_10⟩,
    ⟨11,5,6045000000000000,Or.inl Swell.owed6_9_5_11⟩,
    ⟨12,5,6045000000000000,Or.inl Swell.owed6_9_5_12⟩,
    ⟨13,5,6045000000000000,Or.inl Swell.owed6_9_5_13⟩,
    ⟨14,5,6045000000000000,Or.inl Swell.owed6_9_5_14⟩,
    ⟨3,6,7254000000000000,Or.inr Biv.owed6_9_6_3⟩,
    ⟨4,6,7254000000000000,Or.inr Biv.owed6_9_6_4⟩,
    ⟨5,6,7254000000000000,Or.inr Biv.owed6_9_6_5⟩,
    ⟨6,6,7254000000000000,Or.inr Biv.owed6_9_6_6⟩,
    ⟨7,6,7254000000000000,Or.inr Biv.owed6_9_6_7⟩],
    finalPath [123794003928538027489492992, 3456919839413062598656, 172246080, 48],⟨by decide, by decide, Biv.reduced_6_9⟩, Passfirm6x9.valid, ?_⟩
  decide +kernel

theorem paid6x10 : Funded 10 6 := by
  refine ⟨167100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x10,165,71,[⟨8,5,5815000000000000,Or.inl Swell.owed6_10_5_8⟩,
    ⟨9,5,5815000000000000,Or.inl Swell.owed6_10_5_9⟩,
    ⟨10,5,5815000000000000,Or.inl Swell.owed6_10_5_10⟩,
    ⟨11,5,5815000000000000,Or.inl Swell.owed6_10_5_11⟩,
    ⟨12,5,5815000000000000,Or.inl Swell.owed6_10_5_12⟩,
    ⟨13,5,5815000000000000,Or.inl Swell.owed6_10_5_13⟩,
    ⟨3,6,6978000000000000,Or.inr Biv.owed6_10_6_3⟩,
    ⟨4,6,6978000000000000,Or.inr Biv.owed6_10_6_4⟩,
    ⟨5,6,6978000000000000,Or.inr Biv.owed6_10_6_5⟩,
    ⟨6,6,6978000000000000,Or.inr Biv.owed6_10_6_6⟩,
    ⟨2,6,6978000000000000,Or.inr Biv.owed6_10_6_2⟩],
    finalPath [7737125245533626717700096, 3462684446936096833536, 155468864],⟨by decide, by decide, Biv.reduced_6_10⟩, ⟨Passfirm6x10.valid.globalCheck,
      fun i j hi hj ha hv hlim => Passfirm6x10.valid.charge i j hi hj
        (ha.trans (by decide)) (hv.trans (by decide)) hlim⟩, ?_⟩
  decide +kernel

theorem paid6x11 : Funded 11 6 := by
  refine ⟨169800000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x11,175,73,[⟨7,5,5525000000000000,Or.inl Swell.owed6_11_5_7⟩,
    ⟨8,5,5525000000000000,Or.inl Swell.owed6_11_5_8⟩,
    ⟨9,5,5525000000000000,Or.inl Swell.owed6_11_5_9⟩,
    ⟨10,5,5525000000000000,Or.inl Swell.owed6_11_5_10⟩,
    ⟨11,5,5525000000000000,Or.inl Swell.owed6_11_5_11⟩,
    ⟨12,5,5525000000000000,Or.inl Swell.owed6_11_5_12⟩,
    ⟨2,6,6630000000000000,Or.inr Biv.owed6_11_6_2⟩,
    ⟨3,6,6630000000000000,Or.inr Biv.owed6_11_6_3⟩,
    ⟨4,6,6630000000000000,Or.inr Biv.owed6_11_6_4⟩,
    ⟨5,6,6630000000000000,Or.inr Biv.owed6_11_6_5⟩,
    ⟨6,6,6630000000000000,Or.inr Biv.owed6_11_6_6⟩],
    finalPath [483570327845851669463040, 216417777933512343552, 4473920],⟨by decide, by decide, Biv.reduced_6_11⟩, Passfirm6x11.valid, ?_⟩
  decide +kernel

theorem paid6x12 : Funded 12 6 := by
  refine ⟨177100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x12,165,68,[⟨7,5,5390000000000000,Or.inl Swell.owed6_12_5_7⟩,
    ⟨8,5,5390000000000000,Or.inl Swell.owed6_12_5_8⟩,
    ⟨9,5,5390000000000000,Or.inl Swell.owed6_12_5_9⟩,
    ⟨10,5,5390000000000000,Or.inl Swell.owed6_12_5_10⟩,
    ⟨11,5,5390000000000000,Or.inl Swell.owed6_12_5_11⟩,
    ⟨2,6,6468000000000000,Or.inr Biv.owed6_12_6_2⟩,
    ⟨3,6,6468000000000000,Or.inr Biv.owed6_12_6_3⟩,
    ⟨4,6,6468000000000000,Or.inr Biv.owed6_12_6_4⟩,
    ⟨5,6,6468000000000000,Or.inr Biv.owed6_12_6_5⟩],
    finalPath [30223145490365728948224, 13527518495728074752, 9716800],⟨by decide, by decide, Biv.reduced_6_12⟩, ⟨Passfirm6x12.valid.globalCheck,
      fun i j hi hj ha hv hlim => Passfirm6x12.valid.charge i j hi hj
        (ha.trans (by decide)) (hv.trans (by decide)) hlim⟩, ?_⟩
  decide +kernel

theorem paid6x13 : Funded 13 6 := by
  refine ⟨170800000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x13,175,73,[⟨7,5,5455000000000000,Or.inl Swell.owed6_13_5_7⟩,
    ⟨8,5,5455000000000000,Or.inl Swell.owed6_13_5_8⟩,
    ⟨9,5,5455000000000000,Or.inl Swell.owed6_13_5_9⟩,
    ⟨10,5,5455000000000000,Or.inl Swell.owed6_13_5_10⟩,
    ⟨2,6,6546000000000000,Or.inr Biv.owed6_13_6_2⟩,
    ⟨3,6,6546000000000000,Or.inr Biv.owed6_13_6_3⟩,
    ⟨4,6,6546000000000000,Or.inr Biv.owed6_13_6_4⟩],
    finalPath [1888946593147857666048, 843974570168811520, 4473920],⟨by decide, by decide, Biv.reduced_6_13⟩, Passfirm6x13.valid, ?_⟩
  decide +kernel

theorem paid6x14 : Funded 14 6 := by
  refine ⟨171800000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x14,175,73,[⟨7,5,5390000000000000,Or.inl Swell.owed6_14_5_7⟩,
    ⟨8,5,5390000000000000,Or.inl Swell.owed6_14_5_8⟩,
    ⟨9,5,5390000000000000,Or.inl Swell.owed6_14_5_9⟩,
    ⟨2,6,6468000000000000,Or.inr Biv.owed6_14_6_2⟩,
    ⟨3,6,6468000000000000,Or.inr Biv.owed6_14_6_3⟩],
    finalPath [1888946593147857666048, 51341035752022016, 4473920],⟨by decide, by decide, Biv.reduced_6_14⟩, Passfirm6x14.valid, ?_⟩
  decide +kernel

theorem paid6x15 : Funded 15 6 := by
  refine ⟨168000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x15,175,73,[⟨8,5,5650000000000000,Or.inl Swell.owed6_15_5_8⟩,
    ⟨2,6,6780000000000000,Or.inr Biv.owed6_15_6_2⟩,
    ⟨7,5,5650000000000000,Or.inl Swell.owed6_15_5_7⟩],
    finalPath [118059162071740710912, 1801439850946560, 4473920],⟨by decide, by decide, Biv.reduced_6_15⟩, Passfirm6x15.valid, ?_⟩
  decide +kernel

theorem paid6x16 : Funded 16 6 := by
  refine ⟨176150000000000000, ?_, by decide +kernel⟩
  refine ⟨firmTop,175,73,[⟨7,5,5090000000000000,Or.inl Swell.earn6_16_5_7⟩,
    ⟨6,5,5090000000000000,Or.inl Swell.earn6_16_5_6⟩],
    finalPath [7378697629483401216, 112589990682624, 279616],⟨by decide, by decide, Biv.reduced_6_16⟩, PassfirmTop.valid, ?_⟩
  decide +kernel

theorem paid6x17 : Funded 17 6 := by
  refine ⟨170000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x17,175,73,[],
    finalPath [461168601842319360, 7036874416128, 4473920],⟨by decide, by decide, Biv.reduced_6_17⟩, Passfirm6x17.valid, ?_⟩
  decide +kernel

theorem paid6x18 : Funded 18 6 := by
  refine ⟨140000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x18,175,73,[],
    finalPath [33626877209870336, 513105424384, 279616],⟨by decide, by decide, Biv.reduced_6_18⟩, Passfirm6x18.valid, ?_⟩
  decide +kernel

theorem paid6x19 : Funded 19 6 := by
  refine ⟨116000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x19,175,73,[],
    finalPath [2101677821788160, 32069058560, 17472],⟨by decide, by decide, Biv.reduced_6_19⟩, Passfirm6x19.valid, ?_⟩
  decide +kernel

theorem paid6x20 : Funded 20 6 := by
  refine ⟨116000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x20,175,73,[],
    finalPath [131352984813568, 2004287488, 1088],⟨by decide, by decide, Biv.reduced_6_20⟩, Passfirm6x20.valid, ?_⟩
  decide +kernel

theorem paid6x21 : Funded 21 6 := by
  refine ⟨116000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x21,175,73,[],
    finalPath [8207682502656, 125239296, 64],⟨by decide, by decide, Biv.reduced_6_21⟩, Passfirm6x21.valid, ?_⟩
  decide +kernel

theorem fund6 (b : ℕ) (hl : 2≤b) (hh : b≤21)  : Funded b 6 := by
  interval_cases b
  · exact paid6x2
  · exact paid6x3
  · exact paid6x4
  · exact paid6x5
  · exact paid6x6
  · exact paid6x7
  · exact paid6x8
  · exact paid6x9
  · exact paid6x10
  · exact paid6x11
  · exact paid6x12
  · exact paid6x13
  · exact paid6x14
  · exact paid6x15
  · exact paid6x16
  · exact paid6x17
  · exact paid6x18
  · exact paid6x19
  · exact paid6x20
  · exact paid6x21

end Aster71.Tests
end
