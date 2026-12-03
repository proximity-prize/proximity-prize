import ProximityPrize.SubmissionLower.CP_Batch_LowJoinCompanionCert00_025a6ccd6d64fae4
set_option Elab.async false

-- merge9 module CP_Batch_LowJoinCompanionCert16_e673d59bfdd029b9
section Merged_CP_Batch_LowJoinCompanionCert16_e673d59bfdd029b9

/- Transported from Checkpoint.LowJoinCompanionCert16. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_16_0 : List Row :=
  [⟨3,1,[69377]⟩,
   ⟨4,1,[68354,235015180,251923725,268766734,302386959]⟩,
   ⟨5,1,[66562,117572869,134415878,151258887,168101896,184944905,201787914,218630923,235473932,252316941,285937166,302780175]⟩,
   ⟨6,1,[84411139,84476932,118097413,151717639,168560648,185403657,219024138,235867148,252710157,286330638]⟩,
   ⟨7,1,[68027139,101647620,135267846,152111111,202508809,219351819,236195084,286592782]⟩,
   ⟨8,1,[101975300,152372998,169216520,219614219,270011917,303632143]⟩,
   ⟨9,1,[85394436,119014917,169412871,219810570,253431308,303828751]⟩,
   ⟨10,1,[102434309,169609479,220007434,270405389]⟩,
   ⟨11,1,[136185861,203361033,253759244]⟩,
   ⟨12,1,[102762246,186715144,270667533]⟩,
   ⟨13,1,[102893574,203623689,287575822]⟩]
private theorem rows_16_0_ok : rows_16_0.all (rowCheck Height2307Companion.rule16 3000006033941526) = true := by decide +kernel

theorem rate_16 : LowJoinCompanion.rateFold Height2307Companion.rule16 = 3000006033941526 := by
  apply le_antisymm
  · apply upper_of_rows (rows_16_0)
    · decide +kernel
    · simp only [List.all_append,rows_16_0_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨11,4,1⟩
    have h : 3000006033941526 ≤ rateAt Height2307Companion.rule16 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule16 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionCert17. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_17_0 : List Row :=
  [⟨3,1,[68609]⟩,
   ⟨4,1,[68098,218237707,235146252]⟩,
   ⟨5,1,[66306,100795396,117638405,134481414,151324423,168167432,185010441,201918986,218761995,235605004]⟩,
   ⟨6,1,[84476675,101319684,118162949,151783175,185403400,185469193,219089674,235932684]⟩,
   ⟨7,1,[68092675,101713156,135333382,152176647,202574345,236194571,253037580]⟩,
   ⟨8,1,[68420612,118818309,152438791,202836489,236456971]⟩,
   ⟨9,1,[68682756,119080453,152701191,219876362]⟩,
   ⟨10,1,[102500101,186452488,236850187]⟩,
   ⟨11,1,[85853445,136251398,203426825]⟩,
   ⟨12,1,[119605254,203557897]⟩,
   ⟨13,1,[136513798,220466186]⟩]
private theorem rows_17_0_ok : rows_17_0.all (rowCheck Height2307Companion.rule17 2865079643621837) = true := by decide +kernel

theorem rate_17 : LowJoinCompanion.rateFold Height2307Companion.rule17 = 2865079643621837 := by
  apply le_antisymm
  · apply upper_of_rows (rows_17_0)
    · decide +kernel
    · simp only [List.all_append,rows_17_0_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨3,5,1⟩
    have h : 2865079643621837 ≤ rateAt Height2307Companion.rule17 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule17 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionCert18. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_18_0 : List Row :=
  [⟨3,1,[67841]⟩,
   ⟨4,1,[67842]⟩,
   ⟨5,1,[66050,84017923,100860932,117703941,134546950,151455495,168298504,185141513]⟩,
   ⟨6,1,[84542211,101385220,118228229,135071494,168691720,185534729]⟩,
   ⟨7,1,[84935427,101778692,135398918,152242183,185862409]⟩,
   ⟨8,1,[85263364,118883845,169281543,186124553]⟩,
   ⟨9,1,[85525508,119146245,169543944]⟩,
   ⟨10,1,[136120069,169740552]⟩,
   ⟨11,1,[85918981,153094406]⟩,
   ⟨12,1,[153225478]⟩,
   ⟨13,1,[153356550]⟩]
private theorem rows_18_0_ok : rows_18_0.all (rowCheck Height2307Companion.rule18 2865062349561564) = true := by decide +kernel

theorem rate_18 : LowJoinCompanion.rateFold Height2307Companion.rule18 = 2865062349561564 := by
  apply le_antisymm
  · apply upper_of_rows (rows_18_0)
    · decide +kernel
    · simp only [List.all_append,rows_18_0_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨2,5,1⟩
    have h : 2865062349561564 ≤ rateAt Height2307Companion.rule18 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule18 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionCert19. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_19_0 : List Row :=
  [⟨3,1,[67585]⟩,
   ⟨4,1,[67586]⟩,
   ⟨5,1,[67240450,84083459,117703684,134612229,151455238,168298247,185141256]⟩,
   ⟨6,1,[84607747,118227972,135070981,151913990,168757255]⟩,
   ⟨7,1,[101778179,118621444,152241670,169084935]⟩,
   ⟨8,1,[102106116,135726597,169347079]⟩,
   ⟨9,1,[102368260,135988997,186386440]⟩,
   ⟨10,1,[136185605,203360264]⟩,
   ⟨11,1,[102761989,186714119]⟩,
   ⟨12,1,[153290758]⟩,
   ⟨13,1,[86246918,186976263]⟩]
private theorem rows_19_0_ok : rows_19_0.all (rowCheck Height2307Companion.rule19 2167422189773061) = true := by decide +kernel

theorem rate_19 : LowJoinCompanion.rateFold Height2307Companion.rule19 = 2167422189773061 := by
  apply le_antisymm
  · apply upper_of_rows (rows_19_0)
    · decide +kernel
    · simp only [List.all_append,rows_19_0_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨6,13,1⟩
    have h : 2167422189773061 ≤ rateAt Height2307Companion.rule19 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule19 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionCert20. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_20_0 : List Row :=
  [⟨3,1,[66817]⟩,
   ⟨4,1,[66818]⟩,
   ⟨5,1,[67305986,84214531,101057540,134677765]⟩,
   ⟨6,1,[84673283,101516292,135136517]⟩,
   ⟨7,1,[68289283,101909508,135529733]⟩,
   ⟨8,1,[85394436,135791877]⟩,
   ⟨9,1,[85656580,136054021]⟩,
   ⟨10,1,[136250629]⟩,
   ⟨11,1,[119604485]⟩]
private theorem rows_20_0_ok : rows_20_0.all (rowCheck Height2307Companion.rule20 1430520609415662) = true := by decide +kernel

theorem rate_20 : LowJoinCompanion.rateFold Height2307Companion.rule20 = 1430520609415662 := by
  apply le_antisymm
  · apply upper_of_rows (rows_20_0)
    · decide +kernel
    · simp only [List.all_append,rows_20_0_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨5,11,1⟩
    have h : 1430520609415662 ≤ rateAt Height2307Companion.rule20 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule20 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionCert21. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_21_0 : List Row :=
  [⟨3,1,[66049]⟩,
   ⟨4,1,[66050]⟩,
   ⟨5,1,[67437058]⟩]
private theorem rows_21_0_ok : rows_21_0.all (rowCheck Height2307Companion.rule21 1004923590479968) = true := by decide +kernel

theorem rate_21 : LowJoinCompanion.rateFold Height2307Companion.rule21 = 1004923590479968 := by
  apply le_antisymm
  · apply upper_of_rows (rows_21_0)
    · decide +kernel
    · simp only [List.all_append,rows_21_0_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨2,4,1⟩
    have h : 1004923590479968 ≤ rateAt Height2307Companion.rule21 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule21 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionCert22. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_22_0 : List Row :=
  [⟨3,1,[67841]⟩,
   ⟨4,1,[67074,151127815,167970824,184879369]⟩,
   ⟨5,1,[67502594,84345603,84411396,101254405,118097414,151717639,168560904]⟩,
   ⟨6,1,[84870147,118490373,118556422,168954120]⟩,
   ⟨7,1,[68420355,85263620,135661318,169281800]⟩,
   ⟨8,1,[85525508,119146245,169543944]⟩,
   ⟨9,1,[102565380,152963335]⟩,
   ⟨10,1,[102762245,169937160]⟩,
   ⟨11,1,[86115589,136513798]⟩,
   ⟨12,1,[136644870]⟩]
private theorem rows_22_0_ok : rows_22_0.all (rowCheck Height2307Companion.rule22 1668146414883179) = true := by decide +kernel

theorem rate_22 : LowJoinCompanion.rateFold Height2307Companion.rule22 = 1668146414883179 := by
  apply le_antisymm
  · apply upper_of_rows (rows_22_0)
    · decide +kernel
    · simp only [List.all_append,rows_22_0_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨9,12,1⟩
    have h : 1668146414883179 ≤ rateAt Height2307Companion.rule22 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule22 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionCert23. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_23_0 : List Row :=
  [⟨3,1,[67073]⟩,
   ⟨4,1,[66818,134350342]⟩,
   ⟨5,1,[67568130,84411139,101254148,118097157,134940166]⟩,
   ⟨6,1,[84935683,118555909,135398918]⟩,
   ⟨7,1,[68485891,102106372,135726598]⟩,
   ⟨8,1,[102368516,135988742]⟩,
   ⟨9,1,[102630916]⟩,
   ⟨10,1,[119604741]⟩,
   ⟨11,1,[102958597]⟩,
   ⟨12,1,[69535238]⟩]
private theorem rows_23_0_ok : rows_23_0.all (rowCheck Height2307Companion.rule23 1668139578134432) = true := by decide +kernel

theorem rate_23 : LowJoinCompanion.rateFold Height2307Companion.rule23 = 1668139578134432 := by
  apply le_antisymm
  · apply upper_of_rows (rows_23_0)
    · decide +kernel
    · simp only [List.all_append,rows_23_0_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨6,12,1⟩
    have h : 1668139578134432 ≤ rateAt Height2307Companion.rule23 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule23 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

end Merged_CP_Batch_LowJoinCompanionCert16_e673d59bfdd029b9

-- merge9 module CP_Batch_LowJoinCompanionCert24_ff141dcc9eb0f941
section Merged_CP_Batch_LowJoinCompanionCert24_ff141dcc9eb0f941

/- Transported from Checkpoint.LowJoinCompanionCert24. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_24_0 : List Row :=
  [⟨3,1,[66049]⟩,
   ⟨4,1,[66050]⟩,
   ⟨5,1,[67633666]⟩]
private theorem rows_24_0_ok : rows_24_0.all (rowCheck Height2307Companion.rule24 1004923590479968) = true := by decide +kernel

theorem rate_24 : LowJoinCompanion.rateFold Height2307Companion.rule24 = 1004923590479968 := by
  apply le_antisymm
  · apply upper_of_rows (rows_24_0)
    · decide +kernel
    · simp only [List.all_append,rows_24_0_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨2,4,1⟩
    have h : 1004923590479968 ≤ rateAt Height2307Companion.rule24 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule24 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionCert25. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_25_0 : List Row :=
  [⟨3,1,[67073]⟩,
   ⟨4,1,[66306,100795396,117703941,134546950]⟩,
   ⟨5,1,[67764738,84607747,118227972,135071237]⟩,
   ⟨6,1,[85066755,135464197,152307206]⟩,
   ⟨7,1,[68616963,119014660,152634886]⟩,
   ⟨8,1,[102499588,152897030]⟩,
   ⟨9,1,[69141508,136316421]⟩,
   ⟨10,1,[136513029]⟩,
   ⟨11,1,[103089669]⟩,
   ⟨12,1,[103220742]⟩]
private theorem rows_25_0_ok : rows_25_0.all (rowCheck Height2307Companion.rule25 1588984865021192) = true := by decide +kernel

theorem rate_25 : LowJoinCompanion.rateFold Height2307Companion.rule25 = 1588984865021192 := by
  apply le_antisymm
  · apply upper_of_rows (rows_25_0)
    · decide +kernel
    · simp only [List.all_append,rows_25_0_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨6,12,1⟩
    have h : 1588984865021192 ≤ rateAt Height2307Companion.rule25 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule25 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionCert26. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_26_0 : List Row :=
  [⟨3,1,[66049]⟩,
   ⟨4,1,[66050]⟩,
   ⟨5,1,[67502594]⟩]
private theorem rows_26_0_ok : rows_26_0.all (rowCheck Height2307Companion.rule26 1004923590479968) = true := by decide +kernel

theorem rate_26 : LowJoinCompanion.rateFold Height2307Companion.rule26 = 1004923590479968 := by
  apply le_antisymm
  · apply upper_of_rows (rows_26_0)
    · decide +kernel
    · simp only [List.all_append,rows_26_0_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨2,4,1⟩
    have h : 1004923590479968 ≤ rateAt Height2307Companion.rule26 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule26 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionCert27. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_27_0 : List Row :=
  [⟨3,1,[65793]⟩]
private theorem rows_27_0_ok : rows_27_0.all (rowCheck Height2307Companion.rule27 145490116675975) = true := by decide +kernel

theorem rate_27 : LowJoinCompanion.rateFold Height2307Companion.rule27 = 145490116675975 := by
  apply le_antisymm
  · apply upper_of_rows (rows_27_0)
    · decide +kernel
    · simp only [List.all_append,rows_27_0_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨1,3,1⟩
    have h : 145490116675975 ≤ rateAt Height2307Companion.rule27 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule27 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionCert28. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_28_0 : List Row :=
  [⟨3,1,[524545,67764738,84607747,84739076]⟩,
   ⟨4,1,[68485634,85328643,102171652]⟩,
   ⟨5,1,[1901058,85852931,102695940]⟩,
   ⟨6,1,[86246403]⟩,
   ⟨7,1,[69731331]⟩,
   ⟨8,1,[103547908]⟩,
   ⟨9,1,[19792900]⟩]
private theorem rows_28_0_ok : rows_28_0.all (rowCheck Height2307Companion.rule28 574281834994943) = true := by decide +kernel

theorem rate_28 : LowJoinCompanion.rateFold Height2307Companion.rule28 = 574281834994943 := by
  apply le_antisymm
  · apply upper_of_rows (rows_28_0)
    · decide +kernel
    · simp only [List.all_append,rows_28_0_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨4,9,1⟩
    have h : 574281834994943 ≤ rateAt Height2307Companion.rule28 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule28 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

end Merged_CP_Batch_LowJoinCompanionCert24_ff141dcc9eb0f941
