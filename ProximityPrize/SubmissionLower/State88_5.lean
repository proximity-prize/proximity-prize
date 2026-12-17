import ProximityPrize.SubmissionLower.Proof08Ticket95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Proof08
noncomputable section
def ack95_5_32_:Plan:=pref 32 5 50 49 15 209101760513611177
private theorem uack95_5_32_1:Covers ack95_5_32_ 1 3 13 5:=
  checked 14 4467621427269709 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_2:Covers ack95_5_32_ 1 6 13 8:=
  checked 72 2996377724966620 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_3:Covers ack95_5_32_ 1 3 13 8:=
  byIndex 5 uack95_5_32_1 uack95_5_32_2
private theorem uack95_5_32_4:Covers ack95_5_32_ 14 3 25 8:=
  checked 58 7304151691696297 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_5:Covers ack95_5_32_ 1 3 25 8:=
  byTotal 13 uack95_5_32_3 uack95_5_32_4
private theorem uack95_5_32_6:Covers ack95_5_32_ 1 9 7 10:=
  checked 136 2501471673384757 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_7:Covers ack95_5_32_ 1 11 7 11:=
  checked 160 2235317362219778 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_8:Covers ack95_5_32_ 1 9 7 11:=
  byIndex 10 uack95_5_32_6 uack95_5_32_7
private theorem uack95_5_32_9:Covers ack95_5_32_ 8 9 13 10:=
  checked 154 2649649691143283 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_10:Covers ack95_5_32_ 8 11 13 11:=
  checked 172 2489458273763302 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_11:Covers ack95_5_32_ 8 9 13 11:=
  byIndex 10 uack95_5_32_9 uack95_5_32_10
private theorem uack95_5_32_12:Covers ack95_5_32_ 1 9 13 11:=
  byTotal 7 uack95_5_32_8 uack95_5_32_11
private theorem uack95_5_32_13:Covers ack95_5_32_ 1 12 13 14:=
  checked 169 5010738500729902 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_14:Covers ack95_5_32_ 1 9 13 14:=
  byIndex 11 uack95_5_32_12 uack95_5_32_13
private theorem uack95_5_32_15:Covers ack95_5_32_ 14 9 19 10:=
  checked 165 3585528047275045 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_16:Covers ack95_5_32_ 14 11 19 11:=
  checked 180 3466989677005447 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_17:Covers ack95_5_32_ 14 9 19 11:=
  byIndex 10 uack95_5_32_15 uack95_5_32_16
private theorem uack95_5_32_18:Covers ack95_5_32_ 20 9 25 10:=
  checked 175 4421725655322857 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_19:Covers ack95_5_32_ 20 11 25 11:=
  checked 188 4353617418655108 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_20:Covers ack95_5_32_ 20 9 25 11:=
  byIndex 10 uack95_5_32_18 uack95_5_32_19
private theorem uack95_5_32_21:Covers ack95_5_32_ 14 9 25 11:=
  byTotal 19 uack95_5_32_17 uack95_5_32_20
private theorem uack95_5_32_22:Covers ack95_5_32_ 14 12 25 14:=
  checked 186 7657001063249427 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_23:Covers ack95_5_32_ 14 9 25 14:=
  byIndex 11 uack95_5_32_21 uack95_5_32_22
private theorem uack95_5_32_24:Covers ack95_5_32_ 1 9 25 14:=
  byTotal 13 uack95_5_32_14 uack95_5_32_23
private theorem uack95_5_32_25:Covers ack95_5_32_ 1 3 25 14:=
  byIndex 8 uack95_5_32_5 uack95_5_32_24
private theorem uack95_5_32_26:Covers ack95_5_32_ 26 3 50 8:=
  checked 120 6695144526818899 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_27:Covers ack95_5_32_ 26 9 32 10:=
  checked 183 5390783841765466 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_28:Covers ack95_5_32_ 26 11 32 11:=
  checked 194 5390215338050519 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_29:Covers ack95_5_32_ 26 9 32 11:=
  byIndex 10 uack95_5_32_27 uack95_5_32_28
private theorem uack95_5_32_30:Covers ack95_5_32_ 33 9 38 10:=
  checked 191 6108868566055960 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_31:Covers ack95_5_32_ 33 11 38 11:=
  checked 200 6194223163251018 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_32:Covers ack95_5_32_ 33 9 38 11:=
  byIndex 10 uack95_5_32_30 uack95_5_32_31
private theorem uack95_5_32_33:Covers ack95_5_32_ 26 9 38 11:=
  byTotal 32 uack95_5_32_29 uack95_5_32_32
private theorem uack95_5_32_34:Covers ack95_5_32_ 26 12 38 14:=
  checked 198 10843563380179780 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_35:Covers ack95_5_32_ 26 9 38 14:=
  byIndex 11 uack95_5_32_33 uack95_5_32_34
private theorem uack95_5_32_36:Covers ack95_5_32_ 39 9 44 10:=
  checked 196 6878115080725114 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_37:Covers ack95_5_32_ 39 11 44 11:=
  checked 204 7022539704718753 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_38:Covers ack95_5_32_ 39 9 44 11:=
  byIndex 10 uack95_5_32_36 uack95_5_32_37
private theorem uack95_5_32_39:Covers ack95_5_32_ 45 9 50 10:=
  checked 201 7605018498373348 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_40:Covers ack95_5_32_ 45 11 50 11:=
  checked 208 7815661759342053 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_41:Covers ack95_5_32_ 45 9 50 11:=
  byIndex 10 uack95_5_32_39 uack95_5_32_40
private theorem uack95_5_32_42:Covers ack95_5_32_ 39 9 50 11:=
  byTotal 44 uack95_5_32_38 uack95_5_32_41
private theorem uack95_5_32_43:Covers ack95_5_32_ 39 12 50 14:=
  checked 207 13578598077489799 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_44:Covers ack95_5_32_ 39 9 50 14:=
  byIndex 11 uack95_5_32_42 uack95_5_32_43
private theorem uack95_5_32_45:Covers ack95_5_32_ 26 9 50 14:=
  byTotal 38 uack95_5_32_35 uack95_5_32_44
private theorem uack95_5_32_46:Covers ack95_5_32_ 26 3 50 14:=
  byIndex 8 uack95_5_32_26 uack95_5_32_45
private theorem uack95_5_32_47:Covers ack95_5_32_ 1 3 50 14:=
  byTotal 25 uack95_5_32_25 uack95_5_32_46
private theorem uack95_5_32_48:Covers ack95_5_32_ 1 15 50 26:=
  checked 189 58119450466125119 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_49:Covers ack95_5_32_ 1 3 50 26:=
  byIndex 14 uack95_5_32_47 uack95_5_32_48
private theorem uack95_5_32_50:Covers ack95_5_32_ 1 27 50 38:=
  checked 224 106888237542587638 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_51:Covers ack95_5_32_ 1 39 50 49:=
  checked 238 164573423372569698 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_32_52:Covers ack95_5_32_ 1 27 50 49:=
  byIndex 38 uack95_5_32_50 uack95_5_32_51
private theorem uack95_5_32_53:Covers ack95_5_32_ 1 3 50 49:=
  byIndex 26 uack95_5_32_49 uack95_5_32_52
private theorem lack95_5_32_1:LowCovers ack95_5_32_ 1 2 50 49:=
  checkedLow 7157641976997933 rfl (by unfold Allows; decide)
theorem ack95_5_32__cert:Certified ack95_5_32_ ∧ LowCertified ack95_5_32_:=
  ⟨uack95_5_32_53,lack95_5_32_1⟩


end
end Koala6979.Proof08
