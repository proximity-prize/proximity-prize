import ProximityPrize.SubmissionLower.Proof08Ticket95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Proof08
noncomputable section
def ack95_5_31_:Plan:=pref 31 5 50 49 15 207970079281466530
private theorem uack95_5_31_1:Covers ack95_5_31_ 1 3 13 5:=
  checked 14 4467621427269709 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_2:Covers ack95_5_31_ 1 6 13 8:=
  checked 64 3408020568267597 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_3:Covers ack95_5_31_ 1 3 13 8:=
  byIndex 5 uack95_5_31_1 uack95_5_31_2
private theorem uack95_5_31_4:Covers ack95_5_31_ 14 3 25 8:=
  checked 50 8582522942468984 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_5:Covers ack95_5_31_ 1 3 25 8:=
  byTotal 13 uack95_5_31_3 uack95_5_31_4
private theorem uack95_5_31_6:Covers ack95_5_31_ 1 9 7 10:=
  checked 131 2616683115743623 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_7:Covers ack95_5_31_ 1 11 7 11:=
  checked 155 2326146069211923 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_8:Covers ack95_5_31_ 1 9 7 11:=
  byIndex 10 uack95_5_31_6 uack95_5_31_7
private theorem uack95_5_31_9:Covers ack95_5_31_ 8 9 13 10:=
  checked 149 2757545359228926 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_10:Covers ack95_5_31_ 8 11 13 11:=
  checked 168 2565199437685343 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_11:Covers ack95_5_31_ 8 9 13 11:=
  byIndex 10 uack95_5_31_9 uack95_5_31_10
private theorem uack95_5_31_12:Covers ack95_5_31_ 1 9 13 11:=
  byTotal 7 uack95_5_31_8 uack95_5_31_11
private theorem uack95_5_31_13:Covers ack95_5_31_ 1 12 13 14:=
  checked 165 5168593118424119 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_14:Covers ack95_5_31_ 1 9 13 14:=
  byIndex 11 uack95_5_31_12 uack95_5_31_13
private theorem uack95_5_31_15:Covers ack95_5_31_ 14 9 19 10:=
  checked 161 3692516541099122 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_16:Covers ack95_5_31_ 14 11 19 11:=
  checked 177 3541140049440553 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_17:Covers ack95_5_31_ 14 9 19 11:=
  byIndex 10 uack95_5_31_15 uack95_5_31_16
private theorem uack95_5_31_18:Covers ack95_5_31_ 20 9 25 10:=
  checked 171 4544331806270383 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_19:Covers ack95_5_31_ 20 11 25 11:=
  checked 184 4467810293301023 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_20:Covers ack95_5_31_ 20 9 25 11:=
  byIndex 10 uack95_5_31_18 uack95_5_31_19
private theorem uack95_5_31_21:Covers ack95_5_31_ 14 9 25 11:=
  byTotal 19 uack95_5_31_17 uack95_5_31_20
private theorem uack95_5_31_22:Covers ack95_5_31_ 14 12 25 14:=
  checked 183 7816900355822702 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_23:Covers ack95_5_31_ 14 9 25 14:=
  byIndex 11 uack95_5_31_21 uack95_5_31_22
private theorem uack95_5_31_24:Covers ack95_5_31_ 1 9 25 14:=
  byTotal 13 uack95_5_31_14 uack95_5_31_23
private theorem uack95_5_31_25:Covers ack95_5_31_ 1 3 25 14:=
  byIndex 8 uack95_5_31_5 uack95_5_31_24
private theorem uack95_5_31_26:Covers ack95_5_31_ 26 3 50 8:=
  checked 114 7077541542534963 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_27:Covers ack95_5_31_ 26 9 32 10:=
  checked 179 5532002990306140 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_28:Covers ack95_5_31_ 26 11 32 11:=
  checked 190 5525006730706160 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_29:Covers ack95_5_31_ 26 9 32 11:=
  byIndex 10 uack95_5_31_27 uack95_5_31_28
private theorem uack95_5_31_30:Covers ack95_5_31_ 33 9 38 10:=
  checked 187 6261375713923502 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_31:Covers ack95_5_31_ 33 11 38 11:=
  checked 197 6307320180136293 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_32:Covers ack95_5_31_ 33 9 38 11:=
  byIndex 10 uack95_5_31_30 uack95_5_31_31
private theorem uack95_5_31_33:Covers ack95_5_31_ 26 9 38 11:=
  byTotal 32 uack95_5_31_29 uack95_5_31_32
private theorem uack95_5_31_34:Covers ack95_5_31_ 26 12 38 14:=
  checked 195 11048695853163680 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_35:Covers ack95_5_31_ 26 9 38 14:=
  byIndex 11 uack95_5_31_33 uack95_5_31_34
private theorem uack95_5_31_36:Covers ack95_5_31_ 39 9 44 10:=
  checked 193 7003994629304067 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_37:Covers ack95_5_31_ 39 11 44 11:=
  checked 201 7147176363835517 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_38:Covers ack95_5_31_ 39 9 44 11:=
  byIndex 10 uack95_5_31_36 uack95_5_31_37
private theorem uack95_5_31_39:Covers ack95_5_31_ 45 9 50 10:=
  checked 198 7740102609864042 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_40:Covers ack95_5_31_ 45 11 50 11:=
  checked 205 7950858354757705 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_41:Covers ack95_5_31_ 45 9 50 11:=
  byIndex 10 uack95_5_31_39 uack95_5_31_40
private theorem uack95_5_31_42:Covers ack95_5_31_ 39 9 50 11:=
  byTotal 44 uack95_5_31_38 uack95_5_31_41
private theorem uack95_5_31_43:Covers ack95_5_31_ 39 12 50 14:=
  checked 205 13744444061514025 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_44:Covers ack95_5_31_ 39 9 50 14:=
  byIndex 11 uack95_5_31_42 uack95_5_31_43
private theorem uack95_5_31_45:Covers ack95_5_31_ 26 9 50 14:=
  byTotal 38 uack95_5_31_35 uack95_5_31_44
private theorem uack95_5_31_46:Covers ack95_5_31_ 26 3 50 14:=
  byIndex 8 uack95_5_31_26 uack95_5_31_45
private theorem uack95_5_31_47:Covers ack95_5_31_ 1 3 50 14:=
  byTotal 25 uack95_5_31_25 uack95_5_31_46
private theorem uack95_5_31_48:Covers ack95_5_31_ 1 15 50 26:=
  checked 185 59677556577304247 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_49:Covers ack95_5_31_ 1 3 50 26:=
  byIndex 14 uack95_5_31_47 uack95_5_31_48
private theorem uack95_5_31_50:Covers ack95_5_31_ 1 27 50 38:=
  checked 222 108454902300251102 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_51:Covers ack95_5_31_ 1 39 25 49:=
  checked 236 139701024212263017 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_52:Covers ack95_5_31_ 26 39 50 49:=
  checked 240 163766599769930855 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_5_31_53:Covers ack95_5_31_ 1 39 50 49:=
  byTotal 25 uack95_5_31_51 uack95_5_31_52
private theorem uack95_5_31_54:Covers ack95_5_31_ 1 27 50 49:=
  byIndex 38 uack95_5_31_50 uack95_5_31_53
private theorem uack95_5_31_55:Covers ack95_5_31_ 1 3 50 49:=
  byIndex 26 uack95_5_31_49 uack95_5_31_54
private theorem lack95_5_31_1:LowCovers ack95_5_31_ 1 2 50 49:=
  checkedLow 7157641976997933 rfl (by unfold Allows; decide)
theorem ack95_5_31__cert:Certified ack95_5_31_ ∧ LowCertified ack95_5_31_:=
  ⟨uack95_5_31_55,lack95_5_31_1⟩


end
end Koala6979.Proof08
