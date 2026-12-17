import ProximityPrize.SubmissionLower.Proof08Ticket95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Proof08
noncomputable section
def ack95_13_6_:Plan:=pref 6 13 40 23 6 30039795564168111
private theorem uack95_13_6_1:Covers ack95_13_6_ 1 3 20 8:=
  checked 110 2864615844629812 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_2:Covers ack95_13_6_ 1 9 5 10:=
  checked 214 1501571644908607 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_3:Covers ack95_13_6_ 1 11 5 11:=
  checked 223 1554592230791103 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_4:Covers ack95_13_6_ 1 9 5 11:=
  byIndex 10 uack95_13_6_2 uack95_13_6_3
private theorem uack95_13_6_5:Covers ack95_13_6_ 6 9 10 10:=
  checked 219 1652636618011014 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_6:Covers ack95_13_6_ 6 11 10 11:=
  checked 227 1704825645652151 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_7:Covers ack95_13_6_ 6 9 10 11:=
  byIndex 10 uack95_13_6_5 uack95_13_6_6
private theorem uack95_13_6_8:Covers ack95_13_6_ 1 9 10 11:=
  byTotal 5 uack95_13_6_4 uack95_13_6_7
private theorem uack95_13_6_9:Covers ack95_13_6_ 1 12 10 13:=
  checked 227 3380197825036319 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_10:Covers ack95_13_6_ 1 9 10 13:=
  byIndex 11 uack95_13_6_8 uack95_13_6_9
private theorem uack95_13_6_11:Covers ack95_13_6_ 11 9 15 10:=
  checked 223 2025401734902475 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_12:Covers ack95_13_6_ 11 11 15 11:=
  checked 230 2091503379438312 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_13:Covers ack95_13_6_ 11 9 15 11:=
  byIndex 10 uack95_13_6_11 uack95_13_6_12
private theorem uack95_13_6_14:Covers ack95_13_6_ 16 9 20 10:=
  checked 227 2564972961877350 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_15:Covers ack95_13_6_ 16 11 20 11:=
  checked 233 2660791634179798 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_16:Covers ack95_13_6_ 16 9 20 11:=
  byIndex 10 uack95_13_6_14 uack95_13_6_15
private theorem uack95_13_6_17:Covers ack95_13_6_ 11 9 20 11:=
  byTotal 15 uack95_13_6_13 uack95_13_6_16
private theorem uack95_13_6_18:Covers ack95_13_6_ 11 12 20 13:=
  checked 233 4532808804158147 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_19:Covers ack95_13_6_ 11 9 20 13:=
  byIndex 11 uack95_13_6_17 uack95_13_6_18
private theorem uack95_13_6_20:Covers ack95_13_6_ 1 9 20 13:=
  byTotal 10 uack95_13_6_10 uack95_13_6_19
private theorem uack95_13_6_21:Covers ack95_13_6_ 1 3 20 13:=
  byIndex 8 uack95_13_6_1 uack95_13_6_20
private theorem uack95_13_6_22:Covers ack95_13_6_ 21 3 40 8:=
  checked 198 2857752885648365 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_23:Covers ack95_13_6_ 21 9 25 10:=
  checked 230 3096517144823732 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_24:Covers ack95_13_6_ 21 11 25 11:=
  checked 235 3227840117610865 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_25:Covers ack95_13_6_ 21 9 25 11:=
  byIndex 10 uack95_13_6_23 uack95_13_6_24
private theorem uack95_13_6_26:Covers ack95_13_6_ 26 9 30 10:=
  checked 233 3610236165486869 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_27:Covers ack95_13_6_ 26 11 30 11:=
  checked 238 3762914458527944 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_28:Covers ack95_13_6_ 26 9 30 11:=
  byIndex 10 uack95_13_6_26 uack95_13_6_27
private theorem uack95_13_6_29:Covers ack95_13_6_ 21 9 30 11:=
  byTotal 25 uack95_13_6_25 uack95_13_6_28
private theorem uack95_13_6_30:Covers ack95_13_6_ 21 12 30 13:=
  checked 238 6330716631943882 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_31:Covers ack95_13_6_ 21 9 30 13:=
  byIndex 11 uack95_13_6_29 uack95_13_6_30
private theorem uack95_13_6_32:Covers ack95_13_6_ 31 9 35 10:=
  checked 235 4128425244646979 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_33:Covers ack95_13_6_ 31 11 35 11:=
  checked 239 4324885300437775 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_34:Covers ack95_13_6_ 31 9 35 11:=
  byIndex 10 uack95_13_6_32 uack95_13_6_33
private theorem uack95_13_6_35:Covers ack95_13_6_ 36 9 40 10:=
  checked 238 4610935829614117 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_36:Covers ack95_13_6_ 36 11 40 11:=
  checked 241 4855469059357916 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_37:Covers ack95_13_6_ 36 9 40 11:=
  byIndex 10 uack95_13_6_35 uack95_13_6_36
private theorem uack95_13_6_38:Covers ack95_13_6_ 31 9 40 11:=
  byTotal 35 uack95_13_6_34 uack95_13_6_37
private theorem uack95_13_6_39:Covers ack95_13_6_ 31 12 40 13:=
  checked 241 8114073170088943 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_40:Covers ack95_13_6_ 31 9 40 13:=
  byIndex 11 uack95_13_6_38 uack95_13_6_39
private theorem uack95_13_6_41:Covers ack95_13_6_ 21 9 40 13:=
  byTotal 30 uack95_13_6_31 uack95_13_6_40
private theorem uack95_13_6_42:Covers ack95_13_6_ 21 3 40 13:=
  byIndex 8 uack95_13_6_22 uack95_13_6_41
private theorem uack95_13_6_43:Covers ack95_13_6_ 1 3 40 13:=
  byTotal 20 uack95_13_6_21 uack95_13_6_42
private theorem uack95_13_6_44:Covers ack95_13_6_ 1 14 20 23:=
  checked 233 15893621344355527 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_45:Covers ack95_13_6_ 21 14 40 18:=
  checked 241 18044765238458575 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_46:Covers ack95_13_6_ 21 19 40 23:=
  checked 247 24189829134729904 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_13_6_47:Covers ack95_13_6_ 21 14 40 23:=
  byIndex 18 uack95_13_6_45 uack95_13_6_46
private theorem uack95_13_6_48:Covers ack95_13_6_ 1 14 40 23:=
  byTotal 20 uack95_13_6_44 uack95_13_6_47
private theorem uack95_13_6_49:Covers ack95_13_6_ 1 3 40 23:=
  byIndex 13 uack95_13_6_43 uack95_13_6_48
private theorem lack95_13_6_1:LowCovers ack95_13_6_ 1 2 40 23:=
  checkedLow 1654816208257640 rfl (by unfold Allows; decide)
theorem ack95_13_6__cert:Certified ack95_13_6_ ∧ LowCertified ack95_13_6_:=
  ⟨uack95_13_6_49,lack95_13_6_1⟩


end
end Koala6979.Proof08
