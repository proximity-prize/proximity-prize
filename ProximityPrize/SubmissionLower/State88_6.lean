import ProximityPrize.SubmissionLower.Proof08Tables
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Proof08
noncomputable section
def book6_36:Plan:=pref 36 6 146 34 10 176253738567408980
private theorem ubook6_361:Covers book6_36 1 3 37 10:=
  byTotal 19 (checked 75 8487815084102005 rfl (by decide) (by unfold Allows; decide)) (checked 189 5925569575767948 rfl (by decide) (by unfold Allows; decide))
private theorem ubook6_362:Covers book6_36 1 11 37 18:=
  checked 225 18253819254155918 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_363:Covers book6_36 1 3 37 18:=
  byIndex 10 ubook6_361 ubook6_362
private theorem ubook6_364:Covers book6_36 38 3 73 10:=
  checked 222 9789380035327981 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_365:Covers book6_36 38 11 73 18:=
  checked 249 32063165007271602 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_366:Covers book6_36 38 3 73 18:=
  byIndex 10 ubook6_364 ubook6_365
private theorem ubook6_367:Covers book6_36 1 3 73 18:=
  byTotal 37 ubook6_363 ubook6_366
private theorem ubook6_368:Covers book6_36 1 19 73 34:=
  byTotal 37 (checked 250 51089051842920250 rfl (by decide) (by unfold Allows; decide)) (checked 260 96374790060391521 rfl (by decide) (by unfold Allows; decide))
private theorem ubook6_369:Covers book6_36 1 3 73 34:=
  byIndex 18 ubook6_367 ubook6_368
private theorem ubook6_3610:Covers book6_36 74 3 110 10:=
  checked 247 13096046799341014 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3611:Covers book6_36 74 11 110 18:=
  checked 259 46242421219789718 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3612:Covers book6_36 74 3 110 18:=
  byIndex 10 ubook6_3610 ubook6_3611
private theorem ubook6_3613:Covers book6_36 111 3 128 10:=
  checked 258 14509933267778623 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3614:Covers book6_36 129 3 146 10:=
  byIndex 6 (checked 262 6745107556869986 rfl (by decide) (by unfold Allows; decide)) (checked 264 16130591863321313 rfl (by decide) (by unfold Allows; decide))
private theorem ubook6_3615:Covers book6_36 111 3 146 10:=
  byTotal 128 ubook6_3613 ubook6_3614
private theorem ubook6_3616:Covers book6_36 111 11 128 18:=
  checked 265 52431412057207814 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3617:Covers book6_36 129 11 146 14:=
  checked 267 29271305207845032 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3618:Covers book6_36 129 15 146 18:=
  checked 269 58806317312524084 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3619:Covers book6_36 129 11 146 18:=
  byIndex 14 ubook6_3617 ubook6_3618
private theorem ubook6_3620:Covers book6_36 111 11 146 18:=
  byTotal 128 ubook6_3616 ubook6_3619
private theorem ubook6_3621:Covers book6_36 111 3 146 18:=
  byIndex 10 ubook6_3615 ubook6_3620
private theorem ubook6_3622:Covers book6_36 74 3 146 18:=
  byTotal 110 ubook6_3612 ubook6_3621
private theorem ubook6_3623:Covers book6_36 74 19 110 26:=
  checked 265 84500833757937910 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3624:Covers book6_36 74 27 110 34:=
  checked 269 139716231781324068 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3625:Covers book6_36 74 19 110 34:=
  byIndex 26 ubook6_3623 ubook6_3624
private theorem ubook6_3626:Covers book6_36 111 19 128 26:=
  checked 269 96682925080254930 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3627:Covers book6_36 129 19 146 22:=
  checked 270 82219620356889532 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3628:Covers book6_36 129 23 146 26:=
  checked 271 109392013602564885 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3629:Covers book6_36 129 19 146 26:=
  byIndex 22 ubook6_3627 ubook6_3628
private theorem ubook6_3630:Covers book6_36 111 19 146 26:=
  byTotal 128 ubook6_3626 ubook6_3629
private theorem ubook6_3631:Covers book6_36 111 27 128 30:=
  byTotal 119 (checked 271 131914055932401196 rfl (by decide) (by unfold Allows; decide)) (byIndex 28 (checked 272 117273801242969601 rfl (by decide) (by unfold Allows; decide)) (checked 272 141323126675931378 rfl (by decide) (by unfold Allows; decide)))
private theorem ubook6_3632:Covers book6_36 111 31 128 34:=
  checked 272 160574145786600735 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3633:Covers book6_36 111 27 128 34:=
  byIndex 30 ubook6_3631 ubook6_3632
private theorem ubook6_3634:Covers book6_36 129 27 137 28:=
  checked 272 125561670728505563 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3635:Covers book6_36 129 29 137 30:=
  byTotal 133 (checked 273 146233460963031575 rfl (by decide) (by unfold Allows; decide)) (byIndex 29 (checked 273 128018691306098124 rfl (by decide) (by unfold Allows; decide)) (checked 273 150652858772279198 rfl (by decide) (by unfold Allows; decide)))
private theorem ubook6_3636:Covers book6_36 129 27 137 30:=
  byIndex 28 ubook6_3634 ubook6_3635
private theorem ubook6_3637:Covers book6_36 138 27 146 28:=
  checked 273 133272411684386312 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3638:Covers book6_36 138 29 140 30:=
  byIndex 29 (checked 273 130835961812175150 rfl (by decide) (by unfold Allows; decide)) (checked 273 153967407129214916 rfl (by decide) (by unfold Allows; decide))
private theorem ubook6_3639:Covers book6_36 141 29 142 29:=
  checked 273 132714142149559834 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3640:Covers book6_36 141 30 142 30:=
  byTotal 141 (checked 273 155072256581526821 rfl (by decide) (by unfold Allows; decide)) (dualCheck 282 150285645836983597 Duo.p9 rfl (by decide) (by unfold Allows; decide))
private theorem ubook6_3641:Covers book6_36 141 29 142 30:=
  byIndex 29 ubook6_3639 ubook6_3640
private theorem ubook6_3642:Covers book6_36 138 29 142 30:=
  byTotal 140 ubook6_3638 ubook6_3641
private theorem ubook6_3643:Covers book6_36 143 29 146 29:=
  checked 273 136470502824329202 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3644:Covers book6_36 143 30 146 30:=
  dualCheck 282 154543820826204041 Duo.p9 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3645:Covers book6_36 143 29 146 30:=
  byIndex 29 ubook6_3643 ubook6_3644
private theorem ubook6_3646:Covers book6_36 138 29 146 30:=
  byTotal 142 ubook6_3642 ubook6_3645
private theorem ubook6_3647:Covers book6_36 138 27 146 30:=
  byIndex 28 ubook6_3637 ubook6_3646
private theorem ubook6_3648:Covers book6_36 129 27 146 30:=
  byTotal 137 ubook6_3636 ubook6_3647
private theorem ubook6_3649:Covers book6_36 129 31 137 32:=
  checked 273 157320621335958883 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3650:Covers book6_36 129 33 137 34:=
  checked 274 170435386034378548 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3651:Covers book6_36 129 31 137 34:=
  byIndex 32 ubook6_3649 ubook6_3650
private theorem ubook6_3652:Covers book6_36 138 31 142 32:=
  byTotal 140 (checked 274 160087797698812704 rfl (by decide) (by unfold Allows; decide)) (byIndex 31 (checked 274 158944572400151070 rfl (by decide) (by unfold Allows; decide)) (checked 274 162385969637690383 rfl (by decide) (by unfold Allows; decide)))
private theorem ubook6_3653:Covers book6_36 143 31 146 31:=
  dualCheck 282 157962760386352108 Duo.p9 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3654:Covers book6_36 143 32 146 32:=
  dualCheck 282 161381699946500174 Duo.p9 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3655:Covers book6_36 143 31 146 32:=
  byIndex 31 ubook6_3653 ubook6_3654
private theorem ubook6_3656:Covers book6_36 138 31 146 32:=
  byTotal 142 ubook6_3652 ubook6_3655
private theorem ubook6_3657:Covers book6_36 138 33 142 34:=
  byTotal 140 (byIndex 33 (checked 274 163480347803523199 rfl (by decide) (by unfold Allows; decide)) (checked 274 174186638983021955 rfl (by decide) (by unfold Allows; decide))) (byIndex 33 (checked 274 165827366875229697 rfl (by decide) (by unfold Allows; decide)) (byTotal 141 (checked 274 175437056632569758 rfl (by decide) (by unfold Allows; decide)) (dualCheck 282 170749398027595128 Duo.p9 rfl (by decide) (by unfold Allows; decide))))
private theorem ubook6_3658:Covers book6_36 143 33 146 33:=
  checked 274 170521405018642692 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3659:Covers book6_36 143 34 146 34:=
  dualCheck 282 175588884024250478 Duo.p9 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3660:Covers book6_36 143 33 146 34:=
  byIndex 33 ubook6_3658 ubook6_3659
private theorem ubook6_3661:Covers book6_36 138 33 146 34:=
  byTotal 142 ubook6_3657 ubook6_3660
private theorem ubook6_3662:Covers book6_36 138 31 146 34:=
  byIndex 32 ubook6_3656 ubook6_3661
private theorem ubook6_3663:Covers book6_36 129 31 146 34:=
  byTotal 137 ubook6_3651 ubook6_3662
private theorem ubook6_3664:Covers book6_36 129 27 146 34:=
  byIndex 30 ubook6_3648 ubook6_3663
private theorem ubook6_3665:Covers book6_36 111 27 146 34:=
  byTotal 128 ubook6_3633 ubook6_3664
private theorem ubook6_3666:Covers book6_36 111 19 146 34:=
  byIndex 26 ubook6_3630 ubook6_3665
private theorem ubook6_3667:Covers book6_36 74 19 146 34:=
  byTotal 110 ubook6_3625 ubook6_3666
private theorem ubook6_3668:Covers book6_36 74 3 146 34:=
  byIndex 18 ubook6_3622 ubook6_3667
private theorem ubook6_3669:Covers book6_36 1 3 146 34:=
  byTotal 73 ubook6_369 ubook6_3668
private theorem lbook6_361:LowCovers book6_36 1 2 73 34:=
  checkedLow 7308163099662620 rfl (by unfold Allows; decide)
private theorem lbook6_362:LowCovers book6_36 74 2 146 18:=
  checkedLow 4643861870458323 rfl (by unfold Allows; decide)
private theorem lbook6_363:LowCovers book6_36 74 19 146 34:=
  checkedLow 16743014021324835 rfl (by unfold Allows; decide)
private theorem lbook6_364:LowCovers book6_36 74 2 146 34:=
  lowIndex 18 lbook6_362 lbook6_363
private theorem lbook6_365:LowCovers book6_36 1 2 146 34:=
  lowTotal 73 lbook6_361 lbook6_364
theorem book6_36_cert:Certified book6_36 ∧ LowCertified book6_36:=
  ⟨ubook6_3669,lbook6_365⟩


end
end Koala6979.Proof08
