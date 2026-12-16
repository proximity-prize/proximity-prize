import ProximityPrize.SubmissionLower.Proof08Tables
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Proof08
noncomputable section
def book6_36:Plan:=pref 36 6 146 34 10 176253738567408980
private theorem ubook6_361:Covers book6_36 1 3 37 10:=
  checked 137 8488925673878908 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_362:Covers book6_36 1 11 37 18:=
  checked 246 16400808984937213 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_363:Covers book6_36 1 3 37 18:=
  byIndex 10 ubook6_361 ubook6_362
private theorem ubook6_364:Covers book6_36 38 3 73 10:=
  checked 244 8788368086695213 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_365:Covers book6_36 38 11 73 18:=
  checked 263 30064211114274118 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_366:Covers book6_36 38 3 73 18:=
  byIndex 10 ubook6_364 ubook6_365
private theorem ubook6_367:Covers book6_36 1 3 73 18:=
  byTotal 37 ubook6_363 ubook6_366
private theorem ubook6_368:Covers book6_36 1 19 73 34:=
  checked 264 94604869748616371 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_369:Covers book6_36 1 3 73 34:=
  byIndex 18 ubook6_367 ubook6_368
private theorem ubook6_3610:Covers book6_36 74 3 110 10:=
  checked 262 12239927226123253 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3611:Covers book6_36 74 11 110 18:=
  checked 271 43859131830451538 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3612:Covers book6_36 74 3 110 18:=
  byIndex 10 ubook6_3610 ubook6_3611
private theorem ubook6_3613:Covers book6_36 111 3 128 10:=
  checked 270 13770861706414975 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3614:Covers book6_36 129 3 146 10:=
  checked 273 15520154352980399 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3615:Covers book6_36 111 3 146 10:=
  byTotal 128 ubook6_3613 ubook6_3614
private theorem ubook6_3616:Covers book6_36 111 11 128 18:=
  checked 275 50212594371279753 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3617:Covers book6_36 129 11 146 14:=
  checked 276 28169826896585777 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3618:Covers book6_36 129 15 146 18:=
  checked 278 56591898397853218 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3619:Covers book6_36 129 11 146 18:=
  byIndex 14 ubook6_3617 ubook6_3618
private theorem ubook6_3620:Covers book6_36 111 11 146 18:=
  byTotal 128 ubook6_3616 ubook6_3619
private theorem ubook6_3621:Covers book6_36 111 3 146 18:=
  byIndex 10 ubook6_3615 ubook6_3620
private theorem ubook6_3622:Covers book6_36 74 3 146 18:=
  byTotal 110 ubook6_3612 ubook6_3621
private theorem ubook6_3623:Covers book6_36 74 19 110 26:=
  checked 275 80879867586011806 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3624:Covers book6_36 74 27 110 34:=
  checked 278 134320059961344758 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3625:Covers book6_36 74 19 110 34:=
  byIndex 26 ubook6_3623 ubook6_3624
private theorem ubook6_3626:Covers book6_36 111 19 128 26:=
  checked 278 93003508837580292 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3627:Covers book6_36 129 19 146 22:=
  checked 279 79122342950087279 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3628:Covers book6_36 129 23 146 26:=
  checked 280 105269236023563161 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3629:Covers book6_36 129 19 146 26:=
  byIndex 22 ubook6_3627 ubook6_3628
private theorem ubook6_3630:Covers book6_36 111 19 146 26:=
  byTotal 128 ubook6_3626 ubook6_3629
private theorem ubook6_3631:Covers book6_36 111 27 128 30:=
  checked 280 136535935250544534 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3632:Covers book6_36 111 31 128 34:=
  checked 280 155124722824877953 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3633:Covers book6_36 111 27 128 34:=
  byIndex 30 ubook6_3631 ubook6_3632
private theorem ubook6_3634:Covers book6_36 129 27 137 28:=
  checked 280 121331848867259041 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3635:Covers book6_36 129 29 137 30:=
  checked 281 145576948503891979 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3636:Covers book6_36 129 27 137 30:=
  byIndex 28 ubook6_3634 ubook6_3635
private theorem ubook6_3637:Covers book6_36 138 27 146 28:=
  checked 281 128804855584321500 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3638:Covers book6_36 138 29 140 30:=
  checked 281 148783628355341886 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3639:Covers book6_36 141 29 142 29:=
  checked 281 128260478352382005 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3640:Covers book6_36 141 30 142 30:=
  checked 281 150921414922975158 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3641:Covers book6_36 141 29 142 30:=
  byIndex 29 ubook6_3639 ubook6_3640
private theorem ubook6_3642:Covers book6_36 138 29 142 30:=
  byTotal 140 ubook6_3638 ubook6_3641
private theorem ubook6_3643:Covers book6_36 143 29 146 29:=
  checked 281 131894618098261051 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3644:Covers book6_36 143 30 146 30:=
  checked 281 155196988058241700 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3645:Covers book6_36 143 29 146 30:=
  byIndex 29 ubook6_3643 ubook6_3644
private theorem ubook6_3646:Covers book6_36 138 29 146 30:=
  byTotal 142 ubook6_3642 ubook6_3645
private theorem ubook6_3647:Covers book6_36 138 27 146 30:=
  byIndex 28 ubook6_3637 ubook6_3646
private theorem ubook6_3648:Covers book6_36 129 27 146 30:=
  byTotal 137 ubook6_3636 ubook6_3647
private theorem ubook6_3649:Covers book6_36 129 31 137 32:=
  checked 281 152016963815947626 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3650:Covers book6_36 129 33 137 34:=
  checked 281 165398906822785521 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3651:Covers book6_36 129 31 137 34:=
  byIndex 32 ubook6_3649 ubook6_3650
private theorem ubook6_3652:Covers book6_36 138 31 142 32:=
  checked 281 157598733258277042 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3653:Covers book6_36 143 31 146 31:=
  checked 281 158630568435191137 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3654:Covers book6_36 143 32 146 32:=
  checked 282 161381699946500174 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3655:Covers book6_36 143 31 146 32:=
  byIndex 31 ubook6_3653 ubook6_3654
private theorem ubook6_3656:Covers book6_36 138 31 146 32:=
  byTotal 142 ubook6_3652 ubook6_3655
private theorem ubook6_3657:Covers book6_36 138 33 142 34:=
  checked 282 170749398027595128 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3658:Covers book6_36 143 33 146 33:=
  checked 282 164800639506648241 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3659:Covers book6_36 143 34 146 34:=
  checked 282 175588884024250478 rfl (by decide) (by unfold Allows; decide)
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
