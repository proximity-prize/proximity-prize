import ProximityPrize.SubmissionLower.Proof08Tables
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Proof08
noncomputable section
def book6_36:Plan:=pref 36 6 165 32 9 171993090979428970
private theorem ubook6_361:Covers book6_36 1 3 42 10:=
  checked 155 8405879269068381 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_362:Covers book6_36 1 11 42 17:=
  checked 254 13531690136700632 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_363:Covers book6_36 1 3 42 17:=
  byIndex 10 ubook6_361 ubook6_362
private theorem ubook6_364:Covers book6_36 43 3 83 10:=
  checked 255 9508367231475333 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_365:Covers book6_36 43 11 83 17:=
  checked 271 24953643496021653 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_366:Covers book6_36 43 3 83 17:=
  byIndex 10 ubook6_364 ubook6_365
private theorem ubook6_367:Covers book6_36 1 3 83 17:=
  byTotal 42 ubook6_363 ubook6_366
private theorem ubook6_368:Covers book6_36 1 18 83 32:=
  checked 269 92421239124178548 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_369:Covers book6_36 1 3 83 32:=
  byIndex 17 ubook6_367 ubook6_368
private theorem ubook6_3610:Covers book6_36 84 3 124 10:=
  checked 271 13281147947199649 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3611:Covers book6_36 84 11 124 17:=
  checked 277 36447373750245251 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3612:Covers book6_36 84 3 124 17:=
  byIndex 10 ubook6_3610 ubook6_3611
private theorem ubook6_3613:Covers book6_36 125 3 145 10:=
  checked 277 15156604910501881 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3614:Covers book6_36 146 3 165 6:=
  checked 279 7096784823899180 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3615:Covers book6_36 146 7 165 10:=
  checked 281 16975424085653953 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3616:Covers book6_36 146 3 165 10:=
  byIndex 6 ubook6_3614 ubook6_3615
private theorem ubook6_3617:Covers book6_36 125 3 165 10:=
  byTotal 145 ubook6_3613 ubook6_3616
private theorem ubook6_3618:Covers book6_36 125 11 165 17:=
  checked 281 47773017396592828 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3619:Covers book6_36 125 3 165 17:=
  byIndex 10 ubook6_3617 ubook6_3618
private theorem ubook6_3620:Covers book6_36 84 3 165 17:=
  byTotal 124 ubook6_3612 ubook6_3619
private theorem ubook6_3621:Covers book6_36 84 18 124 25:=
  checked 280 86979805976665911 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3622:Covers book6_36 84 26 124 32:=
  checked 283 130322486696850362 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3623:Covers book6_36 84 18 124 32:=
  byIndex 25 ubook6_3621 ubook6_3622
private theorem ubook6_3624:Covers book6_36 125 18 145 21:=
  checked 283 74908131171653073 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3625:Covers book6_36 125 22 145 25:=
  checked 284 100115644525815200 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3626:Covers book6_36 125 18 145 25:=
  byIndex 21 ubook6_3624 ubook6_3625
private theorem ubook6_3627:Covers book6_36 146 18 165 21:=
  checked 284 84947147784388186 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3628:Covers book6_36 146 22 165 25:=
  checked 285 113536450944681641 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3629:Covers book6_36 146 18 165 25:=
  byIndex 21 ubook6_3627 ubook6_3628
private theorem ubook6_3630:Covers book6_36 125 18 165 25:=
  byTotal 145 ubook6_3626 ubook6_3629
private theorem ubook6_3631:Covers book6_36 125 26 135 29:=
  checked 285 119871053236211873 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3632:Covers book6_36 125 30 135 32:=
  checked 285 140783587825097649 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3633:Covers book6_36 125 26 135 32:=
  byIndex 29 ubook6_3631 ubook6_3632
private theorem ubook6_3634:Covers book6_36 136 26 145 29:=
  checked 285 128810127553035431 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3635:Covers book6_36 136 30 145 32:=
  checked 285 151286284461658465 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3636:Covers book6_36 136 26 145 32:=
  byIndex 29 ubook6_3634 ubook6_3635
private theorem ubook6_3637:Covers book6_36 125 26 145 32:=
  byTotal 135 ubook6_3633 ubook6_3636
private theorem ubook6_3638:Covers book6_36 146 26 155 29:=
  checked 285 137749201869858989 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3639:Covers book6_36 146 30 155 32:=
  checked 286 161118116274980575 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3640:Covers book6_36 146 26 155 32:=
  byIndex 29 ubook6_3638 ubook6_3639
private theorem ubook6_3641:Covers book6_36 156 26 160 27:=
  checked 285 135554575004178648 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3642:Covers book6_36 161 26 165 27:=
  checked 286 139236428585058564 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3643:Covers book6_36 156 26 165 27:=
  byTotal 160 ubook6_3641 ubook6_3642
private theorem ubook6_3644:Covers book6_36 156 28 165 29:=
  checked 286 146082053054304364 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3645:Covers book6_36 156 26 165 29:=
  byIndex 27 ubook6_3643 ubook6_3644
private theorem ubook6_3646:Covers book6_36 156 30 160 31:=
  checked 286 155471418237340668 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3647:Covers book6_36 156 32 160 32:=
  checked 286 166348380801570109 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3648:Covers book6_36 156 30 160 32:=
  byIndex 31 ubook6_3646 ubook6_3647
private theorem ubook6_3649:Covers book6_36 161 30 165 31:=
  checked 286 160358909734045540 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3650:Covers book6_36 161 32 165 32:=
  checked 286 171578645328159642 rfl (by decide) (by unfold Allows; decide)
private theorem ubook6_3651:Covers book6_36 161 30 165 32:=
  byIndex 31 ubook6_3649 ubook6_3650
private theorem ubook6_3652:Covers book6_36 156 30 165 32:=
  byTotal 160 ubook6_3648 ubook6_3651
private theorem ubook6_3653:Covers book6_36 156 26 165 32:=
  byIndex 29 ubook6_3645 ubook6_3652
private theorem ubook6_3654:Covers book6_36 146 26 165 32:=
  byTotal 155 ubook6_3640 ubook6_3653
private theorem ubook6_3655:Covers book6_36 125 26 165 32:=
  byTotal 145 ubook6_3637 ubook6_3654
private theorem ubook6_3656:Covers book6_36 125 18 165 32:=
  byIndex 25 ubook6_3630 ubook6_3655
private theorem ubook6_3657:Covers book6_36 84 18 165 32:=
  byTotal 124 ubook6_3623 ubook6_3656
private theorem ubook6_3658:Covers book6_36 84 3 165 32:=
  byIndex 17 ubook6_3620 ubook6_3657
private theorem ubook6_3659:Covers book6_36 1 3 165 32:=
  byTotal 83 ubook6_369 ubook6_3658
private theorem lbook6_361:LowCovers book6_36 1 2 83 32:=
  checkedLow 7695628860927247 rfl (by unfold Allows; decide)
private theorem lbook6_362:LowCovers book6_36 84 2 165 17:=
  checkedLow 4686976344631884 rfl (by unfold Allows; decide)
private theorem lbook6_363:LowCovers book6_36 84 18 165 32:=
  checkedLow 17038060347930441 rfl (by unfold Allows; decide)
private theorem lbook6_364:LowCovers book6_36 84 2 165 32:=
  lowIndex 17 lbook6_362 lbook6_363
private theorem lbook6_365:LowCovers book6_36 1 2 165 32:=
  lowTotal 83 lbook6_361 lbook6_364
theorem book6_36_cert:Certified book6_36 ∧ LowCertified book6_36:=
  ⟨ubook6_3659,lbook6_365⟩


end
end Koala6979.Proof08
