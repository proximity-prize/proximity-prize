import ProximityPrize.SubmissionBinaryLower.GradedShearWideSourceGrade6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open B6407HomogeneousShear B6401QuotInterp B6402LocalMoments
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 2600
set_option Elab.async false

private theorem join (f : ℕ→ℕ) (a b u v : ℕ)
    (left : (∑ i∈Finset.range a,f i)=u)
    (right : (∑ i∈Finset.range b,f (a+i))=v) :
    (∑ i∈Finset.range (a+b),f i)=u+v := by
  rw [Finset.sum_range_add,left,right]

attribute [local irreducible] shearCount gradedMoment

private def sourcePowerSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityMoment 1048575 9552409053 646 8339 200878 k r 0 1
private theorem sourcePower0 : (∑ i∈Finset.range 24,sourcePowerSlice (0+i))=912351017686 := by
  decide +kernel
private theorem sourcePower1 : (∑ i∈Finset.range 24,sourcePowerSlice (24+i))=6257857941574 := by
  decide +kernel
private theorem sourcePower2 : (∑ i∈Finset.range 24,sourcePowerSlice (48+i))=16568818629814 := by
  decide +kernel
private theorem sourcePower3 : (∑ i∈Finset.range 24,sourcePowerSlice (72+i))=31430695061542 := by
  decide +kernel
private theorem sourcePower4 : (∑ i∈Finset.range 24,sourcePowerSlice (96+i))=50428949215894 := by
  decide +kernel
private theorem sourcePower5 : (∑ i∈Finset.range 24,sourcePowerSlice (120+i))=73149043072006 := by
  decide +kernel
private theorem sourcePower6 : (∑ i∈Finset.range 24,sourcePowerSlice (144+i))=99176438609014 := by
  decide +kernel
private theorem sourcePower7 : (∑ i∈Finset.range 24,sourcePowerSlice (168+i))=128096597806054 := by
  decide +kernel
private theorem sourcePower8 : (∑ i∈Finset.range 24,sourcePowerSlice (192+i))=159494982642262 := by
  decide +kernel
private theorem sourcePower9 : (∑ i∈Finset.range 24,sourcePowerSlice (216+i))=192957055096774 := by
  decide +kernel
private theorem sourcePower10 : (∑ i∈Finset.range 24,sourcePowerSlice (240+i))=228068277148726 := by
  decide +kernel
private theorem sourcePower11 : (∑ i∈Finset.range 24,sourcePowerSlice (264+i))=264414110777254 := by
  decide +kernel
private theorem sourcePower12 : (∑ i∈Finset.range 24,sourcePowerSlice (288+i))=301580017961494 := by
  decide +kernel
private theorem sourcePower13 : (∑ i∈Finset.range 24,sourcePowerSlice (312+i))=339151460680582 := by
  decide +kernel
private theorem sourcePower14 : (∑ i∈Finset.range 24,sourcePowerSlice (336+i))=376713900913654 := by
  decide +kernel
private theorem sourcePower15 : (∑ i∈Finset.range 24,sourcePowerSlice (360+i))=413852800639846 := by
  decide +kernel
private theorem sourcePower16 : (∑ i∈Finset.range 24,sourcePowerSlice (384+i))=450153621838294 := by
  decide +kernel
private theorem sourcePower17 : (∑ i∈Finset.range 24,sourcePowerSlice (408+i))=485201826488134 := by
  decide +kernel
private theorem sourcePower18 : (∑ i∈Finset.range 24,sourcePowerSlice (432+i))=518582876568502 := by
  decide +kernel
private theorem sourcePower19 : (∑ i∈Finset.range 24,sourcePowerSlice (456+i))=549882234058534 := by
  decide +kernel
private theorem sourcePower20 : (∑ i∈Finset.range 24,sourcePowerSlice (480+i))=578685360937366 := by
  decide +kernel
private theorem sourcePower21 : (∑ i∈Finset.range 24,sourcePowerSlice (504+i))=604577719184134 := by
  decide +kernel
private theorem sourcePower22 : (∑ i∈Finset.range 24,sourcePowerSlice (528+i))=627144770777974 := by
  decide +kernel
private theorem sourcePower23 : (∑ i∈Finset.range 24,sourcePowerSlice (552+i))=645971977698022 := by
  decide +kernel
private theorem sourcePower24 : (∑ i∈Finset.range 24,sourcePowerSlice (576+i))=660644801923414 := by
  decide +kernel
private theorem sourcePower25 : (∑ i∈Finset.range 24,sourcePowerSlice (600+i))=670748705433286 := by
  decide +kernel
private theorem sourcePower26 : (∑ i∈Finset.range 23,sourcePowerSlice (624+i))=633577394215720 := by
  decide +kernel
private theorem sourcePower_prefix0 : (∑ i∈Finset.range 24,sourcePowerSlice i)=912351017686 :=
  by simpa only [Nat.zero_add] using sourcePower0

private theorem sourcePower_prefix1 : (∑ i∈Finset.range 48,sourcePowerSlice i)=7170208959260 :=
  join sourcePowerSlice 24 24 912351017686 6257857941574 sourcePower_prefix0 sourcePower1

private theorem sourcePower_prefix2 : (∑ i∈Finset.range 72,sourcePowerSlice i)=23739027589074 :=
  join sourcePowerSlice 48 24 7170208959260 16568818629814 sourcePower_prefix1 sourcePower2

private theorem sourcePower_prefix3 : (∑ i∈Finset.range 96,sourcePowerSlice i)=55169722650616 :=
  join sourcePowerSlice 72 24 23739027589074 31430695061542 sourcePower_prefix2 sourcePower3

private theorem sourcePower_prefix4 : (∑ i∈Finset.range 120,sourcePowerSlice i)=105598671866510 :=
  join sourcePowerSlice 96 24 55169722650616 50428949215894 sourcePower_prefix3 sourcePower4

private theorem sourcePower_prefix5 : (∑ i∈Finset.range 144,sourcePowerSlice i)=178747714938516 :=
  join sourcePowerSlice 120 24 105598671866510 73149043072006 sourcePower_prefix4 sourcePower5

private theorem sourcePower_prefix6 : (∑ i∈Finset.range 168,sourcePowerSlice i)=277924153547530 :=
  join sourcePowerSlice 144 24 178747714938516 99176438609014 sourcePower_prefix5 sourcePower6

private theorem sourcePower_prefix7 : (∑ i∈Finset.range 192,sourcePowerSlice i)=406020751353584 :=
  join sourcePowerSlice 168 24 277924153547530 128096597806054 sourcePower_prefix6 sourcePower7

private theorem sourcePower_prefix8 : (∑ i∈Finset.range 216,sourcePowerSlice i)=565515733995846 :=
  join sourcePowerSlice 192 24 406020751353584 159494982642262 sourcePower_prefix7 sourcePower8

private theorem sourcePower_prefix9 : (∑ i∈Finset.range 240,sourcePowerSlice i)=758472789092620 :=
  join sourcePowerSlice 216 24 565515733995846 192957055096774 sourcePower_prefix8 sourcePower9

private theorem sourcePower_prefix10 : (∑ i∈Finset.range 264,sourcePowerSlice i)=986541066241346 :=
  join sourcePowerSlice 240 24 758472789092620 228068277148726 sourcePower_prefix9 sourcePower10

private theorem sourcePower_prefix11 : (∑ i∈Finset.range 288,sourcePowerSlice i)=1250955177018600 :=
  join sourcePowerSlice 264 24 986541066241346 264414110777254 sourcePower_prefix10 sourcePower11

private theorem sourcePower_prefix12 : (∑ i∈Finset.range 312,sourcePowerSlice i)=1552535194980094 :=
  join sourcePowerSlice 288 24 1250955177018600 301580017961494 sourcePower_prefix11 sourcePower12

private theorem sourcePower_prefix13 : (∑ i∈Finset.range 336,sourcePowerSlice i)=1891686655660676 :=
  join sourcePowerSlice 312 24 1552535194980094 339151460680582 sourcePower_prefix12 sourcePower13

private theorem sourcePower_prefix14 : (∑ i∈Finset.range 360,sourcePowerSlice i)=2268400556574330 :=
  join sourcePowerSlice 336 24 1891686655660676 376713900913654 sourcePower_prefix13 sourcePower14

private theorem sourcePower_prefix15 : (∑ i∈Finset.range 384,sourcePowerSlice i)=2682253357214176 :=
  join sourcePowerSlice 360 24 2268400556574330 413852800639846 sourcePower_prefix14 sourcePower15

private theorem sourcePower_prefix16 : (∑ i∈Finset.range 408,sourcePowerSlice i)=3132406979052470 :=
  join sourcePowerSlice 384 24 2682253357214176 450153621838294 sourcePower_prefix15 sourcePower16

private theorem sourcePower_prefix17 : (∑ i∈Finset.range 432,sourcePowerSlice i)=3617608805540604 :=
  join sourcePowerSlice 408 24 3132406979052470 485201826488134 sourcePower_prefix16 sourcePower17

private theorem sourcePower_prefix18 : (∑ i∈Finset.range 456,sourcePowerSlice i)=4136191682109106 :=
  join sourcePowerSlice 432 24 3617608805540604 518582876568502 sourcePower_prefix17 sourcePower18

private theorem sourcePower_prefix19 : (∑ i∈Finset.range 480,sourcePowerSlice i)=4686073916167640 :=
  join sourcePowerSlice 456 24 4136191682109106 549882234058534 sourcePower_prefix18 sourcePower19

private theorem sourcePower_prefix20 : (∑ i∈Finset.range 504,sourcePowerSlice i)=5264759277105006 :=
  join sourcePowerSlice 480 24 4686073916167640 578685360937366 sourcePower_prefix19 sourcePower20

private theorem sourcePower_prefix21 : (∑ i∈Finset.range 528,sourcePowerSlice i)=5869336996289140 :=
  join sourcePowerSlice 504 24 5264759277105006 604577719184134 sourcePower_prefix20 sourcePower21

private theorem sourcePower_prefix22 : (∑ i∈Finset.range 552,sourcePowerSlice i)=6496481767067114 :=
  join sourcePowerSlice 528 24 5869336996289140 627144770777974 sourcePower_prefix21 sourcePower22

private theorem sourcePower_prefix23 : (∑ i∈Finset.range 576,sourcePowerSlice i)=7142453744765136 :=
  join sourcePowerSlice 552 24 6496481767067114 645971977698022 sourcePower_prefix22 sourcePower23

private theorem sourcePower_prefix24 : (∑ i∈Finset.range 600,sourcePowerSlice i)=7803098546688550 :=
  join sourcePowerSlice 576 24 7142453744765136 660644801923414 sourcePower_prefix23 sourcePower24

private theorem sourcePower_prefix25 : (∑ i∈Finset.range 624,sourcePowerSlice i)=8473847252121836 :=
  join sourcePowerSlice 600 24 7803098546688550 670748705433286 sourcePower_prefix24 sourcePower25

private theorem sourcePower_prefix26 : (∑ i∈Finset.range 647,sourcePowerSlice i)=9107424646337556 :=
  join sourcePowerSlice 624 23 8473847252121836 633577394215720 sourcePower_prefix25 sourcePower26

private theorem sourcePower_eval : (∑ i∈Finset.range 647,sourcePowerSlice i)=9107424646337556 :=
  sourcePower_prefix26

private theorem sourcePower_fast : fastGradedMoment 1048575 9552409053 646 8339 200878 0 1=9107424646337556 :=
  sourcePower_eval

theorem sourcePower : gradedMoment 1048575 9552409053 646 8339 200878 0 1=9107424646337556 :=
  (fastGradedMoment_eq 1048575 9552409053 646 8339 200878 0 1 (by decide)).trans sourcePower_fast

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
