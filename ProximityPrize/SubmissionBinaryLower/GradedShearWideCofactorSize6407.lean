import ProximityPrize.SubmissionBinaryLower.GradedShearWideSourceNumbers6407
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

private def cofactorSizeSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 9546899053 645 8335 200878 k r
private theorem cofactorSize0 : (∑ i∈Finset.range 24,cofactorSizeSlice (0+i))=516655460022812 := by
  decide +kernel
private theorem cofactorSize1 : (∑ i∈Finset.range 24,cofactorSizeSlice (24+i))=514136688649244 := by
  decide +kernel
private theorem cofactorSize2 : (∑ i∈Finset.range 24,cofactorSizeSlice (48+i))=511616528806940 := by
  decide +kernel
private theorem cofactorSize3 : (∑ i∈Finset.range 24,cofactorSizeSlice (72+i))=509094980495900 := by
  decide +kernel
private theorem cofactorSize4 : (∑ i∈Finset.range 24,cofactorSizeSlice (96+i))=506572043716124 := by
  decide +kernel
private theorem cofactorSize5 : (∑ i∈Finset.range 24,cofactorSizeSlice (120+i))=504047718467612 := by
  decide +kernel
private theorem cofactorSize6 : (∑ i∈Finset.range 24,cofactorSizeSlice (144+i))=501522004750364 := by
  decide +kernel
private theorem cofactorSize7 : (∑ i∈Finset.range 24,cofactorSizeSlice (168+i))=498994902564380 := by
  decide +kernel
private theorem cofactorSize8 : (∑ i∈Finset.range 24,cofactorSizeSlice (192+i))=496466411909660 := by
  decide +kernel
private theorem cofactorSize9 : (∑ i∈Finset.range 24,cofactorSizeSlice (216+i))=493936532786204 := by
  decide +kernel
private theorem cofactorSize10 : (∑ i∈Finset.range 24,cofactorSizeSlice (240+i))=491405265194012 := by
  decide +kernel
private theorem cofactorSize11 : (∑ i∈Finset.range 24,cofactorSizeSlice (264+i))=488872609133084 := by
  decide +kernel
private theorem cofactorSize12 : (∑ i∈Finset.range 24,cofactorSizeSlice (288+i))=486338564603420 := by
  decide +kernel
private theorem cofactorSize13 : (∑ i∈Finset.range 24,cofactorSizeSlice (312+i))=483803131605020 := by
  decide +kernel
private theorem cofactorSize14 : (∑ i∈Finset.range 24,cofactorSizeSlice (336+i))=481266310137884 := by
  decide +kernel
private theorem cofactorSize15 : (∑ i∈Finset.range 24,cofactorSizeSlice (360+i))=478728100202012 := by
  decide +kernel
private theorem cofactorSize16 : (∑ i∈Finset.range 24,cofactorSizeSlice (384+i))=476188501797404 := by
  decide +kernel
private theorem cofactorSize17 : (∑ i∈Finset.range 24,cofactorSizeSlice (408+i))=473647514924060 := by
  decide +kernel
private theorem cofactorSize18 : (∑ i∈Finset.range 24,cofactorSizeSlice (432+i))=471105139581980 := by
  decide +kernel
private theorem cofactorSize19 : (∑ i∈Finset.range 24,cofactorSizeSlice (456+i))=468561375771164 := by
  decide +kernel
private theorem cofactorSize20 : (∑ i∈Finset.range 24,cofactorSizeSlice (480+i))=466016223491612 := by
  decide +kernel
private theorem cofactorSize21 : (∑ i∈Finset.range 24,cofactorSizeSlice (504+i))=463469682743324 := by
  decide +kernel
private theorem cofactorSize22 : (∑ i∈Finset.range 24,cofactorSizeSlice (528+i))=460921753526300 := by
  decide +kernel
private theorem cofactorSize23 : (∑ i∈Finset.range 24,cofactorSizeSlice (552+i))=458372435840540 := by
  decide +kernel
private theorem cofactorSize24 : (∑ i∈Finset.range 24,cofactorSizeSlice (576+i))=455821729686044 := by
  decide +kernel
private theorem cofactorSize25 : (∑ i∈Finset.range 24,cofactorSizeSlice (600+i))=453269635062812 := by
  decide +kernel
private theorem cofactorSize26 : (∑ i∈Finset.range 22,cofactorSizeSlice (624+i))=403886288548990 := by
  decide +kernel
private theorem cofactorSize_prefix0 : (∑ i∈Finset.range 24,cofactorSizeSlice i)=516655460022812 :=
  by simpa only [Nat.zero_add] using cofactorSize0

private theorem cofactorSize_prefix1 : (∑ i∈Finset.range 48,cofactorSizeSlice i)=1030792148672056 :=
  join cofactorSizeSlice 24 24 516655460022812 514136688649244 cofactorSize_prefix0 cofactorSize1

private theorem cofactorSize_prefix2 : (∑ i∈Finset.range 72,cofactorSizeSlice i)=1542408677478996 :=
  join cofactorSizeSlice 48 24 1030792148672056 511616528806940 cofactorSize_prefix1 cofactorSize2

private theorem cofactorSize_prefix3 : (∑ i∈Finset.range 96,cofactorSizeSlice i)=2051503657974896 :=
  join cofactorSizeSlice 72 24 1542408677478996 509094980495900 cofactorSize_prefix2 cofactorSize3

private theorem cofactorSize_prefix4 : (∑ i∈Finset.range 120,cofactorSizeSlice i)=2558075701691020 :=
  join cofactorSizeSlice 96 24 2051503657974896 506572043716124 cofactorSize_prefix3 cofactorSize4

private theorem cofactorSize_prefix5 : (∑ i∈Finset.range 144,cofactorSizeSlice i)=3062123420158632 :=
  join cofactorSizeSlice 120 24 2558075701691020 504047718467612 cofactorSize_prefix4 cofactorSize5

private theorem cofactorSize_prefix6 : (∑ i∈Finset.range 168,cofactorSizeSlice i)=3563645424908996 :=
  join cofactorSizeSlice 144 24 3062123420158632 501522004750364 cofactorSize_prefix5 cofactorSize6

private theorem cofactorSize_prefix7 : (∑ i∈Finset.range 192,cofactorSizeSlice i)=4062640327473376 :=
  join cofactorSizeSlice 168 24 3563645424908996 498994902564380 cofactorSize_prefix6 cofactorSize7

private theorem cofactorSize_prefix8 : (∑ i∈Finset.range 216,cofactorSizeSlice i)=4559106739383036 :=
  join cofactorSizeSlice 192 24 4062640327473376 496466411909660 cofactorSize_prefix7 cofactorSize8

private theorem cofactorSize_prefix9 : (∑ i∈Finset.range 240,cofactorSizeSlice i)=5053043272169240 :=
  join cofactorSizeSlice 216 24 4559106739383036 493936532786204 cofactorSize_prefix8 cofactorSize9

private theorem cofactorSize_prefix10 : (∑ i∈Finset.range 264,cofactorSizeSlice i)=5544448537363252 :=
  join cofactorSizeSlice 240 24 5053043272169240 491405265194012 cofactorSize_prefix9 cofactorSize10

private theorem cofactorSize_prefix11 : (∑ i∈Finset.range 288,cofactorSizeSlice i)=6033321146496336 :=
  join cofactorSizeSlice 264 24 5544448537363252 488872609133084 cofactorSize_prefix10 cofactorSize11

private theorem cofactorSize_prefix12 : (∑ i∈Finset.range 312,cofactorSizeSlice i)=6519659711099756 :=
  join cofactorSizeSlice 288 24 6033321146496336 486338564603420 cofactorSize_prefix11 cofactorSize12

private theorem cofactorSize_prefix13 : (∑ i∈Finset.range 336,cofactorSizeSlice i)=7003462842704776 :=
  join cofactorSizeSlice 312 24 6519659711099756 483803131605020 cofactorSize_prefix12 cofactorSize13

private theorem cofactorSize_prefix14 : (∑ i∈Finset.range 360,cofactorSizeSlice i)=7484729152842660 :=
  join cofactorSizeSlice 336 24 7003462842704776 481266310137884 cofactorSize_prefix13 cofactorSize14

private theorem cofactorSize_prefix15 : (∑ i∈Finset.range 384,cofactorSizeSlice i)=7963457253044672 :=
  join cofactorSizeSlice 360 24 7484729152842660 478728100202012 cofactorSize_prefix14 cofactorSize15

private theorem cofactorSize_prefix16 : (∑ i∈Finset.range 408,cofactorSizeSlice i)=8439645754842076 :=
  join cofactorSizeSlice 384 24 7963457253044672 476188501797404 cofactorSize_prefix15 cofactorSize16

private theorem cofactorSize_prefix17 : (∑ i∈Finset.range 432,cofactorSizeSlice i)=8913293269766136 :=
  join cofactorSizeSlice 408 24 8439645754842076 473647514924060 cofactorSize_prefix16 cofactorSize17

private theorem cofactorSize_prefix18 : (∑ i∈Finset.range 456,cofactorSizeSlice i)=9384398409348116 :=
  join cofactorSizeSlice 432 24 8913293269766136 471105139581980 cofactorSize_prefix17 cofactorSize18

private theorem cofactorSize_prefix19 : (∑ i∈Finset.range 480,cofactorSizeSlice i)=9852959785119280 :=
  join cofactorSizeSlice 456 24 9384398409348116 468561375771164 cofactorSize_prefix18 cofactorSize19

private theorem cofactorSize_prefix20 : (∑ i∈Finset.range 504,cofactorSizeSlice i)=10318976008610892 :=
  join cofactorSizeSlice 480 24 9852959785119280 466016223491612 cofactorSize_prefix19 cofactorSize20

private theorem cofactorSize_prefix21 : (∑ i∈Finset.range 528,cofactorSizeSlice i)=10782445691354216 :=
  join cofactorSizeSlice 504 24 10318976008610892 463469682743324 cofactorSize_prefix20 cofactorSize21

private theorem cofactorSize_prefix22 : (∑ i∈Finset.range 552,cofactorSizeSlice i)=11243367444880516 :=
  join cofactorSizeSlice 528 24 10782445691354216 460921753526300 cofactorSize_prefix21 cofactorSize22

private theorem cofactorSize_prefix23 : (∑ i∈Finset.range 576,cofactorSizeSlice i)=11701739880721056 :=
  join cofactorSizeSlice 552 24 11243367444880516 458372435840540 cofactorSize_prefix22 cofactorSize23

private theorem cofactorSize_prefix24 : (∑ i∈Finset.range 600,cofactorSizeSlice i)=12157561610407100 :=
  join cofactorSizeSlice 576 24 11701739880721056 455821729686044 cofactorSize_prefix23 cofactorSize24

private theorem cofactorSize_prefix25 : (∑ i∈Finset.range 624,cofactorSizeSlice i)=12610831245469912 :=
  join cofactorSizeSlice 600 24 12157561610407100 453269635062812 cofactorSize_prefix24 cofactorSize25

private theorem cofactorSize_prefix26 : (∑ i∈Finset.range 646,cofactorSizeSlice i)=13014717534018902 :=
  join cofactorSizeSlice 624 22 12610831245469912 403886288548990 cofactorSize_prefix25 cofactorSize26

private theorem cofactorSize_eval : (∑ i∈Finset.range 646,cofactorSizeSlice i)=13014717534018902 :=
  cofactorSize_prefix26

private theorem cofactorSize_fast : fastShearCount 1048575 9546899053 645 8335 200878=13014717534018902 :=
  cofactorSize_eval

theorem cofactorSize : shearCount 1048575 9546899053 645 8335 200878=13014717534018902 :=
  (fastShearCount_eq 1048575 9546899053 645 8335 200878 (by decide)).trans cofactorSize_fast

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
