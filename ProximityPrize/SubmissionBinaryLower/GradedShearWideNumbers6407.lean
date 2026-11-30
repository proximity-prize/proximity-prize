import ProximityPrize.SubmissionBinaryLower.GradedShearWideCofactorGrade6407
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

private def cofactorPowerSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityMoment 1048575 9546899053 645 8335 200878 k r 0 1
private theorem cofactorPower0 : (∑ i∈Finset.range 24,cofactorPowerSlice (0+i))=910837962686 := by
  decide +kernel
private theorem cofactorPower1 : (∑ i∈Finset.range 24,cofactorPowerSlice (24+i))=6247250768174 := by
  decide +kernel
private theorem cofactorPower2 : (∑ i∈Finset.range 24,cofactorPowerSlice (48+i))=16540023219614 := by
  decide +kernel
private theorem cofactorPower3 : (∑ i∈Finset.range 24,cofactorPowerSlice (72+i))=31374617296142 := by
  decide +kernel
private theorem cofactorPower4 : (∑ i∈Finset.range 24,cofactorPowerSlice (96+i))=50336494976894 := by
  decide +kernel
private theorem cofactorPower5 : (∑ i∈Finset.range 24,cofactorPowerSlice (120+i))=73011118241006 := by
  decide +kernel
private theorem cofactorPower6 : (∑ i∈Finset.range 24,cofactorPowerSlice (144+i))=98983949067614 := by
  decide +kernel
private theorem cofactorPower7 : (∑ i∈Finset.range 24,cofactorPowerSlice (168+i))=127840449435854 := by
  decide +kernel
private theorem cofactorPower8 : (∑ i∈Finset.range 24,cofactorPowerSlice (192+i))=159166081324862 := by
  decide +kernel
private theorem cofactorPower9 : (∑ i∈Finset.range 24,cofactorPowerSlice (216+i))=192546306713774 := by
  decide +kernel
private theorem cofactorPower10 : (∑ i∈Finset.range 24,cofactorPowerSlice (240+i))=227566587581726 := by
  decide +kernel
private theorem cofactorPower11 : (∑ i∈Finset.range 24,cofactorPowerSlice (264+i))=263812385907854 := by
  decide +kernel
private theorem cofactorPower12 : (∑ i∈Finset.range 24,cofactorPowerSlice (288+i))=300869163671294 := by
  decide +kernel
private theorem cofactorPower13 : (∑ i∈Finset.range 24,cofactorPowerSlice (312+i))=338322382851182 := by
  decide +kernel
private theorem cofactorPower14 : (∑ i∈Finset.range 24,cofactorPowerSlice (336+i))=375757505426654 := by
  decide +kernel
private theorem cofactorPower15 : (∑ i∈Finset.range 24,cofactorPowerSlice (360+i))=412759993376846 := by
  decide +kernel
private theorem cofactorPower16 : (∑ i∈Finset.range 24,cofactorPowerSlice (384+i))=448915308680894 := by
  decide +kernel
private theorem cofactorPower17 : (∑ i∈Finset.range 24,cofactorPowerSlice (408+i))=483808913317934 := by
  decide +kernel
private theorem cofactorPower18 : (∑ i∈Finset.range 24,cofactorPowerSlice (432+i))=517026269267102 := by
  decide +kernel
private theorem cofactorPower19 : (∑ i∈Finset.range 24,cofactorPowerSlice (456+i))=548152838507534 := by
  decide +kernel
private theorem cofactorPower20 : (∑ i∈Finset.range 24,cofactorPowerSlice (480+i))=576774083018366 := by
  decide +kernel
private theorem cofactorPower21 : (∑ i∈Finset.range 24,cofactorPowerSlice (504+i))=602475464778734 := by
  decide +kernel
private theorem cofactorPower22 : (∑ i∈Finset.range 24,cofactorPowerSlice (528+i))=624842445767774 := by
  decide +kernel
private theorem cofactorPower23 : (∑ i∈Finset.range 24,cofactorPowerSlice (552+i))=643460487964622 := by
  decide +kernel
private theorem cofactorPower24 : (∑ i∈Finset.range 24,cofactorPowerSlice (576+i))=657915053348414 := by
  decide +kernel
private theorem cofactorPower25 : (∑ i∈Finset.range 24,cofactorPowerSlice (600+i))=667791603898286 := by
  decide +kernel
private theorem cofactorPower26 : (∑ i∈Finset.range 22,cofactorPowerSlice (624+i))=602533333532140 := by
  decide +kernel
private theorem cofactorPower_prefix0 : (∑ i∈Finset.range 24,cofactorPowerSlice i)=910837962686 :=
  by simpa only [Nat.zero_add] using cofactorPower0

private theorem cofactorPower_prefix1 : (∑ i∈Finset.range 48,cofactorPowerSlice i)=7158088730860 :=
  join cofactorPowerSlice 24 24 910837962686 6247250768174 cofactorPower_prefix0 cofactorPower1

private theorem cofactorPower_prefix2 : (∑ i∈Finset.range 72,cofactorPowerSlice i)=23698111950474 :=
  join cofactorPowerSlice 48 24 7158088730860 16540023219614 cofactorPower_prefix1 cofactorPower2

private theorem cofactorPower_prefix3 : (∑ i∈Finset.range 96,cofactorPowerSlice i)=55072729246616 :=
  join cofactorPowerSlice 72 24 23698111950474 31374617296142 cofactorPower_prefix2 cofactorPower3

private theorem cofactorPower_prefix4 : (∑ i∈Finset.range 120,cofactorPowerSlice i)=105409224223510 :=
  join cofactorPowerSlice 96 24 55072729246616 50336494976894 cofactorPower_prefix3 cofactorPower4

private theorem cofactorPower_prefix5 : (∑ i∈Finset.range 144,cofactorPowerSlice i)=178420342464516 :=
  join cofactorPowerSlice 120 24 105409224223510 73011118241006 cofactorPower_prefix4 cofactorPower5

private theorem cofactorPower_prefix6 : (∑ i∈Finset.range 168,cofactorPowerSlice i)=277404291532130 :=
  join cofactorPowerSlice 144 24 178420342464516 98983949067614 cofactorPower_prefix5 cofactorPower6

private theorem cofactorPower_prefix7 : (∑ i∈Finset.range 192,cofactorPowerSlice i)=405244740967984 :=
  join cofactorPowerSlice 168 24 277404291532130 127840449435854 cofactorPower_prefix6 cofactorPower7

private theorem cofactorPower_prefix8 : (∑ i∈Finset.range 216,cofactorPowerSlice i)=564410822292846 :=
  join cofactorPowerSlice 192 24 405244740967984 159166081324862 cofactorPower_prefix7 cofactorPower8

private theorem cofactorPower_prefix9 : (∑ i∈Finset.range 240,cofactorPowerSlice i)=756957129006620 :=
  join cofactorPowerSlice 216 24 564410822292846 192546306713774 cofactorPower_prefix8 cofactorPower9

private theorem cofactorPower_prefix10 : (∑ i∈Finset.range 264,cofactorPowerSlice i)=984523716588346 :=
  join cofactorPowerSlice 240 24 756957129006620 227566587581726 cofactorPower_prefix9 cofactorPower10

private theorem cofactorPower_prefix11 : (∑ i∈Finset.range 288,cofactorPowerSlice i)=1248336102496200 :=
  join cofactorPowerSlice 264 24 984523716588346 263812385907854 cofactorPower_prefix10 cofactorPower11

private theorem cofactorPower_prefix12 : (∑ i∈Finset.range 312,cofactorPowerSlice i)=1549205266167494 :=
  join cofactorPowerSlice 288 24 1248336102496200 300869163671294 cofactorPower_prefix11 cofactorPower12

private theorem cofactorPower_prefix13 : (∑ i∈Finset.range 336,cofactorPowerSlice i)=1887527649018676 :=
  join cofactorPowerSlice 312 24 1549205266167494 338322382851182 cofactorPower_prefix12 cofactorPower13

private theorem cofactorPower_prefix14 : (∑ i∈Finset.range 360,cofactorPowerSlice i)=2263285154445330 :=
  join cofactorPowerSlice 336 24 1887527649018676 375757505426654 cofactorPower_prefix13 cofactorPower14

private theorem cofactorPower_prefix15 : (∑ i∈Finset.range 384,cofactorPowerSlice i)=2676045147822176 :=
  join cofactorPowerSlice 360 24 2263285154445330 412759993376846 cofactorPower_prefix14 cofactorPower15

private theorem cofactorPower_prefix16 : (∑ i∈Finset.range 408,cofactorPowerSlice i)=3124960456503070 :=
  join cofactorPowerSlice 384 24 2676045147822176 448915308680894 cofactorPower_prefix15 cofactorPower16

private theorem cofactorPower_prefix17 : (∑ i∈Finset.range 432,cofactorPowerSlice i)=3608769369821004 :=
  join cofactorPowerSlice 408 24 3124960456503070 483808913317934 cofactorPower_prefix16 cofactorPower17

private theorem cofactorPower_prefix18 : (∑ i∈Finset.range 456,cofactorPowerSlice i)=4125795639088106 :=
  join cofactorPowerSlice 432 24 3608769369821004 517026269267102 cofactorPower_prefix17 cofactorPower18

private theorem cofactorPower_prefix19 : (∑ i∈Finset.range 480,cofactorPowerSlice i)=4673948477595640 :=
  join cofactorPowerSlice 456 24 4125795639088106 548152838507534 cofactorPower_prefix18 cofactorPower19

private theorem cofactorPower_prefix20 : (∑ i∈Finset.range 504,cofactorPowerSlice i)=5250722560614006 :=
  join cofactorPowerSlice 480 24 4673948477595640 576774083018366 cofactorPower_prefix19 cofactorPower20

private theorem cofactorPower_prefix21 : (∑ i∈Finset.range 528,cofactorPowerSlice i)=5853198025392740 :=
  join cofactorPowerSlice 504 24 5250722560614006 602475464778734 cofactorPower_prefix20 cofactorPower21

private theorem cofactorPower_prefix22 : (∑ i∈Finset.range 552,cofactorPowerSlice i)=6478040471160514 :=
  join cofactorPowerSlice 528 24 5853198025392740 624842445767774 cofactorPower_prefix21 cofactorPower22

private theorem cofactorPower_prefix23 : (∑ i∈Finset.range 576,cofactorPowerSlice i)=7121500959125136 :=
  join cofactorPowerSlice 552 24 6478040471160514 643460487964622 cofactorPower_prefix22 cofactorPower23

private theorem cofactorPower_prefix24 : (∑ i∈Finset.range 600,cofactorPowerSlice i)=7779416012473550 :=
  join cofactorPowerSlice 576 24 7121500959125136 657915053348414 cofactorPower_prefix23 cofactorPower24

private theorem cofactorPower_prefix25 : (∑ i∈Finset.range 624,cofactorPowerSlice i)=8447207616371836 :=
  join cofactorPowerSlice 600 24 7779416012473550 667791603898286 cofactorPower_prefix24 cofactorPower25

private theorem cofactorPower_prefix26 : (∑ i∈Finset.range 646,cofactorPowerSlice i)=9049740949903976 :=
  join cofactorPowerSlice 624 22 8447207616371836 602533333532140 cofactorPower_prefix25 cofactorPower26

private theorem cofactorPower_eval : (∑ i∈Finset.range 646,cofactorPowerSlice i)=9049740949903976 :=
  cofactorPower_prefix26

private theorem cofactorPower_fast : fastGradedMoment 1048575 9546899053 645 8335 200878 0 1=9049740949903976 :=
  cofactorPower_eval

theorem cofactorPower : gradedMoment 1048575 9546899053 645 8335 200878 0 1=9049740949903976 :=
  (fastGradedMoment_eq 1048575 9546899053 645 8335 200878 0 1 (by decide)).trans cofactorPower_fast

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
