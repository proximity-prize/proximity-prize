import ProximityPrize.SubmissionBinaryLower.GradedShearFastMoments6407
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

def wideWeight : ℕ := 9552409053
def wideSeed (q : ℕ) : ℕ := 54105100*q

private theorem join (f : ℕ→ℕ) (a b u v : ℕ)
    (left : (∑ i∈Finset.range a,f i)=u)
    (right : (∑ i∈Finset.range b,f (a+i))=v) :
    (∑ i∈Finset.range (a+b),f i)=u+v := by
  rw [Finset.sum_range_add,left,right]

attribute [local irreducible] shearCount gradedMoment

private def sourceSizeSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 9552409053 646 8339 200878 k r
private theorem sourceSize0 : (∑ i∈Finset.range 24,sourceSizeSlice (0+i))=517244933449580 := by
  decide +kernel
private theorem sourceSize1 : (∑ i∈Finset.range 24,sourceSizeSlice (24+i))=514724954118764 := by
  decide +kernel
private theorem sourceSize2 : (∑ i∈Finset.range 24,sourceSizeSlice (48+i))=512203586319212 := by
  decide +kernel
private theorem sourceSize3 : (∑ i∈Finset.range 24,sourceSizeSlice (72+i))=509680830050924 := by
  decide +kernel
private theorem sourceSize4 : (∑ i∈Finset.range 24,sourceSizeSlice (96+i))=507156685313900 := by
  decide +kernel
private theorem sourceSize5 : (∑ i∈Finset.range 24,sourceSizeSlice (120+i))=504631152108140 := by
  decide +kernel
private theorem sourceSize6 : (∑ i∈Finset.range 24,sourceSizeSlice (144+i))=502104230433644 := by
  decide +kernel
private theorem sourceSize7 : (∑ i∈Finset.range 24,sourceSizeSlice (168+i))=499575920290412 := by
  decide +kernel
private theorem sourceSize8 : (∑ i∈Finset.range 24,sourceSizeSlice (192+i))=497046221678444 := by
  decide +kernel
private theorem sourceSize9 : (∑ i∈Finset.range 24,sourceSizeSlice (216+i))=494515134597740 := by
  decide +kernel
private theorem sourceSize10 : (∑ i∈Finset.range 24,sourceSizeSlice (240+i))=491982659048300 := by
  decide +kernel
private theorem sourceSize11 : (∑ i∈Finset.range 24,sourceSizeSlice (264+i))=489448795030124 := by
  decide +kernel
private theorem sourceSize12 : (∑ i∈Finset.range 24,sourceSizeSlice (288+i))=486913542543212 := by
  decide +kernel
private theorem sourceSize13 : (∑ i∈Finset.range 24,sourceSizeSlice (312+i))=484376901587564 := by
  decide +kernel
private theorem sourceSize14 : (∑ i∈Finset.range 24,sourceSizeSlice (336+i))=481838872163180 := by
  decide +kernel
private theorem sourceSize15 : (∑ i∈Finset.range 24,sourceSizeSlice (360+i))=479299454270060 := by
  decide +kernel
private theorem sourceSize16 : (∑ i∈Finset.range 24,sourceSizeSlice (384+i))=476758647908204 := by
  decide +kernel
private theorem sourceSize17 : (∑ i∈Finset.range 24,sourceSizeSlice (408+i))=474216453077612 := by
  decide +kernel
private theorem sourceSize18 : (∑ i∈Finset.range 24,sourceSizeSlice (432+i))=471672869778284 := by
  decide +kernel
private theorem sourceSize19 : (∑ i∈Finset.range 24,sourceSizeSlice (456+i))=469127898010220 := by
  decide +kernel
private theorem sourceSize20 : (∑ i∈Finset.range 24,sourceSizeSlice (480+i))=466581537773420 := by
  decide +kernel
private theorem sourceSize21 : (∑ i∈Finset.range 24,sourceSizeSlice (504+i))=464033789067884 := by
  decide +kernel
private theorem sourceSize22 : (∑ i∈Finset.range 24,sourceSizeSlice (528+i))=461484651893612 := by
  decide +kernel
private theorem sourceSize23 : (∑ i∈Finset.range 24,sourceSizeSlice (552+i))=458934126250604 := by
  decide +kernel
private theorem sourceSize24 : (∑ i∈Finset.range 24,sourceSizeSlice (576+i))=456382212138860 := by
  decide +kernel
private theorem sourceSize25 : (∑ i∈Finset.range 24,sourceSizeSlice (600+i))=453828909558380 := by
  decide +kernel
private theorem sourceSize26 : (∑ i∈Finset.range 23,sourceSizeSlice (624+i))=423145005261119 := by
  decide +kernel
private theorem sourceSize_prefix0 : (∑ i∈Finset.range 24,sourceSizeSlice i)=517244933449580 :=
  by simpa only [Nat.zero_add] using sourceSize0

private theorem sourceSize_prefix1 : (∑ i∈Finset.range 48,sourceSizeSlice i)=1031969887568344 :=
  join sourceSizeSlice 24 24 517244933449580 514724954118764 sourceSize_prefix0 sourceSize1

private theorem sourceSize_prefix2 : (∑ i∈Finset.range 72,sourceSizeSlice i)=1544173473887556 :=
  join sourceSizeSlice 48 24 1031969887568344 512203586319212 sourceSize_prefix1 sourceSize2

private theorem sourceSize_prefix3 : (∑ i∈Finset.range 96,sourceSizeSlice i)=2053854303938480 :=
  join sourceSizeSlice 72 24 1544173473887556 509680830050924 sourceSize_prefix2 sourceSize3

private theorem sourceSize_prefix4 : (∑ i∈Finset.range 120,sourceSizeSlice i)=2561010989252380 :=
  join sourceSizeSlice 96 24 2053854303938480 507156685313900 sourceSize_prefix3 sourceSize4

private theorem sourceSize_prefix5 : (∑ i∈Finset.range 144,sourceSizeSlice i)=3065642141360520 :=
  join sourceSizeSlice 120 24 2561010989252380 504631152108140 sourceSize_prefix4 sourceSize5

private theorem sourceSize_prefix6 : (∑ i∈Finset.range 168,sourceSizeSlice i)=3567746371794164 :=
  join sourceSizeSlice 144 24 3065642141360520 502104230433644 sourceSize_prefix5 sourceSize6

private theorem sourceSize_prefix7 : (∑ i∈Finset.range 192,sourceSizeSlice i)=4067322292084576 :=
  join sourceSizeSlice 168 24 3567746371794164 499575920290412 sourceSize_prefix6 sourceSize7

private theorem sourceSize_prefix8 : (∑ i∈Finset.range 216,sourceSizeSlice i)=4564368513763020 :=
  join sourceSizeSlice 192 24 4067322292084576 497046221678444 sourceSize_prefix7 sourceSize8

private theorem sourceSize_prefix9 : (∑ i∈Finset.range 240,sourceSizeSlice i)=5058883648360760 :=
  join sourceSizeSlice 216 24 4564368513763020 494515134597740 sourceSize_prefix8 sourceSize9

private theorem sourceSize_prefix10 : (∑ i∈Finset.range 264,sourceSizeSlice i)=5550866307409060 :=
  join sourceSizeSlice 240 24 5058883648360760 491982659048300 sourceSize_prefix9 sourceSize10

private theorem sourceSize_prefix11 : (∑ i∈Finset.range 288,sourceSizeSlice i)=6040315102439184 :=
  join sourceSizeSlice 264 24 5550866307409060 489448795030124 sourceSize_prefix10 sourceSize11

private theorem sourceSize_prefix12 : (∑ i∈Finset.range 312,sourceSizeSlice i)=6527228644982396 :=
  join sourceSizeSlice 288 24 6040315102439184 486913542543212 sourceSize_prefix11 sourceSize12

private theorem sourceSize_prefix13 : (∑ i∈Finset.range 336,sourceSizeSlice i)=7011605546569960 :=
  join sourceSizeSlice 312 24 6527228644982396 484376901587564 sourceSize_prefix12 sourceSize13

private theorem sourceSize_prefix14 : (∑ i∈Finset.range 360,sourceSizeSlice i)=7493444418733140 :=
  join sourceSizeSlice 336 24 7011605546569960 481838872163180 sourceSize_prefix13 sourceSize14

private theorem sourceSize_prefix15 : (∑ i∈Finset.range 384,sourceSizeSlice i)=7972743873003200 :=
  join sourceSizeSlice 360 24 7493444418733140 479299454270060 sourceSize_prefix14 sourceSize15

private theorem sourceSize_prefix16 : (∑ i∈Finset.range 408,sourceSizeSlice i)=8449502520911404 :=
  join sourceSizeSlice 384 24 7972743873003200 476758647908204 sourceSize_prefix15 sourceSize16

private theorem sourceSize_prefix17 : (∑ i∈Finset.range 432,sourceSizeSlice i)=8923718973989016 :=
  join sourceSizeSlice 408 24 8449502520911404 474216453077612 sourceSize_prefix16 sourceSize17

private theorem sourceSize_prefix18 : (∑ i∈Finset.range 456,sourceSizeSlice i)=9395391843767300 :=
  join sourceSizeSlice 432 24 8923718973989016 471672869778284 sourceSize_prefix17 sourceSize18

private theorem sourceSize_prefix19 : (∑ i∈Finset.range 480,sourceSizeSlice i)=9864519741777520 :=
  join sourceSizeSlice 456 24 9395391843767300 469127898010220 sourceSize_prefix18 sourceSize19

private theorem sourceSize_prefix20 : (∑ i∈Finset.range 504,sourceSizeSlice i)=10331101279550940 :=
  join sourceSizeSlice 480 24 9864519741777520 466581537773420 sourceSize_prefix19 sourceSize20

private theorem sourceSize_prefix21 : (∑ i∈Finset.range 528,sourceSizeSlice i)=10795135068618824 :=
  join sourceSizeSlice 504 24 10331101279550940 464033789067884 sourceSize_prefix20 sourceSize21

private theorem sourceSize_prefix22 : (∑ i∈Finset.range 552,sourceSizeSlice i)=11256619720512436 :=
  join sourceSizeSlice 528 24 10795135068618824 461484651893612 sourceSize_prefix21 sourceSize22

private theorem sourceSize_prefix23 : (∑ i∈Finset.range 576,sourceSizeSlice i)=11715553846763040 :=
  join sourceSizeSlice 552 24 11256619720512436 458934126250604 sourceSize_prefix22 sourceSize23

private theorem sourceSize_prefix24 : (∑ i∈Finset.range 600,sourceSizeSlice i)=12171936058901900 :=
  join sourceSizeSlice 576 24 11715553846763040 456382212138860 sourceSize_prefix23 sourceSize24

private theorem sourceSize_prefix25 : (∑ i∈Finset.range 624,sourceSizeSlice i)=12625764968460280 :=
  join sourceSizeSlice 600 24 12171936058901900 453828909558380 sourceSize_prefix24 sourceSize25

private theorem sourceSize_prefix26 : (∑ i∈Finset.range 647,sourceSizeSlice i)=13048909973721399 :=
  join sourceSizeSlice 624 23 12625764968460280 423145005261119 sourceSize_prefix25 sourceSize26

private theorem sourceSize_eval : (∑ i∈Finset.range 647,sourceSizeSlice i)=13048909973721399 :=
  sourceSize_prefix26

private theorem sourceSize_fast : fastShearCount 1048575 9552409053 646 8339 200878=13048909973721399 :=
  sourceSize_eval

theorem sourceSize : shearCount 1048575 9552409053 646 8339 200878=13048909973721399 :=
  (fastShearCount_eq 1048575 9552409053 646 8339 200878 (by decide)).trans sourceSize_fast

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
