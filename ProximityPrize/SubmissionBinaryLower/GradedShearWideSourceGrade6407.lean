import ProximityPrize.SubmissionBinaryLower.GradedShearWideSourceSize6407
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

private def sourceGradeSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityMoment 1048575 9552409053 646 8339 200878 k r 1 0
private theorem sourceGrade0 : (∑ i∈Finset.range 24,sourceGradeSlice (0+i))=1554323328078968500 := by
  decide +kernel
private theorem sourceGrade1 : (∑ i∈Finset.range 24,sourceGradeSlice (24+i))=1556134920142672852 := by
  decide +kernel
private theorem sourceGrade2 : (∑ i∈Finset.range 24,sourceGradeSlice (48+i))=1557813941434458868 := by
  decide +kernel
private theorem sourceGrade3 : (∑ i∈Finset.range 24,sourceGradeSlice (72+i))=1559360325307827220 := by
  decide +kernel
private theorem sourceGrade4 : (∑ i∈Finset.range 24,sourceGradeSlice (96+i))=1560774005116278580 := by
  decide +kernel
private theorem sourceGrade5 : (∑ i∈Finset.range 24,sourceGradeSlice (120+i))=1562054914213313620 := by
  decide +kernel
private theorem sourceGrade6 : (∑ i∈Finset.range 24,sourceGradeSlice (144+i))=1563202985952433012 := by
  decide +kernel
private theorem sourceGrade7 : (∑ i∈Finset.range 24,sourceGradeSlice (168+i))=1564218153687137428 := by
  decide +kernel
private theorem sourceGrade8 : (∑ i∈Finset.range 24,sourceGradeSlice (192+i))=1565100350770927540 := by
  decide +kernel
private theorem sourceGrade9 : (∑ i∈Finset.range 24,sourceGradeSlice (216+i))=1565849510557304020 := by
  decide +kernel
private theorem sourceGrade10 : (∑ i∈Finset.range 24,sourceGradeSlice (240+i))=1566465566399767540 := by
  decide +kernel
private theorem sourceGrade11 : (∑ i∈Finset.range 24,sourceGradeSlice (264+i))=1566948451651818772 := by
  decide +kernel
private theorem sourceGrade12 : (∑ i∈Finset.range 24,sourceGradeSlice (288+i))=1567298099666958388 := by
  decide +kernel
private theorem sourceGrade13 : (∑ i∈Finset.range 24,sourceGradeSlice (312+i))=1567514443798687060 := by
  decide +kernel
private theorem sourceGrade14 : (∑ i∈Finset.range 24,sourceGradeSlice (336+i))=1567597417400505460 := by
  decide +kernel
private theorem sourceGrade15 : (∑ i∈Finset.range 24,sourceGradeSlice (360+i))=1567546953825914260 := by
  decide +kernel
private theorem sourceGrade16 : (∑ i∈Finset.range 24,sourceGradeSlice (384+i))=1567362986428414132 := by
  decide +kernel
private theorem sourceGrade17 : (∑ i∈Finset.range 24,sourceGradeSlice (408+i))=1567045448561505748 := by
  decide +kernel
private theorem sourceGrade18 : (∑ i∈Finset.range 24,sourceGradeSlice (432+i))=1566594273578689780 := by
  decide +kernel
private theorem sourceGrade19 : (∑ i∈Finset.range 24,sourceGradeSlice (456+i))=1566009394833466900 := by
  decide +kernel
private theorem sourceGrade20 : (∑ i∈Finset.range 24,sourceGradeSlice (480+i))=1565290745679337780 := by
  decide +kernel
private theorem sourceGrade21 : (∑ i∈Finset.range 24,sourceGradeSlice (504+i))=1564438259469803092 := by
  decide +kernel
private theorem sourceGrade22 : (∑ i∈Finset.range 24,sourceGradeSlice (528+i))=1563451869558363508 := by
  decide +kernel
private theorem sourceGrade23 : (∑ i∈Finset.range 24,sourceGradeSlice (552+i))=1562331509298519700 := by
  decide +kernel
private theorem sourceGrade24 : (∑ i∈Finset.range 24,sourceGradeSlice (576+i))=1561077112043772340 := by
  decide +kernel
private theorem sourceGrade25 : (∑ i∈Finset.range 24,sourceGradeSlice (600+i))=1559688611147622100 := by
  decide +kernel
private theorem sourceGrade26 : (∑ i∈Finset.range 23,sourceGradeSlice (624+i))=1460828075416680646 := by
  decide +kernel
private theorem sourceGrade_prefix0 : (∑ i∈Finset.range 24,sourceGradeSlice i)=1554323328078968500 :=
  by simpa only [Nat.zero_add] using sourceGrade0

private theorem sourceGrade_prefix1 : (∑ i∈Finset.range 48,sourceGradeSlice i)=3110458248221641352 :=
  join sourceGradeSlice 24 24 1554323328078968500 1556134920142672852 sourceGrade_prefix0 sourceGrade1

private theorem sourceGrade_prefix2 : (∑ i∈Finset.range 72,sourceGradeSlice i)=4668272189656100220 :=
  join sourceGradeSlice 48 24 3110458248221641352 1557813941434458868 sourceGrade_prefix1 sourceGrade2

private theorem sourceGrade_prefix3 : (∑ i∈Finset.range 96,sourceGradeSlice i)=6227632514963927440 :=
  join sourceGradeSlice 72 24 4668272189656100220 1559360325307827220 sourceGrade_prefix2 sourceGrade3

private theorem sourceGrade_prefix4 : (∑ i∈Finset.range 120,sourceGradeSlice i)=7788406520080206020 :=
  join sourceGradeSlice 96 24 6227632514963927440 1560774005116278580 sourceGrade_prefix3 sourceGrade4

private theorem sourceGrade_prefix5 : (∑ i∈Finset.range 144,sourceGradeSlice i)=9350461434293519640 :=
  join sourceGradeSlice 120 24 7788406520080206020 1562054914213313620 sourceGrade_prefix4 sourceGrade5

private theorem sourceGrade_prefix6 : (∑ i∈Finset.range 168,sourceGradeSlice i)=10913664420245952652 :=
  join sourceGradeSlice 144 24 9350461434293519640 1563202985952433012 sourceGrade_prefix5 sourceGrade6

private theorem sourceGrade_prefix7 : (∑ i∈Finset.range 192,sourceGradeSlice i)=12477882573933090080 :=
  join sourceGradeSlice 168 24 10913664420245952652 1564218153687137428 sourceGrade_prefix6 sourceGrade7

private theorem sourceGrade_prefix8 : (∑ i∈Finset.range 216,sourceGradeSlice i)=14042982924704017620 :=
  join sourceGradeSlice 192 24 12477882573933090080 1565100350770927540 sourceGrade_prefix7 sourceGrade8

private theorem sourceGrade_prefix9 : (∑ i∈Finset.range 240,sourceGradeSlice i)=15608832435261321640 :=
  join sourceGradeSlice 216 24 14042982924704017620 1565849510557304020 sourceGrade_prefix8 sourceGrade9

private theorem sourceGrade_prefix10 : (∑ i∈Finset.range 264,sourceGradeSlice i)=17175298001661089180 :=
  join sourceGradeSlice 240 24 15608832435261321640 1566465566399767540 sourceGrade_prefix9 sourceGrade10

private theorem sourceGrade_prefix11 : (∑ i∈Finset.range 288,sourceGradeSlice i)=18742246453312907952 :=
  join sourceGradeSlice 264 24 17175298001661089180 1566948451651818772 sourceGrade_prefix10 sourceGrade11

private theorem sourceGrade_prefix12 : (∑ i∈Finset.range 312,sourceGradeSlice i)=20309544552979866340 :=
  join sourceGradeSlice 288 24 18742246453312907952 1567298099666958388 sourceGrade_prefix11 sourceGrade12

private theorem sourceGrade_prefix13 : (∑ i∈Finset.range 336,sourceGradeSlice i)=21877058996778553400 :=
  join sourceGradeSlice 312 24 20309544552979866340 1567514443798687060 sourceGrade_prefix12 sourceGrade13

private theorem sourceGrade_prefix14 : (∑ i∈Finset.range 360,sourceGradeSlice i)=23444656414179058860 :=
  join sourceGradeSlice 336 24 21877058996778553400 1567597417400505460 sourceGrade_prefix13 sourceGrade14

private theorem sourceGrade_prefix15 : (∑ i∈Finset.range 384,sourceGradeSlice i)=25012203368004973120 :=
  join sourceGradeSlice 360 24 23444656414179058860 1567546953825914260 sourceGrade_prefix14 sourceGrade15

private theorem sourceGrade_prefix16 : (∑ i∈Finset.range 408,sourceGradeSlice i)=26579566354433387252 :=
  join sourceGradeSlice 384 24 25012203368004973120 1567362986428414132 sourceGrade_prefix15 sourceGrade16

private theorem sourceGrade_prefix17 : (∑ i∈Finset.range 432,sourceGradeSlice i)=28146611802994893000 :=
  join sourceGradeSlice 408 24 26579566354433387252 1567045448561505748 sourceGrade_prefix16 sourceGrade17

private theorem sourceGrade_prefix18 : (∑ i∈Finset.range 456,sourceGradeSlice i)=29713206076573582780 :=
  join sourceGradeSlice 432 24 28146611802994893000 1566594273578689780 sourceGrade_prefix17 sourceGrade18

private theorem sourceGrade_prefix19 : (∑ i∈Finset.range 480,sourceGradeSlice i)=31279215471407049680 :=
  join sourceGradeSlice 456 24 29713206076573582780 1566009394833466900 sourceGrade_prefix18 sourceGrade19

private theorem sourceGrade_prefix20 : (∑ i∈Finset.range 504,sourceGradeSlice i)=32844506217086387460 :=
  join sourceGradeSlice 480 24 31279215471407049680 1565290745679337780 sourceGrade_prefix19 sourceGrade20

private theorem sourceGrade_prefix21 : (∑ i∈Finset.range 528,sourceGradeSlice i)=34408944476556190552 :=
  join sourceGradeSlice 504 24 32844506217086387460 1564438259469803092 sourceGrade_prefix20 sourceGrade21

private theorem sourceGrade_prefix22 : (∑ i∈Finset.range 552,sourceGradeSlice i)=35972396346114554060 :=
  join sourceGradeSlice 528 24 34408944476556190552 1563451869558363508 sourceGrade_prefix21 sourceGrade22

private theorem sourceGrade_prefix23 : (∑ i∈Finset.range 576,sourceGradeSlice i)=37534727855413073760 :=
  join sourceGradeSlice 552 24 35972396346114554060 1562331509298519700 sourceGrade_prefix22 sourceGrade23

private theorem sourceGrade_prefix24 : (∑ i∈Finset.range 600,sourceGradeSlice i)=39095804967456846100 :=
  join sourceGradeSlice 576 24 37534727855413073760 1561077112043772340 sourceGrade_prefix23 sourceGrade24

private theorem sourceGrade_prefix25 : (∑ i∈Finset.range 624,sourceGradeSlice i)=40655493578604468200 :=
  join sourceGradeSlice 600 24 39095804967456846100 1559688611147622100 sourceGrade_prefix24 sourceGrade25

private theorem sourceGrade_prefix26 : (∑ i∈Finset.range 647,sourceGradeSlice i)=42116321654021148846 :=
  join sourceGradeSlice 624 23 40655493578604468200 1460828075416680646 sourceGrade_prefix25 sourceGrade26

private theorem sourceGrade_eval : (∑ i∈Finset.range 647,sourceGradeSlice i)=42116321654021148846 :=
  sourceGrade_prefix26

private theorem sourceGrade_fast : fastGradedMoment 1048575 9552409053 646 8339 200878 1 0=42116321654021148846 :=
  sourceGrade_eval

theorem sourceGrade : gradedMoment 1048575 9552409053 646 8339 200878 1 0=42116321654021148846 :=
  (fastGradedMoment_eq 1048575 9552409053 646 8339 200878 1 0 (by decide)).trans sourceGrade_fast

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
