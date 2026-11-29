import ProximityPrize.SubmissionBinaryLower.GradedShearWideCofactorSize6407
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

private def cofactorGradeSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityMoment 1048575 9546899053 645 8335 200878 k r 1 0
private theorem cofactorGrade0 : (∑ i∈Finset.range 24,cofactorGradeSlice (0+i))=1551700223091955956 := by
  decide +kernel
private theorem cofactorGrade1 : (∑ i∈Finset.range 24,cofactorGradeSlice (24+i))=1553507787573330324 := by
  decide +kernel
private theorem cofactorGrade2 : (∑ i∈Finset.range 24,cofactorGradeSlice (48+i))=1555182844818609204 := by
  decide +kernel
private theorem cofactorGrade3 : (∑ i∈Finset.range 24,cofactorGradeSlice (72+i))=1556725328181293268 := by
  decide +kernel
private theorem cofactorGrade4 : (∑ i∈Finset.range 24,cofactorGradeSlice (96+i))=1558135171014883188 := by
  decide +kernel
private theorem cofactorGrade5 : (∑ i∈Finset.range 24,cofactorGradeSlice (120+i))=1559412306672879636 := by
  decide +kernel
private theorem cofactorGrade6 : (∑ i∈Finset.range 24,cofactorGradeSlice (144+i))=1560556668508783284 := by
  decide +kernel
private theorem cofactorGrade7 : (∑ i∈Finset.range 24,cofactorGradeSlice (168+i))=1561568189876094804 := by
  decide +kernel
private theorem cofactorGrade8 : (∑ i∈Finset.range 24,cofactorGradeSlice (192+i))=1562446804128314868 := by
  decide +kernel
private theorem cofactorGrade9 : (∑ i∈Finset.range 24,cofactorGradeSlice (216+i))=1563192444618944148 := by
  decide +kernel
private theorem cofactorGrade10 : (∑ i∈Finset.range 24,cofactorGradeSlice (240+i))=1563805044701483316 := by
  decide +kernel
private theorem cofactorGrade11 : (∑ i∈Finset.range 24,cofactorGradeSlice (264+i))=1564284537729433044 := by
  decide +kernel
private theorem cofactorGrade12 : (∑ i∈Finset.range 24,cofactorGradeSlice (288+i))=1564630857056294004 := by
  decide +kernel
private theorem cofactorGrade13 : (∑ i∈Finset.range 24,cofactorGradeSlice (312+i))=1564843936035566868 := by
  decide +kernel
private theorem cofactorGrade14 : (∑ i∈Finset.range 24,cofactorGradeSlice (336+i))=1564923708020752308 := by
  decide +kernel
private theorem cofactorGrade15 : (∑ i∈Finset.range 24,cofactorGradeSlice (360+i))=1564870106365350996 := by
  decide +kernel
private theorem cofactorGrade16 : (∑ i∈Finset.range 24,cofactorGradeSlice (384+i))=1564683064422863604 := by
  decide +kernel
private theorem cofactorGrade17 : (∑ i∈Finset.range 24,cofactorGradeSlice (408+i))=1564362515546790804 := by
  decide +kernel
private theorem cofactorGrade18 : (∑ i∈Finset.range 24,cofactorGradeSlice (432+i))=1563908393090633268 := by
  decide +kernel
private theorem cofactorGrade19 : (∑ i∈Finset.range 24,cofactorGradeSlice (456+i))=1563320630407891668 := by
  decide +kernel
private theorem cofactorGrade20 : (∑ i∈Finset.range 24,cofactorGradeSlice (480+i))=1562599160852066676 := by
  decide +kernel
private theorem cofactorGrade21 : (∑ i∈Finset.range 24,cofactorGradeSlice (504+i))=1561743917776658964 := by
  decide +kernel
private theorem cofactorGrade22 : (∑ i∈Finset.range 24,cofactorGradeSlice (528+i))=1560754834535169204 := by
  decide +kernel
private theorem cofactorGrade23 : (∑ i∈Finset.range 24,cofactorGradeSlice (552+i))=1559631844481098068 := by
  decide +kernel
private theorem cofactorGrade24 : (∑ i∈Finset.range 24,cofactorGradeSlice (576+i))=1558374880967946228 := by
  decide +kernel
private theorem cofactorGrade25 : (∑ i∈Finset.range 24,cofactorGradeSlice (600+i))=1556983877349214356 := by
  decide +kernel
private theorem cofactorGrade26 : (∑ i∈Finset.range 22,cofactorGradeSlice (624+i))=1393507283415072316 := by
  decide +kernel
private theorem cofactorGrade_prefix0 : (∑ i∈Finset.range 24,cofactorGradeSlice i)=1551700223091955956 :=
  by simpa only [Nat.zero_add] using cofactorGrade0

private theorem cofactorGrade_prefix1 : (∑ i∈Finset.range 48,cofactorGradeSlice i)=3105208010665286280 :=
  join cofactorGradeSlice 24 24 1551700223091955956 1553507787573330324 cofactorGrade_prefix0 cofactorGrade1

private theorem cofactorGrade_prefix2 : (∑ i∈Finset.range 72,cofactorGradeSlice i)=4660390855483895484 :=
  join cofactorGradeSlice 48 24 3105208010665286280 1555182844818609204 cofactorGrade_prefix1 cofactorGrade2

private theorem cofactorGrade_prefix3 : (∑ i∈Finset.range 96,cofactorGradeSlice i)=6217116183665188752 :=
  join cofactorGradeSlice 72 24 4660390855483895484 1556725328181293268 cofactorGrade_prefix2 cofactorGrade3

private theorem cofactorGrade_prefix4 : (∑ i∈Finset.range 120,cofactorGradeSlice i)=7775251354680071940 :=
  join cofactorGradeSlice 96 24 6217116183665188752 1558135171014883188 cofactorGrade_prefix3 cofactorGrade4

private theorem cofactorGrade_prefix5 : (∑ i∈Finset.range 144,cofactorGradeSlice i)=9334663661352951576 :=
  join cofactorGradeSlice 120 24 7775251354680071940 1559412306672879636 cofactorGrade_prefix4 cofactorGrade5

private theorem cofactorGrade_prefix6 : (∑ i∈Finset.range 168,cofactorGradeSlice i)=10895220329861734860 :=
  join cofactorGradeSlice 144 24 9334663661352951576 1560556668508783284 cofactorGrade_prefix5 cofactorGrade6

private theorem cofactorGrade_prefix7 : (∑ i∈Finset.range 192,cofactorGradeSlice i)=12456788519737829664 :=
  join cofactorGradeSlice 168 24 10895220329861734860 1561568189876094804 cofactorGrade_prefix6 cofactorGrade7

private theorem cofactorGrade_prefix8 : (∑ i∈Finset.range 216,cofactorGradeSlice i)=14019235323866144532 :=
  join cofactorGradeSlice 192 24 12456788519737829664 1562446804128314868 cofactorGrade_prefix7 cofactorGrade8

private theorem cofactorGrade_prefix9 : (∑ i∈Finset.range 240,cofactorGradeSlice i)=15582427768485088680 :=
  join cofactorGradeSlice 216 24 14019235323866144532 1563192444618944148 cofactorGrade_prefix8 cofactorGrade9

private theorem cofactorGrade_prefix10 : (∑ i∈Finset.range 264,cofactorGradeSlice i)=17146232813186571996 :=
  join cofactorGradeSlice 240 24 15582427768485088680 1563805044701483316 cofactorGrade_prefix9 cofactorGrade10

private theorem cofactorGrade_prefix11 : (∑ i∈Finset.range 288,cofactorGradeSlice i)=18710517350916005040 :=
  join cofactorGradeSlice 264 24 17146232813186571996 1564284537729433044 cofactorGrade_prefix10 cofactorGrade11

private theorem cofactorGrade_prefix12 : (∑ i∈Finset.range 312,cofactorGradeSlice i)=20275148207972299044 :=
  join cofactorGradeSlice 288 24 18710517350916005040 1564630857056294004 cofactorGrade_prefix11 cofactorGrade12

private theorem cofactorGrade_prefix13 : (∑ i∈Finset.range 336,cofactorGradeSlice i)=21839992144007865912 :=
  join cofactorGradeSlice 312 24 20275148207972299044 1564843936035566868 cofactorGrade_prefix12 cofactorGrade13

private theorem cofactorGrade_prefix14 : (∑ i∈Finset.range 360,cofactorGradeSlice i)=23404915852028618220 :=
  join cofactorGradeSlice 336 24 21839992144007865912 1564923708020752308 cofactorGrade_prefix13 cofactorGrade14

private theorem cofactorGrade_prefix15 : (∑ i∈Finset.range 384,cofactorGradeSlice i)=24969785958393969216 :=
  join cofactorGradeSlice 360 24 23404915852028618220 1564870106365350996 cofactorGrade_prefix14 cofactorGrade15

private theorem cofactorGrade_prefix16 : (∑ i∈Finset.range 408,cofactorGradeSlice i)=26534469022816832820 :=
  join cofactorGradeSlice 384 24 24969785958393969216 1564683064422863604 cofactorGrade_prefix15 cofactorGrade16

private theorem cofactorGrade_prefix17 : (∑ i∈Finset.range 432,cofactorGradeSlice i)=28098831538363623624 :=
  join cofactorGradeSlice 408 24 26534469022816832820 1564362515546790804 cofactorGrade_prefix16 cofactorGrade17

private theorem cofactorGrade_prefix18 : (∑ i∈Finset.range 456,cofactorGradeSlice i)=29662739931454256892 :=
  join cofactorGradeSlice 432 24 28098831538363623624 1563908393090633268 cofactorGrade_prefix17 cofactorGrade18

private theorem cofactorGrade_prefix19 : (∑ i∈Finset.range 480,cofactorGradeSlice i)=31226060561862148560 :=
  join cofactorGradeSlice 456 24 29662739931454256892 1563320630407891668 cofactorGrade_prefix18 cofactorGrade19

private theorem cofactorGrade_prefix20 : (∑ i∈Finset.range 504,cofactorGradeSlice i)=32788659722714215236 :=
  join cofactorGradeSlice 480 24 31226060561862148560 1562599160852066676 cofactorGrade_prefix19 cofactorGrade20

private theorem cofactorGrade_prefix21 : (∑ i∈Finset.range 528,cofactorGradeSlice i)=34350403640490874200 :=
  join cofactorGradeSlice 504 24 32788659722714215236 1561743917776658964 cofactorGrade_prefix20 cofactorGrade21

private theorem cofactorGrade_prefix22 : (∑ i∈Finset.range 552,cofactorGradeSlice i)=35911158475026043404 :=
  join cofactorGradeSlice 528 24 34350403640490874200 1560754834535169204 cofactorGrade_prefix21 cofactorGrade22

private theorem cofactorGrade_prefix23 : (∑ i∈Finset.range 576,cofactorGradeSlice i)=37470790319507141472 :=
  join cofactorGradeSlice 552 24 35911158475026043404 1559631844481098068 cofactorGrade_prefix22 cofactorGrade23

private theorem cofactorGrade_prefix24 : (∑ i∈Finset.range 600,cofactorGradeSlice i)=39029165200475087700 :=
  join cofactorGradeSlice 576 24 37470790319507141472 1558374880967946228 cofactorGrade_prefix23 cofactorGrade24

private theorem cofactorGrade_prefix25 : (∑ i∈Finset.range 624,cofactorGradeSlice i)=40586149077824302056 :=
  join cofactorGradeSlice 600 24 39029165200475087700 1556983877349214356 cofactorGrade_prefix24 cofactorGrade25

private theorem cofactorGrade_prefix26 : (∑ i∈Finset.range 646,cofactorGradeSlice i)=41979656361239374372 :=
  join cofactorGradeSlice 624 22 40586149077824302056 1393507283415072316 cofactorGrade_prefix25 cofactorGrade26

private theorem cofactorGrade_eval : (∑ i∈Finset.range 646,cofactorGradeSlice i)=41979656361239374372 :=
  cofactorGrade_prefix26

private theorem cofactorGrade_fast : fastGradedMoment 1048575 9546899053 645 8335 200878 1 0=41979656361239374372 :=
  cofactorGrade_eval

theorem cofactorGrade : gradedMoment 1048575 9546899053 645 8335 200878 1 0=41979656361239374372 :=
  (fastGradedMoment_eq 1048575 9546899053 645 8335 200878 1 0 (by decide)).trans cofactorGrade_fast

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
