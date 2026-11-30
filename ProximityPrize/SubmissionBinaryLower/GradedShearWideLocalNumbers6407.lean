import ProximityPrize.SubmissionBinaryLower.LocalMoments
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open B6402LocalMoments B6401QuotInterp B6401ContactKerD
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
set_option Elab.async false

private theorem join (f : ℕ→ℕ) (a b u v : ℕ)
    (left : (∑ i∈Finset.range a,f i)=u)
    (right : (∑ i∈Finset.range b,f (a+i))=v) :
    (∑ i∈Finset.range (a+b),f i)=u+v := by
  rw [Finset.sum_range_add,left,right]

private def primarySlice (q : ℕ) : ℕ :=
  let n := 3125-q
  basic q n + (if q+1≤646 then basic (q+1) n else 0) +
    (if q+2≤646 then high q n (646-q+1-2) else 0)
private theorem primary0 : (∑ i∈Finset.range 24,primarySlice (0+i))=648657288370 := by
  decide +kernel
private theorem primary1 : (∑ i∈Finset.range 24,primarySlice (24+i))=635108562274 := by
  decide +kernel
private theorem primary2 : (∑ i∈Finset.range 24,primarySlice (48+i))=621706778386 := by
  decide +kernel
private theorem primary3 : (∑ i∈Finset.range 24,primarySlice (72+i))=608451604930 := by
  decide +kernel
private theorem primary4 : (∑ i∈Finset.range 24,primarySlice (96+i))=595342710130 := by
  decide +kernel
private theorem primary5 : (∑ i∈Finset.range 24,primarySlice (120+i))=582379762210 := by
  decide +kernel
private theorem primary6 : (∑ i∈Finset.range 24,primarySlice (144+i))=569562429394 := by
  decide +kernel
private theorem primary7 : (∑ i∈Finset.range 24,primarySlice (168+i))=556890379906 := by
  decide +kernel
private theorem primary8 : (∑ i∈Finset.range 24,primarySlice (192+i))=544363281970 := by
  decide +kernel
private theorem primary9 : (∑ i∈Finset.range 24,primarySlice (216+i))=531980803810 := by
  decide +kernel
private theorem primary10 : (∑ i∈Finset.range 24,primarySlice (240+i))=519742613650 := by
  decide +kernel
private theorem primary11 : (∑ i∈Finset.range 24,primarySlice (264+i))=507648379714 := by
  decide +kernel
private theorem primary12 : (∑ i∈Finset.range 24,primarySlice (288+i))=495697770226 := by
  decide +kernel
private theorem primary13 : (∑ i∈Finset.range 24,primarySlice (312+i))=483890453410 := by
  decide +kernel
private theorem primary14 : (∑ i∈Finset.range 24,primarySlice (336+i))=472226097490 := by
  decide +kernel
private theorem primary15 : (∑ i∈Finset.range 24,primarySlice (360+i))=460704370690 := by
  decide +kernel
private theorem primary16 : (∑ i∈Finset.range 24,primarySlice (384+i))=449324941234 := by
  decide +kernel
private theorem primary17 : (∑ i∈Finset.range 24,primarySlice (408+i))=438087477346 := by
  decide +kernel
private theorem primary18 : (∑ i∈Finset.range 24,primarySlice (432+i))=426991647250 := by
  decide +kernel
private theorem primary19 : (∑ i∈Finset.range 24,primarySlice (456+i))=416037119170 := by
  decide +kernel
private theorem primary20 : (∑ i∈Finset.range 24,primarySlice (480+i))=405223561330 := by
  decide +kernel
private theorem primary21 : (∑ i∈Finset.range 24,primarySlice (504+i))=394550641954 := by
  decide +kernel
private theorem primary22 : (∑ i∈Finset.range 24,primarySlice (528+i))=384018029266 := by
  decide +kernel
private theorem primary23 : (∑ i∈Finset.range 24,primarySlice (552+i))=373625391490 := by
  decide +kernel
private theorem primary24 : (∑ i∈Finset.range 24,primarySlice (576+i))=363372396850 := by
  decide +kernel
private theorem primary25 : (∑ i∈Finset.range 24,primarySlice (600+i))=353258713570 := by
  decide +kernel
private theorem primary26 : (∑ i∈Finset.range 23,primarySlice (624+i))=322118561920 := by
  decide +kernel
theorem primaryMoment : localMoment 3125 646=13160961767940 := by
  have h0 : (∑ i∈Finset.range 24,primarySlice i)=648657288370 :=
    by simpa only [Nat.zero_add] using primary0
  have h1 : (∑ i∈Finset.range 48,primarySlice i)=1283765850644 :=
    join primarySlice 24 24 _ _ h0 primary1
  have h2 : (∑ i∈Finset.range 72,primarySlice i)=1905472629030 :=
    join primarySlice 48 24 _ _ h1 primary2
  have h3 : (∑ i∈Finset.range 96,primarySlice i)=2513924233960 :=
    join primarySlice 72 24 _ _ h2 primary3
  have h4 : (∑ i∈Finset.range 120,primarySlice i)=3109266944090 :=
    join primarySlice 96 24 _ _ h3 primary4
  have h5 : (∑ i∈Finset.range 144,primarySlice i)=3691646706300 :=
    join primarySlice 120 24 _ _ h4 primary5
  have h6 : (∑ i∈Finset.range 168,primarySlice i)=4261209135694 :=
    join primarySlice 144 24 _ _ h5 primary6
  have h7 : (∑ i∈Finset.range 192,primarySlice i)=4818099515600 :=
    join primarySlice 168 24 _ _ h6 primary7
  have h8 : (∑ i∈Finset.range 216,primarySlice i)=5362462797570 :=
    join primarySlice 192 24 _ _ h7 primary8
  have h9 : (∑ i∈Finset.range 240,primarySlice i)=5894443601380 :=
    join primarySlice 216 24 _ _ h8 primary9
  have h10 : (∑ i∈Finset.range 264,primarySlice i)=6414186215030 :=
    join primarySlice 240 24 _ _ h9 primary10
  have h11 : (∑ i∈Finset.range 288,primarySlice i)=6921834594744 :=
    join primarySlice 264 24 _ _ h10 primary11
  have h12 : (∑ i∈Finset.range 312,primarySlice i)=7417532364970 :=
    join primarySlice 288 24 _ _ h11 primary12
  have h13 : (∑ i∈Finset.range 336,primarySlice i)=7901422818380 :=
    join primarySlice 312 24 _ _ h12 primary13
  have h14 : (∑ i∈Finset.range 360,primarySlice i)=8373648915870 :=
    join primarySlice 336 24 _ _ h13 primary14
  have h15 : (∑ i∈Finset.range 384,primarySlice i)=8834353286560 :=
    join primarySlice 360 24 _ _ h14 primary15
  have h16 : (∑ i∈Finset.range 408,primarySlice i)=9283678227794 :=
    join primarySlice 384 24 _ _ h15 primary16
  have h17 : (∑ i∈Finset.range 432,primarySlice i)=9721765705140 :=
    join primarySlice 408 24 _ _ h16 primary17
  have h18 : (∑ i∈Finset.range 456,primarySlice i)=10148757352390 :=
    join primarySlice 432 24 _ _ h17 primary18
  have h19 : (∑ i∈Finset.range 480,primarySlice i)=10564794471560 :=
    join primarySlice 456 24 _ _ h18 primary19
  have h20 : (∑ i∈Finset.range 504,primarySlice i)=10970018032890 :=
    join primarySlice 480 24 _ _ h19 primary20
  have h21 : (∑ i∈Finset.range 528,primarySlice i)=11364568674844 :=
    join primarySlice 504 24 _ _ h20 primary21
  have h22 : (∑ i∈Finset.range 552,primarySlice i)=11748586704110 :=
    join primarySlice 528 24 _ _ h21 primary22
  have h23 : (∑ i∈Finset.range 576,primarySlice i)=12122212095600 :=
    join primarySlice 552 24 _ _ h22 primary23
  have h24 : (∑ i∈Finset.range 600,primarySlice i)=12485584492450 :=
    join primarySlice 576 24 _ _ h23 primary24
  have h25 : (∑ i∈Finset.range 624,primarySlice i)=12838843206020 :=
    join primarySlice 600 24 _ _ h24 primary25
  have h26 : (∑ i∈Finset.range 647,primarySlice i)=13160961767940 :=
    join primarySlice 624 23 _ _ h25 primary26
  exact h26

private def localCofactorSlice (q : ℕ) : ℕ :=
  let n := 3123-q
  basic q n + (if q+1≤645 then basic (q+1) n else 0) +
    (if q+2≤645 then high q n (645-q+1-2) else 0)
private theorem localCofactor0 : (∑ i∈Finset.range 24,localCofactorSlice (0+i))=647243875770 := by
  decide +kernel
private theorem localCofactor1 : (∑ i∈Finset.range 24,localCofactorSlice (24+i))=633714892650 := by
  decide +kernel
private theorem localCofactor2 : (∑ i∈Finset.range 24,localCofactorSlice (48+i))=620332741146 := by
  decide +kernel
private theorem localCofactor3 : (∑ i∈Finset.range 24,localCofactorSlice (72+i))=607097089482 := by
  decide +kernel
private theorem localCofactor4 : (∑ i∈Finset.range 24,localCofactorSlice (96+i))=594007605882 := by
  decide +kernel
private theorem localCofactor5 : (∑ i∈Finset.range 24,localCofactorSlice (120+i))=581063958570 := by
  decide +kernel
private theorem localCofactor6 : (∑ i∈Finset.range 24,localCofactorSlice (144+i))=568265815770 := by
  decide +kernel
private theorem localCofactor7 : (∑ i∈Finset.range 24,localCofactorSlice (168+i))=555612845706 := by
  decide +kernel
private theorem localCofactor8 : (∑ i∈Finset.range 24,localCofactorSlice (192+i))=543104716602 := by
  decide +kernel
private theorem localCofactor9 : (∑ i∈Finset.range 24,localCofactorSlice (216+i))=530741096682 := by
  decide +kernel
private theorem localCofactor10 : (∑ i∈Finset.range 24,localCofactorSlice (240+i))=518521654170 := by
  decide +kernel
private theorem localCofactor11 : (∑ i∈Finset.range 24,localCofactorSlice (264+i))=506446057290 := by
  decide +kernel
private theorem localCofactor12 : (∑ i∈Finset.range 24,localCofactorSlice (288+i))=494513974266 := by
  decide +kernel
private theorem localCofactor13 : (∑ i∈Finset.range 24,localCofactorSlice (312+i))=482725073322 := by
  decide +kernel
private theorem localCofactor14 : (∑ i∈Finset.range 24,localCofactorSlice (336+i))=471079022682 := by
  decide +kernel
private theorem localCofactor15 : (∑ i∈Finset.range 24,localCofactorSlice (360+i))=459575490570 := by
  decide +kernel
private theorem localCofactor16 : (∑ i∈Finset.range 24,localCofactorSlice (384+i))=448214145210 := by
  decide +kernel
private theorem localCofactor17 : (∑ i∈Finset.range 24,localCofactorSlice (408+i))=436994654826 := by
  decide +kernel
private theorem localCofactor18 : (∑ i∈Finset.range 24,localCofactorSlice (432+i))=425916687642 := by
  decide +kernel
private theorem localCofactor19 : (∑ i∈Finset.range 24,localCofactorSlice (456+i))=414979911882 := by
  decide +kernel
private theorem localCofactor20 : (∑ i∈Finset.range 24,localCofactorSlice (480+i))=404183995770 := by
  decide +kernel
private theorem localCofactor21 : (∑ i∈Finset.range 24,localCofactorSlice (504+i))=393528607530 := by
  decide +kernel
private theorem localCofactor22 : (∑ i∈Finset.range 24,localCofactorSlice (528+i))=383013415386 := by
  decide +kernel
private theorem localCofactor23 : (∑ i∈Finset.range 24,localCofactorSlice (552+i))=372638087562 := by
  decide +kernel
private theorem localCofactor24 : (∑ i∈Finset.range 24,localCofactorSlice (576+i))=362402292282 := by
  decide +kernel
private theorem localCofactor25 : (∑ i∈Finset.range 24,localCofactorSlice (600+i))=352305697770 := by
  decide +kernel
private theorem localCofactor26 : (∑ i∈Finset.range 22,localCofactorSlice (624+i))=307147444688 := by
  decide +kernel
theorem localCofactorMoment : localMoment 3123 645=13115370851108 := by
  have h0 : (∑ i∈Finset.range 24,localCofactorSlice i)=647243875770 :=
    by simpa only [Nat.zero_add] using localCofactor0
  have h1 : (∑ i∈Finset.range 48,localCofactorSlice i)=1280958768420 :=
    join localCofactorSlice 24 24 _ _ h0 localCofactor1
  have h2 : (∑ i∈Finset.range 72,localCofactorSlice i)=1901291509566 :=
    join localCofactorSlice 48 24 _ _ h1 localCofactor2
  have h3 : (∑ i∈Finset.range 96,localCofactorSlice i)=2508388599048 :=
    join localCofactorSlice 72 24 _ _ h2 localCofactor3
  have h4 : (∑ i∈Finset.range 120,localCofactorSlice i)=3102396204930 :=
    join localCofactorSlice 96 24 _ _ h3 localCofactor4
  have h5 : (∑ i∈Finset.range 144,localCofactorSlice i)=3683460163500 :=
    join localCofactorSlice 120 24 _ _ h4 localCofactor5
  have h6 : (∑ i∈Finset.range 168,localCofactorSlice i)=4251725979270 :=
    join localCofactorSlice 144 24 _ _ h5 localCofactor6
  have h7 : (∑ i∈Finset.range 192,localCofactorSlice i)=4807338824976 :=
    join localCofactorSlice 168 24 _ _ h6 localCofactor7
  have h8 : (∑ i∈Finset.range 216,localCofactorSlice i)=5350443541578 :=
    join localCofactorSlice 192 24 _ _ h7 localCofactor8
  have h9 : (∑ i∈Finset.range 240,localCofactorSlice i)=5881184638260 :=
    join localCofactorSlice 216 24 _ _ h8 localCofactor9
  have h10 : (∑ i∈Finset.range 264,localCofactorSlice i)=6399706292430 :=
    join localCofactorSlice 240 24 _ _ h9 localCofactor10
  have h11 : (∑ i∈Finset.range 288,localCofactorSlice i)=6906152349720 :=
    join localCofactorSlice 264 24 _ _ h10 localCofactor11
  have h12 : (∑ i∈Finset.range 312,localCofactorSlice i)=7400666323986 :=
    join localCofactorSlice 288 24 _ _ h11 localCofactor12
  have h13 : (∑ i∈Finset.range 336,localCofactorSlice i)=7883391397308 :=
    join localCofactorSlice 312 24 _ _ h12 localCofactor13
  have h14 : (∑ i∈Finset.range 360,localCofactorSlice i)=8354470419990 :=
    join localCofactorSlice 336 24 _ _ h13 localCofactor14
  have h15 : (∑ i∈Finset.range 384,localCofactorSlice i)=8814045910560 :=
    join localCofactorSlice 360 24 _ _ h14 localCofactor15
  have h16 : (∑ i∈Finset.range 408,localCofactorSlice i)=9262260055770 :=
    join localCofactorSlice 384 24 _ _ h15 localCofactor16
  have h17 : (∑ i∈Finset.range 432,localCofactorSlice i)=9699254710596 :=
    join localCofactorSlice 408 24 _ _ h16 localCofactor17
  have h18 : (∑ i∈Finset.range 456,localCofactorSlice i)=10125171398238 :=
    join localCofactorSlice 432 24 _ _ h17 localCofactor18
  have h19 : (∑ i∈Finset.range 480,localCofactorSlice i)=10540151310120 :=
    join localCofactorSlice 456 24 _ _ h18 localCofactor19
  have h20 : (∑ i∈Finset.range 504,localCofactorSlice i)=10944335305890 :=
    join localCofactorSlice 480 24 _ _ h19 localCofactor20
  have h21 : (∑ i∈Finset.range 528,localCofactorSlice i)=11337863913420 :=
    join localCofactorSlice 504 24 _ _ h20 localCofactor21
  have h22 : (∑ i∈Finset.range 552,localCofactorSlice i)=11720877328806 :=
    join localCofactorSlice 528 24 _ _ h21 localCofactor22
  have h23 : (∑ i∈Finset.range 576,localCofactorSlice i)=12093515416368 :=
    join localCofactorSlice 552 24 _ _ h22 localCofactor23
  have h24 : (∑ i∈Finset.range 600,localCofactorSlice i)=12455917708650 :=
    join localCofactorSlice 576 24 _ _ h23 localCofactor24
  have h25 : (∑ i∈Finset.range 624,localCofactorSlice i)=12808223406420 :=
    join localCofactorSlice 600 24 _ _ h24 localCofactor25
  have h26 : (∑ i∈Finset.range 646,localCofactorSlice i)=13115370851108 :=
    join localCofactorSlice 624 22 _ _ h25 localCofactor26
  exact h26

attribute [local irreducible] rankKerD

theorem wide_ranks : rankKerD 3125 646=5707362165 ∧ rankKerD 3123 645=5691753041 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq,←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
