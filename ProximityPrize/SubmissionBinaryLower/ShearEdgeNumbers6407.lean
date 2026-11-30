import ProximityPrize.SubmissionBinaryLower.ZeroP0P64Numbers06407
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ShearEdge

open B6407GradedShear B6407HomogeneousShear B6401ContactKerD B6402LocalMoments
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
set_option Elab.async false

private theorem join (f : ℕ→ℕ) (a b u v : ℕ)
    (left : (∑ i∈Finset.range a,f i)=u)
    (right : (∑ i∈Finset.range b,f (a+i))=v) :
    (∑ i∈Finset.range (a+b),f i)=u+v := by
  rw [Finset.sum_range_add,left,right]

attribute [local irreducible] shearCount gradedMoment rankKerD

private theorem receipts (N w W WF s q T H m b J t h wc sc mc jc : ℕ)
    (wsub : W-WF=wc) (ssub : s-1=sc) (msub : m-2=mc) (jsub : J-4=jc)
    {sv cv sg cg sp cp rp ra pm am : ℕ}
    (hs : shearCount w W s J t=sv)
    (hg : gradedMoment w W s J t 1 0=sg)
    (hp : gradedMoment w W s J t 0 1=sp)
    (cs : shearCount w wc sc jc t=cv)
    (cg' : gradedMoment w wc sc jc t 1 0=cg)
    (cp' : gradedMoment w wc sc jc t 0 1=cp)
    (pM : localMoment m s=pm) (pR : rankKerD m s=rp)
    (aM : localMoment mc sc=am) (aR : rankKerD mc sc=ra)
    (budget :
      N*(rp*(T+1)+B6407TotalDegree.feeRows m s b J*(T+s*H+1))+
        cv*(T-H+1)+q*sg+h*sp+N*(q*am) <
      sv*(T+1)+N*(ra*(T-H+1))+q*cg+h*cp+N*(q*pm)) :
    EndpointFee N w W WF s q T H m b J t h := by
  unfold EndpointFee
  rw [wsub,ssub,msub,jsub,hs,hg,hp,cs,cg',cp',pM,pR,aM,aR]
  exact budget

private def edgeSourceSizeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityShear 1048575 8924972267 612 7794 201005 k r
private theorem edgeSourceSize0 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (0+k))=451481512968700 := by
  decide +kernel
private theorem edgeSourceSizePrefix0 : (∑ k∈Finset.range 24,edgeSourceSizeSlice k)=451481512968700 :=
  by simpa only [Nat.zero_add] using edgeSourceSize0
private theorem edgeSourceSize1 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (24+k))=449126116935100 := by
  decide +kernel
private theorem edgeSourceSizePrefix1 : (∑ k∈Finset.range 48,edgeSourceSizeSlice k)=900607629903800 :=
  join edgeSourceSizeSlice 24 24 451481512968700 449126116935100 edgeSourceSizePrefix0 edgeSourceSize1
private theorem edgeSourceSize2 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (48+k))=446769331554940 := by
  decide +kernel
private theorem edgeSourceSizePrefix2 : (∑ k∈Finset.range 72,edgeSourceSizeSlice k)=1347376961458740 :=
  join edgeSourceSizeSlice 48 24 900607629903800 446769331554940 edgeSourceSizePrefix1 edgeSourceSize2
private theorem edgeSourceSize3 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (72+k))=444411156828220 := by
  decide +kernel
private theorem edgeSourceSizePrefix3 : (∑ k∈Finset.range 96,edgeSourceSizeSlice k)=1791788118286960 :=
  join edgeSourceSizeSlice 72 24 1347376961458740 444411156828220 edgeSourceSizePrefix2 edgeSourceSize3
private theorem edgeSourceSize4 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (96+k))=442051592754940 := by
  decide +kernel
private theorem edgeSourceSizePrefix4 : (∑ k∈Finset.range 120,edgeSourceSizeSlice k)=2233839711041900 :=
  join edgeSourceSizeSlice 96 24 1791788118286960 442051592754940 edgeSourceSizePrefix3 edgeSourceSize4
private theorem edgeSourceSize5 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (120+k))=439690639335100 := by
  decide +kernel
private theorem edgeSourceSizePrefix5 : (∑ k∈Finset.range 144,edgeSourceSizeSlice k)=2673530350377000 :=
  join edgeSourceSizeSlice 120 24 2233839711041900 439690639335100 edgeSourceSizePrefix4 edgeSourceSize5
private theorem edgeSourceSize6 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (144+k))=437328296568700 := by
  decide +kernel
private theorem edgeSourceSizePrefix6 : (∑ k∈Finset.range 168,edgeSourceSizeSlice k)=3110858646945700 :=
  join edgeSourceSizeSlice 144 24 2673530350377000 437328296568700 edgeSourceSizePrefix5 edgeSourceSize6
private theorem edgeSourceSize7 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (168+k))=434964564455740 := by
  decide +kernel
private theorem edgeSourceSizePrefix7 : (∑ k∈Finset.range 192,edgeSourceSizeSlice k)=3545823211401440 :=
  join edgeSourceSizeSlice 168 24 3110858646945700 434964564455740 edgeSourceSizePrefix6 edgeSourceSize7
private theorem edgeSourceSize8 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (192+k))=432599442996220 := by
  decide +kernel
private theorem edgeSourceSizePrefix8 : (∑ k∈Finset.range 216,edgeSourceSizeSlice k)=3978422654397660 :=
  join edgeSourceSizeSlice 192 24 3545823211401440 432599442996220 edgeSourceSizePrefix7 edgeSourceSize8
private theorem edgeSourceSize9 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (216+k))=430232932190140 := by
  decide +kernel
private theorem edgeSourceSizePrefix9 : (∑ k∈Finset.range 240,edgeSourceSizeSlice k)=4408655586587800 :=
  join edgeSourceSizeSlice 216 24 3978422654397660 430232932190140 edgeSourceSizePrefix8 edgeSourceSize9
private theorem edgeSourceSize10 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (240+k))=427865032037500 := by
  decide +kernel
private theorem edgeSourceSizePrefix10 : (∑ k∈Finset.range 264,edgeSourceSizeSlice k)=4836520618625300 :=
  join edgeSourceSizeSlice 240 24 4408655586587800 427865032037500 edgeSourceSizePrefix9 edgeSourceSize10
private theorem edgeSourceSize11 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (264+k))=425495742538300 := by
  decide +kernel
private theorem edgeSourceSizePrefix11 : (∑ k∈Finset.range 288,edgeSourceSizeSlice k)=5262016361163600 :=
  join edgeSourceSizeSlice 264 24 4836520618625300 425495742538300 edgeSourceSizePrefix10 edgeSourceSize11
private theorem edgeSourceSize12 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (288+k))=423125063692540 := by
  decide +kernel
private theorem edgeSourceSizePrefix12 : (∑ k∈Finset.range 312,edgeSourceSizeSlice k)=5685141424856140 :=
  join edgeSourceSizeSlice 288 24 5262016361163600 423125063692540 edgeSourceSizePrefix11 edgeSourceSize12
private theorem edgeSourceSize13 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (312+k))=420752995500220 := by
  decide +kernel
private theorem edgeSourceSizePrefix13 : (∑ k∈Finset.range 336,edgeSourceSizeSlice k)=6105894420356360 :=
  join edgeSourceSizeSlice 312 24 5685141424856140 420752995500220 edgeSourceSizePrefix12 edgeSourceSize13
private theorem edgeSourceSize14 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (336+k))=418379537961340 := by
  decide +kernel
private theorem edgeSourceSizePrefix14 : (∑ k∈Finset.range 360,edgeSourceSizeSlice k)=6524273958317700 :=
  join edgeSourceSizeSlice 336 24 6105894420356360 418379537961340 edgeSourceSizePrefix13 edgeSourceSize14
private theorem edgeSourceSize15 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (360+k))=416004691075900 := by
  decide +kernel
private theorem edgeSourceSizePrefix15 : (∑ k∈Finset.range 384,edgeSourceSizeSlice k)=6940278649393600 :=
  join edgeSourceSizeSlice 360 24 6524273958317700 416004691075900 edgeSourceSizePrefix14 edgeSourceSize15
private theorem edgeSourceSize16 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (384+k))=413628454843900 := by
  decide +kernel
private theorem edgeSourceSizePrefix16 : (∑ k∈Finset.range 408,edgeSourceSizeSlice k)=7353907104237500 :=
  join edgeSourceSizeSlice 384 24 6940278649393600 413628454843900 edgeSourceSizePrefix15 edgeSourceSize16
private theorem edgeSourceSize17 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (408+k))=411250829265340 := by
  decide +kernel
private theorem edgeSourceSizePrefix17 : (∑ k∈Finset.range 432,edgeSourceSizeSlice k)=7765157933502840 :=
  join edgeSourceSizeSlice 408 24 7353907104237500 411250829265340 edgeSourceSizePrefix16 edgeSourceSize17
private theorem edgeSourceSize18 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (432+k))=408871814340220 := by
  decide +kernel
private theorem edgeSourceSizePrefix18 : (∑ k∈Finset.range 456,edgeSourceSizeSlice k)=8174029747843060 :=
  join edgeSourceSizeSlice 432 24 7765157933502840 408871814340220 edgeSourceSizePrefix17 edgeSourceSize18
private theorem edgeSourceSize19 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (456+k))=406491410068540 := by
  decide +kernel
private theorem edgeSourceSizePrefix19 : (∑ k∈Finset.range 480,edgeSourceSizeSlice k)=8580521157911600 :=
  join edgeSourceSizeSlice 456 24 8174029747843060 406491410068540 edgeSourceSizePrefix18 edgeSourceSize19
private theorem edgeSourceSize20 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (480+k))=404109616450300 := by
  decide +kernel
private theorem edgeSourceSizePrefix20 : (∑ k∈Finset.range 504,edgeSourceSizeSlice k)=8984630774361900 :=
  join edgeSourceSizeSlice 480 24 8580521157911600 404109616450300 edgeSourceSizePrefix19 edgeSourceSize20
private theorem edgeSourceSize21 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (504+k))=401726433485500 := by
  decide +kernel
private theorem edgeSourceSizePrefix21 : (∑ k∈Finset.range 528,edgeSourceSizeSlice k)=9386357207847400 :=
  join edgeSourceSizeSlice 504 24 8984630774361900 401726433485500 edgeSourceSizePrefix20 edgeSourceSize21
private theorem edgeSourceSize22 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (528+k))=399341861174140 := by
  decide +kernel
private theorem edgeSourceSizePrefix22 : (∑ k∈Finset.range 552,edgeSourceSizeSlice k)=9785699069021540 :=
  join edgeSourceSizeSlice 528 24 9386357207847400 399341861174140 edgeSourceSizePrefix21 edgeSourceSize22
private theorem edgeSourceSize23 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (552+k))=396955899516220 := by
  decide +kernel
private theorem edgeSourceSizePrefix23 : (∑ k∈Finset.range 576,edgeSourceSizeSlice k)=10182654968537760 :=
  join edgeSourceSizeSlice 552 24 9785699069021540 396955899516220 edgeSourceSizePrefix22 edgeSourceSize23
private theorem edgeSourceSize24 : (∑ k∈Finset.range 24,edgeSourceSizeSlice (576+k))=394568548511740 := by
  decide +kernel
private theorem edgeSourceSizePrefix24 : (∑ k∈Finset.range 600,edgeSourceSizeSlice k)=10577223517049500 :=
  join edgeSourceSizeSlice 576 24 10182654968537760 394568548511740 edgeSourceSizePrefix23 edgeSourceSize24
private theorem edgeSourceSize25 : (∑ k∈Finset.range 13,edgeSourceSizeSlice (600+k))=204559112633950 := by
  decide +kernel
private theorem edgeSourceSizePrefix25 : (∑ k∈Finset.range 613,edgeSourceSizeSlice k)=10781782629683450 :=
  join edgeSourceSizeSlice 600 13 10577223517049500 204559112633950 edgeSourceSizePrefix24 edgeSourceSize25
private theorem edgeSourceSizeFast : fastShearCount 1048575 8924972267 612 7794 201005=10781782629683450 := edgeSourceSizePrefix25
private theorem edgeSourceSize : shearCount 1048575 8924972267 612 7794 201005=10781782629683450 :=
  (fastShearCount_eq 1048575 8924972267 612 7794 201005 (by decide)).trans edgeSourceSizeFast

private def edgeSourceGradeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 8924972267 612 7794 201005 k r 1 0
private theorem edgeSourceGrade0 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (0+k))=1267962853702250960 := by
  decide +kernel
private theorem edgeSourceGradePrefix0 : (∑ k∈Finset.range 24,edgeSourceGradeSlice k)=1267962853702250960 :=
  by simpa only [Nat.zero_add] using edgeSourceGrade0
private theorem edgeSourceGrade1 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (24+k))=1269530416805308880 := by
  decide +kernel
private theorem edgeSourceGradePrefix1 : (∑ k∈Finset.range 48,edgeSourceGradeSlice k)=2537493270507559840 :=
  join edgeSourceGradeSlice 24 24 1267962853702250960 1269530416805308880 edgeSourceGradePrefix0 edgeSourceGrade1
private theorem edgeSourceGrade2 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (48+k))=1270974058987347920 := by
  decide +kernel
private theorem edgeSourceGradePrefix2 : (∑ k∈Finset.range 72,edgeSourceGradeSlice k)=3808467329494907760 :=
  join edgeSourceGradeSlice 48 24 2537493270507559840 1270974058987347920 edgeSourceGradePrefix1 edgeSourceGrade2
private theorem edgeSourceGrade3 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (72+k))=1272293713559733200 := by
  decide +kernel
private theorem edgeSourceGradePrefix3 : (∑ k∈Finset.range 96,edgeSourceGradeSlice k)=5080761043054640960 :=
  join edgeSourceGradeSlice 72 24 3808467329494907760 1272293713559733200 edgeSourceGradePrefix2 edgeSourceGrade3
private theorem edgeSourceGrade4 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (96+k))=1273489313833829840 := by
  decide +kernel
private theorem edgeSourceGradePrefix4 : (∑ k∈Finset.range 120,edgeSourceGradeSlice k)=6354250356888470800 :=
  join edgeSourceGradeSlice 96 24 5080761043054640960 1273489313833829840 edgeSourceGradePrefix3 edgeSourceGrade4
private theorem edgeSourceGrade5 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (120+k))=1274560793121002960 := by
  decide +kernel
private theorem edgeSourceGradePrefix5 : (∑ k∈Finset.range 144,edgeSourceGradeSlice k)=7628811150009473760 :=
  join edgeSourceGradeSlice 120 24 6354250356888470800 1274560793121002960 edgeSourceGradePrefix4 edgeSourceGrade5
private theorem edgeSourceGrade6 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (144+k))=1275508084732617680 := by
  decide +kernel
private theorem edgeSourceGradePrefix6 : (∑ k∈Finset.range 168,edgeSourceGradeSlice k)=8904319234742091440 :=
  join edgeSourceGradeSlice 144 24 7628811150009473760 1275508084732617680 edgeSourceGradePrefix5 edgeSourceGrade6
private theorem edgeSourceGrade7 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (168+k))=1276331121980039120 := by
  decide +kernel
private theorem edgeSourceGradePrefix7 : (∑ k∈Finset.range 192,edgeSourceGradeSlice k)=10180650356722130560 :=
  join edgeSourceGradeSlice 168 24 8904319234742091440 1276331121980039120 edgeSourceGradePrefix6 edgeSourceGrade7
private theorem edgeSourceGrade8 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (192+k))=1277029838174632400 := by
  decide +kernel
private theorem edgeSourceGradePrefix8 : (∑ k∈Finset.range 216,edgeSourceGradeSlice k)=11457680194896762960 :=
  join edgeSourceGradeSlice 192 24 10180650356722130560 1277029838174632400 edgeSourceGradePrefix7 edgeSourceGrade8
private theorem edgeSourceGrade9 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (216+k))=1277604166627762640 := by
  decide +kernel
private theorem edgeSourceGradePrefix9 : (∑ k∈Finset.range 240,edgeSourceGradeSlice k)=12735284361524525600 :=
  join edgeSourceGradeSlice 216 24 11457680194896762960 1277604166627762640 edgeSourceGradePrefix8 edgeSourceGrade9
private theorem edgeSourceGrade10 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (240+k))=1278054040650794960 := by
  decide +kernel
private theorem edgeSourceGradePrefix10 : (∑ k∈Finset.range 264,edgeSourceGradeSlice k)=14013338402175320560 :=
  join edgeSourceGradeSlice 240 24 12735284361524525600 1278054040650794960 edgeSourceGradePrefix9 edgeSourceGrade10
private theorem edgeSourceGrade11 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (264+k))=1278379393555094480 := by
  decide +kernel
private theorem edgeSourceGradePrefix11 : (∑ k∈Finset.range 288,edgeSourceGradeSlice k)=15291717795730415040 :=
  join edgeSourceGradeSlice 264 24 14013338402175320560 1278379393555094480 edgeSourceGradePrefix10 edgeSourceGrade11
private theorem edgeSourceGrade12 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (288+k))=1278580158652026320 := by
  decide +kernel
private theorem edgeSourceGradePrefix12 : (∑ k∈Finset.range 312,edgeSourceGradeSlice k)=16570297954382441360 :=
  join edgeSourceGradeSlice 288 24 15291717795730415040 1278580158652026320 edgeSourceGradePrefix11 edgeSourceGrade12
private theorem edgeSourceGrade13 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (312+k))=1278656269252955600 := by
  decide +kernel
private theorem edgeSourceGradePrefix13 : (∑ k∈Finset.range 336,edgeSourceGradeSlice k)=17848954223635396960 :=
  join edgeSourceGradeSlice 312 24 16570297954382441360 1278656269252955600 edgeSourceGradePrefix12 edgeSourceGrade13
private theorem edgeSourceGrade14 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (336+k))=1278607658669247440 := by
  decide +kernel
private theorem edgeSourceGradePrefix14 : (∑ k∈Finset.range 360,edgeSourceGradeSlice k)=19127561882304644400 :=
  join edgeSourceGradeSlice 336 24 17848954223635396960 1278607658669247440 edgeSourceGradePrefix13 edgeSourceGrade14
private theorem edgeSourceGrade15 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (360+k))=1278434260212266960 := by
  decide +kernel
private theorem edgeSourceGradePrefix15 : (∑ k∈Finset.range 384,edgeSourceGradeSlice k)=20405996142516911360 :=
  join edgeSourceGradeSlice 360 24 19127561882304644400 1278434260212266960 edgeSourceGradePrefix14 edgeSourceGrade15
private theorem edgeSourceGrade16 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (384+k))=1278136007193379280 := by
  decide +kernel
private theorem edgeSourceGradePrefix16 : (∑ k∈Finset.range 408,edgeSourceGradeSlice k)=21684132149710290640 :=
  join edgeSourceGradeSlice 384 24 20405996142516911360 1278136007193379280 edgeSourceGradePrefix15 edgeSourceGrade16
private theorem edgeSourceGrade17 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (408+k))=1277712832923949520 := by
  decide +kernel
private theorem edgeSourceGradePrefix17 : (∑ k∈Finset.range 432,edgeSourceGradeSlice k)=22961844982634240160 :=
  join edgeSourceGradeSlice 408 24 21684132149710290640 1277712832923949520 edgeSourceGradePrefix16 edgeSourceGrade17
private theorem edgeSourceGrade18 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (432+k))=1277164670715342800 := by
  decide +kernel
private theorem edgeSourceGradePrefix18 : (∑ k∈Finset.range 456,edgeSourceGradeSlice k)=24239009653349582960 :=
  join edgeSourceGradeSlice 432 24 22961844982634240160 1277164670715342800 edgeSourceGradePrefix17 edgeSourceGrade18
private theorem edgeSourceGrade19 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (456+k))=1276491453878924240 := by
  decide +kernel
private theorem edgeSourceGradePrefix19 : (∑ k∈Finset.range 480,edgeSourceGradeSlice k)=25515501107228507200 :=
  join edgeSourceGradeSlice 456 24 24239009653349582960 1276491453878924240 edgeSourceGradePrefix18 edgeSourceGrade19
private theorem edgeSourceGrade20 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (480+k))=1275693115726058960 := by
  decide +kernel
private theorem edgeSourceGradePrefix20 : (∑ k∈Finset.range 504,edgeSourceGradeSlice k)=26791194222954566160 :=
  join edgeSourceGradeSlice 480 24 25515501107228507200 1275693115726058960 edgeSourceGradePrefix19 edgeSourceGrade20
private theorem edgeSourceGrade21 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (504+k))=1274769589568112080 := by
  decide +kernel
private theorem edgeSourceGradePrefix21 : (∑ k∈Finset.range 528,edgeSourceGradeSlice k)=28065963812522678240 :=
  join edgeSourceGradeSlice 504 24 26791194222954566160 1274769589568112080 edgeSourceGradePrefix20 edgeSourceGrade21
private theorem edgeSourceGrade22 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (528+k))=1273720808716448720 := by
  decide +kernel
private theorem edgeSourceGradePrefix22 : (∑ k∈Finset.range 552,edgeSourceGradeSlice k)=29339684621239126960 :=
  join edgeSourceGradeSlice 528 24 28065963812522678240 1273720808716448720 edgeSourceGradePrefix21 edgeSourceGrade22
private theorem edgeSourceGrade23 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (552+k))=1272546706482434000 := by
  decide +kernel
private theorem edgeSourceGradePrefix23 : (∑ k∈Finset.range 576,edgeSourceGradeSlice k)=30612231327721560960 :=
  join edgeSourceGradeSlice 552 24 29339684621239126960 1272546706482434000 edgeSourceGradePrefix22 edgeSourceGrade23
private theorem edgeSourceGrade24 : (∑ k∈Finset.range 24,edgeSourceGradeSlice (576+k))=1271247216177433040 := by
  decide +kernel
private theorem edgeSourceGradePrefix24 : (∑ k∈Finset.range 600,edgeSourceGradeSlice k)=31883478543898994000 :=
  join edgeSourceGradeSlice 576 24 30612231327721560960 1271247216177433040 edgeSourceGradePrefix23 edgeSourceGrade24
private theorem edgeSourceGrade25 : (∑ k∈Finset.range 13,edgeSourceGradeSlice (600+k))=661552805821102505 := by
  decide +kernel
private theorem edgeSourceGradePrefix25 : (∑ k∈Finset.range 613,edgeSourceGradeSlice k)=32545031349720096505 :=
  join edgeSourceGradeSlice 600 13 31883478543898994000 661552805821102505 edgeSourceGradePrefix24 edgeSourceGrade25
private theorem edgeSourceGradeFast : fastGradedMoment 1048575 8924972267 612 7794 201005 1 0=32545031349720096505 := edgeSourceGradePrefix25
private theorem edgeSourceGrade : gradedMoment 1048575 8924972267 612 7794 201005 1 0=32545031349720096505 :=
  (fastGradedMoment_eq 1048575 8924972267 612 7794 201005 1 0 (by decide)).trans edgeSourceGradeFast

private def edgeSourcePowerSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 8924972267 612 7794 201005 k r 0 1
private theorem edgeSourcePower0 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (0+k))=847991342436 := by
  decide +kernel
private theorem edgeSourcePowerPrefix0 : (∑ k∈Finset.range 24,edgeSourcePowerSlice k)=847991342436 :=
  by simpa only [Nat.zero_add] using edgeSourcePower0
private theorem edgeSourcePower1 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (24+k))=5806654596516 := by
  decide +kernel
private theorem edgeSourcePowerPrefix1 : (∑ k∈Finset.range 48,edgeSourcePowerSlice k)=6654645938952 :=
  join edgeSourcePowerSlice 24 24 847991342436 5806654596516 edgeSourcePowerPrefix0 edgeSourcePower1
private theorem edgeSourcePower2 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (48+k))=15343889314788 := by
  decide +kernel
private theorem edgeSourcePowerPrefix2 : (∑ k∈Finset.range 72,edgeSourcePowerSlice k)=21998535253740 :=
  join edgeSourcePowerSlice 48 24 6654645938952 15343889314788 edgeSourcePowerPrefix1 edgeSourcePower2
private theorem edgeSourcePower3 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (72+k))=29045115340836 := by
  decide +kernel
private theorem edgeSourcePowerPrefix3 : (∑ k∈Finset.range 96,edgeSourcePowerSlice k)=51043650594576 :=
  join edgeSourcePowerSlice 72 24 21998535253740 29045115340836 edgeSourcePowerPrefix2 edgeSourcePower3
private theorem edgeSourcePower4 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (96+k))=46495752518244 := by
  decide +kernel
private theorem edgeSourcePowerPrefix4 : (∑ k∈Finset.range 120,edgeSourcePowerSlice k)=97539403112820 :=
  join edgeSourcePowerSlice 96 24 51043650594576 46495752518244 edgeSourcePowerPrefix3 edgeSourcePower4
private theorem edgeSourcePower5 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (120+k))=67281220690596 := by
  decide +kernel
private theorem edgeSourcePowerPrefix5 : (∑ k∈Finset.range 144,edgeSourcePowerSlice k)=164820623803416 :=
  join edgeSourcePowerSlice 120 24 97539403112820 67281220690596 edgeSourcePowerPrefix4 edgeSourcePower5
private theorem edgeSourcePower6 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (144+k))=90986939701476 := by
  decide +kernel
private theorem edgeSourcePowerPrefix6 : (∑ k∈Finset.range 168,edgeSourcePowerSlice k)=255807563504892 :=
  join edgeSourcePowerSlice 144 24 164820623803416 90986939701476 edgeSourcePowerPrefix5 edgeSourcePower6
private theorem edgeSourcePower7 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (168+k))=117198329394468 := by
  decide +kernel
private theorem edgeSourcePowerPrefix7 : (∑ k∈Finset.range 192,edgeSourcePowerSlice k)=373005892899360 :=
  join edgeSourcePowerSlice 168 24 255807563504892 117198329394468 edgeSourcePowerPrefix6 edgeSourcePower7
private theorem edgeSourcePower8 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (192+k))=145500809613156 := by
  decide +kernel
private theorem edgeSourcePowerPrefix8 : (∑ k∈Finset.range 216,edgeSourcePowerSlice k)=518506702512516 :=
  join edgeSourcePowerSlice 192 24 373005892899360 145500809613156 edgeSourcePowerPrefix7 edgeSourcePower8
private theorem edgeSourcePower9 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (216+k))=175479800201124 := by
  decide +kernel
private theorem edgeSourcePowerPrefix9 : (∑ k∈Finset.range 240,edgeSourcePowerSlice k)=693986502713640 :=
  join edgeSourcePowerSlice 216 24 518506702512516 175479800201124 edgeSourcePowerPrefix8 edgeSourcePower9
private theorem edgeSourcePower10 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (240+k))=206720721001956 := by
  decide +kernel
private theorem edgeSourcePowerPrefix10 : (∑ k∈Finset.range 264,edgeSourcePowerSlice k)=900707223715596 :=
  join edgeSourcePowerSlice 240 24 693986502713640 206720721001956 edgeSourcePowerPrefix9 edgeSourcePower10
private theorem edgeSourcePower11 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (264+k))=238808991859236 := by
  decide +kernel
private theorem edgeSourcePowerPrefix11 : (∑ k∈Finset.range 288,edgeSourcePowerSlice k)=1139516215574832 :=
  join edgeSourcePowerSlice 264 24 900707223715596 238808991859236 edgeSourcePowerPrefix10 edgeSourcePower11
private theorem edgeSourcePower12 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (288+k))=271330032616548 := by
  decide +kernel
private theorem edgeSourcePowerPrefix12 : (∑ k∈Finset.range 312,edgeSourcePowerSlice k)=1410846248191380 :=
  join edgeSourcePowerSlice 288 24 1139516215574832 271330032616548 edgeSourcePowerPrefix11 edgeSourcePower12
private theorem edgeSourcePower13 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (312+k))=303869263117476 := by
  decide +kernel
private theorem edgeSourcePowerPrefix13 : (∑ k∈Finset.range 336,edgeSourcePowerSlice k)=1714715511308856 :=
  join edgeSourcePowerSlice 312 24 1410846248191380 303869263117476 edgeSourcePowerPrefix12 edgeSourcePower13
private theorem edgeSourcePower14 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (336+k))=336012103205604 := by
  decide +kernel
private theorem edgeSourcePowerPrefix14 : (∑ k∈Finset.range 360,edgeSourcePowerSlice k)=2050727614514460 :=
  join edgeSourcePowerSlice 336 24 1714715511308856 336012103205604 edgeSourcePowerPrefix13 edgeSourcePower14
private theorem edgeSourcePower15 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (360+k))=367343972724516 := by
  decide +kernel
private theorem edgeSourcePowerPrefix15 : (∑ k∈Finset.range 384,edgeSourcePowerSlice k)=2418071587238976 :=
  join edgeSourcePowerSlice 360 24 2050727614514460 367343972724516 edgeSourcePowerPrefix14 edgeSourcePower15
private theorem edgeSourcePower16 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (384+k))=397450291517796 := by
  decide +kernel
private theorem edgeSourcePowerPrefix16 : (∑ k∈Finset.range 408,edgeSourcePowerSlice k)=2815521878756772 :=
  join edgeSourcePowerSlice 384 24 2418071587238976 397450291517796 edgeSourcePowerPrefix15 edgeSourcePower16
private theorem edgeSourcePower17 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (408+k))=425916479429028 := by
  decide +kernel
private theorem edgeSourcePowerPrefix17 : (∑ k∈Finset.range 432,edgeSourcePowerSlice k)=3241438358185800 :=
  join edgeSourcePowerSlice 408 24 2815521878756772 425916479429028 edgeSourcePowerPrefix16 edgeSourcePower17
private theorem edgeSourcePower18 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (432+k))=452327956301796 := by
  decide +kernel
private theorem edgeSourcePowerPrefix18 : (∑ k∈Finset.range 456,edgeSourcePowerSlice k)=3693766314487596 :=
  join edgeSourcePowerSlice 432 24 3241438358185800 452327956301796 edgeSourcePowerPrefix17 edgeSourcePower18
private theorem edgeSourcePower19 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (456+k))=476270141979684 := by
  decide +kernel
private theorem edgeSourcePowerPrefix19 : (∑ k∈Finset.range 480,edgeSourcePowerSlice k)=4170036456467280 :=
  join edgeSourcePowerSlice 456 24 3693766314487596 476270141979684 edgeSourcePowerPrefix18 edgeSourcePower19
private theorem edgeSourcePower20 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (480+k))=497328456306276 := by
  decide +kernel
private theorem edgeSourcePowerPrefix20 : (∑ k∈Finset.range 504,edgeSourcePowerSlice k)=4667364912773556 :=
  join edgeSourcePowerSlice 480 24 4170036456467280 497328456306276 edgeSourcePowerPrefix19 edgeSourcePower20
private theorem edgeSourcePower21 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (504+k))=515088319125156 := by
  decide +kernel
private theorem edgeSourcePowerPrefix21 : (∑ k∈Finset.range 528,edgeSourcePowerSlice k)=5182453231898712 :=
  join edgeSourcePowerSlice 504 24 4667364912773556 515088319125156 edgeSourcePowerPrefix20 edgeSourcePower21
private theorem edgeSourcePower22 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (528+k))=529135150279908 := by
  decide +kernel
private theorem edgeSourcePowerPrefix22 : (∑ k∈Finset.range 552,edgeSourcePowerSlice k)=5711588382178620 :=
  join edgeSourcePowerSlice 528 24 5182453231898712 529135150279908 edgeSourcePowerPrefix21 edgeSourcePower22
private theorem edgeSourcePower23 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (552+k))=539054369614116 := by
  decide +kernel
private theorem edgeSourcePowerPrefix23 : (∑ k∈Finset.range 576,edgeSourcePowerSlice k)=6250642751792736 :=
  join edgeSourcePowerSlice 552 24 5711588382178620 539054369614116 edgeSourcePowerPrefix22 edgeSourcePower23
private theorem edgeSourcePower24 : (∑ k∈Finset.range 24,edgeSourcePowerSlice (576+k))=544431396971364 := by
  decide +kernel
private theorem edgeSourcePowerPrefix24 : (∑ k∈Finset.range 600,edgeSourcePowerSlice k)=6795074148764100 :=
  join edgeSourcePowerSlice 576 24 6250642751792736 544431396971364 edgeSourcePowerPrefix23 edgeSourcePower24
private theorem edgeSourcePower25 : (∑ k∈Finset.range 13,edgeSourcePowerSlice (600+k))=284125001103115 := by
  decide +kernel
private theorem edgeSourcePowerPrefix25 : (∑ k∈Finset.range 613,edgeSourcePowerSlice k)=7079199149867215 :=
  join edgeSourcePowerSlice 600 13 6795074148764100 284125001103115 edgeSourcePowerPrefix24 edgeSourcePower25
private theorem edgeSourcePowerFast : fastGradedMoment 1048575 8924972267 612 7794 201005 0 1=7079199149867215 := edgeSourcePowerPrefix25
private theorem edgeSourcePower : gradedMoment 1048575 8924972267 612 7794 201005 0 1=7079199149867215 :=
  (fastGradedMoment_eq 1048575 8924972267 612 7794 201005 0 1 (by decide)).trans edgeSourcePowerFast

private def edgeCofactorSizeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityShear 1048575 8919462267 611 7790 201005 k r
private theorem edgeCofactorSize0 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (0+k))=450930761185660 := by
  decide +kernel
private theorem edgeCofactorSizePrefix0 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice k)=450930761185660 :=
  by simpa only [Nat.zero_add] using edgeCofactorSize0
private theorem edgeCofactorSize1 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (24+k))=448576573109308 := by
  decide +kernel
private theorem edgeCofactorSizePrefix1 : (∑ k∈Finset.range 48,edgeCofactorSizeSlice k)=899507334294968 :=
  join edgeCofactorSizeSlice 24 24 450930761185660 448576573109308 edgeCofactorSizePrefix0 edgeCofactorSize1
private theorem edgeCofactorSize2 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (48+k))=446220995686396 := by
  decide +kernel
private theorem edgeCofactorSizePrefix2 : (∑ k∈Finset.range 72,edgeCofactorSizeSlice k)=1345728329981364 :=
  join edgeCofactorSizeSlice 48 24 899507334294968 446220995686396 edgeCofactorSizePrefix1 edgeCofactorSize2
private theorem edgeCofactorSize3 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (72+k))=443864028916924 := by
  decide +kernel
private theorem edgeCofactorSizePrefix3 : (∑ k∈Finset.range 96,edgeCofactorSizeSlice k)=1789592358898288 :=
  join edgeCofactorSizeSlice 72 24 1345728329981364 443864028916924 edgeCofactorSizePrefix2 edgeCofactorSize3
private theorem edgeCofactorSize4 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (96+k))=441505672800892 := by
  decide +kernel
private theorem edgeCofactorSizePrefix4 : (∑ k∈Finset.range 120,edgeCofactorSizeSlice k)=2231098031699180 :=
  join edgeCofactorSizeSlice 96 24 1789592358898288 441505672800892 edgeCofactorSizePrefix3 edgeCofactorSize4
private theorem edgeCofactorSize5 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (120+k))=439145927338300 := by
  decide +kernel
private theorem edgeCofactorSizePrefix5 : (∑ k∈Finset.range 144,edgeCofactorSizeSlice k)=2670243959037480 :=
  join edgeCofactorSizeSlice 120 24 2231098031699180 439145927338300 edgeCofactorSizePrefix4 edgeCofactorSize5
private theorem edgeCofactorSize6 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (144+k))=436784792529148 := by
  decide +kernel
private theorem edgeCofactorSizePrefix6 : (∑ k∈Finset.range 168,edgeCofactorSizeSlice k)=3107028751566628 :=
  join edgeCofactorSizeSlice 144 24 2670243959037480 436784792529148 edgeCofactorSizePrefix5 edgeCofactorSize6
private theorem edgeCofactorSize7 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (168+k))=434422268373436 := by
  decide +kernel
private theorem edgeCofactorSizePrefix7 : (∑ k∈Finset.range 192,edgeCofactorSizeSlice k)=3541451019940064 :=
  join edgeCofactorSizeSlice 168 24 3107028751566628 434422268373436 edgeCofactorSizePrefix6 edgeCofactorSize7
private theorem edgeCofactorSize8 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (192+k))=432058354871164 := by
  decide +kernel
private theorem edgeCofactorSizePrefix8 : (∑ k∈Finset.range 216,edgeCofactorSizeSlice k)=3973509374811228 :=
  join edgeCofactorSizeSlice 192 24 3541451019940064 432058354871164 edgeCofactorSizePrefix7 edgeCofactorSize8
private theorem edgeCofactorSize9 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (216+k))=429693052022332 := by
  decide +kernel
private theorem edgeCofactorSizePrefix9 : (∑ k∈Finset.range 240,edgeCofactorSizeSlice k)=4403202426833560 :=
  join edgeCofactorSizeSlice 216 24 3973509374811228 429693052022332 edgeCofactorSizePrefix8 edgeCofactorSize9
private theorem edgeCofactorSize10 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (240+k))=427326359826940 := by
  decide +kernel
private theorem edgeCofactorSizePrefix10 : (∑ k∈Finset.range 264,edgeCofactorSizeSlice k)=4830528786660500 :=
  join edgeCofactorSizeSlice 240 24 4403202426833560 427326359826940 edgeCofactorSizePrefix9 edgeCofactorSize10
private theorem edgeCofactorSize11 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (264+k))=424958278284988 := by
  decide +kernel
private theorem edgeCofactorSizePrefix11 : (∑ k∈Finset.range 288,edgeCofactorSizeSlice k)=5255487064945488 :=
  join edgeCofactorSizeSlice 264 24 4830528786660500 424958278284988 edgeCofactorSizePrefix10 edgeCofactorSize11
private theorem edgeCofactorSize12 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (288+k))=422588807396476 := by
  decide +kernel
private theorem edgeCofactorSizePrefix12 : (∑ k∈Finset.range 312,edgeCofactorSizeSlice k)=5678075872341964 :=
  join edgeCofactorSizeSlice 288 24 5255487064945488 422588807396476 edgeCofactorSizePrefix11 edgeCofactorSize12
private theorem edgeCofactorSize13 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (312+k))=420217947161404 := by
  decide +kernel
private theorem edgeCofactorSizePrefix13 : (∑ k∈Finset.range 336,edgeCofactorSizeSlice k)=6098293819503368 :=
  join edgeCofactorSizeSlice 312 24 5678075872341964 420217947161404 edgeCofactorSizePrefix12 edgeCofactorSize13
private theorem edgeCofactorSize14 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (336+k))=417845697579772 := by
  decide +kernel
private theorem edgeCofactorSizePrefix14 : (∑ k∈Finset.range 360,edgeCofactorSizeSlice k)=6516139517083140 :=
  join edgeCofactorSizeSlice 336 24 6098293819503368 417845697579772 edgeCofactorSizePrefix13 edgeCofactorSize14
private theorem edgeCofactorSize15 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (360+k))=415472058651580 := by
  decide +kernel
private theorem edgeCofactorSizePrefix15 : (∑ k∈Finset.range 384,edgeCofactorSizeSlice k)=6931611575734720 :=
  join edgeCofactorSizeSlice 360 24 6516139517083140 415472058651580 edgeCofactorSizePrefix14 edgeCofactorSize15
private theorem edgeCofactorSize16 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (384+k))=413097030376828 := by
  decide +kernel
private theorem edgeCofactorSizePrefix16 : (∑ k∈Finset.range 408,edgeCofactorSizeSlice k)=7344708606111548 :=
  join edgeCofactorSizeSlice 384 24 6931611575734720 413097030376828 edgeCofactorSizePrefix15 edgeCofactorSize16
private theorem edgeCofactorSize17 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (408+k))=410720612755516 := by
  decide +kernel
private theorem edgeCofactorSizePrefix17 : (∑ k∈Finset.range 432,edgeCofactorSizeSlice k)=7755429218867064 :=
  join edgeCofactorSizeSlice 408 24 7344708606111548 410720612755516 edgeCofactorSizePrefix16 edgeCofactorSize17
private theorem edgeCofactorSize18 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (432+k))=408342805787644 := by
  decide +kernel
private theorem edgeCofactorSizePrefix18 : (∑ k∈Finset.range 456,edgeCofactorSizeSlice k)=8163772024654708 :=
  join edgeCofactorSizeSlice 432 24 7755429218867064 408342805787644 edgeCofactorSizePrefix17 edgeCofactorSize18
private theorem edgeCofactorSize19 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (456+k))=405963609473212 := by
  decide +kernel
private theorem edgeCofactorSizePrefix19 : (∑ k∈Finset.range 480,edgeCofactorSizeSlice k)=8569735634127920 :=
  join edgeCofactorSizeSlice 456 24 8163772024654708 405963609473212 edgeCofactorSizePrefix18 edgeCofactorSize19
private theorem edgeCofactorSize20 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (480+k))=403583023812220 := by
  decide +kernel
private theorem edgeCofactorSizePrefix20 : (∑ k∈Finset.range 504,edgeCofactorSizeSlice k)=8973318657940140 :=
  join edgeCofactorSizeSlice 480 24 8569735634127920 403583023812220 edgeCofactorSizePrefix19 edgeCofactorSize20
private theorem edgeCofactorSize21 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (504+k))=401201048804668 := by
  decide +kernel
private theorem edgeCofactorSizePrefix21 : (∑ k∈Finset.range 528,edgeCofactorSizeSlice k)=9374519706744808 :=
  join edgeCofactorSizeSlice 504 24 8973318657940140 401201048804668 edgeCofactorSizePrefix20 edgeCofactorSize21
private theorem edgeCofactorSize22 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (528+k))=398817684450556 := by
  decide +kernel
private theorem edgeCofactorSizePrefix22 : (∑ k∈Finset.range 552,edgeCofactorSizeSlice k)=9773337391195364 :=
  join edgeCofactorSizeSlice 528 24 9374519706744808 398817684450556 edgeCofactorSizePrefix21 edgeCofactorSize22
private theorem edgeCofactorSize23 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (552+k))=396432930749884 := by
  decide +kernel
private theorem edgeCofactorSizePrefix23 : (∑ k∈Finset.range 576,edgeCofactorSizeSlice k)=10169770321945248 :=
  join edgeCofactorSizeSlice 552 24 9773337391195364 396432930749884 edgeCofactorSizePrefix22 edgeCofactorSize23
private theorem edgeCofactorSize24 : (∑ k∈Finset.range 24,edgeCofactorSizeSlice (576+k))=394046787702652 := by
  decide +kernel
private theorem edgeCofactorSizePrefix24 : (∑ k∈Finset.range 600,edgeCofactorSizeSlice k)=10563817109647900 :=
  join edgeCofactorSizeSlice 576 24 10169770321945248 394046787702652 edgeCofactorSizePrefix23 edgeCofactorSize24
private theorem edgeCofactorSize25 : (∑ k∈Finset.range 12,edgeCofactorSizeSlice (600+k))=187968703915359 := by
  decide +kernel
private theorem edgeCofactorSizePrefix25 : (∑ k∈Finset.range 612,edgeCofactorSizeSlice k)=10751785813563259 :=
  join edgeCofactorSizeSlice 600 12 10563817109647900 187968703915359 edgeCofactorSizePrefix24 edgeCofactorSize25
private theorem edgeCofactorSizeFast : fastShearCount 1048575 8919462267 611 7790 201005=10751785813563259 := edgeCofactorSizePrefix25
private theorem edgeCofactorSize : shearCount 1048575 8919462267 611 7790 201005=10751785813563259 :=
  (fastShearCount_eq 1048575 8919462267 611 7790 201005 (by decide)).trans edgeCofactorSizeFast

private def edgeCofactorGradeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 8919462267 611 7790 201005 k r 1 0
private theorem edgeCofactorGrade0 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (0+k))=1265672551922364488 := by
  decide +kernel
private theorem edgeCofactorGradePrefix0 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice k)=1265672551922364488 :=
  by simpa only [Nat.zero_add] using edgeCofactorGrade0
private theorem edgeCofactorGrade1 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (24+k))=1267236358429353032 := by
  decide +kernel
private theorem edgeCofactorGradePrefix1 : (∑ k∈Finset.range 48,edgeCofactorGradeSlice k)=2532908910351717520 :=
  join edgeCofactorGradeSlice 24 24 1265672551922364488 1267236358429353032 edgeCofactorGradePrefix0 edgeCofactorGrade1
private theorem edgeCofactorGrade2 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (48+k))=1268676307554656840 := by
  decide +kernel
private theorem edgeCofactorGradePrefix2 : (∑ k∈Finset.range 72,edgeCofactorGradeSlice k)=3801585217906374360 :=
  join edgeCofactorGradeSlice 48 24 2532908910351717520 1268676307554656840 edgeCofactorGradePrefix1 edgeCofactorGrade2
private theorem edgeCofactorGrade3 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (72+k))=1269992332609641032 := by
  decide +kernel
private theorem edgeCofactorGradePrefix3 : (∑ k∈Finset.range 96,edgeCofactorGradeSlice k)=5071577550516015392 :=
  join edgeCofactorGradeSlice 72 24 3801585217906374360 1269992332609641032 edgeCofactorGradePrefix2 edgeCofactorGrade3
private theorem edgeCofactorGrade4 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (96+k))=1271184366905670728 := by
  decide +kernel
private theorem edgeCofactorGradePrefix4 : (∑ k∈Finset.range 120,edgeCofactorGradeSlice k)=6342761917421686120 :=
  join edgeCofactorGradeSlice 96 24 5071577550516015392 1271184366905670728 edgeCofactorGradePrefix3 edgeCofactorGrade4
private theorem edgeCofactorGrade5 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (120+k))=1272252343754111048 := by
  decide +kernel
private theorem edgeCofactorGradePrefix5 : (∑ k∈Finset.range 144,edgeCofactorGradeSlice k)=7615014261175797168 :=
  join edgeCofactorGradeSlice 120 24 6342761917421686120 1272252343754111048 edgeCofactorGradePrefix4 edgeCofactorGrade5
private theorem edgeCofactorGrade6 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (144+k))=1273196196466327112 := by
  decide +kernel
private theorem edgeCofactorGradePrefix6 : (∑ k∈Finset.range 168,edgeCofactorGradeSlice k)=8888210457642124280 :=
  join edgeCofactorGradeSlice 144 24 7615014261175797168 1273196196466327112 edgeCofactorGradePrefix5 edgeCofactorGrade6
private theorem edgeCofactorGrade7 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (168+k))=1274015858353684040 := by
  decide +kernel
private theorem edgeCofactorGradePrefix7 : (∑ k∈Finset.range 192,edgeCofactorGradeSlice k)=10162226315995808320 :=
  join edgeCofactorGradeSlice 168 24 8888210457642124280 1274015858353684040 edgeCofactorGradePrefix6 edgeCofactorGrade7
private theorem edgeCofactorGrade8 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (192+k))=1274711262727546952 := by
  decide +kernel
private theorem edgeCofactorGradePrefix8 : (∑ k∈Finset.range 216,edgeCofactorGradeSlice k)=11436937578723355272 :=
  join edgeCofactorGradeSlice 192 24 10162226315995808320 1274711262727546952 edgeCofactorGradePrefix7 edgeCofactorGrade8
private theorem edgeCofactorGrade9 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (216+k))=1275282342899280968 := by
  decide +kernel
private theorem edgeCofactorGradePrefix9 : (∑ k∈Finset.range 240,edgeCofactorGradeSlice k)=12712219921622636240 :=
  join edgeCofactorGradeSlice 216 24 11436937578723355272 1275282342899280968 edgeCofactorGradePrefix8 edgeCofactorGrade9
private theorem edgeCofactorGrade10 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (240+k))=1275729032180251208 := by
  decide +kernel
private theorem edgeCofactorGradePrefix10 : (∑ k∈Finset.range 264,edgeCofactorGradeSlice k)=13987948953802887448 :=
  join edgeCofactorGradeSlice 240 24 12712219921622636240 1275729032180251208 edgeCofactorGradePrefix9 edgeCofactorGrade10
private theorem edgeCofactorGrade11 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (264+k))=1276051263881822792 := by
  decide +kernel
private theorem edgeCofactorGradePrefix11 : (∑ k∈Finset.range 288,edgeCofactorGradeSlice k)=15264000217684710240 :=
  join edgeCofactorGradeSlice 264 24 13987948953802887448 1276051263881822792 edgeCofactorGradePrefix10 edgeCofactorGrade11
private theorem edgeCofactorGrade12 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (288+k))=1276248971315360840 := by
  decide +kernel
private theorem edgeCofactorGradePrefix12 : (∑ k∈Finset.range 312,edgeCofactorGradeSlice k)=16540249189000071080 :=
  join edgeCofactorGradeSlice 288 24 15264000217684710240 1276248971315360840 edgeCofactorGradePrefix11 edgeCofactorGrade12
private theorem edgeCofactorGrade13 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (312+k))=1276322087792230472 := by
  decide +kernel
private theorem edgeCofactorGradePrefix13 : (∑ k∈Finset.range 336,edgeCofactorGradeSlice k)=17816571276792301552 :=
  join edgeCofactorGradeSlice 312 24 16540249189000071080 1276322087792230472 edgeCofactorGradePrefix12 edgeCofactorGrade13
private theorem edgeCofactorGrade14 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (336+k))=1276270546623796808 := by
  decide +kernel
private theorem edgeCofactorGradePrefix14 : (∑ k∈Finset.range 360,edgeCofactorGradeSlice k)=19092841823416098360 :=
  join edgeCofactorGradeSlice 336 24 17816571276792301552 1276270546623796808 edgeCofactorGradePrefix13 edgeCofactorGrade14
private theorem edgeCofactorGrade15 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (360+k))=1276094281121424968 := by
  decide +kernel
private theorem edgeCofactorGradePrefix15 : (∑ k∈Finset.range 384,edgeCofactorGradeSlice k)=20368936104537523328 :=
  join edgeCofactorGradeSlice 360 24 19092841823416098360 1276094281121424968 edgeCofactorGradePrefix14 edgeCofactorGrade15
private theorem edgeCofactorGrade16 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (384+k))=1275793224596480072 := by
  decide +kernel
private theorem edgeCofactorGradePrefix16 : (∑ k∈Finset.range 408,edgeCofactorGradeSlice k)=21644729329134003400 :=
  join edgeCofactorGradeSlice 384 24 20368936104537523328 1275793224596480072 edgeCofactorGradePrefix15 edgeCofactorGrade16
private theorem edgeCofactorGrade17 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (408+k))=1275367310360327240 := by
  decide +kernel
private theorem edgeCofactorGradePrefix17 : (∑ k∈Finset.range 432,edgeCofactorGradeSlice k)=22920096639494330640 :=
  join edgeCofactorGradeSlice 408 24 21644729329134003400 1275367310360327240 edgeCofactorGradePrefix16 edgeCofactorGrade17
private theorem edgeCofactorGrade18 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (432+k))=1274816471724331592 := by
  decide +kernel
private theorem edgeCofactorGradePrefix18 : (∑ k∈Finset.range 456,edgeCofactorGradeSlice k)=24194913111218662232 :=
  join edgeCofactorGradeSlice 432 24 22920096639494330640 1274816471724331592 edgeCofactorGradePrefix17 edgeCofactorGrade18
private theorem edgeCofactorGrade19 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (456+k))=1274140641999858248 := by
  decide +kernel
private theorem edgeCofactorGradePrefix19 : (∑ k∈Finset.range 480,edgeCofactorGradeSlice k)=25469053753218520480 :=
  join edgeCofactorGradeSlice 456 24 24194913111218662232 1274140641999858248 edgeCofactorGradePrefix18 edgeCofactorGrade19
private theorem edgeCofactorGrade20 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (480+k))=1273339754498272328 := by
  decide +kernel
private theorem edgeCofactorGradePrefix20 : (∑ k∈Finset.range 504,edgeCofactorGradeSlice k)=26742393507716792808 :=
  join edgeCofactorGradeSlice 480 24 25469053753218520480 1273339754498272328 edgeCofactorGradePrefix19 edgeCofactorGrade20
private theorem edgeCofactorGrade21 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (504+k))=1272413742530938952 := by
  decide +kernel
private theorem edgeCofactorGradePrefix21 : (∑ k∈Finset.range 528,edgeCofactorGradeSlice k)=28014807250247731760 :=
  join edgeCofactorGradeSlice 504 24 26742393507716792808 1272413742530938952 edgeCofactorGradePrefix20 edgeCofactorGrade21
private theorem edgeCofactorGrade22 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (528+k))=1271362539409223240 := by
  decide +kernel
private theorem edgeCofactorGradePrefix22 : (∑ k∈Finset.range 552,edgeCofactorGradeSlice k)=29286169789656955000 :=
  join edgeCofactorGradeSlice 528 24 28014807250247731760 1271362539409223240 edgeCofactorGradePrefix21 edgeCofactorGrade22
private theorem edgeCofactorGrade23 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (552+k))=1270186078444490312 := by
  decide +kernel
private theorem edgeCofactorGradePrefix23 : (∑ k∈Finset.range 576,edgeCofactorGradeSlice k)=30556355868101445312 :=
  join edgeCofactorGradeSlice 552 24 29286169789656955000 1270186078444490312 edgeCofactorGradePrefix22 edgeCofactorGrade23
private theorem edgeCofactorGrade24 : (∑ k∈Finset.range 24,edgeCofactorGradeSlice (576+k))=1268884292948105288 := by
  decide +kernel
private theorem edgeCofactorGradePrefix24 : (∑ k∈Finset.range 600,edgeCofactorGradeSlice k)=31825240161049550600 :=
  join edgeCofactorGradeSlice 576 24 30556355868101445312 1268884292948105288 edgeCofactorGradePrefix23 edgeCofactorGrade24
private theorem edgeCofactorGrade25 : (∑ k∈Finset.range 12,edgeCofactorGradeSlice (600+k))=607510310474785545 := by
  decide +kernel
private theorem edgeCofactorGradePrefix25 : (∑ k∈Finset.range 612,edgeCofactorGradeSlice k)=32432750471524336145 :=
  join edgeCofactorGradeSlice 600 12 31825240161049550600 607510310474785545 edgeCofactorGradePrefix24 edgeCofactorGrade25
private theorem edgeCofactorGradeFast : fastGradedMoment 1048575 8919462267 611 7790 201005 1 0=32432750471524336145 := edgeCofactorGradePrefix25
private theorem edgeCofactorGrade : gradedMoment 1048575 8919462267 611 7790 201005 1 0=32432750471524336145 :=
  (fastGradedMoment_eq 1048575 8919462267 611 7790 201005 1 0 (by decide)).trans edgeCofactorGradeFast

private def edgeCofactorPowerSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 8919462267 611 7790 201005 k r 0 1
private theorem edgeCofactorPower0 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (0+k))=846478287436 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix0 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice k)=846478287436 :=
  by simpa only [Nat.zero_add] using edgeCofactorPower0
private theorem edgeCofactorPower1 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (24+k))=5796047423116 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix1 : (∑ k∈Finset.range 48,edgeCofactorPowerSlice k)=6642525710552 :=
  join edgeCofactorPowerSlice 24 24 846478287436 5796047423116 edgeCofactorPowerPrefix0 edgeCofactorPower1
private theorem edgeCofactorPower2 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (48+k))=15315093904588 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix2 : (∑ k∈Finset.range 72,edgeCofactorPowerSlice k)=21957619615140 :=
  join edgeCofactorPowerSlice 48 24 6642525710552 15315093904588 edgeCofactorPowerPrefix1 edgeCofactorPower2
private theorem edgeCofactorPower3 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (72+k))=28989037575436 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix3 : (∑ k∈Finset.range 96,edgeCofactorPowerSlice k)=50946657190576 :=
  join edgeCofactorPowerSlice 72 24 21957619615140 28989037575436 edgeCofactorPowerPrefix2 edgeCofactorPower3
private theorem edgeCofactorPower4 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (96+k))=46403298279244 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix4 : (∑ k∈Finset.range 120,edgeCofactorPowerSlice k)=97349955469820 :=
  join edgeCofactorPowerSlice 96 24 50946657190576 46403298279244 edgeCofactorPowerPrefix3 edgeCofactorPower4
private theorem edgeCofactorPower5 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (120+k))=67143295859596 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix5 : (∑ k∈Finset.range 144,edgeCofactorPowerSlice k)=164493251329416 :=
  join edgeCofactorPowerSlice 120 24 97349955469820 67143295859596 edgeCofactorPowerPrefix4 edgeCofactorPower5
private theorem edgeCofactorPower6 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (144+k))=90794450160076 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix6 : (∑ k∈Finset.range 168,edgeCofactorPowerSlice k)=255287701489492 :=
  join edgeCofactorPowerSlice 144 24 164493251329416 90794450160076 edgeCofactorPowerPrefix5 edgeCofactorPower6
private theorem edgeCofactorPower7 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (168+k))=116942181024268 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix7 : (∑ k∈Finset.range 192,edgeCofactorPowerSlice k)=372229882513760 :=
  join edgeCofactorPowerSlice 168 24 255287701489492 116942181024268 edgeCofactorPowerPrefix6 edgeCofactorPower7
private theorem edgeCofactorPower8 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (192+k))=145171908295756 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix8 : (∑ k∈Finset.range 216,edgeCofactorPowerSlice k)=517401790809516 :=
  join edgeCofactorPowerSlice 192 24 372229882513760 145171908295756 edgeCofactorPowerPrefix7 edgeCofactorPower8
private theorem edgeCofactorPower9 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (216+k))=175069051818124 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix9 : (∑ k∈Finset.range 240,edgeCofactorPowerSlice k)=692470842627640 :=
  join edgeCofactorPowerSlice 216 24 517401790809516 175069051818124 edgeCofactorPowerPrefix8 edgeCofactorPower9
private theorem edgeCofactorPower10 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (240+k))=206219031434956 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix10 : (∑ k∈Finset.range 264,edgeCofactorPowerSlice k)=898689874062596 :=
  join edgeCofactorPowerSlice 240 24 692470842627640 206219031434956 edgeCofactorPowerPrefix9 edgeCofactorPower10
private theorem edgeCofactorPower11 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (264+k))=238207266989836 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix11 : (∑ k∈Finset.range 288,edgeCofactorPowerSlice k)=1136897141052432 :=
  join edgeCofactorPowerSlice 264 24 898689874062596 238207266989836 edgeCofactorPowerPrefix10 edgeCofactorPower11
private theorem edgeCofactorPower12 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (288+k))=270619178326348 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix12 : (∑ k∈Finset.range 312,edgeCofactorPowerSlice k)=1407516319378780 :=
  join edgeCofactorPowerSlice 288 24 1136897141052432 270619178326348 edgeCofactorPowerPrefix11 edgeCofactorPower12
private theorem edgeCofactorPower13 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (312+k))=303040185288076 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix13 : (∑ k∈Finset.range 336,edgeCofactorPowerSlice k)=1710556504666856 :=
  join edgeCofactorPowerSlice 312 24 1407516319378780 303040185288076 edgeCofactorPowerPrefix12 edgeCofactorPower13
private theorem edgeCofactorPower14 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (336+k))=335055707718604 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix14 : (∑ k∈Finset.range 360,edgeCofactorPowerSlice k)=2045612212385460 :=
  join edgeCofactorPowerSlice 336 24 1710556504666856 335055707718604 edgeCofactorPowerPrefix13 edgeCofactorPower14
private theorem edgeCofactorPower15 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (360+k))=366251165461516 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix15 : (∑ k∈Finset.range 384,edgeCofactorPowerSlice k)=2411863377846976 :=
  join edgeCofactorPowerSlice 360 24 2045612212385460 366251165461516 edgeCofactorPowerPrefix14 edgeCofactorPower15
private theorem edgeCofactorPower16 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (384+k))=396211978360396 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix16 : (∑ k∈Finset.range 408,edgeCofactorPowerSlice k)=2808075356207372 :=
  join edgeCofactorPowerSlice 384 24 2411863377846976 396211978360396 edgeCofactorPowerPrefix15 edgeCofactorPower16
private theorem edgeCofactorPower17 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (408+k))=424523566258828 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix17 : (∑ k∈Finset.range 432,edgeCofactorPowerSlice k)=3232598922466200 :=
  join edgeCofactorPowerSlice 408 24 2808075356207372 424523566258828 edgeCofactorPowerPrefix16 edgeCofactorPower17
private theorem edgeCofactorPower18 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (432+k))=450771349000396 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix18 : (∑ k∈Finset.range 456,edgeCofactorPowerSlice k)=3683370271466596 :=
  join edgeCofactorPowerSlice 432 24 3232598922466200 450771349000396 edgeCofactorPowerPrefix17 edgeCofactorPower18
private theorem edgeCofactorPower19 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (456+k))=474540746428684 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix19 : (∑ k∈Finset.range 480,edgeCofactorPowerSlice k)=4157911017895280 :=
  join edgeCofactorPowerSlice 456 24 3683370271466596 474540746428684 edgeCofactorPowerPrefix18 edgeCofactorPower19
private theorem edgeCofactorPower20 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (480+k))=495417178387276 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix20 : (∑ k∈Finset.range 504,edgeCofactorPowerSlice k)=4653328196282556 :=
  join edgeCofactorPowerSlice 480 24 4157911017895280 495417178387276 edgeCofactorPowerPrefix19 edgeCofactorPower20
private theorem edgeCofactorPower21 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (504+k))=512986064719756 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix21 : (∑ k∈Finset.range 528,edgeCofactorPowerSlice k)=5166314261002312 :=
  join edgeCofactorPowerSlice 504 24 4653328196282556 512986064719756 edgeCofactorPowerPrefix20 edgeCofactorPower21
private theorem edgeCofactorPower22 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (528+k))=526832825269708 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix22 : (∑ k∈Finset.range 552,edgeCofactorPowerSlice k)=5693147086272020 :=
  join edgeCofactorPowerSlice 528 24 5166314261002312 526832825269708 edgeCofactorPowerPrefix21 edgeCofactorPower22
private theorem edgeCofactorPower23 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (552+k))=536542879880716 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix23 : (∑ k∈Finset.range 576,edgeCofactorPowerSlice k)=6229689966152736 :=
  join edgeCofactorPowerSlice 552 24 5693147086272020 536542879880716 edgeCofactorPowerPrefix22 edgeCofactorPower23
private theorem edgeCofactorPower24 : (∑ k∈Finset.range 24,edgeCofactorPowerSlice (576+k))=541701648396364 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix24 : (∑ k∈Finset.range 600,edgeCofactorPowerSlice k)=6771391614549100 :=
  join edgeCofactorPowerSlice 576 24 6229689966152736 541701648396364 edgeCofactorPowerPrefix23 edgeCofactorPower24
private theorem edgeCofactorPower25 : (∑ k∈Finset.range 12,edgeCofactorPowerSlice (600+k))=260026494868945 := by
  decide +kernel
private theorem edgeCofactorPowerPrefix25 : (∑ k∈Finset.range 612,edgeCofactorPowerSlice k)=7031418109418045 :=
  join edgeCofactorPowerSlice 600 12 6771391614549100 260026494868945 edgeCofactorPowerPrefix24 edgeCofactorPower25
private theorem edgeCofactorPowerFast : fastGradedMoment 1048575 8919462267 611 7790 201005 0 1=7031418109418045 := edgeCofactorPowerPrefix25
private theorem edgeCofactorPower : gradedMoment 1048575 8919462267 611 7790 201005 0 1=7031418109418045 :=
  (fastGradedMoment_eq 1048575 8919462267 611 7790 201005 0 1 (by decide)).trans edgeCofactorPowerFast

private def edgePrimaryMomentSlice (q : ℕ) : ℕ :=
  let n := 2920-q
  basic q n+(if q+1≤612 then basic (q+1) n else 0)+
    (if q+2≤612 then high q n (612-q+1-2) else 0)
private theorem edgePrimaryMoment0 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (0+k))=530867575818 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix0 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice k)=530867575818 :=
  by simpa only [Nat.zero_add] using edgePrimaryMoment0
private theorem edgePrimaryMoment1 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (24+k))=519016253178 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix1 : (∑ k∈Finset.range 48,edgePrimaryMomentSlice k)=1049883828996 :=
  join edgePrimaryMomentSlice 24 24 530867575818 519016253178 edgePrimaryMomentPrefix0 edgePrimaryMoment1
private theorem edgePrimaryMoment2 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (48+k))=507302430954 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix2 : (∑ k∈Finset.range 72,edgePrimaryMomentSlice k)=1557186259950 :=
  join edgePrimaryMomentSlice 48 24 1049883828996 507302430954 edgePrimaryMomentPrefix1 edgePrimaryMoment2
private theorem edgePrimaryMoment3 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (72+k))=495725777370 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix3 : (∑ k∈Finset.range 96,edgePrimaryMomentSlice k)=2052912037320 :=
  join edgePrimaryMomentSlice 72 24 1557186259950 495725777370 edgePrimaryMomentPrefix2 edgePrimaryMoment3
private theorem edgePrimaryMoment4 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (96+k))=484285960650 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix4 : (∑ k∈Finset.range 120,edgePrimaryMomentSlice k)=2537197997970 :=
  join edgePrimaryMomentSlice 96 24 2052912037320 484285960650 edgePrimaryMomentPrefix3 edgePrimaryMoment4
private theorem edgePrimaryMoment5 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (120+k))=472982649018 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix5 : (∑ k∈Finset.range 144,edgePrimaryMomentSlice k)=3010180646988 :=
  join edgePrimaryMomentSlice 120 24 2537197997970 472982649018 edgePrimaryMomentPrefix4 edgePrimaryMoment5
private theorem edgePrimaryMoment6 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (144+k))=461815510698 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix6 : (∑ k∈Finset.range 168,edgePrimaryMomentSlice k)=3471996157686 :=
  join edgePrimaryMomentSlice 144 24 3010180646988 461815510698 edgePrimaryMomentPrefix5 edgePrimaryMoment6
private theorem edgePrimaryMoment7 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (168+k))=450784213914 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix7 : (∑ k∈Finset.range 192,edgePrimaryMomentSlice k)=3922780371600 :=
  join edgePrimaryMomentSlice 168 24 3471996157686 450784213914 edgePrimaryMomentPrefix6 edgePrimaryMoment7
private theorem edgePrimaryMoment8 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (192+k))=439888426890 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix8 : (∑ k∈Finset.range 216,edgePrimaryMomentSlice k)=4362668798490 :=
  join edgePrimaryMomentSlice 192 24 3922780371600 439888426890 edgePrimaryMomentPrefix7 edgePrimaryMoment8
private theorem edgePrimaryMoment9 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (216+k))=429127817850 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix9 : (∑ k∈Finset.range 240,edgePrimaryMomentSlice k)=4791796616340 :=
  join edgePrimaryMomentSlice 216 24 4362668798490 429127817850 edgePrimaryMomentPrefix8 edgePrimaryMoment9
private theorem edgePrimaryMoment10 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (240+k))=418502055018 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix10 : (∑ k∈Finset.range 264,edgePrimaryMomentSlice k)=5210298671358 :=
  join edgePrimaryMomentSlice 240 24 4791796616340 418502055018 edgePrimaryMomentPrefix9 edgePrimaryMoment10
private theorem edgePrimaryMoment11 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (264+k))=408010806618 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix11 : (∑ k∈Finset.range 288,edgePrimaryMomentSlice k)=5618309477976 :=
  join edgePrimaryMomentSlice 264 24 5210298671358 408010806618 edgePrimaryMomentPrefix10 edgePrimaryMoment11
private theorem edgePrimaryMoment12 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (288+k))=397653740874 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix12 : (∑ k∈Finset.range 312,edgePrimaryMomentSlice k)=6015963218850 :=
  join edgePrimaryMomentSlice 288 24 5618309477976 397653740874 edgePrimaryMomentPrefix11 edgePrimaryMoment12
private theorem edgePrimaryMoment13 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (312+k))=387430526010 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix13 : (∑ k∈Finset.range 336,edgePrimaryMomentSlice k)=6403393744860 :=
  join edgePrimaryMomentSlice 312 24 6015963218850 387430526010 edgePrimaryMomentPrefix12 edgePrimaryMoment13
private theorem edgePrimaryMoment14 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (336+k))=377340830250 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix14 : (∑ k∈Finset.range 360,edgePrimaryMomentSlice k)=6780734575110 :=
  join edgePrimaryMomentSlice 336 24 6403393744860 377340830250 edgePrimaryMomentPrefix13 edgePrimaryMoment14
private theorem edgePrimaryMoment15 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (360+k))=367384321818 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix15 : (∑ k∈Finset.range 384,edgePrimaryMomentSlice k)=7148118896928 :=
  join edgePrimaryMomentSlice 360 24 6780734575110 367384321818 edgePrimaryMomentPrefix14 edgePrimaryMoment15
private theorem edgePrimaryMoment16 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (384+k))=357560668938 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix16 : (∑ k∈Finset.range 408,edgePrimaryMomentSlice k)=7505679565866 :=
  join edgePrimaryMomentSlice 384 24 7148118896928 357560668938 edgePrimaryMomentPrefix15 edgePrimaryMoment16
private theorem edgePrimaryMoment17 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (408+k))=347869539834 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix17 : (∑ k∈Finset.range 432,edgePrimaryMomentSlice k)=7853549105700 :=
  join edgePrimaryMomentSlice 408 24 7505679565866 347869539834 edgePrimaryMomentPrefix16 edgePrimaryMoment17
private theorem edgePrimaryMoment18 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (432+k))=338310602730 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix18 : (∑ k∈Finset.range 456,edgePrimaryMomentSlice k)=8191859708430 :=
  join edgePrimaryMomentSlice 432 24 7853549105700 338310602730 edgePrimaryMomentPrefix17 edgePrimaryMoment18
private theorem edgePrimaryMoment19 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (456+k))=328883525850 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix19 : (∑ k∈Finset.range 480,edgePrimaryMomentSlice k)=8520743234280 :=
  join edgePrimaryMomentSlice 456 24 8191859708430 328883525850 edgePrimaryMomentPrefix18 edgePrimaryMoment19
private theorem edgePrimaryMoment20 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (480+k))=319587977418 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix20 : (∑ k∈Finset.range 504,edgePrimaryMomentSlice k)=8840331211698 :=
  join edgePrimaryMomentSlice 480 24 8520743234280 319587977418 edgePrimaryMomentPrefix19 edgePrimaryMoment20
private theorem edgePrimaryMoment21 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (504+k))=310423625658 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix21 : (∑ k∈Finset.range 528,edgePrimaryMomentSlice k)=9150754837356 :=
  join edgePrimaryMomentSlice 504 24 8840331211698 310423625658 edgePrimaryMomentPrefix20 edgePrimaryMoment21
private theorem edgePrimaryMoment22 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (528+k))=301390138794 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix22 : (∑ k∈Finset.range 552,edgePrimaryMomentSlice k)=9452144976150 :=
  join edgePrimaryMomentSlice 528 24 9150754837356 301390138794 edgePrimaryMomentPrefix21 edgePrimaryMoment22
private theorem edgePrimaryMoment23 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (552+k))=292487185050 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix23 : (∑ k∈Finset.range 576,edgePrimaryMomentSlice k)=9744632161200 :=
  join edgePrimaryMomentSlice 552 24 9452144976150 292487185050 edgePrimaryMomentPrefix22 edgePrimaryMoment23
private theorem edgePrimaryMoment24 : (∑ k∈Finset.range 24,edgePrimaryMomentSlice (576+k))=283714432650 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix24 : (∑ k∈Finset.range 600,edgePrimaryMomentSlice k)=10028346593850 :=
  join edgePrimaryMomentSlice 576 24 9744632161200 283714432650 edgePrimaryMomentPrefix23 edgePrimaryMoment24
private theorem edgePrimaryMoment25 : (∑ k∈Finset.range 13,edgePrimaryMomentSlice (600+k))=144336891275 := by
  decide +kernel
private theorem edgePrimaryMomentPrefix25 : (∑ k∈Finset.range 613,edgePrimaryMomentSlice k)=10172683485125 :=
  join edgePrimaryMomentSlice 600 13 10028346593850 144336891275 edgePrimaryMomentPrefix24 edgePrimaryMoment25
private theorem edgePrimaryMoment : localMoment 2920 612=10172683485125 := edgePrimaryMomentPrefix25
private theorem edgePrimaryRank : rankKerD 2920 612=4714684126 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def edgeAuxiliaryMomentSlice (q : ℕ) : ℕ :=
  let n := 2918-q
  basic q n+(if q+1≤611 then basic (q+1) n else 0)+
    (if q+2≤611 then high q n (611-q+1-2) else 0)
private theorem edgeAuxiliaryMoment0 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (0+k))=529631009714 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix0 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice k)=529631009714 :=
  by simpa only [Nat.zero_add] using edgeAuxiliaryMoment0
private theorem edgeAuxiliaryMoment1 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (24+k))=517798151330 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix1 : (∑ k∈Finset.range 48,edgeAuxiliaryMomentSlice k)=1047429161044 :=
  join edgeAuxiliaryMomentSlice 24 24 529631009714 517798151330 edgeAuxiliaryMomentPrefix0 edgeAuxiliaryMoment1
private theorem edgeAuxiliaryMoment2 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (48+k))=506102682770 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix2 : (∑ k∈Finset.range 72,edgeAuxiliaryMomentSlice k)=1553531843814 :=
  join edgeAuxiliaryMomentSlice 48 24 1047429161044 506102682770 edgeAuxiliaryMomentPrefix1 edgeAuxiliaryMoment2
private theorem edgeAuxiliaryMoment3 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (72+k))=494544272258 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix3 : (∑ k∈Finset.range 96,edgeAuxiliaryMomentSlice k)=2048076116072 :=
  join edgeAuxiliaryMomentSlice 72 24 1553531843814 494544272258 edgeAuxiliaryMomentPrefix2 edgeAuxiliaryMoment3
private theorem edgeAuxiliaryMoment4 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (96+k))=483122588018 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix4 : (∑ k∈Finset.range 120,edgeAuxiliaryMomentSlice k)=2531198704090 :=
  join edgeAuxiliaryMomentSlice 96 24 2048076116072 483122588018 edgeAuxiliaryMomentPrefix3 edgeAuxiliaryMoment4
private theorem edgeAuxiliaryMoment5 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (120+k))=471837298274 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix5 : (∑ k∈Finset.range 144,edgeAuxiliaryMomentSlice k)=3003036002364 :=
  join edgeAuxiliaryMomentSlice 120 24 2531198704090 471837298274 edgeAuxiliaryMomentPrefix4 edgeAuxiliaryMoment5
private theorem edgeAuxiliaryMoment6 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (144+k))=460688071250 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix6 : (∑ k∈Finset.range 168,edgeAuxiliaryMomentSlice k)=3463724073614 :=
  join edgeAuxiliaryMomentSlice 144 24 3003036002364 460688071250 edgeAuxiliaryMomentPrefix5 edgeAuxiliaryMoment6
private theorem edgeAuxiliaryMoment7 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (168+k))=449674575170 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix7 : (∑ k∈Finset.range 192,edgeAuxiliaryMomentSlice k)=3913398648784 :=
  join edgeAuxiliaryMomentSlice 168 24 3463724073614 449674575170 edgeAuxiliaryMomentPrefix6 edgeAuxiliaryMoment7
private theorem edgeAuxiliaryMoment8 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (192+k))=438796478258 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix8 : (∑ k∈Finset.range 216,edgeAuxiliaryMomentSlice k)=4352195127042 :=
  join edgeAuxiliaryMomentSlice 192 24 3913398648784 438796478258 edgeAuxiliaryMomentPrefix7 edgeAuxiliaryMoment8
private theorem edgeAuxiliaryMoment9 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (216+k))=428053448738 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix9 : (∑ k∈Finset.range 240,edgeAuxiliaryMomentSlice k)=4780248575780 :=
  join edgeAuxiliaryMomentSlice 216 24 4352195127042 428053448738 edgeAuxiliaryMomentPrefix8 edgeAuxiliaryMoment9
private theorem edgeAuxiliaryMoment10 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (240+k))=417445154834 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix10 : (∑ k∈Finset.range 264,edgeAuxiliaryMomentSlice k)=5197693730614 :=
  join edgeAuxiliaryMomentSlice 240 24 4780248575780 417445154834 edgeAuxiliaryMomentPrefix9 edgeAuxiliaryMoment10
private theorem edgeAuxiliaryMoment11 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (264+k))=406971264770 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix11 : (∑ k∈Finset.range 288,edgeAuxiliaryMomentSlice k)=5604664995384 :=
  join edgeAuxiliaryMomentSlice 264 24 5197693730614 406971264770 edgeAuxiliaryMomentPrefix10 edgeAuxiliaryMoment11
private theorem edgeAuxiliaryMoment12 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (288+k))=396631446770 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix12 : (∑ k∈Finset.range 312,edgeAuxiliaryMomentSlice k)=6001296442154 :=
  join edgeAuxiliaryMomentSlice 288 24 5604664995384 396631446770 edgeAuxiliaryMomentPrefix11 edgeAuxiliaryMoment12
private theorem edgeAuxiliaryMoment13 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (312+k))=386425369058 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix13 : (∑ k∈Finset.range 336,edgeAuxiliaryMomentSlice k)=6387721811212 :=
  join edgeAuxiliaryMomentSlice 312 24 6001296442154 386425369058 edgeAuxiliaryMomentPrefix12 edgeAuxiliaryMoment13
private theorem edgeAuxiliaryMoment14 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (336+k))=376352699858 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix14 : (∑ k∈Finset.range 360,edgeAuxiliaryMomentSlice k)=6764074511070 :=
  join edgeAuxiliaryMomentSlice 336 24 6387721811212 376352699858 edgeAuxiliaryMomentPrefix13 edgeAuxiliaryMoment14
private theorem edgeAuxiliaryMoment15 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (360+k))=366413107394 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix15 : (∑ k∈Finset.range 384,edgeAuxiliaryMomentSlice k)=7130487618464 :=
  join edgeAuxiliaryMomentSlice 360 24 6764074511070 366413107394 edgeAuxiliaryMomentPrefix14 edgeAuxiliaryMoment15
private theorem edgeAuxiliaryMoment16 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (384+k))=356606259890 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix16 : (∑ k∈Finset.range 408,edgeAuxiliaryMomentSlice k)=7487093878354 :=
  join edgeAuxiliaryMomentSlice 384 24 7130487618464 356606259890 edgeAuxiliaryMomentPrefix15 edgeAuxiliaryMoment16
private theorem edgeAuxiliaryMoment17 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (408+k))=346931825570 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix17 : (∑ k∈Finset.range 432,edgeAuxiliaryMomentSlice k)=7834025703924 :=
  join edgeAuxiliaryMomentSlice 408 24 7487093878354 346931825570 edgeAuxiliaryMomentPrefix16 edgeAuxiliaryMoment17
private theorem edgeAuxiliaryMoment18 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (432+k))=337389472658 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix18 : (∑ k∈Finset.range 456,edgeAuxiliaryMomentSlice k)=8171415176582 :=
  join edgeAuxiliaryMomentSlice 432 24 7834025703924 337389472658 edgeAuxiliaryMomentPrefix17 edgeAuxiliaryMoment18
private theorem edgeAuxiliaryMoment19 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (456+k))=327978869378 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix19 : (∑ k∈Finset.range 480,edgeAuxiliaryMomentSlice k)=8499394045960 :=
  join edgeAuxiliaryMomentSlice 456 24 8171415176582 327978869378 edgeAuxiliaryMomentPrefix18 edgeAuxiliaryMoment19
private theorem edgeAuxiliaryMoment20 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (480+k))=318699683954 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix20 : (∑ k∈Finset.range 504,edgeAuxiliaryMomentSlice k)=8818093729914 :=
  join edgeAuxiliaryMomentSlice 480 24 8499394045960 318699683954 edgeAuxiliaryMomentPrefix19 edgeAuxiliaryMoment20
private theorem edgeAuxiliaryMoment21 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (504+k))=309551584610 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix21 : (∑ k∈Finset.range 528,edgeAuxiliaryMomentSlice k)=9127645314524 :=
  join edgeAuxiliaryMomentSlice 504 24 8818093729914 309551584610 edgeAuxiliaryMomentPrefix20 edgeAuxiliaryMoment21
private theorem edgeAuxiliaryMoment22 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (528+k))=300534239570 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix22 : (∑ k∈Finset.range 552,edgeAuxiliaryMomentSlice k)=9428179554094 :=
  join edgeAuxiliaryMomentSlice 528 24 9127645314524 300534239570 edgeAuxiliaryMomentPrefix21 edgeAuxiliaryMoment22
private theorem edgeAuxiliaryMoment23 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (552+k))=291647317058 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix23 : (∑ k∈Finset.range 576,edgeAuxiliaryMomentSlice k)=9719826871152 :=
  join edgeAuxiliaryMomentSlice 552 24 9428179554094 291647317058 edgeAuxiliaryMomentPrefix22 edgeAuxiliaryMoment23
private theorem edgeAuxiliaryMoment24 : (∑ k∈Finset.range 24,edgeAuxiliaryMomentSlice (576+k))=282890485298 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix24 : (∑ k∈Finset.range 600,edgeAuxiliaryMomentSlice k)=10002717356450 :=
  join edgeAuxiliaryMomentSlice 576 24 9719826871152 282890485298 edgeAuxiliaryMomentPrefix23 edgeAuxiliaryMoment24
private theorem edgeAuxiliaryMoment25 : (∑ k∈Finset.range 12,edgeAuxiliaryMomentSlice (600+k))=132486602357 := by
  decide +kernel
private theorem edgeAuxiliaryMomentPrefix25 : (∑ k∈Finset.range 612,edgeAuxiliaryMomentSlice k)=10135203958807 :=
  join edgeAuxiliaryMomentSlice 600 12 10002717356450 132486602357 edgeAuxiliaryMomentPrefix24 edgeAuxiliaryMoment25
private theorem edgeAuxiliaryMoment : localMoment 2918 611=10135203958807 := edgeAuxiliaryMomentPrefix25
private theorem edgeAuxiliaryRank : rankKerD 2918 611=4700987715 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel


private theorem edge_literal (q H h : ℕ) (hq : q=1 ∨ q=2)
    (ht : H≤106*q) (hh : 5*q+h≤H) :
    2097152*(4714684126*(57714415*q+1)+606912*(57714415*q+612*H+1))+
      10751785813563259*(57714415*q-H+1)+q*32545031349720096505+h*7079199149867215+2097152*(q*10135203958807) <
    10781782629683450*(57714415*q+1)+2097152*(4700987715*(57714415*q-H+1))+
      q*32432750471524336145+h*7031418109418045+2097152*(q*10172683485125) := by
  have hT : H≤57714415*q := by omega
  have zt : (H:ℤ)≤106*(q:ℤ) := by exact_mod_cast ht
  have zh : 5*(q:ℤ)+h≤H := by exact_mod_cast hh
  have zq : (1:ℤ)≤q := by omega
  apply Int.ofNat_lt.mp
  push_cast [Nat.cast_sub hT]
  linarith only [zt,zh,zq]

theorem edge_endpoint (q H h : ℕ) (hq : q=1 ∨ q=2)
    (ht : H≤106*q) (hh : 5*q+h≤H) :
    EndpointFee 2097152 1048575 8924972267 5510000 612 q (57714415*q) H 2920 218 7794 201005 h :=
  receipts 2097152 1048575 8924972267 5510000 612 q (57714415*q) H 2920 218 7794 201005 h
    8919462267 611 2918 7790 (by decide) (by decide) (by decide) (by decide)
    (sv:=10781782629683450) (cv:=10751785813563259) (sg:=32545031349720096505) (cg:=32432750471524336145) (sp:=7079199149867215) (cp:=7031418109418045) (rp:=4714684126) (ra:=4700987715) (pm:=10172683485125) (am:=10135203958807)
    edgeSourceSize edgeSourceGrade edgeSourcePower edgeCofactorSize
    edgeCofactorGrade edgeCofactorPower edgePrimaryMoment edgePrimaryRank
    edgeAuxiliaryMoment edgeAuxiliaryRank (edge_literal q H h hq ht hh)
end ProximityPrize.SubmissionBinaryLower.B6407ShearEdge
