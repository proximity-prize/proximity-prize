import ProximityPrize.SubmissionBinaryLower.ZeroP0P64Numbers06407
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ShearHeight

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

private def heightSourceSizeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityShear 1048575 8924972267 612 7794 201011 k r
private theorem heightSourceSize0 : (∑ k∈Finset.range 24,heightSourceSizeSlice (0+k))=451481512961800 := by
  decide +kernel
private theorem heightSourceSizePrefix0 : (∑ k∈Finset.range 24,heightSourceSizeSlice k)=451481512961800 :=
  by simpa only [Nat.zero_add] using heightSourceSize0
private theorem heightSourceSize1 : (∑ k∈Finset.range 24,heightSourceSizeSlice (24+k))=449126116886728 := by
  decide +kernel
private theorem heightSourceSizePrefix1 : (∑ k∈Finset.range 48,heightSourceSizeSlice k)=900607629848528 :=
  join heightSourceSizeSlice 24 24 451481512961800 449126116886728 heightSourceSizePrefix0 heightSourceSize1
private theorem heightSourceSize2 : (∑ k∈Finset.range 24,heightSourceSizeSlice (48+k))=446769331423624 := by
  decide +kernel
private theorem heightSourceSizePrefix2 : (∑ k∈Finset.range 72,heightSourceSizeSlice k)=1347376961272152 :=
  join heightSourceSizeSlice 48 24 900607629848528 446769331423624 heightSourceSizePrefix1 heightSourceSize2
private theorem heightSourceSize3 : (∑ k∈Finset.range 24,heightSourceSizeSlice (72+k))=444411156572488 := by
  decide +kernel
private theorem heightSourceSizePrefix3 : (∑ k∈Finset.range 96,heightSourceSizeSlice k)=1791788117844640 :=
  join heightSourceSizeSlice 72 24 1347376961272152 444411156572488 heightSourceSizePrefix2 heightSourceSize3
private theorem heightSourceSize4 : (∑ k∈Finset.range 24,heightSourceSizeSlice (96+k))=442051592333320 := by
  decide +kernel
private theorem heightSourceSizePrefix4 : (∑ k∈Finset.range 120,heightSourceSizeSlice k)=2233839710177960 :=
  join heightSourceSizeSlice 96 24 1791788117844640 442051592333320 heightSourceSizePrefix3 heightSourceSize4
private theorem heightSourceSize5 : (∑ k∈Finset.range 24,heightSourceSizeSlice (120+k))=439690638706120 := by
  decide +kernel
private theorem heightSourceSizePrefix5 : (∑ k∈Finset.range 144,heightSourceSizeSlice k)=2673530348884080 :=
  join heightSourceSizeSlice 120 24 2233839710177960 439690638706120 heightSourceSizePrefix4 heightSourceSize5
private theorem heightSourceSize6 : (∑ k∈Finset.range 24,heightSourceSizeSlice (144+k))=437328295690888 := by
  decide +kernel
private theorem heightSourceSizePrefix6 : (∑ k∈Finset.range 168,heightSourceSizeSlice k)=3110858644574968 :=
  join heightSourceSizeSlice 144 24 2673530348884080 437328295690888 heightSourceSizePrefix5 heightSourceSize6
private theorem heightSourceSize7 : (∑ k∈Finset.range 24,heightSourceSizeSlice (168+k))=434964563287624 := by
  decide +kernel
private theorem heightSourceSizePrefix7 : (∑ k∈Finset.range 192,heightSourceSizeSlice k)=3545823207862592 :=
  join heightSourceSizeSlice 168 24 3110858644574968 434964563287624 heightSourceSizePrefix6 heightSourceSize7
private theorem heightSourceSize8 : (∑ k∈Finset.range 24,heightSourceSizeSlice (192+k))=432599441496328 := by
  decide +kernel
private theorem heightSourceSizePrefix8 : (∑ k∈Finset.range 216,heightSourceSizeSlice k)=3978422649358920 :=
  join heightSourceSizeSlice 192 24 3545823207862592 432599441496328 heightSourceSizePrefix7 heightSourceSize8
private theorem heightSourceSize9 : (∑ k∈Finset.range 24,heightSourceSizeSlice (216+k))=430232930317000 := by
  decide +kernel
private theorem heightSourceSizePrefix9 : (∑ k∈Finset.range 240,heightSourceSizeSlice k)=4408655579675920 :=
  join heightSourceSizeSlice 216 24 3978422649358920 430232930317000 heightSourceSizePrefix8 heightSourceSize9
private theorem heightSourceSize10 : (∑ k∈Finset.range 24,heightSourceSizeSlice (240+k))=427865029749640 := by
  decide +kernel
private theorem heightSourceSizePrefix10 : (∑ k∈Finset.range 264,heightSourceSizeSlice k)=4836520609425560 :=
  join heightSourceSizeSlice 240 24 4408655579675920 427865029749640 heightSourceSizePrefix9 heightSourceSize10
private theorem heightSourceSize11 : (∑ k∈Finset.range 24,heightSourceSizeSlice (264+k))=425495739794248 := by
  decide +kernel
private theorem heightSourceSizePrefix11 : (∑ k∈Finset.range 288,heightSourceSizeSlice k)=5262016349219808 :=
  join heightSourceSizeSlice 264 24 4836520609425560 425495739794248 heightSourceSizePrefix10 heightSourceSize11
private theorem heightSourceSize12 : (∑ k∈Finset.range 24,heightSourceSizeSlice (288+k))=423125060450824 := by
  decide +kernel
private theorem heightSourceSizePrefix12 : (∑ k∈Finset.range 312,heightSourceSizeSlice k)=5685141409670632 :=
  join heightSourceSizeSlice 288 24 5262016349219808 423125060450824 heightSourceSizePrefix11 heightSourceSize12
private theorem heightSourceSize13 : (∑ k∈Finset.range 24,heightSourceSizeSlice (312+k))=420752991719368 := by
  decide +kernel
private theorem heightSourceSizePrefix13 : (∑ k∈Finset.range 336,heightSourceSizeSlice k)=6105894401390000 :=
  join heightSourceSizeSlice 312 24 5685141409670632 420752991719368 heightSourceSizePrefix12 heightSourceSize13
private theorem heightSourceSize14 : (∑ k∈Finset.range 24,heightSourceSizeSlice (336+k))=418379533599880 := by
  decide +kernel
private theorem heightSourceSizePrefix14 : (∑ k∈Finset.range 360,heightSourceSizeSlice k)=6524273934989880 :=
  join heightSourceSizeSlice 336 24 6105894401390000 418379533599880 heightSourceSizePrefix13 heightSourceSize14
private theorem heightSourceSize15 : (∑ k∈Finset.range 24,heightSourceSizeSlice (360+k))=416004686092360 := by
  decide +kernel
private theorem heightSourceSizePrefix15 : (∑ k∈Finset.range 384,heightSourceSizeSlice k)=6940278621082240 :=
  join heightSourceSizeSlice 360 24 6524273934989880 416004686092360 heightSourceSizePrefix14 heightSourceSize15
private theorem heightSourceSize16 : (∑ k∈Finset.range 24,heightSourceSizeSlice (384+k))=413628449196808 := by
  decide +kernel
private theorem heightSourceSizePrefix16 : (∑ k∈Finset.range 408,heightSourceSizeSlice k)=7353907070279048 :=
  join heightSourceSizeSlice 384 24 6940278621082240 413628449196808 heightSourceSizePrefix15 heightSourceSize16
private theorem heightSourceSize17 : (∑ k∈Finset.range 24,heightSourceSizeSlice (408+k))=411250822913224 := by
  decide +kernel
private theorem heightSourceSizePrefix17 : (∑ k∈Finset.range 432,heightSourceSizeSlice k)=7765157893192272 :=
  join heightSourceSizeSlice 408 24 7353907070279048 411250822913224 heightSourceSizePrefix16 heightSourceSize17
private theorem heightSourceSize18 : (∑ k∈Finset.range 24,heightSourceSizeSlice (432+k))=408871807241608 := by
  decide +kernel
private theorem heightSourceSizePrefix18 : (∑ k∈Finset.range 456,heightSourceSizeSlice k)=8174029700433880 :=
  join heightSourceSizeSlice 432 24 7765157893192272 408871807241608 heightSourceSizePrefix17 heightSourceSize18
private theorem heightSourceSize19 : (∑ k∈Finset.range 24,heightSourceSizeSlice (456+k))=406491402181960 := by
  decide +kernel
private theorem heightSourceSizePrefix19 : (∑ k∈Finset.range 480,heightSourceSizeSlice k)=8580521102615840 :=
  join heightSourceSizeSlice 456 24 8174029700433880 406491402181960 heightSourceSizePrefix18 heightSourceSize19
private theorem heightSourceSize20 : (∑ k∈Finset.range 24,heightSourceSizeSlice (480+k))=404109607734280 := by
  decide +kernel
private theorem heightSourceSizePrefix20 : (∑ k∈Finset.range 504,heightSourceSizeSlice k)=8984630710350120 :=
  join heightSourceSizeSlice 480 24 8580521102615840 404109607734280 heightSourceSizePrefix19 heightSourceSize20
private theorem heightSourceSize21 : (∑ k∈Finset.range 24,heightSourceSizeSlice (504+k))=401726423898568 := by
  decide +kernel
private theorem heightSourceSizePrefix21 : (∑ k∈Finset.range 528,heightSourceSizeSlice k)=9386357134248688 :=
  join heightSourceSizeSlice 504 24 8984630710350120 401726423898568 heightSourceSizePrefix20 heightSourceSize21
private theorem heightSourceSize22 : (∑ k∈Finset.range 24,heightSourceSizeSlice (528+k))=399341850674824 := by
  decide +kernel
private theorem heightSourceSizePrefix22 : (∑ k∈Finset.range 552,heightSourceSizeSlice k)=9785698984923512 :=
  join heightSourceSizeSlice 528 24 9386357134248688 399341850674824 heightSourceSizePrefix21 heightSourceSize22
private theorem heightSourceSize23 : (∑ k∈Finset.range 24,heightSourceSizeSlice (552+k))=396955888063048 := by
  decide +kernel
private theorem heightSourceSizePrefix23 : (∑ k∈Finset.range 576,heightSourceSizeSlice k)=10182654872986560 :=
  join heightSourceSizeSlice 552 24 9785698984923512 396955888063048 heightSourceSizePrefix22 heightSourceSize23
private theorem heightSourceSize24 : (∑ k∈Finset.range 24,heightSourceSizeSlice (576+k))=394568536063240 := by
  decide +kernel
private theorem heightSourceSizePrefix24 : (∑ k∈Finset.range 600,heightSourceSizeSlice k)=10577223409049800 :=
  join heightSourceSizeSlice 576 24 10182654872986560 394568536063240 heightSourceSizePrefix23 heightSourceSize24
private theorem heightSourceSize25 : (∑ k∈Finset.range 13,heightSourceSizeSlice (600+k))=204559105832551 := by
  decide +kernel
private theorem heightSourceSizePrefix25 : (∑ k∈Finset.range 613,heightSourceSizeSlice k)=10781782514882351 :=
  join heightSourceSizeSlice 600 13 10577223409049800 204559105832551 heightSourceSizePrefix24 heightSourceSize25
private theorem heightSourceSizeFast : fastShearCount 1048575 8924972267 612 7794 201011=10781782514882351 := heightSourceSizePrefix25
private theorem heightSourceSize : shearCount 1048575 8924972267 612 7794 201011=10781782514882351 :=
  (fastShearCount_eq 1048575 8924972267 612 7794 201011 (by decide)).trans heightSourceSizeFast

private def heightSourceGradeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 8924972267 612 7794 201011 k r 1 0
private theorem heightSourceGrade0 : (∑ k∈Finset.range 24,heightSourceGradeSlice (0+k))=1267962853648389560 := by
  decide +kernel
private theorem heightSourceGradePrefix0 : (∑ k∈Finset.range 24,heightSourceGradeSlice k)=1267962853648389560 :=
  by simpa only [Nat.zero_add] using heightSourceGrade0
private theorem heightSourceGrade1 : (∑ k∈Finset.range 24,heightSourceGradeSlice (24+k))=1269530416427053784 := by
  decide +kernel
private theorem heightSourceGradePrefix1 : (∑ k∈Finset.range 48,heightSourceGradeSlice k)=2537493270075443344 :=
  join heightSourceGradeSlice 24 24 1267962853648389560 1269530416427053784 heightSourceGradePrefix0 heightSourceGrade1
private theorem heightSourceGrade2 : (∑ k∈Finset.range 24,heightSourceGradeSlice (48+k))=1270974057958480376 := by
  decide +kernel
private theorem heightSourceGradePrefix2 : (∑ k∈Finset.range 72,heightSourceGradeSlice k)=3808467328033923720 :=
  join heightSourceGradeSlice 48 24 2537493270075443344 1270974057958480376 heightSourceGradePrefix1 heightSourceGrade2
private theorem heightSourceGrade3 : (∑ k∈Finset.range 24,heightSourceGradeSlice (72+k))=1272293711552043800 := by
  decide +kernel
private theorem heightSourceGradePrefix3 : (∑ k∈Finset.range 96,heightSourceGradeSlice k)=5080761039585967520 :=
  join heightSourceGradeSlice 72 24 3808467328033923720 1272293711552043800 heightSourceGradePrefix2 heightSourceGrade3
private theorem heightSourceGrade4 : (∑ k∈Finset.range 24,heightSourceGradeSlice (96+k))=1273489310517118520 := by
  decide +kernel
private theorem heightSourceGradePrefix4 : (∑ k∈Finset.range 120,heightSourceGradeSlice k)=6354250350103086040 :=
  join heightSourceGradeSlice 96 24 5080761039585967520 1273489310517118520 heightSourceGradePrefix3 heightSourceGrade4
private theorem heightSourceGrade5 : (∑ k∈Finset.range 24,heightSourceGradeSlice (120+k))=1274560788163079000 := by
  decide +kernel
private theorem heightSourceGradePrefix5 : (∑ k∈Finset.range 144,heightSourceGradeSlice k)=7628811138266165040 :=
  join heightSourceGradeSlice 120 24 6354250350103086040 1274560788163079000 heightSourceGradePrefix4 heightSourceGrade5
private theorem heightSourceGrade6 : (∑ k∈Finset.range 24,heightSourceGradeSlice (144+k))=1275508077799299704 := by
  decide +kernel
private theorem heightSourceGradePrefix6 : (∑ k∈Finset.range 168,heightSourceGradeSlice k)=8904319216065464744 :=
  join heightSourceGradeSlice 144 24 7628811138266165040 1275508077799299704 heightSourceGradePrefix5 heightSourceGrade6
private theorem heightSourceGrade7 : (∑ k∈Finset.range 24,heightSourceGradeSlice (168+k))=1276331112735155096 := by
  decide +kernel
private theorem heightSourceGradePrefix7 : (∑ k∈Finset.range 192,heightSourceGradeSlice k)=10180650328800619840 :=
  join heightSourceGradeSlice 168 24 8904319216065464744 1276331112735155096 heightSourceGradePrefix6 heightSourceGrade7
private theorem heightSourceGrade8 : (∑ k∈Finset.range 24,heightSourceGradeSlice (192+k))=1277029826280019640 := by
  decide +kernel
private theorem heightSourceGradePrefix8 : (∑ k∈Finset.range 216,heightSourceGradeSlice k)=11457680155080639480 :=
  join heightSourceGradeSlice 192 24 10180650328800619840 1277029826280019640 heightSourceGradePrefix7 heightSourceGrade8
private theorem heightSourceGrade9 : (∑ k∈Finset.range 24,heightSourceGradeSlice (216+k))=1277604151743267800 := by
  decide +kernel
private theorem heightSourceGradePrefix9 : (∑ k∈Finset.range 240,heightSourceGradeSlice k)=12735284306823907280 :=
  join heightSourceGradeSlice 216 24 11457680155080639480 1277604151743267800 heightSourceGradePrefix8 heightSourceGrade9
private theorem heightSourceGrade10 : (∑ k∈Finset.range 24,heightSourceGradeSlice (240+k))=1278054022434274040 := by
  decide +kernel
private theorem heightSourceGradePrefix10 : (∑ k∈Finset.range 264,heightSourceGradeSlice k)=14013338329258181320 :=
  join heightSourceGradeSlice 240 24 12735284306823907280 1278054022434274040 heightSourceGradePrefix9 heightSourceGrade10
private theorem heightSourceGrade11 : (∑ k∈Finset.range 24,heightSourceGradeSlice (264+k))=1278379371662412824 := by
  decide +kernel
private theorem heightSourceGradePrefix11 : (∑ k∈Finset.range 288,heightSourceGradeSlice k)=15291717700920594144 :=
  join heightSourceGradeSlice 264 24 14013338329258181320 1278379371662412824 heightSourceGradePrefix10 heightSourceGrade11
private theorem heightSourceGrade12 : (∑ k∈Finset.range 24,heightSourceGradeSlice (288+k))=1278580132737058616 := by
  decide +kernel
private theorem heightSourceGradePrefix12 : (∑ k∈Finset.range 312,heightSourceGradeSlice k)=16570297833657652760 :=
  join heightSourceGradeSlice 288 24 15291717700920594144 1278580132737058616 heightSourceGradePrefix11 heightSourceGrade12
private theorem heightSourceGrade13 : (∑ k∈Finset.range 24,heightSourceGradeSlice (312+k))=1278656238967585880 := by
  decide +kernel
private theorem heightSourceGradePrefix13 : (∑ k∈Finset.range 336,heightSourceGradeSlice k)=17848954072625238640 :=
  join heightSourceGradeSlice 312 24 16570297833657652760 1278656238967585880 heightSourceGradePrefix12 heightSourceGrade13
private theorem heightSourceGrade14 : (∑ k∈Finset.range 24,heightSourceGradeSlice (336+k))=1278607623663369080 := by
  decide +kernel
private theorem heightSourceGradePrefix14 : (∑ k∈Finset.range 360,heightSourceGradeSlice k)=19127561696288607720 :=
  join heightSourceGradeSlice 336 24 17848954072625238640 1278607623663369080 heightSourceGradePrefix13 heightSourceGrade14
private theorem heightSourceGrade15 : (∑ k∈Finset.range 24,heightSourceGradeSlice (360+k))=1278434220133782680 := by
  decide +kernel
private theorem heightSourceGradePrefix15 : (∑ k∈Finset.range 384,heightSourceGradeSlice k)=20405995916422390400 :=
  join heightSourceGradeSlice 360 24 19127561696288607720 1278434220133782680 heightSourceGradePrefix14 heightSourceGrade15
private theorem heightSourceGrade16 : (∑ k∈Finset.range 24,heightSourceGradeSlice (384+k))=1278135961688201144 := by
  decide +kernel
private theorem heightSourceGradePrefix16 : (∑ k∈Finset.range 408,heightSourceGradeSlice k)=21684131878110591544 :=
  join heightSourceGradeSlice 384 24 20405995916422390400 1278135961688201144 heightSourceGradePrefix15 heightSourceGrade16
private theorem heightSourceGrade17 : (∑ k∈Finset.range 24,heightSourceGradeSlice (408+k))=1277712781635998936 := by
  decide +kernel
private theorem heightSourceGradePrefix17 : (∑ k∈Finset.range 432,heightSourceGradeSlice k)=22961844659746590480 :=
  join heightSourceGradeSlice 408 24 21684131878110591544 1277712781635998936 heightSourceGradePrefix16 heightSourceGrade17
private theorem heightSourceGrade18 : (∑ k∈Finset.range 24,heightSourceGradeSlice (432+k))=1277164613286550520 := by
  decide +kernel
private theorem heightSourceGradePrefix18 : (∑ k∈Finset.range 456,heightSourceGradeSlice k)=24239009273033141000 :=
  join heightSourceGradeSlice 432 24 22961844659746590480 1277164613286550520 heightSourceGradePrefix17 heightSourceGrade18
private theorem heightSourceGrade19 : (∑ k∈Finset.range 24,heightSourceGradeSlice (456+k))=1276491389949230360 := by
  decide +kernel
private theorem heightSourceGradePrefix19 : (∑ k∈Finset.range 480,heightSourceGradeSlice k)=25515500662982371360 :=
  join heightSourceGradeSlice 456 24 24239009273033141000 1276491389949230360 heightSourceGradePrefix18 heightSourceGrade19
private theorem heightSourceGrade20 : (∑ k∈Finset.range 24,heightSourceGradeSlice (480+k))=1275693044933412920 := by
  decide +kernel
private theorem heightSourceGradePrefix20 : (∑ k∈Finset.range 504,heightSourceGradeSlice k)=26791193707915784280 :=
  join heightSourceGradeSlice 480 24 25515500662982371360 1275693044933412920 heightSourceGradePrefix19 heightSourceGrade20
private theorem heightSourceGrade21 : (∑ k∈Finset.range 24,heightSourceGradeSlice (504+k))=1274769511548472664 := by
  decide +kernel
private theorem heightSourceGradePrefix21 : (∑ k∈Finset.range 528,heightSourceGradeSlice k)=28065963219464256944 :=
  join heightSourceGradeSlice 504 24 26791193707915784280 1274769511548472664 heightSourceGradePrefix20 heightSourceGrade21
private theorem heightSourceGrade22 : (∑ k∈Finset.range 24,heightSourceGradeSlice (528+k))=1273720723103784056 := by
  decide +kernel
private theorem heightSourceGradePrefix22 : (∑ k∈Finset.range 552,heightSourceGradeSlice k)=29339683942568041000 :=
  join heightSourceGradeSlice 528 24 28065963219464256944 1273720723103784056 heightSourceGradePrefix21 heightSourceGrade22
private theorem heightSourceGrade23 : (∑ k∈Finset.range 24,heightSourceGradeSlice (552+k))=1272546612908721560 := by
  decide +kernel
private theorem heightSourceGradePrefix23 : (∑ k∈Finset.range 576,heightSourceGradeSlice k)=30612230555476762560 :=
  join heightSourceGradeSlice 552 24 29339683942568041000 1272546612908721560 heightSourceGradePrefix22 heightSourceGrade23
private theorem heightSourceGrade24 : (∑ k∈Finset.range 24,heightSourceGradeSlice (576+k))=1271247114272659640 := by
  decide +kernel
private theorem heightSourceGradePrefix24 : (∑ k∈Finset.range 600,heightSourceGradeSlice k)=31883477669749422200 :=
  join heightSourceGradeSlice 576 24 30612230555476762560 1271247114272659640 heightSourceGradePrefix23 heightSourceGrade24
private theorem heightSourceGrade25 : (∑ k∈Finset.range 13,heightSourceGradeSlice (600+k))=661552750080095534 := by
  decide +kernel
private theorem heightSourceGradePrefix25 : (∑ k∈Finset.range 613,heightSourceGradeSlice k)=32545030419829517734 :=
  join heightSourceGradeSlice 600 13 31883477669749422200 661552750080095534 heightSourceGradePrefix24 heightSourceGrade25
private theorem heightSourceGradeFast : fastGradedMoment 1048575 8924972267 612 7794 201011 1 0=32545030419829517734 := heightSourceGradePrefix25
private theorem heightSourceGrade : gradedMoment 1048575 8924972267 612 7794 201011 1 0=32545030419829517734 :=
  (fastGradedMoment_eq 1048575 8924972267 612 7794 201011 1 0 (by decide)).trans heightSourceGradeFast

private def heightSourcePowerSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 8924972267 612 7794 201011 k r 0 1
private theorem heightSourcePower0 : (∑ k∈Finset.range 24,heightSourcePowerSlice (0+k))=847991259636 := by
  decide +kernel
private theorem heightSourcePowerPrefix0 : (∑ k∈Finset.range 24,heightSourcePowerSlice k)=847991259636 :=
  by simpa only [Nat.zero_add] using heightSourcePower0
private theorem heightSourcePower1 : (∑ k∈Finset.range 24,heightSourcePowerSlice (24+k))=5806653352788 := by
  decide +kernel
private theorem heightSourcePowerPrefix1 : (∑ k∈Finset.range 48,heightSourcePowerSlice k)=6654644612424 :=
  join heightSourcePowerSlice 24 24 847991259636 5806653352788 heightSourcePowerPrefix0 heightSourcePower1
private theorem heightSourcePower2 : (∑ k∈Finset.range 24,heightSourcePowerSlice (48+k))=15343883924148 := by
  decide +kernel
private theorem heightSourcePowerPrefix2 : (∑ k∈Finset.range 72,heightSourcePowerSlice k)=21998528536572 :=
  join heightSourcePowerSlice 48 24 6654644612424 15343883924148 heightSourcePowerPrefix1 heightSourcePower2
private theorem heightSourcePower3 : (∑ k∈Finset.range 24,heightSourcePowerSlice (72+k))=29045100826644 := by
  decide +kernel
private theorem heightSourcePowerPrefix3 : (∑ k∈Finset.range 96,heightSourcePowerSlice k)=51043629363216 :=
  join heightSourcePowerSlice 72 24 21998528536572 29045100826644 heightSourcePowerPrefix2 heightSourcePower3
private theorem heightSourcePower4 : (∑ k∈Finset.range 24,heightSourcePowerSlice (96+k))=46495721913204 := by
  decide +kernel
private theorem heightSourcePowerPrefix4 : (∑ k∈Finset.range 120,heightSourcePowerSlice k)=97539351276420 :=
  join heightSourcePowerSlice 96 24 51043629363216 46495721913204 heightSourcePowerPrefix3 heightSourcePower4
private theorem heightSourcePower5 : (∑ k∈Finset.range 24,heightSourcePowerSlice (120+k))=67281165036756 := by
  decide +kernel
private theorem heightSourcePowerPrefix5 : (∑ k∈Finset.range 144,heightSourcePowerSlice k)=164820516313176 :=
  join heightSourcePowerSlice 120 24 97539351276420 67281165036756 heightSourcePowerPrefix4 heightSourcePower5
private theorem heightSourcePower6 : (∑ k∈Finset.range 24,heightSourcePowerSlice (144+k))=90986848050228 := by
  decide +kernel
private theorem heightSourcePowerPrefix6 : (∑ k∈Finset.range 168,heightSourcePowerSlice k)=255807364363404 :=
  join heightSourcePowerSlice 144 24 164820516313176 90986848050228 heightSourcePowerPrefix5 heightSourcePower6
private theorem heightSourcePower7 : (∑ k∈Finset.range 24,heightSourcePowerSlice (168+k))=117198188806548 := by
  decide +kernel
private theorem heightSourcePowerPrefix7 : (∑ k∈Finset.range 192,heightSourcePowerSlice k)=373005553169952 :=
  join heightSourcePowerSlice 168 24 255807364363404 117198188806548 heightSourcePowerPrefix6 heightSourcePower7
private theorem heightSourcePower8 : (∑ k∈Finset.range 24,heightSourcePowerSlice (192+k))=145500605158644 := by
  decide +kernel
private theorem heightSourcePowerPrefix8 : (∑ k∈Finset.range 216,heightSourcePowerSlice k)=518506158328596 :=
  join heightSourcePowerSlice 192 24 373005553169952 145500605158644 heightSourcePowerPrefix7 heightSourcePower8
private theorem heightSourcePower9 : (∑ k∈Finset.range 24,heightSourcePowerSlice (216+k))=175479514959444 := by
  decide +kernel
private theorem heightSourcePowerPrefix9 : (∑ k∈Finset.range 240,heightSourcePowerSlice k)=693985673288040 :=
  join heightSourcePowerSlice 216 24 518506158328596 175479514959444 heightSourcePowerPrefix8 heightSourcePower9
private theorem heightSourcePower10 : (∑ k∈Finset.range 24,heightSourcePowerSlice (240+k))=206720336061876 := by
  decide +kernel
private theorem heightSourcePowerPrefix10 : (∑ k∈Finset.range 264,heightSourcePowerSlice k)=900706009349916 :=
  join heightSourcePowerSlice 240 24 693985673288040 206720336061876 heightSourcePowerPrefix9 heightSourcePower10
private theorem heightSourcePower11 : (∑ k∈Finset.range 24,heightSourcePowerSlice (264+k))=238808486318868 := by
  decide +kernel
private theorem heightSourcePowerPrefix11 : (∑ k∈Finset.range 288,heightSourcePowerSlice k)=1139514495668784 :=
  join heightSourcePowerSlice 264 24 900706009349916 238808486318868 heightSourcePowerPrefix10 heightSourcePower11
private theorem heightSourcePower12 : (∑ k∈Finset.range 24,heightSourcePowerSlice (288+k))=271329383583348 := by
  decide +kernel
private theorem heightSourcePowerPrefix12 : (∑ k∈Finset.range 312,heightSourcePowerSlice k)=1410843879252132 :=
  join heightSourcePowerSlice 288 24 1139514495668784 271329383583348 heightSourcePowerPrefix11 heightSourcePower12
private theorem heightSourcePower13 : (∑ k∈Finset.range 24,heightSourcePowerSlice (312+k))=303868445708244 := by
  decide +kernel
private theorem heightSourcePowerPrefix13 : (∑ k∈Finset.range 336,heightSourcePowerSlice k)=1714712324960376 :=
  join heightSourcePowerSlice 312 24 1410843879252132 303868445708244 heightSourcePowerPrefix12 heightSourcePower13
private theorem heightSourcePower14 : (∑ k∈Finset.range 24,heightSourcePowerSlice (336+k))=336011090546484 := by
  decide +kernel
private theorem heightSourcePowerPrefix14 : (∑ k∈Finset.range 360,heightSourcePowerSlice k)=2050723415506860 :=
  join heightSourcePowerSlice 336 24 1714712324960376 336011090546484 heightSourcePowerPrefix13 heightSourcePower14
private theorem heightSourcePower15 : (∑ k∈Finset.range 24,heightSourcePowerSlice (360+k))=367342735950996 := by
  decide +kernel
private theorem heightSourcePowerPrefix15 : (∑ k∈Finset.range 384,heightSourcePowerSlice k)=2418066151457856 :=
  join heightSourcePowerSlice 360 24 2050723415506860 367342735950996 heightSourcePowerPrefix14 heightSourcePower15
private theorem heightSourcePower16 : (∑ k∈Finset.range 24,heightSourcePowerSlice (384+k))=397448799774708 := by
  decide +kernel
private theorem heightSourcePowerPrefix16 : (∑ k∈Finset.range 408,heightSourcePowerSlice k)=2815514951232564 :=
  join heightSourcePowerSlice 384 24 2418066151457856 397448799774708 heightSourcePowerPrefix15 heightSourcePower16
private theorem heightSourcePower17 : (∑ k∈Finset.range 24,heightSourcePowerSlice (408+k))=425914699870548 := by
  decide +kernel
private theorem heightSourcePowerPrefix17 : (∑ k∈Finset.range 432,heightSourcePowerSlice k)=3241429651103112 :=
  join heightSourcePowerSlice 408 24 2815514951232564 425914699870548 heightSourcePowerPrefix16 heightSourcePower17
private theorem heightSourcePower18 : (∑ k∈Finset.range 24,heightSourcePowerSlice (432+k))=452325854091444 := by
  decide +kernel
private theorem heightSourcePowerPrefix18 : (∑ k∈Finset.range 456,heightSourcePowerSlice k)=3693755505194556 :=
  join heightSourcePowerSlice 432 24 3241429651103112 452325854091444 heightSourcePowerPrefix17 heightSourcePower18
private theorem heightSourcePower19 : (∑ k∈Finset.range 24,heightSourcePowerSlice (456+k))=476267680290324 := by
  decide +kernel
private theorem heightSourcePowerPrefix19 : (∑ k∈Finset.range 480,heightSourcePowerSlice k)=4170023185484880 :=
  join heightSourcePowerSlice 456 24 3693755505194556 476267680290324 heightSourcePowerPrefix18 heightSourcePower19
private theorem heightSourcePower20 : (∑ k∈Finset.range 24,heightSourcePowerSlice (480+k))=497325596320116 := by
  decide +kernel
private theorem heightSourcePowerPrefix20 : (∑ k∈Finset.range 504,heightSourcePowerSlice k)=4667348781804996 :=
  join heightSourcePowerSlice 480 24 4170023185484880 497325596320116 heightSourcePowerPrefix19 heightSourcePower20
private theorem heightSourcePower21 : (∑ k∈Finset.range 24,heightSourcePowerSlice (504+k))=515085020033748 := by
  decide +kernel
private theorem heightSourcePowerPrefix21 : (∑ k∈Finset.range 528,heightSourcePowerSlice k)=5182433801838744 :=
  join heightSourcePowerSlice 504 24 4667348781804996 515085020033748 heightSourcePowerPrefix20 heightSourcePower21
private theorem heightSourcePower22 : (∑ k∈Finset.range 24,heightSourcePowerSlice (528+k))=529131369284148 := by
  decide +kernel
private theorem heightSourcePowerPrefix22 : (∑ k∈Finset.range 552,heightSourcePowerSlice k)=5711565171122892 :=
  join heightSourcePowerSlice 528 24 5182433801838744 529131369284148 heightSourcePowerPrefix21 heightSourcePower22
private theorem heightSourcePower23 : (∑ k∈Finset.range 24,heightSourcePowerSlice (552+k))=539050061924244 := by
  decide +kernel
private theorem heightSourcePowerPrefix23 : (∑ k∈Finset.range 576,heightSourcePowerSlice k)=6250615233047136 :=
  join heightSourcePowerSlice 552 24 5711565171122892 539050061924244 heightSourcePowerPrefix22 heightSourcePower23
private theorem heightSourcePower24 : (∑ k∈Finset.range 24,heightSourcePowerSlice (576+k))=544426515806964 := by
  decide +kernel
private theorem heightSourcePowerPrefix24 : (∑ k∈Finset.range 600,heightSourcePowerSlice k)=6795041748854100 :=
  join heightSourcePowerSlice 576 24 6250615233047136 544426515806964 heightSourcePowerPrefix23 heightSourcePower24
private theorem heightSourcePower25 : (∑ k∈Finset.range 13,heightSourcePowerSlice (600+k))=284122270199950 := by
  decide +kernel
private theorem heightSourcePowerPrefix25 : (∑ k∈Finset.range 613,heightSourcePowerSlice k)=7079164019054050 :=
  join heightSourcePowerSlice 600 13 6795041748854100 284122270199950 heightSourcePowerPrefix24 heightSourcePower25
private theorem heightSourcePowerFast : fastGradedMoment 1048575 8924972267 612 7794 201011 0 1=7079164019054050 := heightSourcePowerPrefix25
private theorem heightSourcePower : gradedMoment 1048575 8924972267 612 7794 201011 0 1=7079164019054050 :=
  (fastGradedMoment_eq 1048575 8924972267 612 7794 201011 0 1 (by decide)).trans heightSourcePowerFast

private def heightCofactorSizeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityShear 1048575 8919462267 611 7790 201011 k r
private theorem heightCofactorSize0 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (0+k))=450930761178760 := by
  decide +kernel
private theorem heightCofactorSizePrefix0 : (∑ k∈Finset.range 24,heightCofactorSizeSlice k)=450930761178760 :=
  by simpa only [Nat.zero_add] using heightCofactorSize0
private theorem heightCofactorSize1 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (24+k))=448576573060936 := by
  decide +kernel
private theorem heightCofactorSizePrefix1 : (∑ k∈Finset.range 48,heightCofactorSizeSlice k)=899507334239696 :=
  join heightCofactorSizeSlice 24 24 450930761178760 448576573060936 heightCofactorSizePrefix0 heightCofactorSize1
private theorem heightCofactorSize2 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (48+k))=446220995555080 := by
  decide +kernel
private theorem heightCofactorSizePrefix2 : (∑ k∈Finset.range 72,heightCofactorSizeSlice k)=1345728329794776 :=
  join heightCofactorSizeSlice 48 24 899507334239696 446220995555080 heightCofactorSizePrefix1 heightCofactorSize2
private theorem heightCofactorSize3 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (72+k))=443864028661192 := by
  decide +kernel
private theorem heightCofactorSizePrefix3 : (∑ k∈Finset.range 96,heightCofactorSizeSlice k)=1789592358455968 :=
  join heightCofactorSizeSlice 72 24 1345728329794776 443864028661192 heightCofactorSizePrefix2 heightCofactorSize3
private theorem heightCofactorSize4 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (96+k))=441505672379272 := by
  decide +kernel
private theorem heightCofactorSizePrefix4 : (∑ k∈Finset.range 120,heightCofactorSizeSlice k)=2231098030835240 :=
  join heightCofactorSizeSlice 96 24 1789592358455968 441505672379272 heightCofactorSizePrefix3 heightCofactorSize4
private theorem heightCofactorSize5 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (120+k))=439145926709320 := by
  decide +kernel
private theorem heightCofactorSizePrefix5 : (∑ k∈Finset.range 144,heightCofactorSizeSlice k)=2670243957544560 :=
  join heightCofactorSizeSlice 120 24 2231098030835240 439145926709320 heightCofactorSizePrefix4 heightCofactorSize5
private theorem heightCofactorSize6 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (144+k))=436784791651336 := by
  decide +kernel
private theorem heightCofactorSizePrefix6 : (∑ k∈Finset.range 168,heightCofactorSizeSlice k)=3107028749195896 :=
  join heightCofactorSizeSlice 144 24 2670243957544560 436784791651336 heightCofactorSizePrefix5 heightCofactorSize6
private theorem heightCofactorSize7 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (168+k))=434422267205320 := by
  decide +kernel
private theorem heightCofactorSizePrefix7 : (∑ k∈Finset.range 192,heightCofactorSizeSlice k)=3541451016401216 :=
  join heightCofactorSizeSlice 168 24 3107028749195896 434422267205320 heightCofactorSizePrefix6 heightCofactorSize7
private theorem heightCofactorSize8 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (192+k))=432058353371272 := by
  decide +kernel
private theorem heightCofactorSizePrefix8 : (∑ k∈Finset.range 216,heightCofactorSizeSlice k)=3973509369772488 :=
  join heightCofactorSizeSlice 192 24 3541451016401216 432058353371272 heightCofactorSizePrefix7 heightCofactorSize8
private theorem heightCofactorSize9 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (216+k))=429693050149192 := by
  decide +kernel
private theorem heightCofactorSizePrefix9 : (∑ k∈Finset.range 240,heightCofactorSizeSlice k)=4403202419921680 :=
  join heightCofactorSizeSlice 216 24 3973509369772488 429693050149192 heightCofactorSizePrefix8 heightCofactorSize9
private theorem heightCofactorSize10 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (240+k))=427326357539080 := by
  decide +kernel
private theorem heightCofactorSizePrefix10 : (∑ k∈Finset.range 264,heightCofactorSizeSlice k)=4830528777460760 :=
  join heightCofactorSizeSlice 240 24 4403202419921680 427326357539080 heightCofactorSizePrefix9 heightCofactorSize10
private theorem heightCofactorSize11 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (264+k))=424958275540936 := by
  decide +kernel
private theorem heightCofactorSizePrefix11 : (∑ k∈Finset.range 288,heightCofactorSizeSlice k)=5255487053001696 :=
  join heightCofactorSizeSlice 264 24 4830528777460760 424958275540936 heightCofactorSizePrefix10 heightCofactorSize11
private theorem heightCofactorSize12 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (288+k))=422588804154760 := by
  decide +kernel
private theorem heightCofactorSizePrefix12 : (∑ k∈Finset.range 312,heightCofactorSizeSlice k)=5678075857156456 :=
  join heightCofactorSizeSlice 288 24 5255487053001696 422588804154760 heightCofactorSizePrefix11 heightCofactorSize12
private theorem heightCofactorSize13 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (312+k))=420217943380552 := by
  decide +kernel
private theorem heightCofactorSizePrefix13 : (∑ k∈Finset.range 336,heightCofactorSizeSlice k)=6098293800537008 :=
  join heightCofactorSizeSlice 312 24 5678075857156456 420217943380552 heightCofactorSizePrefix12 heightCofactorSize13
private theorem heightCofactorSize14 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (336+k))=417845693218312 := by
  decide +kernel
private theorem heightCofactorSizePrefix14 : (∑ k∈Finset.range 360,heightCofactorSizeSlice k)=6516139493755320 :=
  join heightCofactorSizeSlice 336 24 6098293800537008 417845693218312 heightCofactorSizePrefix13 heightCofactorSize14
private theorem heightCofactorSize15 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (360+k))=415472053668040 := by
  decide +kernel
private theorem heightCofactorSizePrefix15 : (∑ k∈Finset.range 384,heightCofactorSizeSlice k)=6931611547423360 :=
  join heightCofactorSizeSlice 360 24 6516139493755320 415472053668040 heightCofactorSizePrefix14 heightCofactorSize15
private theorem heightCofactorSize16 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (384+k))=413097024729736 := by
  decide +kernel
private theorem heightCofactorSizePrefix16 : (∑ k∈Finset.range 408,heightCofactorSizeSlice k)=7344708572153096 :=
  join heightCofactorSizeSlice 384 24 6931611547423360 413097024729736 heightCofactorSizePrefix15 heightCofactorSize16
private theorem heightCofactorSize17 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (408+k))=410720606403400 := by
  decide +kernel
private theorem heightCofactorSizePrefix17 : (∑ k∈Finset.range 432,heightCofactorSizeSlice k)=7755429178556496 :=
  join heightCofactorSizeSlice 408 24 7344708572153096 410720606403400 heightCofactorSizePrefix16 heightCofactorSize17
private theorem heightCofactorSize18 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (432+k))=408342798689032 := by
  decide +kernel
private theorem heightCofactorSizePrefix18 : (∑ k∈Finset.range 456,heightCofactorSizeSlice k)=8163771977245528 :=
  join heightCofactorSizeSlice 432 24 7755429178556496 408342798689032 heightCofactorSizePrefix17 heightCofactorSize18
private theorem heightCofactorSize19 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (456+k))=405963601586632 := by
  decide +kernel
private theorem heightCofactorSizePrefix19 : (∑ k∈Finset.range 480,heightCofactorSizeSlice k)=8569735578832160 :=
  join heightCofactorSizeSlice 456 24 8163771977245528 405963601586632 heightCofactorSizePrefix18 heightCofactorSize19
private theorem heightCofactorSize20 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (480+k))=403583015096200 := by
  decide +kernel
private theorem heightCofactorSizePrefix20 : (∑ k∈Finset.range 504,heightCofactorSizeSlice k)=8973318593928360 :=
  join heightCofactorSizeSlice 480 24 8569735578832160 403583015096200 heightCofactorSizePrefix19 heightCofactorSize20
private theorem heightCofactorSize21 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (504+k))=401201039217736 := by
  decide +kernel
private theorem heightCofactorSizePrefix21 : (∑ k∈Finset.range 528,heightCofactorSizeSlice k)=9374519633146096 :=
  join heightCofactorSizeSlice 504 24 8973318593928360 401201039217736 heightCofactorSizePrefix20 heightCofactorSize21
private theorem heightCofactorSize22 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (528+k))=398817673951240 := by
  decide +kernel
private theorem heightCofactorSizePrefix22 : (∑ k∈Finset.range 552,heightCofactorSizeSlice k)=9773337307097336 :=
  join heightCofactorSizeSlice 528 24 9374519633146096 398817673951240 heightCofactorSizePrefix21 heightCofactorSize22
private theorem heightCofactorSize23 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (552+k))=396432919296712 := by
  decide +kernel
private theorem heightCofactorSizePrefix23 : (∑ k∈Finset.range 576,heightCofactorSizeSlice k)=10169770226394048 :=
  join heightCofactorSizeSlice 552 24 9773337307097336 396432919296712 heightCofactorSizePrefix22 heightCofactorSize23
private theorem heightCofactorSize24 : (∑ k∈Finset.range 24,heightCofactorSizeSlice (576+k))=394046775254152 := by
  decide +kernel
private theorem heightCofactorSizePrefix24 : (∑ k∈Finset.range 600,heightCofactorSizeSlice k)=10563817001648200 :=
  join heightCofactorSizeSlice 576 24 10169770226394048 394046775254152 heightCofactorSizePrefix23 heightCofactorSize24
private theorem heightCofactorSize25 : (∑ k∈Finset.range 12,heightCofactorSizeSlice (600+k))=187968697675626 := by
  decide +kernel
private theorem heightCofactorSizePrefix25 : (∑ k∈Finset.range 612,heightCofactorSizeSlice k)=10751785699323826 :=
  join heightCofactorSizeSlice 600 12 10563817001648200 187968697675626 heightCofactorSizePrefix24 heightCofactorSize25
private theorem heightCofactorSizeFast : fastShearCount 1048575 8919462267 611 7790 201011=10751785699323826 := heightCofactorSizePrefix25
private theorem heightCofactorSize : shearCount 1048575 8919462267 611 7790 201011=10751785699323826 :=
  (fastShearCount_eq 1048575 8919462267 611 7790 201011 (by decide)).trans heightCofactorSizeFast

private def heightCofactorGradeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 8919462267 611 7790 201011 k r 1 0
private theorem heightCofactorGrade0 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (0+k))=1265672551868530688 := by
  decide +kernel
private theorem heightCofactorGradePrefix0 : (∑ k∈Finset.range 24,heightCofactorGradeSlice k)=1265672551868530688 :=
  by simpa only [Nat.zero_add] using heightCofactorGrade0
private theorem heightCofactorGrade1 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (24+k))=1267236358051291424 := by
  decide +kernel
private theorem heightCofactorGradePrefix1 : (∑ k∈Finset.range 48,heightCofactorGradeSlice k)=2532908909919822112 :=
  join heightCofactorGradeSlice 24 24 1265672551868530688 1267236358051291424 heightCofactorGradePrefix0 heightCofactorGrade1
private theorem heightCofactorGrade2 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (48+k))=1268676306526314560 := by
  decide +kernel
private theorem heightCofactorGradePrefix2 : (∑ k∈Finset.range 72,heightCofactorGradeSlice k)=3801585216446136672 :=
  join heightCofactorGradeSlice 48 24 2532908909919822112 1268676306526314560 heightCofactorGradePrefix1 heightCofactorGrade2
private theorem heightCofactorGrade3 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (72+k))=1269992330602974560 := by
  decide +kernel
private theorem heightCofactorGradePrefix3 : (∑ k∈Finset.range 96,heightCofactorGradeSlice k)=5071577547049111232 :=
  join heightCofactorGradeSlice 72 24 3801585216446136672 1269992330602974560 heightCofactorGradePrefix2 heightCofactorGrade3
private theorem heightCofactorGrade4 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (96+k))=1271184363590645888 := by
  decide +kernel
private theorem heightCofactorGradePrefix4 : (∑ k∈Finset.range 120,heightCofactorGradeSlice k)=6342761910639757120 :=
  join heightCofactorGradeSlice 96 24 5071577547049111232 1271184363590645888 heightCofactorGradePrefix3 heightCofactorGrade4
private theorem heightCofactorGrade5 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (120+k))=1272252338798703008 := by
  decide +kernel
private theorem heightCofactorGradePrefix5 : (∑ k∈Finset.range 144,heightCofactorGradeSlice k)=7615014249438460128 :=
  join heightCofactorGradeSlice 120 24 6342761910639757120 1272252338798703008 heightCofactorGradePrefix4 heightCofactorGrade5
private theorem heightCofactorGrade6 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (144+k))=1273196189536520384 := by
  decide +kernel
private theorem heightCofactorGradePrefix6 : (∑ k∈Finset.range 168,heightCofactorGradeSlice k)=8888210438974980512 :=
  join heightCofactorGradeSlice 144 24 7615014249438460128 1273196189536520384 heightCofactorGradePrefix5 heightCofactorGrade6
private theorem heightCofactorGrade7 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (168+k))=1274015849113472480 := by
  decide +kernel
private theorem heightCofactorGradePrefix7 : (∑ k∈Finset.range 192,heightCofactorGradeSlice k)=10162226288088452992 :=
  join heightCofactorGradeSlice 168 24 8888210438974980512 1274015849113472480 heightCofactorGradePrefix6 heightCofactorGrade7
private theorem heightCofactorGrade8 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (192+k))=1274711250838933760 := by
  decide +kernel
private theorem heightCofactorGradePrefix8 : (∑ k∈Finset.range 216,heightCofactorGradeSlice k)=11436937538927386752 :=
  join heightCofactorGradeSlice 192 24 10162226288088452992 1274711250838933760 heightCofactorGradePrefix7 heightCofactorGrade8
private theorem heightCofactorGrade9 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (216+k))=1275282328022278688 := by
  decide +kernel
private theorem heightCofactorGradePrefix9 : (∑ k∈Finset.range 240,heightCofactorGradeSlice k)=12712219866949665440 :=
  join heightCofactorGradeSlice 216 24 11436937538927386752 1275282328022278688 heightCofactorGradePrefix8 heightCofactorGrade9
private theorem heightCofactorGrade10 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (240+k))=1275729013972881728 := by
  decide +kernel
private theorem heightCofactorGradePrefix10 : (∑ k∈Finset.range 264,heightCofactorGradeSlice k)=13987948880922547168 :=
  join heightCofactorGradeSlice 240 24 12712219866949665440 1275729013972881728 heightCofactorGradePrefix9 heightCofactorGrade10
private theorem heightCofactorGrade11 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (264+k))=1276051242000117344 := by
  decide +kernel
private theorem heightCofactorGradePrefix11 : (∑ k∈Finset.range 288,heightCofactorGradeSlice k)=15264000122922664512 :=
  join heightCofactorGradeSlice 264 24 13987948880922547168 1276051242000117344 heightCofactorGradePrefix10 heightCofactorGrade11
private theorem heightCofactorGrade12 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (288+k))=1276248945413360000 := by
  decide +kernel
private theorem heightCofactorGradePrefix12 : (∑ k∈Finset.range 312,heightCofactorGradeSlice k)=16540249068336024512 :=
  join heightCofactorGradeSlice 288 24 15264000122922664512 1276248945413360000 heightCofactorGradePrefix11 heightCofactorGrade12
private theorem heightCofactorGrade13 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (312+k))=1276322057521984160 := by
  decide +kernel
private theorem heightCofactorGradePrefix13 : (∑ k∈Finset.range 336,heightCofactorGradeSlice k)=17816571125858008672 :=
  join heightCofactorGradeSlice 312 24 16540249068336024512 1276322057521984160 heightCofactorGradePrefix12 heightCofactorGrade13
private theorem heightCofactorGrade14 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (336+k))=1276270511635364288 := by
  decide +kernel
private theorem heightCofactorGradePrefix14 : (∑ k∈Finset.range 360,heightCofactorGradeSlice k)=19092841637493372960 :=
  join heightCofactorGradeSlice 336 24 17816571125858008672 1276270511635364288 heightCofactorGradePrefix13 heightCofactorGrade14
private theorem heightCofactorGrade15 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (360+k))=1276094241062874848 := by
  decide +kernel
private theorem heightCofactorGradePrefix15 : (∑ k∈Finset.range 384,heightCofactorGradeSlice k)=20368935878556247808 :=
  join heightCofactorGradeSlice 360 24 19092841637493372960 1276094241062874848 heightCofactorGradePrefix14 heightCofactorGrade15
private theorem heightCofactorGrade16 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (384+k))=1275793179113890304 := by
  decide +kernel
private theorem heightCofactorGradePrefix16 : (∑ k∈Finset.range 408,heightCofactorGradeSlice k)=21644729057670138112 :=
  join heightCofactorGradeSlice 384 24 20368935878556247808 1275793179113890304 heightCofactorGradePrefix15 heightCofactorGrade16
private theorem heightCofactorGrade17 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (408+k))=1275367259097785120 := by
  decide +kernel
private theorem heightCofactorGradePrefix17 : (∑ k∈Finset.range 432,heightCofactorGradeSlice k)=22920096316767923232 :=
  join heightCofactorGradeSlice 408 24 21644729057670138112 1275367259097785120 heightCofactorGradePrefix16 heightCofactorGrade17
private theorem heightCofactorGrade18 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (432+k))=1274816414323933760 := by
  decide +kernel
private theorem heightCofactorGradePrefix18 : (∑ k∈Finset.range 456,heightCofactorGradeSlice k)=24194912731091856992 :=
  join heightCofactorGradeSlice 432 24 22920096316767923232 1274816414323933760 heightCofactorGradePrefix17 heightCofactorGrade18
private theorem heightCofactorGrade19 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (456+k))=1274140578101710688 := by
  decide +kernel
private theorem heightCofactorGradePrefix19 : (∑ k∈Finset.range 480,heightCofactorGradeSlice k)=25469053309193567680 :=
  join heightCofactorGradeSlice 456 24 24194912731091856992 1274140578101710688 heightCofactorGradePrefix18 heightCofactorGrade19
private theorem heightCofactorGrade20 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (480+k))=1273339683740490368 := by
  decide +kernel
private theorem heightCofactorGradePrefix20 : (∑ k∈Finset.range 504,heightCofactorGradeSlice k)=26742392992934058048 :=
  join heightCofactorGradeSlice 480 24 25469053309193567680 1273339683740490368 heightCofactorGradePrefix19 heightCofactorGrade20
private theorem heightCofactorGrade21 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (504+k))=1272413664549647264 := by
  decide +kernel
private theorem heightCofactorGradePrefix21 : (∑ k∈Finset.range 528,heightCofactorGradeSlice k)=28014806657483705312 :=
  join heightCofactorGradeSlice 504 24 26742392992934058048 1272413664549647264 heightCofactorGradePrefix20 heightCofactorGrade21
private theorem heightCofactorGrade22 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (528+k))=1271362453838555840 := by
  decide +kernel
private theorem heightCofactorGradePrefix22 : (∑ k∈Finset.range 552,heightCofactorGradeSlice k)=29286169111322261152 :=
  join heightCofactorGradeSlice 528 24 28014806657483705312 1271362453838555840 heightCofactorGradePrefix21 heightCofactorGrade22
private theorem heightCofactorGrade23 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (552+k))=1270185984916590560 := by
  decide +kernel
private theorem heightCofactorGradePrefix23 : (∑ k∈Finset.range 576,heightCofactorGradeSlice k)=30556355096238851712 :=
  join heightCofactorGradeSlice 552 24 29286169111322261152 1270185984916590560 heightCofactorGradePrefix22 heightCofactorGrade23
private theorem heightCofactorGrade24 : (∑ k∈Finset.range 24,heightCofactorGradeSlice (576+k))=1268884191093125888 := by
  decide +kernel
private theorem heightCofactorGradePrefix24 : (∑ k∈Finset.range 600,heightCofactorGradeSlice k)=31825239287331977600 :=
  join heightCofactorGradeSlice 576 24 30556355096238851712 1268884191093125888 heightCofactorGradePrefix23 heightCofactorGrade24
private theorem heightCofactorGrade25 : (∑ k∈Finset.range 12,heightCofactorGradeSlice (600+k))=607510259365402842 := by
  decide +kernel
private theorem heightCofactorGradePrefix25 : (∑ k∈Finset.range 612,heightCofactorGradeSlice k)=32432749546697380442 :=
  join heightCofactorGradeSlice 600 12 31825239287331977600 607510259365402842 heightCofactorGradePrefix24 heightCofactorGrade25
private theorem heightCofactorGradeFast : fastGradedMoment 1048575 8919462267 611 7790 201011 1 0=32432749546697380442 := heightCofactorGradePrefix25
private theorem heightCofactorGrade : gradedMoment 1048575 8919462267 611 7790 201011 1 0=32432749546697380442 :=
  (fastGradedMoment_eq 1048575 8919462267 611 7790 201011 1 0 (by decide)).trans heightCofactorGradeFast

private def heightCofactorPowerSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 8919462267 611 7790 201011 k r 0 1
private theorem heightCofactorPower0 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (0+k))=846478204636 := by
  decide +kernel
private theorem heightCofactorPowerPrefix0 : (∑ k∈Finset.range 24,heightCofactorPowerSlice k)=846478204636 :=
  by simpa only [Nat.zero_add] using heightCofactorPower0
private theorem heightCofactorPower1 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (24+k))=5796046179388 := by
  decide +kernel
private theorem heightCofactorPowerPrefix1 : (∑ k∈Finset.range 48,heightCofactorPowerSlice k)=6642524384024 :=
  join heightCofactorPowerSlice 24 24 846478204636 5796046179388 heightCofactorPowerPrefix0 heightCofactorPower1
private theorem heightCofactorPower2 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (48+k))=15315088513948 := by
  decide +kernel
private theorem heightCofactorPowerPrefix2 : (∑ k∈Finset.range 72,heightCofactorPowerSlice k)=21957612897972 :=
  join heightCofactorPowerSlice 48 24 6642524384024 15315088513948 heightCofactorPowerPrefix1 heightCofactorPower2
private theorem heightCofactorPower3 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (72+k))=28989023061244 := by
  decide +kernel
private theorem heightCofactorPowerPrefix3 : (∑ k∈Finset.range 96,heightCofactorPowerSlice k)=50946635959216 :=
  join heightCofactorPowerSlice 72 24 21957612897972 28989023061244 heightCofactorPowerPrefix2 heightCofactorPower3
private theorem heightCofactorPower4 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (96+k))=46403267674204 := by
  decide +kernel
private theorem heightCofactorPowerPrefix4 : (∑ k∈Finset.range 120,heightCofactorPowerSlice k)=97349903633420 :=
  join heightCofactorPowerSlice 96 24 50946635959216 46403267674204 heightCofactorPowerPrefix3 heightCofactorPower4
private theorem heightCofactorPower5 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (120+k))=67143240205756 := by
  decide +kernel
private theorem heightCofactorPowerPrefix5 : (∑ k∈Finset.range 144,heightCofactorPowerSlice k)=164493143839176 :=
  join heightCofactorPowerSlice 120 24 97349903633420 67143240205756 heightCofactorPowerPrefix4 heightCofactorPower5
private theorem heightCofactorPower6 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (144+k))=90794358508828 := by
  decide +kernel
private theorem heightCofactorPowerPrefix6 : (∑ k∈Finset.range 168,heightCofactorPowerSlice k)=255287502348004 :=
  join heightCofactorPowerSlice 144 24 164493143839176 90794358508828 heightCofactorPowerPrefix5 heightCofactorPower6
private theorem heightCofactorPower7 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (168+k))=116942040436348 := by
  decide +kernel
private theorem heightCofactorPowerPrefix7 : (∑ k∈Finset.range 192,heightCofactorPowerSlice k)=372229542784352 :=
  join heightCofactorPowerSlice 168 24 255287502348004 116942040436348 heightCofactorPowerPrefix6 heightCofactorPower7
private theorem heightCofactorPower8 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (192+k))=145171703841244 := by
  decide +kernel
private theorem heightCofactorPowerPrefix8 : (∑ k∈Finset.range 216,heightCofactorPowerSlice k)=517401246625596 :=
  join heightCofactorPowerSlice 192 24 372229542784352 145171703841244 heightCofactorPowerPrefix7 heightCofactorPower8
private theorem heightCofactorPower9 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (216+k))=175068766576444 := by
  decide +kernel
private theorem heightCofactorPowerPrefix9 : (∑ k∈Finset.range 240,heightCofactorPowerSlice k)=692470013202040 :=
  join heightCofactorPowerSlice 216 24 517401246625596 175068766576444 heightCofactorPowerPrefix8 heightCofactorPower9
private theorem heightCofactorPower10 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (240+k))=206218646494876 := by
  decide +kernel
private theorem heightCofactorPowerPrefix10 : (∑ k∈Finset.range 264,heightCofactorPowerSlice k)=898688659696916 :=
  join heightCofactorPowerSlice 240 24 692470013202040 206218646494876 heightCofactorPowerPrefix9 heightCofactorPower10
private theorem heightCofactorPower11 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (264+k))=238206761449468 := by
  decide +kernel
private theorem heightCofactorPowerPrefix11 : (∑ k∈Finset.range 288,heightCofactorPowerSlice k)=1136895421146384 :=
  join heightCofactorPowerSlice 264 24 898688659696916 238206761449468 heightCofactorPowerPrefix10 heightCofactorPower11
private theorem heightCofactorPower12 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (288+k))=270618529293148 := by
  decide +kernel
private theorem heightCofactorPowerPrefix12 : (∑ k∈Finset.range 312,heightCofactorPowerSlice k)=1407513950439532 :=
  join heightCofactorPowerSlice 288 24 1136895421146384 270618529293148 heightCofactorPowerPrefix11 heightCofactorPower12
private theorem heightCofactorPower13 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (312+k))=303039367878844 := by
  decide +kernel
private theorem heightCofactorPowerPrefix13 : (∑ k∈Finset.range 336,heightCofactorPowerSlice k)=1710553318318376 :=
  join heightCofactorPowerSlice 312 24 1407513950439532 303039367878844 heightCofactorPowerPrefix12 heightCofactorPower13
private theorem heightCofactorPower14 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (336+k))=335054695059484 := by
  decide +kernel
private theorem heightCofactorPowerPrefix14 : (∑ k∈Finset.range 360,heightCofactorPowerSlice k)=2045608013377860 :=
  join heightCofactorPowerSlice 336 24 1710553318318376 335054695059484 heightCofactorPowerPrefix13 heightCofactorPower14
private theorem heightCofactorPower15 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (360+k))=366249928687996 := by
  decide +kernel
private theorem heightCofactorPowerPrefix15 : (∑ k∈Finset.range 384,heightCofactorPowerSlice k)=2411857942065856 :=
  join heightCofactorPowerSlice 360 24 2045608013377860 366249928687996 heightCofactorPowerPrefix14 heightCofactorPower15
private theorem heightCofactorPower16 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (384+k))=396210486617308 := by
  decide +kernel
private theorem heightCofactorPowerPrefix16 : (∑ k∈Finset.range 408,heightCofactorPowerSlice k)=2808068428683164 :=
  join heightCofactorPowerSlice 384 24 2411857942065856 396210486617308 heightCofactorPowerPrefix15 heightCofactorPower16
private theorem heightCofactorPower17 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (408+k))=424521786700348 := by
  decide +kernel
private theorem heightCofactorPowerPrefix17 : (∑ k∈Finset.range 432,heightCofactorPowerSlice k)=3232590215383512 :=
  join heightCofactorPowerSlice 408 24 2808068428683164 424521786700348 heightCofactorPowerPrefix16 heightCofactorPower17
private theorem heightCofactorPower18 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (432+k))=450769246790044 := by
  decide +kernel
private theorem heightCofactorPowerPrefix18 : (∑ k∈Finset.range 456,heightCofactorPowerSlice k)=3683359462173556 :=
  join heightCofactorPowerSlice 432 24 3232590215383512 450769246790044 heightCofactorPowerPrefix17 heightCofactorPower18
private theorem heightCofactorPower19 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (456+k))=474538284739324 := by
  decide +kernel
private theorem heightCofactorPowerPrefix19 : (∑ k∈Finset.range 480,heightCofactorPowerSlice k)=4157897746912880 :=
  join heightCofactorPowerSlice 456 24 3683359462173556 474538284739324 heightCofactorPowerPrefix18 heightCofactorPower19
private theorem heightCofactorPower20 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (480+k))=495414318401116 := by
  decide +kernel
private theorem heightCofactorPowerPrefix20 : (∑ k∈Finset.range 504,heightCofactorPowerSlice k)=4653312065313996 :=
  join heightCofactorPowerSlice 480 24 4157897746912880 495414318401116 heightCofactorPowerPrefix19 heightCofactorPower20
private theorem heightCofactorPower21 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (504+k))=512982765628348 := by
  decide +kernel
private theorem heightCofactorPowerPrefix21 : (∑ k∈Finset.range 528,heightCofactorPowerSlice k)=5166294830942344 :=
  join heightCofactorPowerSlice 504 24 4653312065313996 512982765628348 heightCofactorPowerPrefix20 heightCofactorPower21
private theorem heightCofactorPower22 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (528+k))=526829044273948 := by
  decide +kernel
private theorem heightCofactorPowerPrefix22 : (∑ k∈Finset.range 552,heightCofactorPowerSlice k)=5693123875216292 :=
  join heightCofactorPowerSlice 528 24 5166294830942344 526829044273948 heightCofactorPowerPrefix21 heightCofactorPower22
private theorem heightCofactorPower23 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (552+k))=536538572190844 := by
  decide +kernel
private theorem heightCofactorPowerPrefix23 : (∑ k∈Finset.range 576,heightCofactorPowerSlice k)=6229662447407136 :=
  join heightCofactorPowerSlice 552 24 5693123875216292 536538572190844 heightCofactorPowerPrefix22 heightCofactorPower23
private theorem heightCofactorPower24 : (∑ k∈Finset.range 24,heightCofactorPowerSlice (576+k))=541696767231964 := by
  decide +kernel
private theorem heightCofactorPowerPrefix24 : (∑ k∈Finset.range 600,heightCofactorPowerSlice k)=6771359214639100 :=
  join heightCofactorPowerSlice 576 24 6229662447407136 541696767231964 heightCofactorPowerPrefix23 heightCofactorPower24
private theorem heightCofactorPower25 : (∑ k∈Finset.range 12,heightCofactorPowerSlice (600+k))=260023993006312 := by
  decide +kernel
private theorem heightCofactorPowerPrefix25 : (∑ k∈Finset.range 612,heightCofactorPowerSlice k)=7031383207645412 :=
  join heightCofactorPowerSlice 600 12 6771359214639100 260023993006312 heightCofactorPowerPrefix24 heightCofactorPower25
private theorem heightCofactorPowerFast : fastGradedMoment 1048575 8919462267 611 7790 201011 0 1=7031383207645412 := heightCofactorPowerPrefix25
private theorem heightCofactorPower : gradedMoment 1048575 8919462267 611 7790 201011 0 1=7031383207645412 :=
  (fastGradedMoment_eq 1048575 8919462267 611 7790 201011 0 1 (by decide)).trans heightCofactorPowerFast

private def heightPrimaryMomentSlice (q : ℕ) : ℕ :=
  let n := 2920-q
  basic q n+(if q+1≤612 then basic (q+1) n else 0)+
    (if q+2≤612 then high q n (612-q+1-2) else 0)
private theorem heightPrimaryMoment0 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (0+k))=530867575818 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix0 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice k)=530867575818 :=
  by simpa only [Nat.zero_add] using heightPrimaryMoment0
private theorem heightPrimaryMoment1 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (24+k))=519016253178 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix1 : (∑ k∈Finset.range 48,heightPrimaryMomentSlice k)=1049883828996 :=
  join heightPrimaryMomentSlice 24 24 530867575818 519016253178 heightPrimaryMomentPrefix0 heightPrimaryMoment1
private theorem heightPrimaryMoment2 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (48+k))=507302430954 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix2 : (∑ k∈Finset.range 72,heightPrimaryMomentSlice k)=1557186259950 :=
  join heightPrimaryMomentSlice 48 24 1049883828996 507302430954 heightPrimaryMomentPrefix1 heightPrimaryMoment2
private theorem heightPrimaryMoment3 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (72+k))=495725777370 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix3 : (∑ k∈Finset.range 96,heightPrimaryMomentSlice k)=2052912037320 :=
  join heightPrimaryMomentSlice 72 24 1557186259950 495725777370 heightPrimaryMomentPrefix2 heightPrimaryMoment3
private theorem heightPrimaryMoment4 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (96+k))=484285960650 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix4 : (∑ k∈Finset.range 120,heightPrimaryMomentSlice k)=2537197997970 :=
  join heightPrimaryMomentSlice 96 24 2052912037320 484285960650 heightPrimaryMomentPrefix3 heightPrimaryMoment4
private theorem heightPrimaryMoment5 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (120+k))=472982649018 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix5 : (∑ k∈Finset.range 144,heightPrimaryMomentSlice k)=3010180646988 :=
  join heightPrimaryMomentSlice 120 24 2537197997970 472982649018 heightPrimaryMomentPrefix4 heightPrimaryMoment5
private theorem heightPrimaryMoment6 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (144+k))=461815510698 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix6 : (∑ k∈Finset.range 168,heightPrimaryMomentSlice k)=3471996157686 :=
  join heightPrimaryMomentSlice 144 24 3010180646988 461815510698 heightPrimaryMomentPrefix5 heightPrimaryMoment6
private theorem heightPrimaryMoment7 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (168+k))=450784213914 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix7 : (∑ k∈Finset.range 192,heightPrimaryMomentSlice k)=3922780371600 :=
  join heightPrimaryMomentSlice 168 24 3471996157686 450784213914 heightPrimaryMomentPrefix6 heightPrimaryMoment7
private theorem heightPrimaryMoment8 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (192+k))=439888426890 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix8 : (∑ k∈Finset.range 216,heightPrimaryMomentSlice k)=4362668798490 :=
  join heightPrimaryMomentSlice 192 24 3922780371600 439888426890 heightPrimaryMomentPrefix7 heightPrimaryMoment8
private theorem heightPrimaryMoment9 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (216+k))=429127817850 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix9 : (∑ k∈Finset.range 240,heightPrimaryMomentSlice k)=4791796616340 :=
  join heightPrimaryMomentSlice 216 24 4362668798490 429127817850 heightPrimaryMomentPrefix8 heightPrimaryMoment9
private theorem heightPrimaryMoment10 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (240+k))=418502055018 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix10 : (∑ k∈Finset.range 264,heightPrimaryMomentSlice k)=5210298671358 :=
  join heightPrimaryMomentSlice 240 24 4791796616340 418502055018 heightPrimaryMomentPrefix9 heightPrimaryMoment10
private theorem heightPrimaryMoment11 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (264+k))=408010806618 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix11 : (∑ k∈Finset.range 288,heightPrimaryMomentSlice k)=5618309477976 :=
  join heightPrimaryMomentSlice 264 24 5210298671358 408010806618 heightPrimaryMomentPrefix10 heightPrimaryMoment11
private theorem heightPrimaryMoment12 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (288+k))=397653740874 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix12 : (∑ k∈Finset.range 312,heightPrimaryMomentSlice k)=6015963218850 :=
  join heightPrimaryMomentSlice 288 24 5618309477976 397653740874 heightPrimaryMomentPrefix11 heightPrimaryMoment12
private theorem heightPrimaryMoment13 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (312+k))=387430526010 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix13 : (∑ k∈Finset.range 336,heightPrimaryMomentSlice k)=6403393744860 :=
  join heightPrimaryMomentSlice 312 24 6015963218850 387430526010 heightPrimaryMomentPrefix12 heightPrimaryMoment13
private theorem heightPrimaryMoment14 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (336+k))=377340830250 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix14 : (∑ k∈Finset.range 360,heightPrimaryMomentSlice k)=6780734575110 :=
  join heightPrimaryMomentSlice 336 24 6403393744860 377340830250 heightPrimaryMomentPrefix13 heightPrimaryMoment14
private theorem heightPrimaryMoment15 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (360+k))=367384321818 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix15 : (∑ k∈Finset.range 384,heightPrimaryMomentSlice k)=7148118896928 :=
  join heightPrimaryMomentSlice 360 24 6780734575110 367384321818 heightPrimaryMomentPrefix14 heightPrimaryMoment15
private theorem heightPrimaryMoment16 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (384+k))=357560668938 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix16 : (∑ k∈Finset.range 408,heightPrimaryMomentSlice k)=7505679565866 :=
  join heightPrimaryMomentSlice 384 24 7148118896928 357560668938 heightPrimaryMomentPrefix15 heightPrimaryMoment16
private theorem heightPrimaryMoment17 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (408+k))=347869539834 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix17 : (∑ k∈Finset.range 432,heightPrimaryMomentSlice k)=7853549105700 :=
  join heightPrimaryMomentSlice 408 24 7505679565866 347869539834 heightPrimaryMomentPrefix16 heightPrimaryMoment17
private theorem heightPrimaryMoment18 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (432+k))=338310602730 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix18 : (∑ k∈Finset.range 456,heightPrimaryMomentSlice k)=8191859708430 :=
  join heightPrimaryMomentSlice 432 24 7853549105700 338310602730 heightPrimaryMomentPrefix17 heightPrimaryMoment18
private theorem heightPrimaryMoment19 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (456+k))=328883525850 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix19 : (∑ k∈Finset.range 480,heightPrimaryMomentSlice k)=8520743234280 :=
  join heightPrimaryMomentSlice 456 24 8191859708430 328883525850 heightPrimaryMomentPrefix18 heightPrimaryMoment19
private theorem heightPrimaryMoment20 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (480+k))=319587977418 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix20 : (∑ k∈Finset.range 504,heightPrimaryMomentSlice k)=8840331211698 :=
  join heightPrimaryMomentSlice 480 24 8520743234280 319587977418 heightPrimaryMomentPrefix19 heightPrimaryMoment20
private theorem heightPrimaryMoment21 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (504+k))=310423625658 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix21 : (∑ k∈Finset.range 528,heightPrimaryMomentSlice k)=9150754837356 :=
  join heightPrimaryMomentSlice 504 24 8840331211698 310423625658 heightPrimaryMomentPrefix20 heightPrimaryMoment21
private theorem heightPrimaryMoment22 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (528+k))=301390138794 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix22 : (∑ k∈Finset.range 552,heightPrimaryMomentSlice k)=9452144976150 :=
  join heightPrimaryMomentSlice 528 24 9150754837356 301390138794 heightPrimaryMomentPrefix21 heightPrimaryMoment22
private theorem heightPrimaryMoment23 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (552+k))=292487185050 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix23 : (∑ k∈Finset.range 576,heightPrimaryMomentSlice k)=9744632161200 :=
  join heightPrimaryMomentSlice 552 24 9452144976150 292487185050 heightPrimaryMomentPrefix22 heightPrimaryMoment23
private theorem heightPrimaryMoment24 : (∑ k∈Finset.range 24,heightPrimaryMomentSlice (576+k))=283714432650 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix24 : (∑ k∈Finset.range 600,heightPrimaryMomentSlice k)=10028346593850 :=
  join heightPrimaryMomentSlice 576 24 9744632161200 283714432650 heightPrimaryMomentPrefix23 heightPrimaryMoment24
private theorem heightPrimaryMoment25 : (∑ k∈Finset.range 13,heightPrimaryMomentSlice (600+k))=144336891275 := by
  decide +kernel
private theorem heightPrimaryMomentPrefix25 : (∑ k∈Finset.range 613,heightPrimaryMomentSlice k)=10172683485125 :=
  join heightPrimaryMomentSlice 600 13 10028346593850 144336891275 heightPrimaryMomentPrefix24 heightPrimaryMoment25
private theorem heightPrimaryMoment : localMoment 2920 612=10172683485125 := heightPrimaryMomentPrefix25
private theorem heightPrimaryRank : rankKerD 2920 612=4714684126 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def heightAuxiliaryMomentSlice (q : ℕ) : ℕ :=
  let n := 2918-q
  basic q n+(if q+1≤611 then basic (q+1) n else 0)+
    (if q+2≤611 then high q n (611-q+1-2) else 0)
private theorem heightAuxiliaryMoment0 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (0+k))=529631009714 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix0 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice k)=529631009714 :=
  by simpa only [Nat.zero_add] using heightAuxiliaryMoment0
private theorem heightAuxiliaryMoment1 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (24+k))=517798151330 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix1 : (∑ k∈Finset.range 48,heightAuxiliaryMomentSlice k)=1047429161044 :=
  join heightAuxiliaryMomentSlice 24 24 529631009714 517798151330 heightAuxiliaryMomentPrefix0 heightAuxiliaryMoment1
private theorem heightAuxiliaryMoment2 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (48+k))=506102682770 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix2 : (∑ k∈Finset.range 72,heightAuxiliaryMomentSlice k)=1553531843814 :=
  join heightAuxiliaryMomentSlice 48 24 1047429161044 506102682770 heightAuxiliaryMomentPrefix1 heightAuxiliaryMoment2
private theorem heightAuxiliaryMoment3 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (72+k))=494544272258 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix3 : (∑ k∈Finset.range 96,heightAuxiliaryMomentSlice k)=2048076116072 :=
  join heightAuxiliaryMomentSlice 72 24 1553531843814 494544272258 heightAuxiliaryMomentPrefix2 heightAuxiliaryMoment3
private theorem heightAuxiliaryMoment4 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (96+k))=483122588018 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix4 : (∑ k∈Finset.range 120,heightAuxiliaryMomentSlice k)=2531198704090 :=
  join heightAuxiliaryMomentSlice 96 24 2048076116072 483122588018 heightAuxiliaryMomentPrefix3 heightAuxiliaryMoment4
private theorem heightAuxiliaryMoment5 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (120+k))=471837298274 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix5 : (∑ k∈Finset.range 144,heightAuxiliaryMomentSlice k)=3003036002364 :=
  join heightAuxiliaryMomentSlice 120 24 2531198704090 471837298274 heightAuxiliaryMomentPrefix4 heightAuxiliaryMoment5
private theorem heightAuxiliaryMoment6 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (144+k))=460688071250 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix6 : (∑ k∈Finset.range 168,heightAuxiliaryMomentSlice k)=3463724073614 :=
  join heightAuxiliaryMomentSlice 144 24 3003036002364 460688071250 heightAuxiliaryMomentPrefix5 heightAuxiliaryMoment6
private theorem heightAuxiliaryMoment7 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (168+k))=449674575170 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix7 : (∑ k∈Finset.range 192,heightAuxiliaryMomentSlice k)=3913398648784 :=
  join heightAuxiliaryMomentSlice 168 24 3463724073614 449674575170 heightAuxiliaryMomentPrefix6 heightAuxiliaryMoment7
private theorem heightAuxiliaryMoment8 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (192+k))=438796478258 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix8 : (∑ k∈Finset.range 216,heightAuxiliaryMomentSlice k)=4352195127042 :=
  join heightAuxiliaryMomentSlice 192 24 3913398648784 438796478258 heightAuxiliaryMomentPrefix7 heightAuxiliaryMoment8
private theorem heightAuxiliaryMoment9 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (216+k))=428053448738 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix9 : (∑ k∈Finset.range 240,heightAuxiliaryMomentSlice k)=4780248575780 :=
  join heightAuxiliaryMomentSlice 216 24 4352195127042 428053448738 heightAuxiliaryMomentPrefix8 heightAuxiliaryMoment9
private theorem heightAuxiliaryMoment10 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (240+k))=417445154834 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix10 : (∑ k∈Finset.range 264,heightAuxiliaryMomentSlice k)=5197693730614 :=
  join heightAuxiliaryMomentSlice 240 24 4780248575780 417445154834 heightAuxiliaryMomentPrefix9 heightAuxiliaryMoment10
private theorem heightAuxiliaryMoment11 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (264+k))=406971264770 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix11 : (∑ k∈Finset.range 288,heightAuxiliaryMomentSlice k)=5604664995384 :=
  join heightAuxiliaryMomentSlice 264 24 5197693730614 406971264770 heightAuxiliaryMomentPrefix10 heightAuxiliaryMoment11
private theorem heightAuxiliaryMoment12 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (288+k))=396631446770 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix12 : (∑ k∈Finset.range 312,heightAuxiliaryMomentSlice k)=6001296442154 :=
  join heightAuxiliaryMomentSlice 288 24 5604664995384 396631446770 heightAuxiliaryMomentPrefix11 heightAuxiliaryMoment12
private theorem heightAuxiliaryMoment13 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (312+k))=386425369058 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix13 : (∑ k∈Finset.range 336,heightAuxiliaryMomentSlice k)=6387721811212 :=
  join heightAuxiliaryMomentSlice 312 24 6001296442154 386425369058 heightAuxiliaryMomentPrefix12 heightAuxiliaryMoment13
private theorem heightAuxiliaryMoment14 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (336+k))=376352699858 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix14 : (∑ k∈Finset.range 360,heightAuxiliaryMomentSlice k)=6764074511070 :=
  join heightAuxiliaryMomentSlice 336 24 6387721811212 376352699858 heightAuxiliaryMomentPrefix13 heightAuxiliaryMoment14
private theorem heightAuxiliaryMoment15 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (360+k))=366413107394 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix15 : (∑ k∈Finset.range 384,heightAuxiliaryMomentSlice k)=7130487618464 :=
  join heightAuxiliaryMomentSlice 360 24 6764074511070 366413107394 heightAuxiliaryMomentPrefix14 heightAuxiliaryMoment15
private theorem heightAuxiliaryMoment16 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (384+k))=356606259890 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix16 : (∑ k∈Finset.range 408,heightAuxiliaryMomentSlice k)=7487093878354 :=
  join heightAuxiliaryMomentSlice 384 24 7130487618464 356606259890 heightAuxiliaryMomentPrefix15 heightAuxiliaryMoment16
private theorem heightAuxiliaryMoment17 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (408+k))=346931825570 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix17 : (∑ k∈Finset.range 432,heightAuxiliaryMomentSlice k)=7834025703924 :=
  join heightAuxiliaryMomentSlice 408 24 7487093878354 346931825570 heightAuxiliaryMomentPrefix16 heightAuxiliaryMoment17
private theorem heightAuxiliaryMoment18 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (432+k))=337389472658 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix18 : (∑ k∈Finset.range 456,heightAuxiliaryMomentSlice k)=8171415176582 :=
  join heightAuxiliaryMomentSlice 432 24 7834025703924 337389472658 heightAuxiliaryMomentPrefix17 heightAuxiliaryMoment18
private theorem heightAuxiliaryMoment19 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (456+k))=327978869378 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix19 : (∑ k∈Finset.range 480,heightAuxiliaryMomentSlice k)=8499394045960 :=
  join heightAuxiliaryMomentSlice 456 24 8171415176582 327978869378 heightAuxiliaryMomentPrefix18 heightAuxiliaryMoment19
private theorem heightAuxiliaryMoment20 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (480+k))=318699683954 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix20 : (∑ k∈Finset.range 504,heightAuxiliaryMomentSlice k)=8818093729914 :=
  join heightAuxiliaryMomentSlice 480 24 8499394045960 318699683954 heightAuxiliaryMomentPrefix19 heightAuxiliaryMoment20
private theorem heightAuxiliaryMoment21 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (504+k))=309551584610 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix21 : (∑ k∈Finset.range 528,heightAuxiliaryMomentSlice k)=9127645314524 :=
  join heightAuxiliaryMomentSlice 504 24 8818093729914 309551584610 heightAuxiliaryMomentPrefix20 heightAuxiliaryMoment21
private theorem heightAuxiliaryMoment22 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (528+k))=300534239570 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix22 : (∑ k∈Finset.range 552,heightAuxiliaryMomentSlice k)=9428179554094 :=
  join heightAuxiliaryMomentSlice 528 24 9127645314524 300534239570 heightAuxiliaryMomentPrefix21 heightAuxiliaryMoment22
private theorem heightAuxiliaryMoment23 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (552+k))=291647317058 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix23 : (∑ k∈Finset.range 576,heightAuxiliaryMomentSlice k)=9719826871152 :=
  join heightAuxiliaryMomentSlice 552 24 9428179554094 291647317058 heightAuxiliaryMomentPrefix22 heightAuxiliaryMoment23
private theorem heightAuxiliaryMoment24 : (∑ k∈Finset.range 24,heightAuxiliaryMomentSlice (576+k))=282890485298 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix24 : (∑ k∈Finset.range 600,heightAuxiliaryMomentSlice k)=10002717356450 :=
  join heightAuxiliaryMomentSlice 576 24 9719826871152 282890485298 heightAuxiliaryMomentPrefix23 heightAuxiliaryMoment24
private theorem heightAuxiliaryMoment25 : (∑ k∈Finset.range 12,heightAuxiliaryMomentSlice (600+k))=132486602357 := by
  decide +kernel
private theorem heightAuxiliaryMomentPrefix25 : (∑ k∈Finset.range 612,heightAuxiliaryMomentSlice k)=10135203958807 :=
  join heightAuxiliaryMomentSlice 600 12 10002717356450 132486602357 heightAuxiliaryMomentPrefix24 heightAuxiliaryMoment25
private theorem heightAuxiliaryMoment : localMoment 2918 611=10135203958807 := heightAuxiliaryMomentPrefix25
private theorem heightAuxiliaryRank : rankKerD 2918 611=4700987715 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel


abbrev finalSeed (q : ℕ) : ℕ := 57778000*q

def auxiliarySeed (q H : ℕ) : ℕ := finalSeed q-612*H

private theorem height_literal (q H h : ℕ) (hq : q=1 ∨ q=2)
    (ht : H≤106*q) (hh : 5*q+h≤H) :
    2097152*(4714684126*(auxiliarySeed q H+1)+606912*(auxiliarySeed q H+612*H+1))+
      10751785699323826*(auxiliarySeed q H-H+1)+q*32545030419829517734+h*7079164019054050+2097152*(q*10135203958807) <
    10781782514882351*(auxiliarySeed q H+1)+2097152*(4700987715*(auxiliarySeed q H-H+1))+
      q*32432749546697380442+h*7031383207645412+2097152*(q*10172683485125) := by
  have hs : 612*H≤57778000*q := by omega
  have hT : H≤auxiliarySeed q H := by unfold auxiliarySeed finalSeed; omega
  have zt : (H:ℤ)≤106*(q:ℤ) := by exact_mod_cast ht
  have zh : 5*(q:ℤ)+h≤H := by exact_mod_cast hh
  have zq : (1:ℤ)≤q := by omega
  apply Int.ofNat_lt.mp
  push_cast [Nat.cast_sub hT]
  unfold auxiliarySeed finalSeed
  push_cast [Nat.cast_sub hs]
  linarith only [zt,zh,zq]

theorem height_endpoint (q H h : ℕ) (hq : q=1 ∨ q=2)
    (ht : H≤106*q) (hh : 5*q+h≤H) :
    EndpointFee 2097152 1048575 8924972267 5510000 612 q (auxiliarySeed q H) H 2920 218 7794 201011 h :=
  receipts 2097152 1048575 8924972267 5510000 612 q (auxiliarySeed q H) H 2920 218 7794 201011 h
    8919462267 611 2918 7790 (by decide) (by decide) (by decide) (by decide)
    (sv:=10781782514882351) (cv:=10751785699323826) (sg:=32545030419829517734) (cg:=32432749546697380442) (sp:=7079164019054050) (cp:=7031383207645412) (rp:=4714684126) (ra:=4700987715) (pm:=10172683485125) (am:=10135203958807)
    heightSourceSize heightSourceGrade heightSourcePower heightCofactorSize
    heightCofactorGrade heightCofactorPower heightPrimaryMoment heightPrimaryRank
    heightAuxiliaryMoment heightAuxiliaryRank (height_literal q H h hq ht hh)
end ProximityPrize.SubmissionBinaryLower.B6407ShearHeight
