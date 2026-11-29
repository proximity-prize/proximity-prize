import ProximityPrize.SubmissionBinaryLower.ZeroP0P64Numbers06407
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroP0P64Numbers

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


private def sourceSizeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityShear 1048575 29536871295 3312 24555 116577 k r
private theorem sourceSizeChunk0 : (∑ k∈Finset.range 48,sourceSizeSlice (0+k))=9805710812881944 := by decide +kernel
private theorem sourceSizePrefix0 : (∑ k∈Finset.range 48,sourceSizeSlice k)=9805710812881944 :=
  by simpa only [Nat.zero_add] using sourceSizeChunk0
private theorem sourceSizeChunk48 : (∑ k∈Finset.range 48,sourceSizeSlice (48+k))=9776041768458264 := by decide +kernel
private theorem sourceSizePrefix48 : (∑ k∈Finset.range 96,sourceSizeSlice k)=19581752581340208 :=
  join sourceSizeSlice 48 48 9805710812881944 9776041768458264 sourceSizePrefix0 sourceSizeChunk48
private theorem sourceSizeChunk96 : (∑ k∈Finset.range 48,sourceSizeSlice (96+k))=9746366277792792 := by decide +kernel
private theorem sourceSizePrefix96 : (∑ k∈Finset.range 144,sourceSizeSlice k)=29328118859133000 :=
  join sourceSizeSlice 96 48 19581752581340208 9746366277792792 sourceSizePrefix48 sourceSizeChunk96
private theorem sourceSizeChunk144 : (∑ k∈Finset.range 48,sourceSizeSlice (144+k))=9716684340885528 := by decide +kernel
private theorem sourceSizePrefix144 : (∑ k∈Finset.range 192,sourceSizeSlice k)=39044803200018528 :=
  join sourceSizeSlice 144 48 29328118859133000 9716684340885528 sourceSizePrefix96 sourceSizeChunk144
private theorem sourceSizeChunk192 : (∑ k∈Finset.range 48,sourceSizeSlice (192+k))=9686995957736472 := by decide +kernel
private theorem sourceSizePrefix192 : (∑ k∈Finset.range 240,sourceSizeSlice k)=48731799157755000 :=
  join sourceSizeSlice 192 48 39044803200018528 9686995957736472 sourceSizePrefix144 sourceSizeChunk192
private theorem sourceSizeChunk240 : (∑ k∈Finset.range 48,sourceSizeSlice (240+k))=9657301128345624 := by decide +kernel
private theorem sourceSizePrefix240 : (∑ k∈Finset.range 288,sourceSizeSlice k)=58389100286100624 :=
  join sourceSizeSlice 240 48 48731799157755000 9657301128345624 sourceSizePrefix192 sourceSizeChunk240
private theorem sourceSizeChunk288 : (∑ k∈Finset.range 48,sourceSizeSlice (288+k))=9627599852712984 := by decide +kernel
private theorem sourceSizePrefix288 : (∑ k∈Finset.range 336,sourceSizeSlice k)=68016700138813608 :=
  join sourceSizeSlice 288 48 58389100286100624 9627599852712984 sourceSizePrefix240 sourceSizeChunk288
private theorem sourceSizeChunk336 : (∑ k∈Finset.range 48,sourceSizeSlice (336+k))=9597892130838552 := by decide +kernel
private theorem sourceSizePrefix336 : (∑ k∈Finset.range 384,sourceSizeSlice k)=77614592269652160 :=
  join sourceSizeSlice 336 48 68016700138813608 9597892130838552 sourceSizePrefix288 sourceSizeChunk336
private theorem sourceSizeChunk384 : (∑ k∈Finset.range 48,sourceSizeSlice (384+k))=9568177962722328 := by decide +kernel
private theorem sourceSizePrefix384 : (∑ k∈Finset.range 432,sourceSizeSlice k)=87182770232374488 :=
  join sourceSizeSlice 384 48 77614592269652160 9568177962722328 sourceSizePrefix336 sourceSizeChunk384
private theorem sourceSizeChunk432 : (∑ k∈Finset.range 48,sourceSizeSlice (432+k))=9538457348364312 := by decide +kernel
private theorem sourceSizePrefix432 : (∑ k∈Finset.range 480,sourceSizeSlice k)=96721227580738800 :=
  join sourceSizeSlice 432 48 87182770232374488 9538457348364312 sourceSizePrefix384 sourceSizeChunk432
private theorem sourceSizeChunk480 : (∑ k∈Finset.range 48,sourceSizeSlice (480+k))=9508730287764504 := by decide +kernel
private theorem sourceSizePrefix480 : (∑ k∈Finset.range 528,sourceSizeSlice k)=106229957868503304 :=
  join sourceSizeSlice 480 48 96721227580738800 9508730287764504 sourceSizePrefix432 sourceSizeChunk480
private theorem sourceSizeChunk528 : (∑ k∈Finset.range 48,sourceSizeSlice (528+k))=9478996780922904 := by decide +kernel
private theorem sourceSizePrefix528 : (∑ k∈Finset.range 576,sourceSizeSlice k)=115708954649426208 :=
  join sourceSizeSlice 528 48 106229957868503304 9478996780922904 sourceSizePrefix480 sourceSizeChunk528
private theorem sourceSizeChunk576 : (∑ k∈Finset.range 48,sourceSizeSlice (576+k))=9449256827839512 := by decide +kernel
private theorem sourceSizePrefix576 : (∑ k∈Finset.range 624,sourceSizeSlice k)=125158211477265720 :=
  join sourceSizeSlice 576 48 115708954649426208 9449256827839512 sourceSizePrefix528 sourceSizeChunk576
private theorem sourceSizeChunk624 : (∑ k∈Finset.range 48,sourceSizeSlice (624+k))=9419510428514328 := by decide +kernel
private theorem sourceSizePrefix624 : (∑ k∈Finset.range 672,sourceSizeSlice k)=134577721905780048 :=
  join sourceSizeSlice 624 48 125158211477265720 9419510428514328 sourceSizePrefix576 sourceSizeChunk624
private theorem sourceSizeChunk672 : (∑ k∈Finset.range 48,sourceSizeSlice (672+k))=9389757582947352 := by decide +kernel
private theorem sourceSizePrefix672 : (∑ k∈Finset.range 720,sourceSizeSlice k)=143967479488727400 :=
  join sourceSizeSlice 672 48 134577721905780048 9389757582947352 sourceSizePrefix624 sourceSizeChunk672
private theorem sourceSizeChunk720 : (∑ k∈Finset.range 48,sourceSizeSlice (720+k))=9359998291138584 := by decide +kernel
private theorem sourceSizePrefix720 : (∑ k∈Finset.range 768,sourceSizeSlice k)=153327477779865984 :=
  join sourceSizeSlice 720 48 143967479488727400 9359998291138584 sourceSizePrefix672 sourceSizeChunk720
private theorem sourceSizeChunk768 : (∑ k∈Finset.range 48,sourceSizeSlice (768+k))=9330232553088024 := by decide +kernel
private theorem sourceSizePrefix768 : (∑ k∈Finset.range 816,sourceSizeSlice k)=162657710332954008 :=
  join sourceSizeSlice 768 48 153327477779865984 9330232553088024 sourceSizePrefix720 sourceSizeChunk768
private theorem sourceSizeChunk816 : (∑ k∈Finset.range 48,sourceSizeSlice (816+k))=9300460368795672 := by decide +kernel
private theorem sourceSizePrefix816 : (∑ k∈Finset.range 864,sourceSizeSlice k)=171958170701749680 :=
  join sourceSizeSlice 816 48 162657710332954008 9300460368795672 sourceSizePrefix768 sourceSizeChunk816
private theorem sourceSizeChunk864 : (∑ k∈Finset.range 48,sourceSizeSlice (864+k))=9270681738261528 := by decide +kernel
private theorem sourceSizePrefix864 : (∑ k∈Finset.range 912,sourceSizeSlice k)=181228852440011208 :=
  join sourceSizeSlice 864 48 171958170701749680 9270681738261528 sourceSizePrefix816 sourceSizeChunk864
private theorem sourceSizeChunk912 : (∑ k∈Finset.range 48,sourceSizeSlice (912+k))=9240896661485592 := by decide +kernel
private theorem sourceSizePrefix912 : (∑ k∈Finset.range 960,sourceSizeSlice k)=190469749101496800 :=
  join sourceSizeSlice 912 48 181228852440011208 9240896661485592 sourceSizePrefix864 sourceSizeChunk912
private theorem sourceSizeChunk960 : (∑ k∈Finset.range 48,sourceSizeSlice (960+k))=9211105138467864 := by decide +kernel
private theorem sourceSizePrefix960 : (∑ k∈Finset.range 1008,sourceSizeSlice k)=199680854239964664 :=
  join sourceSizeSlice 960 48 190469749101496800 9211105138467864 sourceSizePrefix912 sourceSizeChunk960
private theorem sourceSizeChunk1008 : (∑ k∈Finset.range 48,sourceSizeSlice (1008+k))=9181307169208344 := by decide +kernel
private theorem sourceSizePrefix1008 : (∑ k∈Finset.range 1056,sourceSizeSlice k)=208862161409173008 :=
  join sourceSizeSlice 1008 48 199680854239964664 9181307169208344 sourceSizePrefix960 sourceSizeChunk1008
private theorem sourceSizeChunk1056 : (∑ k∈Finset.range 48,sourceSizeSlice (1056+k))=9151502753707032 := by decide +kernel
private theorem sourceSizePrefix1056 : (∑ k∈Finset.range 1104,sourceSizeSlice k)=218013664162880040 :=
  join sourceSizeSlice 1056 48 208862161409173008 9151502753707032 sourceSizePrefix1008 sourceSizeChunk1056
private theorem sourceSizeChunk1104 : (∑ k∈Finset.range 48,sourceSizeSlice (1104+k))=9121691891963928 := by decide +kernel
private theorem sourceSizePrefix1104 : (∑ k∈Finset.range 1152,sourceSizeSlice k)=227135356054843968 :=
  join sourceSizeSlice 1104 48 218013664162880040 9121691891963928 sourceSizePrefix1056 sourceSizeChunk1104
private theorem sourceSizeChunk1152 : (∑ k∈Finset.range 48,sourceSizeSlice (1152+k))=9091874583979032 := by decide +kernel
private theorem sourceSizePrefix1152 : (∑ k∈Finset.range 1200,sourceSizeSlice k)=236227230638823000 :=
  join sourceSizeSlice 1152 48 227135356054843968 9091874583979032 sourceSizePrefix1104 sourceSizeChunk1152
private theorem sourceSizeChunk1200 : (∑ k∈Finset.range 48,sourceSizeSlice (1200+k))=9062050829752344 := by decide +kernel
private theorem sourceSizePrefix1200 : (∑ k∈Finset.range 1248,sourceSizeSlice k)=245289281468575344 :=
  join sourceSizeSlice 1200 48 236227230638823000 9062050829752344 sourceSizePrefix1152 sourceSizeChunk1200
private theorem sourceSizeChunk1248 : (∑ k∈Finset.range 48,sourceSizeSlice (1248+k))=9032220629283864 := by decide +kernel
private theorem sourceSizePrefix1248 : (∑ k∈Finset.range 1296,sourceSizeSlice k)=254321502097859208 :=
  join sourceSizeSlice 1248 48 245289281468575344 9032220629283864 sourceSizePrefix1200 sourceSizeChunk1248
private theorem sourceSizeChunk1296 : (∑ k∈Finset.range 48,sourceSizeSlice (1296+k))=9002383982573592 := by decide +kernel
private theorem sourceSizePrefix1296 : (∑ k∈Finset.range 1344,sourceSizeSlice k)=263323886080432800 :=
  join sourceSizeSlice 1296 48 254321502097859208 9002383982573592 sourceSizePrefix1248 sourceSizeChunk1296
private theorem sourceSizeChunk1344 : (∑ k∈Finset.range 48,sourceSizeSlice (1344+k))=8972540889621528 := by decide +kernel
private theorem sourceSizePrefix1344 : (∑ k∈Finset.range 1392,sourceSizeSlice k)=272296426970054328 :=
  join sourceSizeSlice 1344 48 263323886080432800 8972540889621528 sourceSizePrefix1296 sourceSizeChunk1344
private theorem sourceSizeChunk1392 : (∑ k∈Finset.range 48,sourceSizeSlice (1392+k))=8942691350427672 := by decide +kernel
private theorem sourceSizePrefix1392 : (∑ k∈Finset.range 1440,sourceSizeSlice k)=281239118320482000 :=
  join sourceSizeSlice 1392 48 272296426970054328 8942691350427672 sourceSizePrefix1344 sourceSizeChunk1392
private theorem sourceSizeChunk1440 : (∑ k∈Finset.range 48,sourceSizeSlice (1440+k))=8912835364992024 := by decide +kernel
private theorem sourceSizePrefix1440 : (∑ k∈Finset.range 1488,sourceSizeSlice k)=290151953685474024 :=
  join sourceSizeSlice 1440 48 281239118320482000 8912835364992024 sourceSizePrefix1392 sourceSizeChunk1440
private theorem sourceSizeChunk1488 : (∑ k∈Finset.range 48,sourceSizeSlice (1488+k))=8882972933314584 := by decide +kernel
private theorem sourceSizePrefix1488 : (∑ k∈Finset.range 1536,sourceSizeSlice k)=299034926618788608 :=
  join sourceSizeSlice 1488 48 290151953685474024 8882972933314584 sourceSizePrefix1440 sourceSizeChunk1488
private theorem sourceSizeChunk1536 : (∑ k∈Finset.range 48,sourceSizeSlice (1536+k))=8853104055395352 := by decide +kernel
private theorem sourceSizePrefix1536 : (∑ k∈Finset.range 1584,sourceSizeSlice k)=307888030674183960 :=
  join sourceSizeSlice 1536 48 299034926618788608 8853104055395352 sourceSizePrefix1488 sourceSizeChunk1536
private theorem sourceSizeChunk1584 : (∑ k∈Finset.range 48,sourceSizeSlice (1584+k))=8823228731234328 := by decide +kernel
private theorem sourceSizePrefix1584 : (∑ k∈Finset.range 1632,sourceSizeSlice k)=316711259405418288 :=
  join sourceSizeSlice 1584 48 307888030674183960 8823228731234328 sourceSizePrefix1536 sourceSizeChunk1584
private theorem sourceSizeChunk1632 : (∑ k∈Finset.range 48,sourceSizeSlice (1632+k))=8793346960831512 := by decide +kernel
private theorem sourceSizePrefix1632 : (∑ k∈Finset.range 1680,sourceSizeSlice k)=325504606366249800 :=
  join sourceSizeSlice 1632 48 316711259405418288 8793346960831512 sourceSizePrefix1584 sourceSizeChunk1632
private theorem sourceSizeChunk1680 : (∑ k∈Finset.range 48,sourceSizeSlice (1680+k))=8763458744186904 := by decide +kernel
private theorem sourceSizePrefix1680 : (∑ k∈Finset.range 1728,sourceSizeSlice k)=334268065110436704 :=
  join sourceSizeSlice 1680 48 325504606366249800 8763458744186904 sourceSizePrefix1632 sourceSizeChunk1680
private theorem sourceSizeChunk1728 : (∑ k∈Finset.range 48,sourceSizeSlice (1728+k))=8733564081300504 := by decide +kernel
private theorem sourceSizePrefix1728 : (∑ k∈Finset.range 1776,sourceSizeSlice k)=343001629191737208 :=
  join sourceSizeSlice 1728 48 334268065110436704 8733564081300504 sourceSizePrefix1680 sourceSizeChunk1728
private theorem sourceSizeChunk1776 : (∑ k∈Finset.range 48,sourceSizeSlice (1776+k))=8703662972172312 := by decide +kernel
private theorem sourceSizePrefix1776 : (∑ k∈Finset.range 1824,sourceSizeSlice k)=351705292163909520 :=
  join sourceSizeSlice 1776 48 343001629191737208 8703662972172312 sourceSizePrefix1728 sourceSizeChunk1776
private theorem sourceSizeChunk1824 : (∑ k∈Finset.range 48,sourceSizeSlice (1824+k))=8673755416802328 := by decide +kernel
private theorem sourceSizePrefix1824 : (∑ k∈Finset.range 1872,sourceSizeSlice k)=360379047580711848 :=
  join sourceSizeSlice 1824 48 351705292163909520 8673755416802328 sourceSizePrefix1776 sourceSizeChunk1824
private theorem sourceSizeChunk1872 : (∑ k∈Finset.range 48,sourceSizeSlice (1872+k))=8643841415190552 := by decide +kernel
private theorem sourceSizePrefix1872 : (∑ k∈Finset.range 1920,sourceSizeSlice k)=369022888995902400 :=
  join sourceSizeSlice 1872 48 360379047580711848 8643841415190552 sourceSizePrefix1824 sourceSizeChunk1872
private theorem sourceSizeChunk1920 : (∑ k∈Finset.range 48,sourceSizeSlice (1920+k))=8613920967336984 := by decide +kernel
private theorem sourceSizePrefix1920 : (∑ k∈Finset.range 1968,sourceSizeSlice k)=377636809963239384 :=
  join sourceSizeSlice 1920 48 369022888995902400 8613920967336984 sourceSizePrefix1872 sourceSizeChunk1920
private theorem sourceSizeChunk1968 : (∑ k∈Finset.range 48,sourceSizeSlice (1968+k))=8583994073241624 := by decide +kernel
private theorem sourceSizePrefix1968 : (∑ k∈Finset.range 2016,sourceSizeSlice k)=386220804036481008 :=
  join sourceSizeSlice 1968 48 377636809963239384 8583994073241624 sourceSizePrefix1920 sourceSizeChunk1968
private theorem sourceSizeChunk2016 : (∑ k∈Finset.range 48,sourceSizeSlice (2016+k))=8554060732904472 := by decide +kernel
private theorem sourceSizePrefix2016 : (∑ k∈Finset.range 2064,sourceSizeSlice k)=394774864769385480 :=
  join sourceSizeSlice 2016 48 386220804036481008 8554060732904472 sourceSizePrefix1968 sourceSizeChunk2016
private theorem sourceSizeChunk2064 : (∑ k∈Finset.range 48,sourceSizeSlice (2064+k))=8524120946325528 := by decide +kernel
private theorem sourceSizePrefix2064 : (∑ k∈Finset.range 2112,sourceSizeSlice k)=403298985715711008 :=
  join sourceSizeSlice 2064 48 394774864769385480 8524120946325528 sourceSizePrefix2016 sourceSizeChunk2064
private theorem sourceSizeChunk2112 : (∑ k∈Finset.range 48,sourceSizeSlice (2112+k))=8494174713504792 := by decide +kernel
private theorem sourceSizePrefix2112 : (∑ k∈Finset.range 2160,sourceSizeSlice k)=411793160429215800 :=
  join sourceSizeSlice 2112 48 403298985715711008 8494174713504792 sourceSizePrefix2064 sourceSizeChunk2112
private theorem sourceSizeChunk2160 : (∑ k∈Finset.range 48,sourceSizeSlice (2160+k))=8464222034442264 := by decide +kernel
private theorem sourceSizePrefix2160 : (∑ k∈Finset.range 2208,sourceSizeSlice k)=420257382463658064 :=
  join sourceSizeSlice 2160 48 411793160429215800 8464222034442264 sourceSizePrefix2112 sourceSizeChunk2160
private theorem sourceSizeChunk2208 : (∑ k∈Finset.range 48,sourceSizeSlice (2208+k))=8434262909137944 := by decide +kernel
private theorem sourceSizePrefix2208 : (∑ k∈Finset.range 2256,sourceSizeSlice k)=428691645372796008 :=
  join sourceSizeSlice 2208 48 420257382463658064 8434262909137944 sourceSizePrefix2160 sourceSizeChunk2208
private theorem sourceSizeChunk2256 : (∑ k∈Finset.range 48,sourceSizeSlice (2256+k))=8404297337591832 := by decide +kernel
private theorem sourceSizePrefix2256 : (∑ k∈Finset.range 2304,sourceSizeSlice k)=437095942710387840 :=
  join sourceSizeSlice 2256 48 428691645372796008 8404297337591832 sourceSizePrefix2208 sourceSizeChunk2256
private theorem sourceSizeChunk2304 : (∑ k∈Finset.range 48,sourceSizeSlice (2304+k))=8374325319803928 := by decide +kernel
private theorem sourceSizePrefix2304 : (∑ k∈Finset.range 2352,sourceSizeSlice k)=445470268030191768 :=
  join sourceSizeSlice 2304 48 437095942710387840 8374325319803928 sourceSizePrefix2256 sourceSizeChunk2304
private theorem sourceSizeChunk2352 : (∑ k∈Finset.range 48,sourceSizeSlice (2352+k))=8344346855774232 := by decide +kernel
private theorem sourceSizePrefix2352 : (∑ k∈Finset.range 2400,sourceSizeSlice k)=453814614885966000 :=
  join sourceSizeSlice 2352 48 445470268030191768 8344346855774232 sourceSizePrefix2304 sourceSizeChunk2352
private theorem sourceSizeChunk2400 : (∑ k∈Finset.range 48,sourceSizeSlice (2400+k))=8314361945502744 := by decide +kernel
private theorem sourceSizePrefix2400 : (∑ k∈Finset.range 2448,sourceSizeSlice k)=462128976831468744 :=
  join sourceSizeSlice 2400 48 453814614885966000 8314361945502744 sourceSizePrefix2352 sourceSizeChunk2400
private theorem sourceSizeChunk2448 : (∑ k∈Finset.range 48,sourceSizeSlice (2448+k))=8284370588989464 := by decide +kernel
private theorem sourceSizePrefix2448 : (∑ k∈Finset.range 2496,sourceSizeSlice k)=470413347420458208 :=
  join sourceSizeSlice 2448 48 462128976831468744 8284370588989464 sourceSizePrefix2400 sourceSizeChunk2448
private theorem sourceSizeChunk2496 : (∑ k∈Finset.range 48,sourceSizeSlice (2496+k))=8254372786234392 := by decide +kernel
private theorem sourceSizePrefix2496 : (∑ k∈Finset.range 2544,sourceSizeSlice k)=478667720206692600 :=
  join sourceSizeSlice 2496 48 470413347420458208 8254372786234392 sourceSizePrefix2448 sourceSizeChunk2496
private theorem sourceSizeChunk2544 : (∑ k∈Finset.range 48,sourceSizeSlice (2544+k))=8224368537237528 := by decide +kernel
private theorem sourceSizePrefix2544 : (∑ k∈Finset.range 2592,sourceSizeSlice k)=486892088743930128 :=
  join sourceSizeSlice 2544 48 478667720206692600 8224368537237528 sourceSizePrefix2496 sourceSizeChunk2544
private theorem sourceSizeChunk2592 : (∑ k∈Finset.range 48,sourceSizeSlice (2592+k))=8194357841998872 := by decide +kernel
private theorem sourceSizePrefix2592 : (∑ k∈Finset.range 2640,sourceSizeSlice k)=495086446585929000 :=
  join sourceSizeSlice 2592 48 486892088743930128 8194357841998872 sourceSizePrefix2544 sourceSizeChunk2592
private theorem sourceSizeChunk2640 : (∑ k∈Finset.range 48,sourceSizeSlice (2640+k))=8164340700518424 := by decide +kernel
private theorem sourceSizePrefix2640 : (∑ k∈Finset.range 2688,sourceSizeSlice k)=503250787286447424 :=
  join sourceSizeSlice 2640 48 495086446585929000 8164340700518424 sourceSizePrefix2592 sourceSizeChunk2640
private theorem sourceSizeChunk2688 : (∑ k∈Finset.range 48,sourceSizeSlice (2688+k))=8134317112796184 := by decide +kernel
private theorem sourceSizePrefix2688 : (∑ k∈Finset.range 2736,sourceSizeSlice k)=511385104399243608 :=
  join sourceSizeSlice 2688 48 503250787286447424 8134317112796184 sourceSizePrefix2640 sourceSizeChunk2688
private theorem sourceSizeChunk2736 : (∑ k∈Finset.range 48,sourceSizeSlice (2736+k))=8104287078832152 := by decide +kernel
private theorem sourceSizePrefix2736 : (∑ k∈Finset.range 2784,sourceSizeSlice k)=519489391478075760 :=
  join sourceSizeSlice 2736 48 511385104399243608 8104287078832152 sourceSizePrefix2688 sourceSizeChunk2736
private theorem sourceSizeChunk2784 : (∑ k∈Finset.range 48,sourceSizeSlice (2784+k))=8074250598626328 := by decide +kernel
private theorem sourceSizePrefix2784 : (∑ k∈Finset.range 2832,sourceSizeSlice k)=527563642076702088 :=
  join sourceSizeSlice 2784 48 519489391478075760 8074250598626328 sourceSizePrefix2736 sourceSizeChunk2784
private theorem sourceSizeChunk2832 : (∑ k∈Finset.range 48,sourceSizeSlice (2832+k))=8044207672178712 := by decide +kernel
private theorem sourceSizePrefix2832 : (∑ k∈Finset.range 2880,sourceSizeSlice k)=535607849748880800 :=
  join sourceSizeSlice 2832 48 527563642076702088 8044207672178712 sourceSizePrefix2784 sourceSizeChunk2832
private theorem sourceSizeChunk2880 : (∑ k∈Finset.range 48,sourceSizeSlice (2880+k))=8014158299489304 := by decide +kernel
private theorem sourceSizePrefix2880 : (∑ k∈Finset.range 2928,sourceSizeSlice k)=543622008048370104 :=
  join sourceSizeSlice 2880 48 535607849748880800 8014158299489304 sourceSizePrefix2832 sourceSizeChunk2880
private theorem sourceSizeChunk2928 : (∑ k∈Finset.range 48,sourceSizeSlice (2928+k))=7984102480558104 := by decide +kernel
private theorem sourceSizePrefix2928 : (∑ k∈Finset.range 2976,sourceSizeSlice k)=551606110528928208 :=
  join sourceSizeSlice 2928 48 543622008048370104 7984102480558104 sourceSizePrefix2880 sourceSizeChunk2928
private theorem sourceSizeChunk2976 : (∑ k∈Finset.range 48,sourceSizeSlice (2976+k))=7954040215385112 := by decide +kernel
private theorem sourceSizePrefix2976 : (∑ k∈Finset.range 3024,sourceSizeSlice k)=559560150744313320 :=
  join sourceSizeSlice 2976 48 551606110528928208 7954040215385112 sourceSizePrefix2928 sourceSizeChunk2976
private theorem sourceSizeChunk3024 : (∑ k∈Finset.range 48,sourceSizeSlice (3024+k))=7923971503970328 := by decide +kernel
private theorem sourceSizePrefix3024 : (∑ k∈Finset.range 3072,sourceSizeSlice k)=567484122248283648 :=
  join sourceSizeSlice 3024 48 559560150744313320 7923971503970328 sourceSizePrefix2976 sourceSizeChunk3024
private theorem sourceSizeChunk3072 : (∑ k∈Finset.range 48,sourceSizeSlice (3072+k))=7893896346313752 := by decide +kernel
private theorem sourceSizePrefix3072 : (∑ k∈Finset.range 3120,sourceSizeSlice k)=575378018594597400 :=
  join sourceSizeSlice 3072 48 567484122248283648 7893896346313752 sourceSizePrefix3024 sourceSizeChunk3072
private theorem sourceSizeChunk3120 : (∑ k∈Finset.range 48,sourceSizeSlice (3120+k))=7863814742415384 := by decide +kernel
private theorem sourceSizePrefix3120 : (∑ k∈Finset.range 3168,sourceSizeSlice k)=583241833337012784 :=
  join sourceSizeSlice 3120 48 575378018594597400 7863814742415384 sourceSizePrefix3072 sourceSizeChunk3120
private theorem sourceSizeChunk3168 : (∑ k∈Finset.range 48,sourceSizeSlice (3168+k))=7833726692275224 := by decide +kernel
private theorem sourceSizePrefix3168 : (∑ k∈Finset.range 3216,sourceSizeSlice k)=591075560029288008 :=
  join sourceSizeSlice 3168 48 583241833337012784 7833726692275224 sourceSizePrefix3120 sourceSizeChunk3168
private theorem sourceSizeChunk3216 : (∑ k∈Finset.range 48,sourceSizeSlice (3216+k))=7803632361152813 := by decide +kernel
private theorem sourceSizePrefix3216 : (∑ k∈Finset.range 3264,sourceSizeSlice k)=598879192390440821 :=
  join sourceSizeSlice 3216 48 591075560029288008 7803632361152813 sourceSizePrefix3168 sourceSizeChunk3216
private theorem sourceSizeChunk3264 : (∑ k∈Finset.range 48,sourceSizeSlice (3264+k))=7773552018494372 := by decide +kernel
private theorem sourceSizePrefix3264 : (∑ k∈Finset.range 3312,sourceSizeSlice k)=606652744408935193 :=
  join sourceSizeSlice 3264 48 598879192390440821 7773552018494372 sourceSizePrefix3216 sourceSizeChunk3264
private theorem sourceSizeChunk3312 : (∑ k∈Finset.range 1,sourceSizeSlice (3312+k))=80818009459279 := by decide +kernel
private theorem sourceSizePrefix3312 : (∑ k∈Finset.range 3313,sourceSizeSlice k)=606733562418394472 :=
  join sourceSizeSlice 3312 1 606652744408935193 80818009459279 sourceSizePrefix3264 sourceSizeChunk3312
private theorem sourceSize : shearCount 1048575 29536871295 3312 24555 116577=606733562418394472 :=
  (fastShearCount_eq 1048575 29536871295 3312 24555 116577 (by decide)).trans (show fastShearCount 1048575 29536871295 3312 24555 116577=606733562418394472 from sourceSizePrefix3312)

private def sourceGradeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 29536871295 3312 24555 116577 k r 1 0
private theorem sourceGradeChunk0 : (∑ k∈Finset.range 48,sourceGradeSlice (0+k))=89567002379399628808 := by decide +kernel
private theorem sourceGradePrefix0 : (∑ k∈Finset.range 48,sourceGradeSlice k)=89567002379399628808 :=
  by simpa only [Nat.zero_add] using sourceGradeChunk0
private theorem sourceGradeChunk48 : (∑ k∈Finset.range 48,sourceGradeSlice (48+k))=89671214476583018632 := by decide +kernel
private theorem sourceGradePrefix48 : (∑ k∈Finset.range 96,sourceGradeSlice k)=179238216855982647440 :=
  join sourceGradeSlice 48 48 89567002379399628808 89671214476583018632 sourceGradePrefix0 sourceGradeChunk48
private theorem sourceGradeChunk96 : (∑ k∈Finset.range 48,sourceGradeSlice (96+k))=89772419748614926600 := by decide +kernel
private theorem sourceGradePrefix96 : (∑ k∈Finset.range 144,sourceGradeSlice k)=269010636604597574040 :=
  join sourceGradeSlice 96 48 179238216855982647440 89772419748614926600 sourceGradePrefix48 sourceGradeChunk96
private theorem sourceGradeChunk144 : (∑ k∈Finset.range 48,sourceGradeSlice (144+k))=89870617576656140680 := by decide +kernel
private theorem sourceGradePrefix144 : (∑ k∈Finset.range 192,sourceGradeSlice k)=358881254181253714720 :=
  join sourceGradeSlice 144 48 269010636604597574040 89870617576656140680 sourceGradePrefix96 sourceGradeChunk144
private theorem sourceGradeChunk192 : (∑ k∈Finset.range 48,sourceGradeSlice (192+k))=89965807341867448840 := by decide +kernel
private theorem sourceGradePrefix192 : (∑ k∈Finset.range 240,sourceGradeSlice k)=448847061523121163560 :=
  join sourceGradeSlice 192 48 358881254181253714720 89965807341867448840 sourceGradePrefix144 sourceGradeChunk192
private theorem sourceGradeChunk240 : (∑ k∈Finset.range 48,sourceGradeSlice (240+k))=90057988425409639048 := by decide +kernel
private theorem sourceGradePrefix240 : (∑ k∈Finset.range 288,sourceGradeSlice k)=538905049948530802608 :=
  join sourceGradeSlice 240 48 448847061523121163560 90057988425409639048 sourceGradePrefix192 sourceGradeChunk240
private theorem sourceGradeChunk288 : (∑ k∈Finset.range 48,sourceGradeSlice (288+k))=90147160208443499272 := by decide +kernel
private theorem sourceGradePrefix288 : (∑ k∈Finset.range 336,sourceGradeSlice k)=629052210156974301880 :=
  join sourceGradeSlice 288 48 538905049948530802608 90147160208443499272 sourceGradePrefix240 sourceGradeChunk288
private theorem sourceGradeChunk336 : (∑ k∈Finset.range 48,sourceGradeSlice (336+k))=90233322072129817480 := by decide +kernel
private theorem sourceGradePrefix336 : (∑ k∈Finset.range 384,sourceGradeSlice k)=719285532229104119360 :=
  join sourceGradeSlice 336 48 629052210156974301880 90233322072129817480 sourceGradePrefix288 sourceGradeChunk336
private theorem sourceGradeChunk384 : (∑ k∈Finset.range 48,sourceGradeSlice (384+k))=90316473397629381640 := by decide +kernel
private theorem sourceGradePrefix384 : (∑ k∈Finset.range 432,sourceGradeSlice k)=809602005626733501000 :=
  join sourceGradeSlice 384 48 719285532229104119360 90316473397629381640 sourceGradePrefix336 sourceGradeChunk384
private theorem sourceGradeChunk432 : (∑ k∈Finset.range 48,sourceGradeSlice (432+k))=90396613566102979720 := by decide +kernel
private theorem sourceGradePrefix432 : (∑ k∈Finset.range 480,sourceGradeSlice k)=899998619192836480720 :=
  join sourceGradeSlice 432 48 809602005626733501000 90396613566102979720 sourceGradePrefix384 sourceGradeChunk432
private theorem sourceGradeChunk480 : (∑ k∈Finset.range 48,sourceGradeSlice (480+k))=90473741958711399688 := by decide +kernel
private theorem sourceGradePrefix480 : (∑ k∈Finset.range 528,sourceGradeSlice k)=990472361151547880408 :=
  join sourceGradeSlice 480 48 899998619192836480720 90473741958711399688 sourceGradePrefix432 sourceGradeChunk480
private theorem sourceGradeChunk528 : (∑ k∈Finset.range 48,sourceGradeSlice (528+k))=90547857956615429512 := by decide +kernel
private theorem sourceGradePrefix528 : (∑ k∈Finset.range 576,sourceGradeSlice k)=1081020219108163309920 :=
  join sourceGradeSlice 528 48 990472361151547880408 90547857956615429512 sourceGradePrefix480 sourceGradeChunk528
private theorem sourceGradeChunk576 : (∑ k∈Finset.range 48,sourceGradeSlice (576+k))=90618960940975857160 := by decide +kernel
private theorem sourceGradePrefix576 : (∑ k∈Finset.range 624,sourceGradeSlice k)=1171639180049139167080 :=
  join sourceGradeSlice 576 48 1081020219108163309920 90618960940975857160 sourceGradePrefix528 sourceGradeChunk576
private theorem sourceGradeChunk624 : (∑ k∈Finset.range 48,sourceGradeSlice (624+k))=90687050292953470600 := by decide +kernel
private theorem sourceGradePrefix624 : (∑ k∈Finset.range 672,sourceGradeSlice k)=1262326230342092637680 :=
  join sourceGradeSlice 624 48 1171639180049139167080 90687050292953470600 sourceGradePrefix576 sourceGradeChunk624
private theorem sourceGradeChunk672 : (∑ k∈Finset.range 48,sourceGradeSlice (672+k))=90752125393709057800 := by decide +kernel
private theorem sourceGradePrefix672 : (∑ k∈Finset.range 720,sourceGradeSlice k)=1353078355735801695480 :=
  join sourceGradeSlice 672 48 1262326230342092637680 90752125393709057800 sourceGradePrefix624 sourceGradeChunk672
private theorem sourceGradeChunk720 : (∑ k∈Finset.range 48,sourceGradeSlice (720+k))=90814185624403406728 := by decide +kernel
private theorem sourceGradePrefix720 : (∑ k∈Finset.range 768,sourceGradeSlice k)=1443892541360205102208 :=
  join sourceGradeSlice 720 48 1353078355735801695480 90814185624403406728 sourceGradePrefix672 sourceGradeChunk720
private theorem sourceGradeChunk768 : (∑ k∈Finset.range 48,sourceGradeSlice (768+k))=90873230366197305352 := by decide +kernel
private theorem sourceGradePrefix768 : (∑ k∈Finset.range 816,sourceGradeSlice k)=1534765771726402407560 :=
  join sourceGradeSlice 768 48 1443892541360205102208 90873230366197305352 sourceGradePrefix720 sourceGradeChunk768
private theorem sourceGradeChunk816 : (∑ k∈Finset.range 48,sourceGradeSlice (816+k))=90929259000251541640 := by decide +kernel
private theorem sourceGradePrefix816 : (∑ k∈Finset.range 864,sourceGradeSlice k)=1625695030726653949200 :=
  join sourceGradeSlice 816 48 1534765771726402407560 90929259000251541640 sourceGradePrefix768 sourceGradeChunk816
private theorem sourceGradeChunk864 : (∑ k∈Finset.range 48,sourceGradeSlice (864+k))=90982270907726903560 := by decide +kernel
private theorem sourceGradePrefix864 : (∑ k∈Finset.range 912,sourceGradeSlice k)=1716677301634380852760 :=
  join sourceGradeSlice 864 48 1625695030726653949200 90982270907726903560 sourceGradePrefix816 sourceGradeChunk864
private theorem sourceGradeChunk912 : (∑ k∈Finset.range 48,sourceGradeSlice (912+k))=91032265469784179080 := by decide +kernel
private theorem sourceGradePrefix912 : (∑ k∈Finset.range 960,sourceGradeSlice k)=1807709567104165031840 :=
  join sourceGradeSlice 912 48 1716677301634380852760 91032265469784179080 sourceGradePrefix864 sourceGradeChunk912
private theorem sourceGradeChunk960 : (∑ k∈Finset.range 48,sourceGradeSlice (960+k))=91079242067584156168 := by decide +kernel
private theorem sourceGradePrefix960 : (∑ k∈Finset.range 1008,sourceGradeSlice k)=1898788809171749188008 :=
  join sourceGradeSlice 960 48 1807709567104165031840 91079242067584156168 sourceGradePrefix912 sourceGradeChunk960
private theorem sourceGradeChunk1008 : (∑ k∈Finset.range 48,sourceGradeSlice (1008+k))=91123200082287622792 := by decide +kernel
private theorem sourceGradePrefix1008 : (∑ k∈Finset.range 1056,sourceGradeSlice k)=1989912009254036810800 :=
  join sourceGradeSlice 1008 48 1898788809171749188008 91123200082287622792 sourceGradePrefix960 sourceGradeChunk1008
private theorem sourceGradeChunk1056 : (∑ k∈Finset.range 48,sourceGradeSlice (1056+k))=91164138895055366920 := by decide +kernel
private theorem sourceGradePrefix1056 : (∑ k∈Finset.range 1104,sourceGradeSlice k)=2081076148149092177720 :=
  join sourceGradeSlice 1056 48 1989912009254036810800 91164138895055366920 sourceGradePrefix1008 sourceGradeChunk1056
private theorem sourceGradeChunk1104 : (∑ k∈Finset.range 48,sourceGradeSlice (1104+k))=91202057887048176520 := by decide +kernel
private theorem sourceGradePrefix1104 : (∑ k∈Finset.range 1152,sourceGradeSlice k)=2172278206036140354240 :=
  join sourceGradeSlice 1104 48 2081076148149092177720 91202057887048176520 sourceGradePrefix1056 sourceGradeChunk1104
private theorem sourceGradeChunk1152 : (∑ k∈Finset.range 48,sourceGradeSlice (1152+k))=91236956439426839560 := by decide +kernel
private theorem sourceGradePrefix1152 : (∑ k∈Finset.range 1200,sourceGradeSlice k)=2263515162475567193800 :=
  join sourceGradeSlice 1152 48 2172278206036140354240 91236956439426839560 sourceGradePrefix1104 sourceGradeChunk1152
private theorem sourceGradeChunk1200 : (∑ k∈Finset.range 48,sourceGradeSlice (1200+k))=91268833933352144008 := by decide +kernel
private theorem sourceGradePrefix1200 : (∑ k∈Finset.range 1248,sourceGradeSlice k)=2354783996408919337808 :=
  join sourceGradeSlice 1200 48 2263515162475567193800 91268833933352144008 sourceGradePrefix1152 sourceGradeChunk1200
private theorem sourceGradeChunk1248 : (∑ k∈Finset.range 48,sourceGradeSlice (1248+k))=91297689749984877832 := by decide +kernel
private theorem sourceGradePrefix1248 : (∑ k∈Finset.range 1296,sourceGradeSlice k)=2446081686158904215640 :=
  join sourceGradeSlice 1248 48 2354783996408919337808 91297689749984877832 sourceGradePrefix1200 sourceGradeChunk1248
private theorem sourceGradeChunk1296 : (∑ k∈Finset.range 48,sourceGradeSlice (1296+k))=91323523270485829000 := by decide +kernel
private theorem sourceGradePrefix1296 : (∑ k∈Finset.range 1344,sourceGradeSlice k)=2537405209429390044640 :=
  join sourceGradeSlice 1296 48 2446081686158904215640 91323523270485829000 sourceGradePrefix1248 sourceGradeChunk1296
private theorem sourceGradeChunk1344 : (∑ k∈Finset.range 48,sourceGradeSlice (1344+k))=91346333876015785480 := by decide +kernel
private theorem sourceGradePrefix1344 : (∑ k∈Finset.range 1392,sourceGradeSlice k)=2628751543305405830120 :=
  join sourceGradeSlice 1344 48 2537405209429390044640 91346333876015785480 sourceGradePrefix1296 sourceGradeChunk1344
private theorem sourceGradeChunk1392 : (∑ k∈Finset.range 48,sourceGradeSlice (1392+k))=91366120947735535240 := by decide +kernel
private theorem sourceGradePrefix1392 : (∑ k∈Finset.range 1440,sourceGradeSlice k)=2720117664253141365360 :=
  join sourceGradeSlice 1392 48 2628751543305405830120 91366120947735535240 sourceGradePrefix1344 sourceGradeChunk1392
private theorem sourceGradeChunk1440 : (∑ k∈Finset.range 48,sourceGradeSlice (1440+k))=91382883866805866248 := by decide +kernel
private theorem sourceGradePrefix1440 : (∑ k∈Finset.range 1488,sourceGradeSlice k)=2811500548119947231608 :=
  join sourceGradeSlice 1440 48 2720117664253141365360 91382883866805866248 sourceGradePrefix1392 sourceGradeChunk1440
private theorem sourceGradeChunk1488 : (∑ k∈Finset.range 48,sourceGradeSlice (1488+k))=91396622014387566472 := by decide +kernel
private theorem sourceGradePrefix1488 : (∑ k∈Finset.range 1536,sourceGradeSlice k)=2902897170134334798080 :=
  join sourceGradeSlice 1488 48 2811500548119947231608 91396622014387566472 sourceGradePrefix1440 sourceGradeChunk1488
private theorem sourceGradeChunk1536 : (∑ k∈Finset.range 48,sourceGradeSlice (1536+k))=91407334771641423880 := by decide +kernel
private theorem sourceGradePrefix1536 : (∑ k∈Finset.range 1584,sourceGradeSlice k)=2994304504905976221960 :=
  join sourceGradeSlice 1536 48 2902897170134334798080 91407334771641423880 sourceGradePrefix1488 sourceGradeChunk1536
private theorem sourceGradeChunk1584 : (∑ k∈Finset.range 48,sourceGradeSlice (1584+k))=91415021519728226440 := by decide +kernel
private theorem sourceGradePrefix1584 : (∑ k∈Finset.range 1632,sourceGradeSlice k)=3085719526425704448400 :=
  join sourceGradeSlice 1584 48 2994304504905976221960 91415021519728226440 sourceGradePrefix1536 sourceGradeChunk1584
private theorem sourceGradeChunk1632 : (∑ k∈Finset.range 48,sourceGradeSlice (1632+k))=91419681639808762120 := by decide +kernel
private theorem sourceGradePrefix1632 : (∑ k∈Finset.range 1680,sourceGradeSlice k)=3177139208065513210520 :=
  join sourceGradeSlice 1632 48 3085719526425704448400 91419681639808762120 sourceGradePrefix1584 sourceGradeChunk1632
private theorem sourceGradeChunk1680 : (∑ k∈Finset.range 48,sourceGradeSlice (1680+k))=91421314513043818888 := by decide +kernel
private theorem sourceGradePrefix1680 : (∑ k∈Finset.range 1728,sourceGradeSlice k)=3268560522578557029408 :=
  join sourceGradeSlice 1680 48 3177139208065513210520 91421314513043818888 sourceGradePrefix1632 sourceGradeChunk1680
private theorem sourceGradeChunk1728 : (∑ k∈Finset.range 48,sourceGradeSlice (1728+k))=91419919520594184712 := by decide +kernel
private theorem sourceGradePrefix1728 : (∑ k∈Finset.range 1776,sourceGradeSlice k)=3359980442099151214120 :=
  join sourceGradeSlice 1728 48 3268560522578557029408 91419919520594184712 sourceGradePrefix1680 sourceGradeChunk1728
private theorem sourceGradeChunk1776 : (∑ k∈Finset.range 48,sourceGradeSlice (1776+k))=91415496043620647560 := by decide +kernel
private theorem sourceGradePrefix1776 : (∑ k∈Finset.range 1824,sourceGradeSlice k)=3451395938142771861680 :=
  join sourceGradeSlice 1776 48 3359980442099151214120 91415496043620647560 sourceGradePrefix1728 sourceGradeChunk1776
private theorem sourceGradeChunk1824 : (∑ k∈Finset.range 48,sourceGradeSlice (1824+k))=91408043463283995400 := by decide +kernel
private theorem sourceGradePrefix1824 : (∑ k∈Finset.range 1872,sourceGradeSlice k)=3542803981606055857080 :=
  join sourceGradeSlice 1824 48 3451395938142771861680 91408043463283995400 sourceGradePrefix1776 sourceGradeChunk1824
private theorem sourceGradeChunk1872 : (∑ k∈Finset.range 48,sourceGradeSlice (1872+k))=91397561160745016200 := by decide +kernel
private theorem sourceGradePrefix1872 : (∑ k∈Finset.range 1920,sourceGradeSlice k)=3634201542766800873280 :=
  join sourceGradeSlice 1872 48 3542803981606055857080 91397561160745016200 sourceGradePrefix1824 sourceGradeChunk1872
private theorem sourceGradeChunk1920 : (∑ k∈Finset.range 48,sourceGradeSlice (1920+k))=91384048517164497928 := by decide +kernel
private theorem sourceGradePrefix1920 : (∑ k∈Finset.range 1968,sourceGradeSlice k)=3725585591283965371208 :=
  join sourceGradeSlice 1920 48 3634201542766800873280 91384048517164497928 sourceGradePrefix1872 sourceGradeChunk1920
private theorem sourceGradeChunk1968 : (∑ k∈Finset.range 48,sourceGradeSlice (1968+k))=91367504913703228552 := by decide +kernel
private theorem sourceGradePrefix1968 : (∑ k∈Finset.range 2016,sourceGradeSlice k)=3816953096197668599760 :=
  join sourceGradeSlice 1968 48 3725585591283965371208 91367504913703228552 sourceGradePrefix1920 sourceGradeChunk1968
private theorem sourceGradeChunk2016 : (∑ k∈Finset.range 48,sourceGradeSlice (2016+k))=91347929731521996040 := by decide +kernel
private theorem sourceGradePrefix2016 : (∑ k∈Finset.range 2064,sourceGradeSlice k)=3908301025929190595800 :=
  join sourceGradeSlice 2016 48 3816953096197668599760 91347929731521996040 sourceGradePrefix1968 sourceGradeChunk2016
private theorem sourceGradeChunk2064 : (∑ k∈Finset.range 48,sourceGradeSlice (2064+k))=91325322351781588360 := by decide +kernel
private theorem sourceGradePrefix2064 : (∑ k∈Finset.range 2112,sourceGradeSlice k)=3999626348280972184160 :=
  join sourceGradeSlice 2064 48 3908301025929190595800 91325322351781588360 sourceGradePrefix2016 sourceGradeChunk2064
private theorem sourceGradeChunk2112 : (∑ k∈Finset.range 48,sourceGradeSlice (2112+k))=91299682155642793480 := by decide +kernel
private theorem sourceGradePrefix2112 : (∑ k∈Finset.range 2160,sourceGradeSlice k)=4090926030436614977640 :=
  join sourceGradeSlice 2112 48 3999626348280972184160 91299682155642793480 sourceGradePrefix2064 sourceGradeChunk2112
private theorem sourceGradeChunk2160 : (∑ k∈Finset.range 48,sourceGradeSlice (2160+k))=91271008524266399368 := by decide +kernel
private theorem sourceGradePrefix2160 : (∑ k∈Finset.range 2208,sourceGradeSlice k)=4182197038960881377008 :=
  join sourceGradeSlice 2160 48 4090926030436614977640 91271008524266399368 sourceGradePrefix2112 sourceGradeChunk2160
private theorem sourceGradeChunk2208 : (∑ k∈Finset.range 48,sourceGradeSlice (2208+k))=91239300838813193992 := by decide +kernel
private theorem sourceGradePrefix2208 : (∑ k∈Finset.range 2256,sourceGradeSlice k)=4273436339799694571000 :=
  join sourceGradeSlice 2208 48 4182197038960881377008 91239300838813193992 sourceGradePrefix2160 sourceGradeChunk2208
private theorem sourceGradeChunk2256 : (∑ k∈Finset.range 48,sourceGradeSlice (2256+k))=91204558480443965320 := by decide +kernel
private theorem sourceGradePrefix2256 : (∑ k∈Finset.range 2304,sourceGradeSlice k)=4364640898280138536320 :=
  join sourceGradeSlice 2256 48 4273436339799694571000 91204558480443965320 sourceGradePrefix2208 sourceGradeChunk2256
private theorem sourceGradeChunk2304 : (∑ k∈Finset.range 48,sourceGradeSlice (2304+k))=91166780830319501320 := by decide +kernel
private theorem sourceGradePrefix2304 : (∑ k∈Finset.range 2352,sourceGradeSlice k)=4455807679110458037640 :=
  join sourceGradeSlice 2304 48 4364640898280138536320 91166780830319501320 sourceGradePrefix2256 sourceGradeChunk2304
private theorem sourceGradeChunk2352 : (∑ k∈Finset.range 48,sourceGradeSlice (2352+k))=91125967269600589960 := by decide +kernel
private theorem sourceGradePrefix2352 : (∑ k∈Finset.range 2400,sourceGradeSlice k)=4546933646380058627600 :=
  join sourceGradeSlice 2352 48 4455807679110458037640 91125967269600589960 sourceGradePrefix2304 sourceGradeChunk2352
private theorem sourceGradeChunk2400 : (∑ k∈Finset.range 48,sourceGradeSlice (2400+k))=91082117179448019208 := by decide +kernel
private theorem sourceGradePrefix2400 : (∑ k∈Finset.range 2448,sourceGradeSlice k)=4638015763559506646808 :=
  join sourceGradeSlice 2400 48 4546933646380058627600 91082117179448019208 sourceGradePrefix2352 sourceGradeChunk2400
private theorem sourceGradeChunk2448 : (∑ k∈Finset.range 48,sourceGradeSlice (2448+k))=91035229941022577032 := by decide +kernel
private theorem sourceGradePrefix2448 : (∑ k∈Finset.range 2496,sourceGradeSlice k)=4729050993500529223840 :=
  join sourceGradeSlice 2448 48 4638015763559506646808 91035229941022577032 sourceGradePrefix2400 sourceGradeChunk2448
private theorem sourceGradeChunk2496 : (∑ k∈Finset.range 48,sourceGradeSlice (2496+k))=90985304935485051400 := by decide +kernel
private theorem sourceGradePrefix2496 : (∑ k∈Finset.range 2544,sourceGradeSlice k)=4820036298436014275240 :=
  join sourceGradeSlice 2496 48 4729050993500529223840 90985304935485051400 sourceGradePrefix2448 sourceGradeChunk2496
private theorem sourceGradeChunk2544 : (∑ k∈Finset.range 48,sourceGradeSlice (2544+k))=90932341543996230280 := by decide +kernel
private theorem sourceGradePrefix2544 : (∑ k∈Finset.range 2592,sourceGradeSlice k)=4910968639980010505520 :=
  join sourceGradeSlice 2544 48 4820036298436014275240 90932341543996230280 sourceGradePrefix2496 sourceGradeChunk2544
private theorem sourceGradeChunk2592 : (∑ k∈Finset.range 48,sourceGradeSlice (2592+k))=90876339147716901640 := by decide +kernel
private theorem sourceGradePrefix2592 : (∑ k∈Finset.range 2640,sourceGradeSlice k)=5001844979127727407160 :=
  join sourceGradeSlice 2592 48 4910968639980010505520 90876339147716901640 sourceGradePrefix2544 sourceGradeChunk2592
private theorem sourceGradeChunk2640 : (∑ k∈Finset.range 48,sourceGradeSlice (2640+k))=90817297127807853448 := by decide +kernel
private theorem sourceGradePrefix2640 : (∑ k∈Finset.range 2688,sourceGradeSlice k)=5092662276255535260608 :=
  join sourceGradeSlice 2640 48 5001844979127727407160 90817297127807853448 sourceGradePrefix2592 sourceGradeChunk2640
private theorem sourceGradeChunk2688 : (∑ k∈Finset.range 48,sourceGradeSlice (2688+k))=90755214865429873672 := by decide +kernel
private theorem sourceGradePrefix2688 : (∑ k∈Finset.range 2736,sourceGradeSlice k)=5183417491120965134280 :=
  join sourceGradeSlice 2688 48 5092662276255535260608 90755214865429873672 sourceGradePrefix2640 sourceGradeChunk2688
private theorem sourceGradeChunk2736 : (∑ k∈Finset.range 48,sourceGradeSlice (2736+k))=90690091741743750280 := by decide +kernel
private theorem sourceGradePrefix2736 : (∑ k∈Finset.range 2784,sourceGradeSlice k)=5274107582862708884560 :=
  join sourceGradeSlice 2736 48 5183417491120965134280 90690091741743750280 sourceGradePrefix2688 sourceGradeChunk2736
private theorem sourceGradeChunk2784 : (∑ k∈Finset.range 48,sourceGradeSlice (2784+k))=90621927137910271240 := by decide +kernel
private theorem sourceGradePrefix2784 : (∑ k∈Finset.range 2832,sourceGradeSlice k)=5364729510000619155800 :=
  join sourceGradeSlice 2784 48 5274107582862708884560 90621927137910271240 sourceGradePrefix2736 sourceGradeChunk2784
private theorem sourceGradeChunk2832 : (∑ k∈Finset.range 48,sourceGradeSlice (2832+k))=90550720435090224520 := by decide +kernel
private theorem sourceGradePrefix2832 : (∑ k∈Finset.range 2880,sourceGradeSlice k)=5455280230435709380320 :=
  join sourceGradeSlice 2832 48 5364729510000619155800 90550720435090224520 sourceGradePrefix2784 sourceGradeChunk2832
private theorem sourceGradeChunk2880 : (∑ k∈Finset.range 48,sourceGradeSlice (2880+k))=90476471014444398088 := by decide +kernel
private theorem sourceGradePrefix2880 : (∑ k∈Finset.range 2928,sourceGradeSlice k)=5545756701450153778408 :=
  join sourceGradeSlice 2880 48 5455280230435709380320 90476471014444398088 sourceGradePrefix2832 sourceGradeChunk2880
private theorem sourceGradeChunk2928 : (∑ k∈Finset.range 48,sourceGradeSlice (2928+k))=90399178257133579912 := by decide +kernel
private theorem sourceGradePrefix2928 : (∑ k∈Finset.range 2976,sourceGradeSlice k)=5636155879707287358320 :=
  join sourceGradeSlice 2928 48 5545756701450153778408 90399178257133579912 sourceGradePrefix2880 sourceGradeChunk2928
private theorem sourceGradeChunk2976 : (∑ k∈Finset.range 48,sourceGradeSlice (2976+k))=90318841544318557960 := by decide +kernel
private theorem sourceGradePrefix2976 : (∑ k∈Finset.range 3024,sourceGradeSlice k)=5726474721251605916280 :=
  join sourceGradeSlice 2976 48 5636155879707287358320 90318841544318557960 sourceGradePrefix2928 sourceGradeChunk2976
private theorem sourceGradeChunk3024 : (∑ k∈Finset.range 48,sourceGradeSlice (3024+k))=90235460257160120200 := by decide +kernel
private theorem sourceGradePrefix3024 : (∑ k∈Finset.range 3072,sourceGradeSlice k)=5816710181508766036480 :=
  join sourceGradeSlice 3024 48 5726474721251605916280 90235460257160120200 sourceGradePrefix2976 sourceGradeChunk3024
private theorem sourceGradeChunk3072 : (∑ k∈Finset.range 48,sourceGradeSlice (3072+k))=90149033776819054600 := by decide +kernel
private theorem sourceGradePrefix3072 : (∑ k∈Finset.range 3120,sourceGradeSlice k)=5906859215285585091080 :=
  join sourceGradeSlice 3072 48 5816710181508766036480 90149033776819054600 sourceGradePrefix3024 sourceGradeChunk3072
private theorem sourceGradeChunk3120 : (∑ k∈Finset.range 48,sourceGradeSlice (3120+k))=90059561484456149128 := by decide +kernel
private theorem sourceGradePrefix3120 : (∑ k∈Finset.range 3168,sourceGradeSlice k)=5996918776770041240208 :=
  join sourceGradeSlice 3120 48 5906859215285585091080 90059561484456149128 sourceGradePrefix3072 sourceGradeChunk3120
private theorem sourceGradeChunk3168 : (∑ k∈Finset.range 48,sourceGradeSlice (3168+k))=89967042761232191752 := by decide +kernel
private theorem sourceGradePrefix3168 : (∑ k∈Finset.range 3216,sourceGradeSlice k)=6086885819531273431960 :=
  join sourceGradeSlice 3168 48 5996918776770041240208 89967042761232191752 sourceGradePrefix3120 sourceGradeChunk3168
private theorem sourceGradeChunk3216 : (∑ k∈Finset.range 48,sourceGradeSlice (3216+k))=89871481584673846148 := by decide +kernel
private theorem sourceGradePrefix3216 : (∑ k∈Finset.range 3264,sourceGradeSlice k)=6176757301115947278108 :=
  join sourceGradeSlice 3216 48 6086885819531273431960 89871481584673846148 sourceGradePrefix3168 sourceGradeChunk3216
private theorem sourceGradeChunk3264 : (∑ k∈Finset.range 48,sourceGradeSlice (3264+k))=89773441592724252392 := by decide +kernel
private theorem sourceGradePrefix3264 : (∑ k∈Finset.range 3312,sourceGradeSlice k)=6266530742708671530500 :=
  join sourceGradeSlice 3264 48 6176757301115947278108 89773441592724252392 sourceGradePrefix3216 sourceGradeChunk3264
private theorem sourceGradeChunk3312 : (∑ k∈Finset.range 1,sourceGradeSlice (3312+k))=934624384296479650 := by decide +kernel
private theorem sourceGradePrefix3312 : (∑ k∈Finset.range 3313,sourceGradeSlice k)=6267465367092968010150 :=
  join sourceGradeSlice 3312 1 6266530742708671530500 934624384296479650 sourceGradePrefix3264 sourceGradeChunk3312
private theorem sourceGrade : gradedMoment 1048575 29536871295 3312 24555 116577 1 0=6267465367092968010150 :=
  (fastGradedMoment_eq 1048575 29536871295 3312 24555 116577 1 0 (by decide)).trans (show fastGradedMoment 1048575 29536871295 3312 24555 116577 1 0=6267465367092968010150 from sourceGradePrefix3312)

private def sourcePowerSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 29536871295 3312 24555 116577 k r 0 1
private theorem sourcePowerChunk0 : (∑ k∈Finset.range 48,sourcePowerSlice (0+k))=34647700525364 := by decide +kernel
private theorem sourcePowerPrefix0 : (∑ k∈Finset.range 48,sourcePowerSlice k)=34647700525364 :=
  by simpa only [Nat.zero_add] using sourcePowerChunk0
private theorem sourcePowerChunk48 : (∑ k∈Finset.range 48,sourcePowerSlice (48+k))=240562693766900 := by decide +kernel
private theorem sourcePowerPrefix48 : (∑ k∈Finset.range 96,sourcePowerSlice k)=275210394292264 :=
  join sourcePowerSlice 48 48 34647700525364 240562693766900 sourcePowerPrefix0 sourcePowerChunk48
private theorem sourcePowerChunk96 : (∑ k∈Finset.range 48,sourcePowerSlice (96+k))=646722778281140 := by decide +kernel
private theorem sourcePowerPrefix96 : (∑ k∈Finset.range 144,sourcePowerSlice k)=921933172573404 :=
  join sourcePowerSlice 96 48 275210394292264 646722778281140 sourcePowerPrefix48 sourcePowerChunk96
private theorem sourcePowerChunk144 : (∑ k∈Finset.range 48,sourcePowerSlice (144+k))=1246942850511476 := by decide +kernel
private theorem sourcePowerPrefix144 : (∑ k∈Finset.range 192,sourcePowerSlice k)=2168876023084880 :=
  join sourcePowerSlice 144 48 921933172573404 1246942850511476 sourcePowerPrefix96 sourcePowerChunk144
private theorem sourcePowerChunk192 : (∑ k∈Finset.range 48,sourcePowerSlice (192+k))=2035037806901300 := by decide +kernel
private theorem sourcePowerPrefix192 : (∑ k∈Finset.range 240,sourcePowerSlice k)=4203913829986180 :=
  join sourcePowerSlice 192 48 2168876023084880 2035037806901300 sourcePowerPrefix144 sourcePowerChunk192
private theorem sourcePowerChunk240 : (∑ k∈Finset.range 48,sourcePowerSlice (240+k))=3004822543894004 := by decide +kernel
private theorem sourcePowerPrefix240 : (∑ k∈Finset.range 288,sourcePowerSlice k)=7208736373880184 :=
  join sourcePowerSlice 240 48 4203913829986180 3004822543894004 sourcePowerPrefix192 sourcePowerChunk240
private theorem sourcePowerChunk288 : (∑ k∈Finset.range 48,sourcePowerSlice (288+k))=4150111957932980 := by decide +kernel
private theorem sourcePowerPrefix288 : (∑ k∈Finset.range 336,sourcePowerSlice k)=11358848331813164 :=
  join sourcePowerSlice 288 48 7208736373880184 4150111957932980 sourcePowerPrefix240 sourcePowerChunk288
private theorem sourcePowerChunk336 : (∑ k∈Finset.range 48,sourcePowerSlice (336+k))=5464720945461620 := by decide +kernel
private theorem sourcePowerPrefix336 : (∑ k∈Finset.range 384,sourcePowerSlice k)=16823569277274784 :=
  join sourcePowerSlice 336 48 11358848331813164 5464720945461620 sourcePowerPrefix288 sourcePowerChunk336
private theorem sourcePowerChunk384 : (∑ k∈Finset.range 48,sourcePowerSlice (384+k))=6942464402923316 := by decide +kernel
private theorem sourcePowerPrefix384 : (∑ k∈Finset.range 432,sourcePowerSlice k)=23766033680198100 :=
  join sourcePowerSlice 384 48 16823569277274784 6942464402923316 sourcePowerPrefix336 sourcePowerChunk384
private theorem sourcePowerChunk432 : (∑ k∈Finset.range 48,sourcePowerSlice (432+k))=8577157226761460 := by decide +kernel
private theorem sourcePowerPrefix432 : (∑ k∈Finset.range 480,sourcePowerSlice k)=32343190906959560 :=
  join sourcePowerSlice 432 48 23766033680198100 8577157226761460 sourcePowerPrefix384 sourcePowerChunk432
private theorem sourcePowerChunk480 : (∑ k∈Finset.range 48,sourcePowerSlice (480+k))=10362614313419444 := by decide +kernel
private theorem sourcePowerPrefix480 : (∑ k∈Finset.range 528,sourcePowerSlice k)=42705805220379004 :=
  join sourcePowerSlice 480 48 32343190906959560 10362614313419444 sourcePowerPrefix432 sourcePowerChunk480
private theorem sourcePowerChunk528 : (∑ k∈Finset.range 48,sourcePowerSlice (528+k))=12292650559340660 := by decide +kernel
private theorem sourcePowerPrefix528 : (∑ k∈Finset.range 576,sourcePowerSlice k)=54998455779719664 :=
  join sourcePowerSlice 528 48 42705805220379004 12292650559340660 sourcePowerPrefix480 sourcePowerChunk528
private theorem sourcePowerChunk576 : (∑ k∈Finset.range 48,sourcePowerSlice (576+k))=14361080860968500 := by decide +kernel
private theorem sourcePowerPrefix576 : (∑ k∈Finset.range 624,sourcePowerSlice k)=69359536640688164 :=
  join sourcePowerSlice 576 48 54998455779719664 14361080860968500 sourcePowerPrefix528 sourcePowerChunk576
private theorem sourcePowerChunk624 : (∑ k∈Finset.range 48,sourcePowerSlice (624+k))=16561720114746356 := by decide +kernel
private theorem sourcePowerPrefix624 : (∑ k∈Finset.range 672,sourcePowerSlice k)=85921256755434520 :=
  join sourcePowerSlice 624 48 69359536640688164 16561720114746356 sourcePowerPrefix576 sourcePowerChunk624
private theorem sourcePowerChunk672 : (∑ k∈Finset.range 48,sourcePowerSlice (672+k))=18888383217117620 := by decide +kernel
private theorem sourcePowerPrefix672 : (∑ k∈Finset.range 720,sourcePowerSlice k)=104809639972552140 :=
  join sourcePowerSlice 672 48 85921256755434520 18888383217117620 sourcePowerPrefix624 sourcePowerChunk672
private theorem sourcePowerChunk720 : (∑ k∈Finset.range 48,sourcePowerSlice (720+k))=21334885064525684 := by decide +kernel
private theorem sourcePowerPrefix720 : (∑ k∈Finset.range 768,sourcePowerSlice k)=126144525037077824 :=
  join sourcePowerSlice 720 48 104809639972552140 21334885064525684 sourcePowerPrefix672 sourcePowerChunk720
private theorem sourcePowerChunk768 : (∑ k∈Finset.range 48,sourcePowerSlice (768+k))=23895040553413940 := by decide +kernel
private theorem sourcePowerPrefix768 : (∑ k∈Finset.range 816,sourcePowerSlice k)=150039565590491764 :=
  join sourcePowerSlice 768 48 126144525037077824 23895040553413940 sourcePowerPrefix720 sourcePowerChunk768
private theorem sourcePowerChunk816 : (∑ k∈Finset.range 48,sourcePowerSlice (816+k))=26562664580225780 := by decide +kernel
private theorem sourcePowerPrefix816 : (∑ k∈Finset.range 864,sourcePowerSlice k)=176602230170717544 :=
  join sourcePowerSlice 816 48 150039565590491764 26562664580225780 sourcePowerPrefix768 sourcePowerChunk816
private theorem sourcePowerChunk864 : (∑ k∈Finset.range 48,sourcePowerSlice (864+k))=29331572041404596 := by decide +kernel
private theorem sourcePowerPrefix864 : (∑ k∈Finset.range 912,sourcePowerSlice k)=205933802212122140 :=
  join sourcePowerSlice 864 48 176602230170717544 29331572041404596 sourcePowerPrefix816 sourcePowerChunk864
private theorem sourcePowerChunk912 : (∑ k∈Finset.range 48,sourcePowerSlice (912+k))=32195577833393780 := by decide +kernel
private theorem sourcePowerPrefix912 : (∑ k∈Finset.range 960,sourcePowerSlice k)=238129380045515920 :=
  join sourcePowerSlice 912 48 205933802212122140 32195577833393780 sourcePowerPrefix864 sourcePowerChunk912
private theorem sourcePowerChunk960 : (∑ k∈Finset.range 48,sourcePowerSlice (960+k))=35148496852636724 := by decide +kernel
private theorem sourcePowerPrefix960 : (∑ k∈Finset.range 1008,sourcePowerSlice k)=273277876898152644 :=
  join sourcePowerSlice 960 48 238129380045515920 35148496852636724 sourcePowerPrefix912 sourcePowerChunk960
private theorem sourcePowerChunk1008 : (∑ k∈Finset.range 48,sourcePowerSlice (1008+k))=38184143995576820 := by decide +kernel
private theorem sourcePowerPrefix1008 : (∑ k∈Finset.range 1056,sourcePowerSlice k)=311462020893729464 :=
  join sourcePowerSlice 1008 48 273277876898152644 38184143995576820 sourcePowerPrefix960 sourcePowerChunk1008
private theorem sourcePowerChunk1056 : (∑ k∈Finset.range 48,sourcePowerSlice (1056+k))=41296334158657460 := by decide +kernel
private theorem sourcePowerPrefix1056 : (∑ k∈Finset.range 1104,sourcePowerSlice k)=352758355052386924 :=
  join sourcePowerSlice 1056 48 311462020893729464 41296334158657460 sourcePowerPrefix1008 sourcePowerChunk1056
private theorem sourcePowerChunk1104 : (∑ k∈Finset.range 48,sourcePowerSlice (1104+k))=44478882238322036 := by decide +kernel
private theorem sourcePowerPrefix1104 : (∑ k∈Finset.range 1152,sourcePowerSlice k)=397237237290708960 :=
  join sourcePowerSlice 1104 48 352758355052386924 44478882238322036 sourcePowerPrefix1056 sourcePowerChunk1104
private theorem sourcePowerChunk1152 : (∑ k∈Finset.range 48,sourcePowerSlice (1152+k))=47725603131013940 := by decide +kernel
private theorem sourcePowerPrefix1152 : (∑ k∈Finset.range 1200,sourcePowerSlice k)=444962840421722900 :=
  join sourcePowerSlice 1152 48 397237237290708960 47725603131013940 sourcePowerPrefix1104 sourcePowerChunk1152
private theorem sourcePowerChunk1200 : (∑ k∈Finset.range 48,sourcePowerSlice (1200+k))=51030311733176564 := by decide +kernel
private theorem sourcePowerPrefix1200 : (∑ k∈Finset.range 1248,sourcePowerSlice k)=495993152154899464 :=
  join sourcePowerSlice 1200 48 444962840421722900 51030311733176564 sourcePowerPrefix1152 sourcePowerChunk1200
private theorem sourcePowerChunk1248 : (∑ k∈Finset.range 48,sourcePowerSlice (1248+k))=54386822941253300 := by decide +kernel
private theorem sourcePowerPrefix1248 : (∑ k∈Finset.range 1296,sourcePowerSlice k)=550379975096152764 :=
  join sourcePowerSlice 1248 48 495993152154899464 54386822941253300 sourcePowerPrefix1200 sourcePowerChunk1248
private theorem sourcePowerChunk1296 : (∑ k∈Finset.range 48,sourcePowerSlice (1296+k))=57788951651687540 := by decide +kernel
private theorem sourcePowerPrefix1296 : (∑ k∈Finset.range 1344,sourcePowerSlice k)=608168926747840304 :=
  join sourcePowerSlice 1296 48 550379975096152764 57788951651687540 sourcePowerPrefix1248 sourcePowerChunk1296
private theorem sourcePowerChunk1344 : (∑ k∈Finset.range 48,sourcePowerSlice (1344+k))=61230512760922676 := by decide +kernel
private theorem sourcePowerPrefix1344 : (∑ k∈Finset.range 1392,sourcePowerSlice k)=669399439508762980 :=
  join sourcePowerSlice 1344 48 608168926747840304 61230512760922676 sourcePowerPrefix1296 sourcePowerChunk1344
private theorem sourcePowerChunk1392 : (∑ k∈Finset.range 48,sourcePowerSlice (1392+k))=64705321165402100 := by decide +kernel
private theorem sourcePowerPrefix1392 : (∑ k∈Finset.range 1440,sourcePowerSlice k)=734104760674165080 :=
  join sourcePowerSlice 1392 48 669399439508762980 64705321165402100 sourcePowerPrefix1344 sourcePowerChunk1392
private theorem sourcePowerChunk1440 : (∑ k∈Finset.range 48,sourcePowerSlice (1440+k))=68207191761569204 := by decide +kernel
private theorem sourcePowerPrefix1440 : (∑ k∈Finset.range 1488,sourcePowerSlice k)=802311952435734284 :=
  join sourcePowerSlice 1440 48 734104760674165080 68207191761569204 sourcePowerPrefix1392 sourcePowerChunk1440
private theorem sourcePowerChunk1488 : (∑ k∈Finset.range 48,sourcePowerSlice (1488+k))=71729939445867380 := by decide +kernel
private theorem sourcePowerPrefix1488 : (∑ k∈Finset.range 1536,sourcePowerSlice k)=874041891881601664 :=
  join sourcePowerSlice 1488 48 802311952435734284 71729939445867380 sourcePowerPrefix1440 sourcePowerChunk1488
private theorem sourcePowerChunk1536 : (∑ k∈Finset.range 48,sourcePowerSlice (1536+k))=75267379114740020 := by decide +kernel
private theorem sourcePowerPrefix1536 : (∑ k∈Finset.range 1584,sourcePowerSlice k)=949309270996341684 :=
  join sourcePowerSlice 1536 48 874041891881601664 75267379114740020 sourcePowerPrefix1488 sourcePowerChunk1536
private theorem sourcePowerChunk1584 : (∑ k∈Finset.range 48,sourcePowerSlice (1584+k))=78813325664630516 := by decide +kernel
private theorem sourcePowerPrefix1584 : (∑ k∈Finset.range 1632,sourcePowerSlice k)=1028122596660972200 :=
  join sourcePowerSlice 1584 48 949309270996341684 78813325664630516 sourcePowerPrefix1536 sourcePowerChunk1584
private theorem sourcePowerChunk1632 : (∑ k∈Finset.range 48,sourcePowerSlice (1632+k))=82361593991982260 := by decide +kernel
private theorem sourcePowerPrefix1632 : (∑ k∈Finset.range 1680,sourcePowerSlice k)=1110484190652954460 :=
  join sourcePowerSlice 1632 48 1028122596660972200 82361593991982260 sourcePowerPrefix1584 sourcePowerChunk1632
private theorem sourcePowerChunk1680 : (∑ k∈Finset.range 48,sourcePowerSlice (1680+k))=85905998993238644 := by decide +kernel
private theorem sourcePowerPrefix1680 : (∑ k∈Finset.range 1728,sourcePowerSlice k)=1196390189646193104 :=
  join sourcePowerSlice 1680 48 1110484190652954460 85905998993238644 sourcePowerPrefix1632 sourcePowerChunk1680
private theorem sourcePowerChunk1728 : (∑ k∈Finset.range 48,sourcePowerSlice (1728+k))=89440355564843060 := by decide +kernel
private theorem sourcePowerPrefix1728 : (∑ k∈Finset.range 1776,sourcePowerSlice k)=1285830545211036164 :=
  join sourcePowerSlice 1728 48 1196390189646193104 89440355564843060 sourcePowerPrefix1680 sourcePowerChunk1728
private theorem sourcePowerChunk1776 : (∑ k∈Finset.range 48,sourcePowerSlice (1776+k))=92958478603238900 := by decide +kernel
private theorem sourcePowerPrefix1776 : (∑ k∈Finset.range 1824,sourcePowerSlice k)=1378789023814275064 :=
  join sourcePowerSlice 1776 48 1285830545211036164 92958478603238900 sourcePowerPrefix1728 sourcePowerChunk1776
private theorem sourcePowerChunk1824 : (∑ k∈Finset.range 48,sourcePowerSlice (1824+k))=96454183004869556 := by decide +kernel
private theorem sourcePowerPrefix1824 : (∑ k∈Finset.range 1872,sourcePowerSlice k)=1475243206819144620 :=
  join sourcePowerSlice 1824 48 1378789023814275064 96454183004869556 sourcePowerPrefix1776 sourcePowerChunk1824
private theorem sourcePowerChunk1872 : (∑ k∈Finset.range 48,sourcePowerSlice (1872+k))=99921283666178420 := by decide +kernel
private theorem sourcePowerPrefix1872 : (∑ k∈Finset.range 1920,sourcePowerSlice k)=1575164490485323040 :=
  join sourcePowerSlice 1872 48 1475243206819144620 99921283666178420 sourcePowerPrefix1824 sourcePowerChunk1872
private theorem sourcePowerChunk1920 : (∑ k∈Finset.range 48,sourcePowerSlice (1920+k))=103353595483608884 := by decide +kernel
private theorem sourcePowerPrefix1920 : (∑ k∈Finset.range 1968,sourcePowerSlice k)=1678518085968931924 :=
  join sourcePowerSlice 1920 48 1575164490485323040 103353595483608884 sourcePowerPrefix1872 sourcePowerChunk1920
private theorem sourcePowerChunk1968 : (∑ k∈Finset.range 48,sourcePowerSlice (1968+k))=106744933353604340 := by decide +kernel
private theorem sourcePowerPrefix1968 : (∑ k∈Finset.range 2016,sourcePowerSlice k)=1785263019322536264 :=
  join sourcePowerSlice 1968 48 1678518085968931924 106744933353604340 sourcePowerPrefix1920 sourcePowerChunk1968
private theorem sourcePowerChunk2016 : (∑ k∈Finset.range 48,sourcePowerSlice (2016+k))=110089112172608180 := by decide +kernel
private theorem sourcePowerPrefix2016 : (∑ k∈Finset.range 2064,sourcePowerSlice k)=1895352131495144444 :=
  join sourcePowerSlice 2016 48 1785263019322536264 110089112172608180 sourcePowerPrefix1968 sourcePowerChunk2016
private theorem sourcePowerChunk2064 : (∑ k∈Finset.range 48,sourcePowerSlice (2064+k))=113379946837063796 := by decide +kernel
private theorem sourcePowerPrefix2064 : (∑ k∈Finset.range 2112,sourcePowerSlice k)=2008732078332208240 :=
  join sourcePowerSlice 2064 48 1895352131495144444 113379946837063796 sourcePowerPrefix2016 sourcePowerChunk2064
private theorem sourcePowerChunk2112 : (∑ k∈Finset.range 48,sourcePowerSlice (2112+k))=116611252243414580 := by decide +kernel
private theorem sourcePowerPrefix2112 : (∑ k∈Finset.range 2160,sourcePowerSlice k)=2125343330575622820 :=
  join sourcePowerSlice 2112 48 2008732078332208240 116611252243414580 sourcePowerPrefix2064 sourcePowerChunk2112
private theorem sourcePowerChunk2160 : (∑ k∈Finset.range 48,sourcePowerSlice (2160+k))=119776843288103924 := by decide +kernel
private theorem sourcePowerPrefix2160 : (∑ k∈Finset.range 2208,sourcePowerSlice k)=2245120173863726744 :=
  join sourcePowerSlice 2160 48 2125343330575622820 119776843288103924 sourcePowerPrefix2112 sourcePowerChunk2160
private theorem sourcePowerChunk2208 : (∑ k∈Finset.range 48,sourcePowerSlice (2208+k))=122870534867575220 := by decide +kernel
private theorem sourcePowerPrefix2208 : (∑ k∈Finset.range 2256,sourcePowerSlice k)=2367990708731301964 :=
  join sourcePowerSlice 2208 48 2245120173863726744 122870534867575220 sourcePowerPrefix2160 sourcePowerChunk2208
private theorem sourcePowerChunk2256 : (∑ k∈Finset.range 48,sourcePowerSlice (2256+k))=125886141878271860 := by decide +kernel
private theorem sourcePowerPrefix2256 : (∑ k∈Finset.range 2304,sourcePowerSlice k)=2493876850609573824 :=
  join sourcePowerSlice 2256 48 2367990708731301964 125886141878271860 sourcePowerPrefix2208 sourcePowerChunk2256
private theorem sourcePowerChunk2304 : (∑ k∈Finset.range 48,sourcePowerSlice (2304+k))=128817479216637236 := by decide +kernel
private theorem sourcePowerPrefix2304 : (∑ k∈Finset.range 2352,sourcePowerSlice k)=2622694329826211060 :=
  join sourcePowerSlice 2304 48 2493876850609573824 128817479216637236 sourcePowerPrefix2256 sourcePowerChunk2304
private theorem sourcePowerChunk2352 : (∑ k∈Finset.range 48,sourcePowerSlice (2352+k))=131658361779114740 := by decide +kernel
private theorem sourcePowerPrefix2352 : (∑ k∈Finset.range 2400,sourcePowerSlice k)=2754352691605325800 :=
  join sourcePowerSlice 2352 48 2622694329826211060 131658361779114740 sourcePowerPrefix2304 sourcePowerChunk2352
private theorem sourcePowerChunk2400 : (∑ k∈Finset.range 48,sourcePowerSlice (2400+k))=134402604462147764 := by decide +kernel
private theorem sourcePowerPrefix2400 : (∑ k∈Finset.range 2448,sourcePowerSlice k)=2888755296067473564 :=
  join sourcePowerSlice 2400 48 2754352691605325800 134402604462147764 sourcePowerPrefix2352 sourcePowerChunk2400
private theorem sourcePowerChunk2448 : (∑ k∈Finset.range 48,sourcePowerSlice (2448+k))=137044022162179700 := by decide +kernel
private theorem sourcePowerPrefix2448 : (∑ k∈Finset.range 2496,sourcePowerSlice k)=3025799318229653264 :=
  join sourcePowerSlice 2448 48 2888755296067473564 137044022162179700 sourcePowerPrefix2400 sourcePowerChunk2448
private theorem sourcePowerChunk2496 : (∑ k∈Finset.range 48,sourcePowerSlice (2496+k))=139576429775653940 := by decide +kernel
private theorem sourcePowerPrefix2496 : (∑ k∈Finset.range 2544,sourcePowerSlice k)=3165375748005307204 :=
  join sourcePowerSlice 2496 48 3025799318229653264 139576429775653940 sourcePowerPrefix2448 sourcePowerChunk2496
private theorem sourcePowerChunk2544 : (∑ k∈Finset.range 48,sourcePowerSlice (2544+k))=141993642199013876 := by decide +kernel
private theorem sourcePowerPrefix2544 : (∑ k∈Finset.range 2592,sourcePowerSlice k)=3307369390204321080 :=
  join sourcePowerSlice 2544 48 3165375748005307204 141993642199013876 sourcePowerPrefix2496 sourcePowerChunk2544
private theorem sourcePowerChunk2592 : (∑ k∈Finset.range 48,sourcePowerSlice (2592+k))=144289474328702900 := by decide +kernel
private theorem sourcePowerPrefix2592 : (∑ k∈Finset.range 2640,sourcePowerSlice k)=3451658864533023980 :=
  join sourcePowerSlice 2592 48 3307369390204321080 144289474328702900 sourcePowerPrefix2544 sourcePowerChunk2592
private theorem sourcePowerChunk2640 : (∑ k∈Finset.range 48,sourcePowerSlice (2640+k))=146457741061164404 := by decide +kernel
private theorem sourcePowerPrefix2640 : (∑ k∈Finset.range 2688,sourcePowerSlice k)=3598116605594188384 :=
  join sourcePowerSlice 2640 48 3451658864533023980 146457741061164404 sourcePowerPrefix2592 sourcePowerChunk2640
private theorem sourcePowerChunk2688 : (∑ k∈Finset.range 48,sourcePowerSlice (2688+k))=148492257292841780 := by decide +kernel
private theorem sourcePowerPrefix2688 : (∑ k∈Finset.range 2736,sourcePowerSlice k)=3746608862887030164 :=
  join sourcePowerSlice 2688 48 3598116605594188384 148492257292841780 sourcePowerPrefix2640 sourcePowerChunk2688
private theorem sourcePowerChunk2736 : (∑ k∈Finset.range 48,sourcePowerSlice (2736+k))=150386837920178420 := by decide +kernel
private theorem sourcePowerPrefix2736 : (∑ k∈Finset.range 2784,sourcePowerSlice k)=3896995700807208584 :=
  join sourcePowerSlice 2736 48 3746608862887030164 150386837920178420 sourcePowerPrefix2688 sourcePowerChunk2736
private theorem sourcePowerChunk2784 : (∑ k∈Finset.range 48,sourcePowerSlice (2784+k))=152135297839617716 := by decide +kernel
private theorem sourcePowerPrefix2784 : (∑ k∈Finset.range 2832,sourcePowerSlice k)=4049130998646826300 :=
  join sourcePowerSlice 2784 48 3896995700807208584 152135297839617716 sourcePowerPrefix2736 sourcePowerChunk2784
private theorem sourcePowerChunk2832 : (∑ k∈Finset.range 48,sourcePowerSlice (2832+k))=153731451947603060 := by decide +kernel
private theorem sourcePowerPrefix2832 : (∑ k∈Finset.range 2880,sourcePowerSlice k)=4202862450594429360 :=
  join sourcePowerSlice 2832 48 4049130998646826300 153731451947603060 sourcePowerPrefix2784 sourcePowerChunk2832
private theorem sourcePowerChunk2880 : (∑ k∈Finset.range 48,sourcePowerSlice (2880+k))=155169115140577844 := by decide +kernel
private theorem sourcePowerPrefix2880 : (∑ k∈Finset.range 2928,sourcePowerSlice k)=4358031565735007204 :=
  join sourcePowerSlice 2880 48 4202862450594429360 155169115140577844 sourcePowerPrefix2832 sourcePowerChunk2880
private theorem sourcePowerChunk2928 : (∑ k∈Finset.range 48,sourcePowerSlice (2928+k))=156442102314985460 := by decide +kernel
private theorem sourcePowerPrefix2928 : (∑ k∈Finset.range 2976,sourcePowerSlice k)=4514473668049992664 :=
  join sourcePowerSlice 2928 48 4358031565735007204 156442102314985460 sourcePowerPrefix2880 sourcePowerChunk2928
private theorem sourcePowerChunk2976 : (∑ k∈Finset.range 48,sourcePowerSlice (2976+k))=157544228367269300 := by decide +kernel
private theorem sourcePowerPrefix2976 : (∑ k∈Finset.range 3024,sourcePowerSlice k)=4672017896417261964 :=
  join sourcePowerSlice 2976 48 4514473668049992664 157544228367269300 sourcePowerPrefix2928 sourcePowerChunk2976
private theorem sourcePowerChunk3024 : (∑ k∈Finset.range 48,sourcePowerSlice (3024+k))=158469308193872756 := by decide +kernel
private theorem sourcePowerPrefix3024 : (∑ k∈Finset.range 3072,sourcePowerSlice k)=4830487204611134720 :=
  join sourcePowerSlice 3024 48 4672017896417261964 158469308193872756 sourcePowerPrefix2976 sourcePowerChunk3024
private theorem sourcePowerChunk3072 : (∑ k∈Finset.range 48,sourcePowerSlice (3072+k))=159211156691239220 := by decide +kernel
private theorem sourcePowerPrefix3072 : (∑ k∈Finset.range 3120,sourcePowerSlice k)=4989698361302373940 :=
  join sourcePowerSlice 3072 48 4830487204611134720 159211156691239220 sourcePowerPrefix3024 sourcePowerChunk3072
private theorem sourcePowerChunk3120 : (∑ k∈Finset.range 48,sourcePowerSlice (3120+k))=159763588755812084 := by decide +kernel
private theorem sourcePowerPrefix3120 : (∑ k∈Finset.range 3168,sourcePowerSlice k)=5149461950058186024 :=
  join sourcePowerSlice 3120 48 4989698361302373940 159763588755812084 sourcePowerPrefix3072 sourcePowerChunk3120
private theorem sourcePowerChunk3168 : (∑ k∈Finset.range 48,sourcePowerSlice (3168+k))=160120419284034740 := by decide +kernel
private theorem sourcePowerPrefix3168 : (∑ k∈Finset.range 3216,sourcePowerSlice k)=5309582369342220764 :=
  join sourcePowerSlice 3168 48 5149461950058186024 160120419284034740 sourcePowerPrefix3120 sourcePowerChunk3168
private theorem sourcePowerChunk3216 : (∑ k∈Finset.range 48,sourcePowerSlice (3216+k))=160276001590197033 := by decide +kernel
private theorem sourcePowerPrefix3216 : (∑ k∈Finset.range 3264,sourcePowerSlice k)=5469858370932417797 :=
  join sourcePowerSlice 3216 48 5309582369342220764 160276001590197033 sourcePowerPrefix3168 sourcePowerChunk3216
private theorem sourcePowerChunk3264 : (∑ k∈Finset.range 48,sourcePowerSlice (3264+k))=160290691101137808 := by decide +kernel
private theorem sourcePowerPrefix3264 : (∑ k∈Finset.range 3312,sourcePowerSlice k)=5630149062033555605 :=
  join sourcePowerSlice 3264 48 5469858370932417797 160290691101137808 sourcePowerPrefix3216 sourcePowerChunk3264
private theorem sourcePowerChunk3312 : (∑ k∈Finset.range 1,sourcePowerSlice (3312+k))=1669695188923416 := by decide +kernel
private theorem sourcePowerPrefix3312 : (∑ k∈Finset.range 3313,sourcePowerSlice k)=5631818757222479021 :=
  join sourcePowerSlice 3312 1 5630149062033555605 1669695188923416 sourcePowerPrefix3264 sourcePowerChunk3312
private theorem sourcePower : gradedMoment 1048575 29536871295 3312 24555 116577 0 1=5631818757222479021 :=
  (fastGradedMoment_eq 1048575 29536871295 3312 24555 116577 0 1 (by decide)).trans (show fastGradedMoment 1048575 29536871295 3312 24555 116577 0 1=5631818757222479021 from sourcePowerPrefix3312)

private def cofactorSizeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityShear 1048575 29531365744 3311 24551 116577 k r
private theorem cofactorSizeChunk0 : (∑ k∈Finset.range 48,cofactorSizeSlice (0+k))=9802105137786000 := by decide +kernel
private theorem cofactorSizePrefix0 : (∑ k∈Finset.range 48,cofactorSizeSlice k)=9802105137786000 :=
  by simpa only [Nat.zero_add] using cofactorSizeChunk0
private theorem cofactorSizeChunk48 : (∑ k∈Finset.range 48,cofactorSizeSlice (48+k))=9772440925191312 := by decide +kernel
private theorem cofactorSizePrefix48 : (∑ k∈Finset.range 96,cofactorSizeSlice k)=19574546062977312 :=
  join cofactorSizeSlice 48 48 9802105137786000 9772440925191312 cofactorSizePrefix0 cofactorSizeChunk48
private theorem cofactorSizeChunk96 : (∑ k∈Finset.range 48,cofactorSizeSlice (96+k))=9742770266354832 := by decide +kernel
private theorem cofactorSizePrefix96 : (∑ k∈Finset.range 144,cofactorSizeSlice k)=29317316329332144 :=
  join cofactorSizeSlice 96 48 19574546062977312 9742770266354832 cofactorSizePrefix48 cofactorSizeChunk96
private theorem cofactorSizeChunk144 : (∑ k∈Finset.range 48,cofactorSizeSlice (144+k))=9713093161276560 := by decide +kernel
private theorem cofactorSizePrefix144 : (∑ k∈Finset.range 192,cofactorSizeSlice k)=39030409490608704 :=
  join cofactorSizeSlice 144 48 29317316329332144 9713093161276560 cofactorSizePrefix96 cofactorSizeChunk144
private theorem cofactorSizeChunk192 : (∑ k∈Finset.range 48,cofactorSizeSlice (192+k))=9683409609956496 := by decide +kernel
private theorem cofactorSizePrefix192 : (∑ k∈Finset.range 240,cofactorSizeSlice k)=48713819100565200 :=
  join cofactorSizeSlice 192 48 39030409490608704 9683409609956496 cofactorSizePrefix144 cofactorSizeChunk192
private theorem cofactorSizeChunk240 : (∑ k∈Finset.range 48,cofactorSizeSlice (240+k))=9653719612394640 := by decide +kernel
private theorem cofactorSizePrefix240 : (∑ k∈Finset.range 288,cofactorSizeSlice k)=58367538712959840 :=
  join cofactorSizeSlice 240 48 48713819100565200 9653719612394640 cofactorSizePrefix192 cofactorSizeChunk240
private theorem cofactorSizeChunk288 : (∑ k∈Finset.range 48,cofactorSizeSlice (288+k))=9624023168590992 := by decide +kernel
private theorem cofactorSizePrefix288 : (∑ k∈Finset.range 336,cofactorSizeSlice k)=67991561881550832 :=
  join cofactorSizeSlice 288 48 58367538712959840 9624023168590992 cofactorSizePrefix240 cofactorSizeChunk288
private theorem cofactorSizeChunk336 : (∑ k∈Finset.range 48,cofactorSizeSlice (336+k))=9594320278545552 := by decide +kernel
private theorem cofactorSizePrefix336 : (∑ k∈Finset.range 384,cofactorSizeSlice k)=77585882160096384 :=
  join cofactorSizeSlice 336 48 67991561881550832 9594320278545552 cofactorSizePrefix288 cofactorSizeChunk336
private theorem cofactorSizeChunk384 : (∑ k∈Finset.range 48,cofactorSizeSlice (384+k))=9564610942258320 := by decide +kernel
private theorem cofactorSizePrefix384 : (∑ k∈Finset.range 432,cofactorSizeSlice k)=87150493102354704 :=
  join cofactorSizeSlice 384 48 77585882160096384 9564610942258320 cofactorSizePrefix336 cofactorSizeChunk384
private theorem cofactorSizeChunk432 : (∑ k∈Finset.range 48,cofactorSizeSlice (432+k))=9534895159729296 := by decide +kernel
private theorem cofactorSizePrefix432 : (∑ k∈Finset.range 480,cofactorSizeSlice k)=96685388262084000 :=
  join cofactorSizeSlice 432 48 87150493102354704 9534895159729296 cofactorSizePrefix384 cofactorSizeChunk432
private theorem cofactorSizeChunk480 : (∑ k∈Finset.range 48,cofactorSizeSlice (480+k))=9505172930958480 := by decide +kernel
private theorem cofactorSizePrefix480 : (∑ k∈Finset.range 528,cofactorSizeSlice k)=106190561193042480 :=
  join cofactorSizeSlice 480 48 96685388262084000 9505172930958480 cofactorSizePrefix432 cofactorSizeChunk480
private theorem cofactorSizeChunk528 : (∑ k∈Finset.range 48,cofactorSizeSlice (528+k))=9475444255945872 := by decide +kernel
private theorem cofactorSizePrefix528 : (∑ k∈Finset.range 576,cofactorSizeSlice k)=115666005448988352 :=
  join cofactorSizeSlice 528 48 106190561193042480 9475444255945872 cofactorSizePrefix480 cofactorSizeChunk528
private theorem cofactorSizeChunk576 : (∑ k∈Finset.range 48,cofactorSizeSlice (576+k))=9445709134691472 := by decide +kernel
private theorem cofactorSizePrefix576 : (∑ k∈Finset.range 624,cofactorSizeSlice k)=125111714583679824 :=
  join cofactorSizeSlice 576 48 115666005448988352 9445709134691472 cofactorSizePrefix528 cofactorSizeChunk576
private theorem cofactorSizeChunk624 : (∑ k∈Finset.range 48,cofactorSizeSlice (624+k))=9415967567195280 := by decide +kernel
private theorem cofactorSizePrefix624 : (∑ k∈Finset.range 672,cofactorSizeSlice k)=134527682150875104 :=
  join cofactorSizeSlice 624 48 125111714583679824 9415967567195280 cofactorSizePrefix576 cofactorSizeChunk624
private theorem cofactorSizeChunk672 : (∑ k∈Finset.range 48,cofactorSizeSlice (672+k))=9386219553457296 := by decide +kernel
private theorem cofactorSizePrefix672 : (∑ k∈Finset.range 720,cofactorSizeSlice k)=143913901704332400 :=
  join cofactorSizeSlice 672 48 134527682150875104 9386219553457296 cofactorSizePrefix624 cofactorSizeChunk672
private theorem cofactorSizeChunk720 : (∑ k∈Finset.range 48,cofactorSizeSlice (720+k))=9356465093477520 := by decide +kernel
private theorem cofactorSizePrefix720 : (∑ k∈Finset.range 768,cofactorSizeSlice k)=153270366797809920 :=
  join cofactorSizeSlice 720 48 143913901704332400 9356465093477520 cofactorSizePrefix672 cofactorSizeChunk720
private theorem cofactorSizeChunk768 : (∑ k∈Finset.range 48,cofactorSizeSlice (768+k))=9326704187255952 := by decide +kernel
private theorem cofactorSizePrefix768 : (∑ k∈Finset.range 816,cofactorSizeSlice k)=162597070985065872 :=
  join cofactorSizeSlice 768 48 153270366797809920 9326704187255952 cofactorSizePrefix720 cofactorSizeChunk768
private theorem cofactorSizeChunk816 : (∑ k∈Finset.range 48,cofactorSizeSlice (816+k))=9296936834792592 := by decide +kernel
private theorem cofactorSizePrefix816 : (∑ k∈Finset.range 864,cofactorSizeSlice k)=171894007819858464 :=
  join cofactorSizeSlice 816 48 162597070985065872 9296936834792592 cofactorSizePrefix768 cofactorSizeChunk816
private theorem cofactorSizeChunk864 : (∑ k∈Finset.range 48,cofactorSizeSlice (864+k))=9267163036087440 := by decide +kernel
private theorem cofactorSizePrefix864 : (∑ k∈Finset.range 912,cofactorSizeSlice k)=181161170855945904 :=
  join cofactorSizeSlice 864 48 171894007819858464 9267163036087440 cofactorSizePrefix816 cofactorSizeChunk864
private theorem cofactorSizeChunk912 : (∑ k∈Finset.range 48,cofactorSizeSlice (912+k))=9237382791140496 := by decide +kernel
private theorem cofactorSizePrefix912 : (∑ k∈Finset.range 960,cofactorSizeSlice k)=190398553647086400 :=
  join cofactorSizeSlice 912 48 181161170855945904 9237382791140496 cofactorSizePrefix864 cofactorSizeChunk912
private theorem cofactorSizeChunk960 : (∑ k∈Finset.range 48,cofactorSizeSlice (960+k))=9207596099951760 := by decide +kernel
private theorem cofactorSizePrefix960 : (∑ k∈Finset.range 1008,cofactorSizeSlice k)=199606149747038160 :=
  join cofactorSizeSlice 960 48 190398553647086400 9207596099951760 cofactorSizePrefix912 cofactorSizeChunk960
private theorem cofactorSizeChunk1008 : (∑ k∈Finset.range 48,cofactorSizeSlice (1008+k))=9177802962521232 := by decide +kernel
private theorem cofactorSizePrefix1008 : (∑ k∈Finset.range 1056,cofactorSizeSlice k)=208783952709559392 :=
  join cofactorSizeSlice 1008 48 199606149747038160 9177802962521232 cofactorSizePrefix960 cofactorSizeChunk1008
private theorem cofactorSizeChunk1056 : (∑ k∈Finset.range 48,cofactorSizeSlice (1056+k))=9148003378848912 := by decide +kernel
private theorem cofactorSizePrefix1056 : (∑ k∈Finset.range 1104,cofactorSizeSlice k)=217931956088408304 :=
  join cofactorSizeSlice 1056 48 208783952709559392 9148003378848912 cofactorSizePrefix1008 cofactorSizeChunk1056
private theorem cofactorSizeChunk1104 : (∑ k∈Finset.range 48,cofactorSizeSlice (1104+k))=9118197348934800 := by decide +kernel
private theorem cofactorSizePrefix1104 : (∑ k∈Finset.range 1152,cofactorSizeSlice k)=227050153437343104 :=
  join cofactorSizeSlice 1104 48 217931956088408304 9118197348934800 cofactorSizePrefix1056 cofactorSizeChunk1104
private theorem cofactorSizeChunk1152 : (∑ k∈Finset.range 48,cofactorSizeSlice (1152+k))=9088384872778896 := by decide +kernel
private theorem cofactorSizePrefix1152 : (∑ k∈Finset.range 1200,cofactorSizeSlice k)=236138538310122000 :=
  join cofactorSizeSlice 1152 48 227050153437343104 9088384872778896 cofactorSizePrefix1104 cofactorSizeChunk1152
private theorem cofactorSizeChunk1200 : (∑ k∈Finset.range 48,cofactorSizeSlice (1200+k))=9058565950381200 := by decide +kernel
private theorem cofactorSizePrefix1200 : (∑ k∈Finset.range 1248,cofactorSizeSlice k)=245197104260503200 :=
  join cofactorSizeSlice 1200 48 236138538310122000 9058565950381200 cofactorSizePrefix1152 cofactorSizeChunk1200
private theorem cofactorSizeChunk1248 : (∑ k∈Finset.range 48,cofactorSizeSlice (1248+k))=9028740581741712 := by decide +kernel
private theorem cofactorSizePrefix1248 : (∑ k∈Finset.range 1296,cofactorSizeSlice k)=254225844842244912 :=
  join cofactorSizeSlice 1248 48 245197104260503200 9028740581741712 cofactorSizePrefix1200 cofactorSizeChunk1248
private theorem cofactorSizeChunk1296 : (∑ k∈Finset.range 48,cofactorSizeSlice (1296+k))=8998908766860432 := by decide +kernel
private theorem cofactorSizePrefix1296 : (∑ k∈Finset.range 1344,cofactorSizeSlice k)=263224753609105344 :=
  join cofactorSizeSlice 1296 48 254225844842244912 8998908766860432 cofactorSizePrefix1248 cofactorSizeChunk1296
private theorem cofactorSizeChunk1344 : (∑ k∈Finset.range 48,cofactorSizeSlice (1344+k))=8969070505737360 := by decide +kernel
private theorem cofactorSizePrefix1344 : (∑ k∈Finset.range 1392,cofactorSizeSlice k)=272193824114842704 :=
  join cofactorSizeSlice 1344 48 263224753609105344 8969070505737360 cofactorSizePrefix1296 cofactorSizeChunk1344
private theorem cofactorSizeChunk1392 : (∑ k∈Finset.range 48,cofactorSizeSlice (1392+k))=8939225798372496 := by decide +kernel
private theorem cofactorSizePrefix1392 : (∑ k∈Finset.range 1440,cofactorSizeSlice k)=281133049913215200 :=
  join cofactorSizeSlice 1392 48 272193824114842704 8939225798372496 cofactorSizePrefix1344 cofactorSizeChunk1392
private theorem cofactorSizeChunk1440 : (∑ k∈Finset.range 48,cofactorSizeSlice (1440+k))=8909374644765840 := by decide +kernel
private theorem cofactorSizePrefix1440 : (∑ k∈Finset.range 1488,cofactorSizeSlice k)=290042424557981040 :=
  join cofactorSizeSlice 1440 48 281133049913215200 8909374644765840 cofactorSizePrefix1392 cofactorSizeChunk1440
private theorem cofactorSizeChunk1488 : (∑ k∈Finset.range 48,cofactorSizeSlice (1488+k))=8879517044917392 := by decide +kernel
private theorem cofactorSizePrefix1488 : (∑ k∈Finset.range 1536,cofactorSizeSlice k)=298921941602898432 :=
  join cofactorSizeSlice 1488 48 290042424557981040 8879517044917392 cofactorSizePrefix1440 cofactorSizeChunk1488
private theorem cofactorSizeChunk1536 : (∑ k∈Finset.range 48,cofactorSizeSlice (1536+k))=8849652998827152 := by decide +kernel
private theorem cofactorSizePrefix1536 : (∑ k∈Finset.range 1584,cofactorSizeSlice k)=307771594601725584 :=
  join cofactorSizeSlice 1536 48 298921941602898432 8849652998827152 cofactorSizePrefix1488 cofactorSizeChunk1536
private theorem cofactorSizeChunk1584 : (∑ k∈Finset.range 48,cofactorSizeSlice (1584+k))=8819782506495120 := by decide +kernel
private theorem cofactorSizePrefix1584 : (∑ k∈Finset.range 1632,cofactorSizeSlice k)=316591377108220704 :=
  join cofactorSizeSlice 1584 48 307771594601725584 8819782506495120 cofactorSizePrefix1536 cofactorSizeChunk1584
private theorem cofactorSizeChunk1632 : (∑ k∈Finset.range 48,cofactorSizeSlice (1632+k))=8789905567921296 := by decide +kernel
private theorem cofactorSizePrefix1632 : (∑ k∈Finset.range 1680,cofactorSizeSlice k)=325381282676142000 :=
  join cofactorSizeSlice 1632 48 316591377108220704 8789905567921296 cofactorSizePrefix1584 cofactorSizeChunk1632
private theorem cofactorSizeChunk1680 : (∑ k∈Finset.range 48,cofactorSizeSlice (1680+k))=8760022183105680 := by decide +kernel
private theorem cofactorSizePrefix1680 : (∑ k∈Finset.range 1728,cofactorSizeSlice k)=334141304859247680 :=
  join cofactorSizeSlice 1680 48 325381282676142000 8760022183105680 cofactorSizePrefix1632 cofactorSizeChunk1680
private theorem cofactorSizeChunk1728 : (∑ k∈Finset.range 48,cofactorSizeSlice (1728+k))=8730132352048272 := by decide +kernel
private theorem cofactorSizePrefix1728 : (∑ k∈Finset.range 1776,cofactorSizeSlice k)=342871437211295952 :=
  join cofactorSizeSlice 1728 48 334141304859247680 8730132352048272 cofactorSizePrefix1680 cofactorSizeChunk1728
private theorem cofactorSizeChunk1776 : (∑ k∈Finset.range 48,cofactorSizeSlice (1776+k))=8700236074749072 := by decide +kernel
private theorem cofactorSizePrefix1776 : (∑ k∈Finset.range 1824,cofactorSizeSlice k)=351571673286045024 :=
  join cofactorSizeSlice 1776 48 342871437211295952 8700236074749072 cofactorSizePrefix1728 cofactorSizeChunk1776
private theorem cofactorSizeChunk1824 : (∑ k∈Finset.range 48,cofactorSizeSlice (1824+k))=8670333351208080 := by decide +kernel
private theorem cofactorSizePrefix1824 : (∑ k∈Finset.range 1872,cofactorSizeSlice k)=360242006637253104 :=
  join cofactorSizeSlice 1824 48 351571673286045024 8670333351208080 cofactorSizePrefix1776 cofactorSizeChunk1824
private theorem cofactorSizeChunk1872 : (∑ k∈Finset.range 48,cofactorSizeSlice (1872+k))=8640424181425296 := by decide +kernel
private theorem cofactorSizePrefix1872 : (∑ k∈Finset.range 1920,cofactorSizeSlice k)=368882430818678400 :=
  join cofactorSizeSlice 1872 48 360242006637253104 8640424181425296 cofactorSizePrefix1824 cofactorSizeChunk1872
private theorem cofactorSizeChunk1920 : (∑ k∈Finset.range 48,cofactorSizeSlice (1920+k))=8610508565400720 := by decide +kernel
private theorem cofactorSizePrefix1920 : (∑ k∈Finset.range 1968,cofactorSizeSlice k)=377492939384079120 :=
  join cofactorSizeSlice 1920 48 368882430818678400 8610508565400720 cofactorSizePrefix1872 cofactorSizeChunk1920
private theorem cofactorSizeChunk1968 : (∑ k∈Finset.range 48,cofactorSizeSlice (1968+k))=8580586503134352 := by decide +kernel
private theorem cofactorSizePrefix1968 : (∑ k∈Finset.range 2016,cofactorSizeSlice k)=386073525887213472 :=
  join cofactorSizeSlice 1968 48 377492939384079120 8580586503134352 cofactorSizePrefix1920 cofactorSizeChunk1968
private theorem cofactorSizeChunk2016 : (∑ k∈Finset.range 48,cofactorSizeSlice (2016+k))=8550657994626192 := by decide +kernel
private theorem cofactorSizePrefix2016 : (∑ k∈Finset.range 2064,cofactorSizeSlice k)=394624183881839664 :=
  join cofactorSizeSlice 2016 48 386073525887213472 8550657994626192 cofactorSizePrefix1968 cofactorSizeChunk2016
private theorem cofactorSizeChunk2064 : (∑ k∈Finset.range 48,cofactorSizeSlice (2064+k))=8520723039876240 := by decide +kernel
private theorem cofactorSizePrefix2064 : (∑ k∈Finset.range 2112,cofactorSizeSlice k)=403144906921715904 :=
  join cofactorSizeSlice 2064 48 394624183881839664 8520723039876240 cofactorSizePrefix2016 cofactorSizeChunk2064
private theorem cofactorSizeChunk2112 : (∑ k∈Finset.range 48,cofactorSizeSlice (2112+k))=8490781638884496 := by decide +kernel
private theorem cofactorSizePrefix2112 : (∑ k∈Finset.range 2160,cofactorSizeSlice k)=411635688560600400 :=
  join cofactorSizeSlice 2112 48 403144906921715904 8490781638884496 cofactorSizePrefix2064 cofactorSizeChunk2112
private theorem cofactorSizeChunk2160 : (∑ k∈Finset.range 48,cofactorSizeSlice (2160+k))=8460833791650960 := by decide +kernel
private theorem cofactorSizePrefix2160 : (∑ k∈Finset.range 2208,cofactorSizeSlice k)=420096522352251360 :=
  join cofactorSizeSlice 2160 48 411635688560600400 8460833791650960 cofactorSizePrefix2112 cofactorSizeChunk2160
private theorem cofactorSizeChunk2208 : (∑ k∈Finset.range 48,cofactorSizeSlice (2208+k))=8430879498175632 := by decide +kernel
private theorem cofactorSizePrefix2208 : (∑ k∈Finset.range 2256,cofactorSizeSlice k)=428527401850426992 :=
  join cofactorSizeSlice 2208 48 420096522352251360 8430879498175632 cofactorSizePrefix2160 cofactorSizeChunk2208
private theorem cofactorSizeChunk2256 : (∑ k∈Finset.range 48,cofactorSizeSlice (2256+k))=8400918758458512 := by decide +kernel
private theorem cofactorSizePrefix2256 : (∑ k∈Finset.range 2304,cofactorSizeSlice k)=436928320608885504 :=
  join cofactorSizeSlice 2256 48 428527401850426992 8400918758458512 cofactorSizePrefix2208 cofactorSizeChunk2256
private theorem cofactorSizeChunk2304 : (∑ k∈Finset.range 48,cofactorSizeSlice (2304+k))=8370951572499600 := by decide +kernel
private theorem cofactorSizePrefix2304 : (∑ k∈Finset.range 2352,cofactorSizeSlice k)=445299272181385104 :=
  join cofactorSizeSlice 2304 48 436928320608885504 8370951572499600 cofactorSizePrefix2256 cofactorSizeChunk2304
private theorem cofactorSizeChunk2352 : (∑ k∈Finset.range 48,cofactorSizeSlice (2352+k))=8340977940298896 := by decide +kernel
private theorem cofactorSizePrefix2352 : (∑ k∈Finset.range 2400,cofactorSizeSlice k)=453640250121684000 :=
  join cofactorSizeSlice 2352 48 445299272181385104 8340977940298896 cofactorSizePrefix2304 cofactorSizeChunk2352
private theorem cofactorSizeChunk2400 : (∑ k∈Finset.range 48,cofactorSizeSlice (2400+k))=8310997861856400 := by decide +kernel
private theorem cofactorSizePrefix2400 : (∑ k∈Finset.range 2448,cofactorSizeSlice k)=461951247983540400 :=
  join cofactorSizeSlice 2400 48 453640250121684000 8310997861856400 cofactorSizePrefix2352 cofactorSizeChunk2400
private theorem cofactorSizeChunk2448 : (∑ k∈Finset.range 48,cofactorSizeSlice (2448+k))=8281011337172112 := by decide +kernel
private theorem cofactorSizePrefix2448 : (∑ k∈Finset.range 2496,cofactorSizeSlice k)=470232259320712512 :=
  join cofactorSizeSlice 2448 48 461951247983540400 8281011337172112 cofactorSizePrefix2400 cofactorSizeChunk2448
private theorem cofactorSizeChunk2496 : (∑ k∈Finset.range 48,cofactorSizeSlice (2496+k))=8251018366246032 := by decide +kernel
private theorem cofactorSizePrefix2496 : (∑ k∈Finset.range 2544,cofactorSizeSlice k)=478483277686958544 :=
  join cofactorSizeSlice 2496 48 470232259320712512 8251018366246032 cofactorSizePrefix2448 cofactorSizeChunk2496
private theorem cofactorSizeChunk2544 : (∑ k∈Finset.range 48,cofactorSizeSlice (2544+k))=8221018949078160 := by decide +kernel
private theorem cofactorSizePrefix2544 : (∑ k∈Finset.range 2592,cofactorSizeSlice k)=486704296636036704 :=
  join cofactorSizeSlice 2544 48 478483277686958544 8221018949078160 cofactorSizePrefix2496 cofactorSizeChunk2544
private theorem cofactorSizeChunk2592 : (∑ k∈Finset.range 48,cofactorSizeSlice (2592+k))=8191013085668496 := by decide +kernel
private theorem cofactorSizePrefix2592 : (∑ k∈Finset.range 2640,cofactorSizeSlice k)=494895309721705200 :=
  join cofactorSizeSlice 2592 48 486704296636036704 8191013085668496 cofactorSizePrefix2544 cofactorSizeChunk2592
private theorem cofactorSizeChunk2640 : (∑ k∈Finset.range 48,cofactorSizeSlice (2640+k))=8161000776017040 := by decide +kernel
private theorem cofactorSizePrefix2640 : (∑ k∈Finset.range 2688,cofactorSizeSlice k)=503056310497722240 :=
  join cofactorSizeSlice 2640 48 494895309721705200 8161000776017040 cofactorSizePrefix2592 cofactorSizeChunk2640
private theorem cofactorSizeChunk2688 : (∑ k∈Finset.range 48,cofactorSizeSlice (2688+k))=8130982020123792 := by decide +kernel
private theorem cofactorSizePrefix2688 : (∑ k∈Finset.range 2736,cofactorSizeSlice k)=511187292517846032 :=
  join cofactorSizeSlice 2688 48 503056310497722240 8130982020123792 cofactorSizePrefix2640 cofactorSizeChunk2688
private theorem cofactorSizeChunk2736 : (∑ k∈Finset.range 48,cofactorSizeSlice (2736+k))=8100956817988752 := by decide +kernel
private theorem cofactorSizePrefix2736 : (∑ k∈Finset.range 2784,cofactorSizeSlice k)=519288249335834784 :=
  join cofactorSizeSlice 2736 48 511187292517846032 8100956817988752 cofactorSizePrefix2688 cofactorSizeChunk2736
private theorem cofactorSizeChunk2784 : (∑ k∈Finset.range 48,cofactorSizeSlice (2784+k))=8070925169611920 := by decide +kernel
private theorem cofactorSizePrefix2784 : (∑ k∈Finset.range 2832,cofactorSizeSlice k)=527359174505446704 :=
  join cofactorSizeSlice 2784 48 519288249335834784 8070925169611920 cofactorSizePrefix2736 cofactorSizeChunk2784
private theorem cofactorSizeChunk2832 : (∑ k∈Finset.range 48,cofactorSizeSlice (2832+k))=8040887074993296 := by decide +kernel
private theorem cofactorSizePrefix2832 : (∑ k∈Finset.range 2880,cofactorSizeSlice k)=535400061580440000 :=
  join cofactorSizeSlice 2832 48 527359174505446704 8040887074993296 cofactorSizePrefix2784 cofactorSizeChunk2832
private theorem cofactorSizeChunk2880 : (∑ k∈Finset.range 48,cofactorSizeSlice (2880+k))=8010842534132880 := by decide +kernel
private theorem cofactorSizePrefix2880 : (∑ k∈Finset.range 2928,cofactorSizeSlice k)=543410904114572880 :=
  join cofactorSizeSlice 2880 48 535400061580440000 8010842534132880 cofactorSizePrefix2832 cofactorSizeChunk2880
private theorem cofactorSizeChunk2928 : (∑ k∈Finset.range 48,cofactorSizeSlice (2928+k))=7980791547030672 := by decide +kernel
private theorem cofactorSizePrefix2928 : (∑ k∈Finset.range 2976,cofactorSizeSlice k)=551391695661603552 :=
  join cofactorSizeSlice 2928 48 543410904114572880 7980791547030672 cofactorSizePrefix2880 cofactorSizeChunk2928
private theorem cofactorSizeChunk2976 : (∑ k∈Finset.range 48,cofactorSizeSlice (2976+k))=7950734113686672 := by decide +kernel
private theorem cofactorSizePrefix2976 : (∑ k∈Finset.range 3024,cofactorSizeSlice k)=559342429775290224 :=
  join cofactorSizeSlice 2976 48 551391695661603552 7950734113686672 cofactorSizePrefix2928 cofactorSizeChunk2976
private theorem cofactorSizeChunk3024 : (∑ k∈Finset.range 48,cofactorSizeSlice (3024+k))=7920670234100880 := by decide +kernel
private theorem cofactorSizePrefix3024 : (∑ k∈Finset.range 3072,cofactorSizeSlice k)=567263100009391104 :=
  join cofactorSizeSlice 3024 48 559342429775290224 7920670234100880 cofactorSizePrefix2976 cofactorSizeChunk3024
private theorem cofactorSizeChunk3072 : (∑ k∈Finset.range 48,cofactorSizeSlice (3072+k))=7890599908273296 := by decide +kernel
private theorem cofactorSizePrefix3072 : (∑ k∈Finset.range 3120,cofactorSizeSlice k)=575153699917664400 :=
  join cofactorSizeSlice 3072 48 567263100009391104 7890599908273296 cofactorSizePrefix3024 cofactorSizeChunk3072
private theorem cofactorSizeChunk3120 : (∑ k∈Finset.range 48,cofactorSizeSlice (3120+k))=7860523136203920 := by decide +kernel
private theorem cofactorSizePrefix3120 : (∑ k∈Finset.range 3168,cofactorSizeSlice k)=583014223053868320 :=
  join cofactorSizeSlice 3120 48 575153699917664400 7860523136203920 cofactorSizePrefix3072 cofactorSizeChunk3120
private theorem cofactorSizeChunk3168 : (∑ k∈Finset.range 48,cofactorSizeSlice (3168+k))=7830439917892752 := by decide +kernel
private theorem cofactorSizePrefix3168 : (∑ k∈Finset.range 3216,cofactorSizeSlice k)=590844662971761072 :=
  join cofactorSizeSlice 3168 48 583014223053868320 7830439917892752 cofactorSizePrefix3120 cofactorSizeChunk3168
private theorem cofactorSizeChunk3216 : (∑ k∈Finset.range 48,cofactorSizeSlice (3216+k))=7800350470173703 := by decide +kernel
private theorem cofactorSizePrefix3216 : (∑ k∈Finset.range 3264,cofactorSizeSlice k)=598645013441934775 :=
  join cofactorSizeSlice 3216 48 590844662971761072 7800350470173703 cofactorSizePrefix3168 cofactorSizeChunk3216
private theorem cofactorSizeChunk3264 : (∑ k∈Finset.range 48,cofactorSizeSlice (3264+k))=7689492140186574 := by decide +kernel
private theorem cofactorSizePrefix3264 : (∑ k∈Finset.range 3312,cofactorSizeSlice k)=606334505582121349 :=
  join cofactorSizeSlice 3264 48 598645013441934775 7689492140186574 cofactorSizePrefix3216 cofactorSizeChunk3264
private theorem cofactorSize : shearCount 1048575 29531365744 3311 24551 116577=606334505582121349 :=
  (fastShearCount_eq 1048575 29531365744 3311 24551 116577 (by decide)).trans (show fastShearCount 1048575 29531365744 3311 24551 116577=606334505582121349 from cofactorSizePrefix3264)

private def cofactorGradeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 29531365744 3311 24551 116577 k r 1 0
private theorem cofactorGradeChunk0 : (∑ k∈Finset.range 48,cofactorGradeSlice (0+k))=89518217214801030288 := by decide +kernel
private theorem cofactorGradePrefix0 : (∑ k∈Finset.range 48,cofactorGradeSlice k)=89518217214801030288 :=
  by simpa only [Nat.zero_add] using cofactorGradeChunk0
private theorem cofactorGradeChunk48 : (∑ k∈Finset.range 48,cofactorGradeSlice (48+k))=89622375249153709968 := by decide +kernel
private theorem cofactorGradePrefix48 : (∑ k∈Finset.range 96,cofactorGradeSlice k)=179140592463954740256 :=
  join cofactorGradeSlice 48 48 89518217214801030288 89622375249153709968 cofactorGradePrefix0 cofactorGradeChunk48
private theorem cofactorGradeChunk96 : (∑ k∈Finset.range 48,cofactorGradeSlice (96+k))=89723526947995458192 := by decide +kernel
private theorem cofactorGradePrefix96 : (∑ k∈Finset.range 144,cofactorGradeSlice k)=268864119411950198448 :=
  join cofactorGradeSlice 96 48 179140592463954740256 89723526947995458192 cofactorGradePrefix48 cofactorGradeChunk96
private theorem cofactorGradeChunk144 : (∑ k∈Finset.range 48,cofactorGradeSlice (144+k))=89821671692487062928 := by decide +kernel
private theorem cofactorGradePrefix144 : (∑ k∈Finset.range 192,cofactorGradeSlice k)=358685791104437261376 :=
  join cofactorGradeSlice 144 48 268864119411950198448 89821671692487062928 cofactorGradePrefix96 cofactorGradeChunk144
private theorem cofactorGradeChunk192 : (∑ k∈Finset.range 48,cofactorGradeSlice (192+k))=89916808863789312144 := by decide +kernel
private theorem cofactorGradePrefix192 : (∑ k∈Finset.range 240,cofactorGradeSlice k)=448602599968226573520 :=
  join cofactorGradeSlice 192 48 358685791104437261376 89916808863789312144 cofactorGradePrefix144 cofactorGradeChunk192
private theorem cofactorGradeChunk240 : (∑ k∈Finset.range 48,cofactorGradeSlice (240+k))=90008937843062993808 := by decide +kernel
private theorem cofactorGradePrefix240 : (∑ k∈Finset.range 288,cofactorGradeSlice k)=538611537811289567328 :=
  join cofactorGradeSlice 240 48 448602599968226573520 90008937843062993808 cofactorGradePrefix192 cofactorGradeChunk240
private theorem cofactorGradeChunk288 : (∑ k∈Finset.range 48,cofactorGradeSlice (288+k))=90098058011468895888 := by decide +kernel
private theorem cofactorGradePrefix288 : (∑ k∈Finset.range 336,cofactorGradeSlice k)=628709595822758463216 :=
  join cofactorGradeSlice 288 48 538611537811289567328 90098058011468895888 cofactorGradePrefix240 cofactorGradeChunk288
private theorem cofactorGradeChunk336 : (∑ k∈Finset.range 48,cofactorGradeSlice (336+k))=90184168750167806352 := by decide +kernel
private theorem cofactorGradePrefix336 : (∑ k∈Finset.range 384,cofactorGradeSlice k)=718893764572926269568 :=
  join cofactorGradeSlice 336 48 628709595822758463216 90184168750167806352 cofactorGradePrefix288 cofactorGradeChunk336
private theorem cofactorGradeChunk384 : (∑ k∈Finset.range 48,cofactorGradeSlice (384+k))=90267269440320513168 := by decide +kernel
private theorem cofactorGradePrefix384 : (∑ k∈Finset.range 432,cofactorGradeSlice k)=809161034013246782736 :=
  join cofactorGradeSlice 384 48 718893764572926269568 90267269440320513168 cofactorGradePrefix336 cofactorGradeChunk384
private theorem cofactorGradeChunk432 : (∑ k∈Finset.range 48,cofactorGradeSlice (432+k))=90347359463087804304 := by decide +kernel
private theorem cofactorGradePrefix432 : (∑ k∈Finset.range 480,cofactorGradeSlice k)=899508393476334587040 :=
  join cofactorGradeSlice 432 48 809161034013246782736 90347359463087804304 cofactorGradePrefix384 cofactorGradeChunk432
private theorem cofactorGradeChunk480 : (∑ k∈Finset.range 48,cofactorGradeSlice (480+k))=90424438199630467728 := by decide +kernel
private theorem cofactorGradePrefix480 : (∑ k∈Finset.range 528,cofactorGradeSlice k)=989932831675965054768 :=
  join cofactorGradeSlice 480 48 899508393476334587040 90424438199630467728 cofactorGradePrefix432 cofactorGradeChunk480
private theorem cofactorGradeChunk528 : (∑ k∈Finset.range 48,cofactorGradeSlice (528+k))=90498505031109291408 := by decide +kernel
private theorem cofactorGradePrefix528 : (∑ k∈Finset.range 576,cofactorGradeSlice k)=1080431336707074346176 :=
  join cofactorGradeSlice 528 48 989932831675965054768 90498505031109291408 cofactorGradePrefix480 cofactorGradeChunk528
private theorem cofactorGradeChunk576 : (∑ k∈Finset.range 48,cofactorGradeSlice (576+k))=90569559338685063312 := by decide +kernel
private theorem cofactorGradePrefix576 : (∑ k∈Finset.range 624,cofactorGradeSlice k)=1171000896045759409488 :=
  join cofactorGradeSlice 576 48 1080431336707074346176 90569559338685063312 cofactorGradePrefix528 cofactorGradeChunk576
private theorem cofactorGradeChunk624 : (∑ k∈Finset.range 48,cofactorGradeSlice (624+k))=90637600503518571408 := by decide +kernel
private theorem cofactorGradePrefix624 : (∑ k∈Finset.range 672,cofactorGradeSlice k)=1261638496549277980896 :=
  join cofactorGradeSlice 624 48 1171000896045759409488 90637600503518571408 cofactorGradePrefix576 cofactorGradeChunk624
private theorem cofactorGradeChunk672 : (∑ k∈Finset.range 48,cofactorGradeSlice (672+k))=90702627906770603664 := by decide +kernel
private theorem cofactorGradePrefix672 : (∑ k∈Finset.range 720,cofactorGradeSlice k)=1352341124456048584560 :=
  join cofactorGradeSlice 672 48 1261638496549277980896 90702627906770603664 cofactorGradePrefix624 cofactorGradeChunk672
private theorem cofactorGradeChunk720 : (∑ k∈Finset.range 48,cofactorGradeSlice (720+k))=90764640929601948048 := by decide +kernel
private theorem cofactorGradePrefix720 : (∑ k∈Finset.range 768,cofactorGradeSlice k)=1443105765385650532608 :=
  join cofactorGradeSlice 720 48 1352341124456048584560 90764640929601948048 cofactorGradePrefix672 cofactorGradeChunk720
private theorem cofactorGradeChunk768 : (∑ k∈Finset.range 48,cofactorGradeSlice (768+k))=90823638953173392528 := by decide +kernel
private theorem cofactorGradePrefix768 : (∑ k∈Finset.range 816,cofactorGradeSlice k)=1533929404338823925136 :=
  join cofactorGradeSlice 768 48 1443105765385650532608 90823638953173392528 cofactorGradePrefix720 cofactorGradeChunk768
private theorem cofactorGradeChunk816 : (∑ k∈Finset.range 48,cofactorGradeSlice (816+k))=90879621358645725072 := by decide +kernel
private theorem cofactorGradePrefix816 : (∑ k∈Finset.range 864,cofactorGradeSlice k)=1624809025697469650208 :=
  join cofactorGradeSlice 816 48 1533929404338823925136 90879621358645725072 cofactorGradePrefix768 cofactorGradeChunk816
private theorem cofactorGradeChunk864 : (∑ k∈Finset.range 48,cofactorGradeSlice (864+k))=90932587527179733648 := by decide +kernel
private theorem cofactorGradePrefix864 : (∑ k∈Finset.range 912,cofactorGradeSlice k)=1715741613224649383856 :=
  join cofactorGradeSlice 864 48 1624809025697469650208 90932587527179733648 cofactorGradePrefix816 cofactorGradeChunk864
private theorem cofactorGradeChunk912 : (∑ k∈Finset.range 48,cofactorGradeSlice (912+k))=90982536839936206224 := by decide +kernel
private theorem cofactorGradePrefix912 : (∑ k∈Finset.range 960,cofactorGradeSlice k)=1806724150064585590080 :=
  join cofactorGradeSlice 912 48 1715741613224649383856 90982536839936206224 cofactorGradePrefix864 cofactorGradeChunk912
private theorem cofactorGradeChunk960 : (∑ k∈Finset.range 48,cofactorGradeSlice (960+k))=91029468678075930768 := by decide +kernel
private theorem cofactorGradePrefix960 : (∑ k∈Finset.range 1008,cofactorGradeSlice k)=1897753618742661520848 :=
  join cofactorGradeSlice 960 48 1806724150064585590080 91029468678075930768 cofactorGradePrefix912 cofactorGradeChunk960
private theorem cofactorGradeChunk1008 : (∑ k∈Finset.range 48,cofactorGradeSlice (1008+k))=91073382422759695248 := by decide +kernel
private theorem cofactorGradePrefix1008 : (∑ k∈Finset.range 1056,cofactorGradeSlice k)=1988827001165421216096 :=
  join cofactorGradeSlice 1008 48 1897753618742661520848 91073382422759695248 cofactorGradePrefix960 cofactorGradeChunk1008
private theorem cofactorGradeChunk1056 : (∑ k∈Finset.range 48,cofactorGradeSlice (1056+k))=91114277455148287632 := by decide +kernel
private theorem cofactorGradePrefix1056 : (∑ k∈Finset.range 1104,cofactorGradeSlice k)=2079941278620569503728 :=
  join cofactorGradeSlice 1056 48 1988827001165421216096 91114277455148287632 cofactorGradePrefix1008 cofactorGradeChunk1056
private theorem cofactorGradeChunk1104 : (∑ k∈Finset.range 48,cofactorGradeSlice (1104+k))=91152153156402495888 := by decide +kernel
private theorem cofactorGradePrefix1104 : (∑ k∈Finset.range 1152,cofactorGradeSlice k)=2171093431776971999616 :=
  join cofactorGradeSlice 1104 48 2079941278620569503728 91152153156402495888 cofactorGradePrefix1056 cofactorGradeChunk1104
private theorem cofactorGradeChunk1152 : (∑ k∈Finset.range 48,cofactorGradeSlice (1152+k))=91187008907683107984 := by decide +kernel
private theorem cofactorGradePrefix1152 : (∑ k∈Finset.range 1200,cofactorGradeSlice k)=2262280440684655107600 :=
  join cofactorGradeSlice 1152 48 2171093431776971999616 91187008907683107984 cofactorGradePrefix1104 cofactorGradeChunk1152
private theorem cofactorGradeChunk1200 : (∑ k∈Finset.range 48,cofactorGradeSlice (1200+k))=91218844090150911888 := by decide +kernel
private theorem cofactorGradePrefix1200 : (∑ k∈Finset.range 1248,cofactorGradeSlice k)=2353499284774806019488 :=
  join cofactorGradeSlice 1200 48 2262280440684655107600 91218844090150911888 cofactorGradePrefix1152 cofactorGradeChunk1200
private theorem cofactorGradeChunk1248 : (∑ k∈Finset.range 48,cofactorGradeSlice (1248+k))=91247658084966695568 := by decide +kernel
private theorem cofactorGradePrefix1248 : (∑ k∈Finset.range 1296,cofactorGradeSlice k)=2444746942859772715056 :=
  join cofactorGradeSlice 1248 48 2353499284774806019488 91247658084966695568 cofactorGradePrefix1200 cofactorGradeChunk1248
private theorem cofactorGradeChunk1296 : (∑ k∈Finset.range 48,cofactorGradeSlice (1296+k))=91273450273291246992 := by decide +kernel
private theorem cofactorGradePrefix1296 : (∑ k∈Finset.range 1344,cofactorGradeSlice k)=2536020393133063962048 :=
  join cofactorGradeSlice 1296 48 2444746942859772715056 91273450273291246992 cofactorGradePrefix1248 cofactorGradeChunk1296
private theorem cofactorGradeChunk1344 : (∑ k∈Finset.range 48,cofactorGradeSlice (1344+k))=91296220036285354128 := by decide +kernel
private theorem cofactorGradePrefix1344 : (∑ k∈Finset.range 1392,cofactorGradeSlice k)=2627316613169349316176 :=
  join cofactorGradeSlice 1344 48 2536020393133063962048 91296220036285354128 cofactorGradePrefix1296 cofactorGradeChunk1344
private theorem cofactorGradeChunk1392 : (∑ k∈Finset.range 48,cofactorGradeSlice (1392+k))=91315966755109804944 := by decide +kernel
private theorem cofactorGradePrefix1392 : (∑ k∈Finset.range 1440,cofactorGradeSlice k)=2718632579924459121120 :=
  join cofactorGradeSlice 1392 48 2627316613169349316176 91315966755109804944 cofactorGradePrefix1344 cofactorGradeChunk1392
private theorem cofactorGradeChunk1440 : (∑ k∈Finset.range 48,cofactorGradeSlice (1440+k))=91332689810925387408 := by decide +kernel
private theorem cofactorGradePrefix1440 : (∑ k∈Finset.range 1488,cofactorGradeSlice k)=2809965269735384508528 :=
  join cofactorGradeSlice 1440 48 2718632579924459121120 91332689810925387408 cofactorGradePrefix1392 cofactorGradeChunk1440
private theorem cofactorGradeChunk1488 : (∑ k∈Finset.range 48,cofactorGradeSlice (1488+k))=91346388584892889488 := by decide +kernel
private theorem cofactorGradePrefix1488 : (∑ k∈Finset.range 1536,cofactorGradeSlice k)=2901311658320277398016 :=
  join cofactorGradeSlice 1488 48 2809965269735384508528 91346388584892889488 cofactorGradePrefix1440 cofactorGradeChunk1488
private theorem cofactorGradeChunk1536 : (∑ k∈Finset.range 48,cofactorGradeSlice (1536+k))=91357062458173099152 := by decide +kernel
private theorem cofactorGradePrefix1536 : (∑ k∈Finset.range 1584,cofactorGradeSlice k)=2992668720778450497168 :=
  join cofactorGradeSlice 1536 48 2901311658320277398016 91357062458173099152 cofactorGradePrefix1488 cofactorGradeChunk1536
private theorem cofactorGradeChunk1584 : (∑ k∈Finset.range 48,cofactorGradeSlice (1584+k))=91364710811926804368 := by decide +kernel
private theorem cofactorGradePrefix1584 : (∑ k∈Finset.range 1632,cofactorGradeSlice k)=3084033431590377301536 :=
  join cofactorGradeSlice 1584 48 2992668720778450497168 91364710811926804368 cofactorGradePrefix1536 cofactorGradeChunk1584
private theorem cofactorGradeChunk1632 : (∑ k∈Finset.range 48,cofactorGradeSlice (1632+k))=91369333027314793104 := by decide +kernel
private theorem cofactorGradePrefix1632 : (∑ k∈Finset.range 1680,cofactorGradeSlice k)=3175402764617692094640 :=
  join cofactorGradeSlice 1632 48 3084033431590377301536 91369333027314793104 cofactorGradePrefix1584 cofactorGradeChunk1632
private theorem cofactorGradeChunk1680 : (∑ k∈Finset.range 48,cofactorGradeSlice (1680+k))=91370928485497853328 := by decide +kernel
private theorem cofactorGradePrefix1680 : (∑ k∈Finset.range 1728,cofactorGradeSlice k)=3266773693103189947968 :=
  join cofactorGradeSlice 1680 48 3175402764617692094640 91370928485497853328 cofactorGradePrefix1632 cofactorGradeChunk1680
private theorem cofactorGradeChunk1728 : (∑ k∈Finset.range 48,cofactorGradeSlice (1728+k))=91369496567636773008 := by decide +kernel
private theorem cofactorGradePrefix1728 : (∑ k∈Finset.range 1776,cofactorGradeSlice k)=3358143189670826720976 :=
  join cofactorGradeSlice 1728 48 3266773693103189947968 91369496567636773008 cofactorGradePrefix1680 cofactorGradeChunk1728
private theorem cofactorGradeChunk1776 : (∑ k∈Finset.range 48,cofactorGradeSlice (1776+k))=91365036654892340112 := by decide +kernel
private theorem cofactorGradePrefix1776 : (∑ k∈Finset.range 1824,cofactorGradeSlice k)=3449508226325719061088 :=
  join cofactorGradeSlice 1776 48 3358143189670826720976 91365036654892340112 cofactorGradePrefix1728 cofactorGradeChunk1776
private theorem cofactorGradeChunk1824 : (∑ k∈Finset.range 48,cofactorGradeSlice (1824+k))=91357548128425342608 := by decide +kernel
private theorem cofactorGradePrefix1824 : (∑ k∈Finset.range 1872,cofactorGradeSlice k)=3540865774454144403696 :=
  join cofactorGradeSlice 1824 48 3449508226325719061088 91357548128425342608 cofactorGradePrefix1776 cofactorGradeChunk1824
private theorem cofactorGradeChunk1872 : (∑ k∈Finset.range 48,cofactorGradeSlice (1872+k))=91347030369396568464 := by decide +kernel
private theorem cofactorGradePrefix1872 : (∑ k∈Finset.range 1920,cofactorGradeSlice k)=3632212804823540972160 :=
  join cofactorGradeSlice 1872 48 3540865774454144403696 91347030369396568464 cofactorGradePrefix1824 cofactorGradeChunk1872
private theorem cofactorGradeChunk1920 : (∑ k∈Finset.range 48,cofactorGradeSlice (1920+k))=91333482758966805648 := by decide +kernel
private theorem cofactorGradePrefix1920 : (∑ k∈Finset.range 1968,cofactorGradeSlice k)=3723546287582507777808 :=
  join cofactorGradeSlice 1920 48 3632212804823540972160 91333482758966805648 cofactorGradePrefix1872 cofactorGradeChunk1920
private theorem cofactorGradeChunk1968 : (∑ k∈Finset.range 48,cofactorGradeSlice (1968+k))=91316904678296842128 := by decide +kernel
private theorem cofactorGradePrefix1968 : (∑ k∈Finset.range 2016,cofactorGradeSlice k)=3814863192260804619936 :=
  join cofactorGradeSlice 1968 48 3723546287582507777808 91316904678296842128 cofactorGradePrefix1920 cofactorGradeChunk1968
private theorem cofactorGradeChunk2016 : (∑ k∈Finset.range 48,cofactorGradeSlice (2016+k))=91297295508547465872 := by decide +kernel
private theorem cofactorGradePrefix2016 : (∑ k∈Finset.range 2064,cofactorGradeSlice k)=3906160487769352085808 :=
  join cofactorGradeSlice 2016 48 3814863192260804619936 91297295508547465872 cofactorGradePrefix1968 cofactorGradeChunk2016
private theorem cofactorGradeChunk2064 : (∑ k∈Finset.range 48,cofactorGradeSlice (2064+k))=91274654630879464848 := by decide +kernel
private theorem cofactorGradePrefix2064 : (∑ k∈Finset.range 2112,cofactorGradeSlice k)=3997435142400231550656 :=
  join cofactorGradeSlice 2064 48 3906160487769352085808 91274654630879464848 cofactorGradePrefix2016 cofactorGradeChunk2064
private theorem cofactorGradeChunk2112 : (∑ k∈Finset.range 48,cofactorGradeSlice (2112+k))=91248981426453627024 := by decide +kernel
private theorem cofactorGradePrefix2112 : (∑ k∈Finset.range 2160,cofactorGradeSlice k)=4088684123826685177680 :=
  join cofactorGradeSlice 2112 48 3997435142400231550656 91248981426453627024 cofactorGradePrefix2064 cofactorGradeChunk2112
private theorem cofactorGradeChunk2160 : (∑ k∈Finset.range 48,cofactorGradeSlice (2160+k))=91220275276430740368 := by decide +kernel
private theorem cofactorGradePrefix2160 : (∑ k∈Finset.range 2208,cofactorGradeSlice k)=4179904399103115918048 :=
  join cofactorGradeSlice 2160 48 4088684123826685177680 91220275276430740368 cofactorGradePrefix2112 cofactorGradeChunk2160
private theorem cofactorGradeChunk2208 : (∑ k∈Finset.range 48,cofactorGradeSlice (2208+k))=91188535561971592848 := by decide +kernel
private theorem cofactorGradePrefix2208 : (∑ k∈Finset.range 2256,cofactorGradeSlice k)=4271092934665087510896 :=
  join cofactorGradeSlice 2208 48 4179904399103115918048 91188535561971592848 cofactorGradePrefix2160 cofactorGradeChunk2208
private theorem cofactorGradeChunk2256 : (∑ k∈Finset.range 48,cofactorGradeSlice (2256+k))=91153761664236972432 := by decide +kernel
private theorem cofactorGradePrefix2256 : (∑ k∈Finset.range 2304,cofactorGradeSlice k)=4362246696329324483328 :=
  join cofactorGradeSlice 2256 48 4271092934665087510896 91153761664236972432 cofactorGradePrefix2208 cofactorGradeChunk2256
private theorem cofactorGradeChunk2304 : (∑ k∈Finset.range 48,cofactorGradeSlice (2304+k))=91115952964387667088 := by decide +kernel
private theorem cofactorGradePrefix2304 : (∑ k∈Finset.range 2352,cofactorGradeSlice k)=4453362649293712150416 :=
  join cofactorGradeSlice 2304 48 4362246696329324483328 91115952964387667088 cofactorGradePrefix2256 cofactorGradeChunk2304
private theorem cofactorGradeChunk2352 : (∑ k∈Finset.range 48,cofactorGradeSlice (2352+k))=91075108843584464784 := by decide +kernel
private theorem cofactorGradePrefix2352 : (∑ k∈Finset.range 2400,cofactorGradeSlice k)=4544437758137296615200 :=
  join cofactorGradeSlice 2352 48 4453362649293712150416 91075108843584464784 cofactorGradePrefix2304 cofactorGradeChunk2352
private theorem cofactorGradeChunk2400 : (∑ k∈Finset.range 48,cofactorGradeSlice (2400+k))=91031228682988153488 := by decide +kernel
private theorem cofactorGradePrefix2400 : (∑ k∈Finset.range 2448,cofactorGradeSlice k)=4635468986820284768688 :=
  join cofactorGradeSlice 2400 48 4544437758137296615200 91031228682988153488 cofactorGradePrefix2352 cofactorGradeChunk2400
private theorem cofactorGradeChunk2448 : (∑ k∈Finset.range 48,cofactorGradeSlice (2448+k))=90984311863759521168 := by decide +kernel
private theorem cofactorGradePrefix2448 : (∑ k∈Finset.range 2496,cofactorGradeSlice k)=4726453298684044289856 :=
  join cofactorGradeSlice 2448 48 4635468986820284768688 90984311863759521168 cofactorGradePrefix2400 cofactorGradeChunk2448
private theorem cofactorGradeChunk2496 : (∑ k∈Finset.range 48,cofactorGradeSlice (2496+k))=90934357767059355792 := by decide +kernel
private theorem cofactorGradePrefix2496 : (∑ k∈Finset.range 2544,cofactorGradeSlice k)=4817387656451103645648 :=
  join cofactorGradeSlice 2496 48 4726453298684044289856 90934357767059355792 cofactorGradePrefix2448 cofactorGradeChunk2496
private theorem cofactorGradeChunk2544 : (∑ k∈Finset.range 48,cofactorGradeSlice (2544+k))=90881365774048445328 := by decide +kernel
private theorem cofactorGradePrefix2544 : (∑ k∈Finset.range 2592,cofactorGradeSlice k)=4908269022225152090976 :=
  join cofactorGradeSlice 2544 48 4817387656451103645648 90881365774048445328 cofactorGradePrefix2496 cofactorGradeChunk2544
private theorem cofactorGradeChunk2592 : (∑ k∈Finset.range 48,cofactorGradeSlice (2592+k))=90825335265887577744 := by decide +kernel
private theorem cofactorGradePrefix2592 : (∑ k∈Finset.range 2640,cofactorGradeSlice k)=4999094357491039668720 :=
  join cofactorGradeSlice 2592 48 4908269022225152090976 90825335265887577744 cofactorGradePrefix2544 cofactorGradeChunk2592
private theorem cofactorGradeChunk2640 : (∑ k∈Finset.range 48,cofactorGradeSlice (2640+k))=90766265623737541008 := by decide +kernel
private theorem cofactorGradePrefix2640 : (∑ k∈Finset.range 2688,cofactorGradeSlice k)=5089860623114777209728 :=
  join cofactorGradeSlice 2640 48 4999094357491039668720 90766265623737541008 cofactorGradePrefix2592 cofactorGradeChunk2640
private theorem cofactorGradeChunk2688 : (∑ k∈Finset.range 48,cofactorGradeSlice (2688+k))=90704156228759123088 := by decide +kernel
private theorem cofactorGradePrefix2688 : (∑ k∈Finset.range 2736,cofactorGradeSlice k)=5180564779343536332816 :=
  join cofactorGradeSlice 2688 48 5089860623114777209728 90704156228759123088 cofactorGradePrefix2640 cofactorGradeChunk2688
private theorem cofactorGradeChunk2736 : (∑ k∈Finset.range 48,cofactorGradeSlice (2736+k))=90639006462113111952 := by decide +kernel
private theorem cofactorGradePrefix2736 : (∑ k∈Finset.range 2784,cofactorGradeSlice k)=5271203785805649444768 :=
  join cofactorGradeSlice 2736 48 5180564779343536332816 90639006462113111952 cofactorGradePrefix2688 cofactorGradeChunk2736
private theorem cofactorGradeChunk2784 : (∑ k∈Finset.range 48,cofactorGradeSlice (2784+k))=90570815704960295568 := by decide +kernel
private theorem cofactorGradePrefix2784 : (∑ k∈Finset.range 2832,cofactorGradeSlice k)=5361774601510609740336 :=
  join cofactorGradeSlice 2784 48 5271203785805649444768 90570815704960295568 cofactorGradePrefix2736 cofactorGradeChunk2784
private theorem cofactorGradeChunk2832 : (∑ k∈Finset.range 48,cofactorGradeSlice (2832+k))=90499583338461461904 := by decide +kernel
private theorem cofactorGradePrefix2832 : (∑ k∈Finset.range 2880,cofactorGradeSlice k)=5452274184849071202240 :=
  join cofactorGradeSlice 2832 48 5361774601510609740336 90499583338461461904 cofactorGradePrefix2784 cofactorGradeChunk2832
private theorem cofactorGradeChunk2880 : (∑ k∈Finset.range 48,cofactorGradeSlice (2880+k))=90425308743777398928 := by decide +kernel
private theorem cofactorGradePrefix2880 : (∑ k∈Finset.range 2928,cofactorGradeSlice k)=5542699493592848601168 :=
  join cofactorGradeSlice 2880 48 5452274184849071202240 90425308743777398928 cofactorGradePrefix2832 cofactorGradeChunk2880
private theorem cofactorGradeChunk2928 : (∑ k∈Finset.range 48,cofactorGradeSlice (2928+k))=90347991302068894608 := by decide +kernel
private theorem cofactorGradePrefix2928 : (∑ k∈Finset.range 2976,cofactorGradeSlice k)=5633047484894917495776 :=
  join cofactorGradeSlice 2928 48 5542699493592848601168 90347991302068894608 cofactorGradePrefix2880 cofactorGradeChunk2928
private theorem cofactorGradeChunk2976 : (∑ k∈Finset.range 48,cofactorGradeSlice (2976+k))=90267630394496736912 := by decide +kernel
private theorem cofactorGradePrefix2976 : (∑ k∈Finset.range 3024,cofactorGradeSlice k)=5723315115289414232688 :=
  join cofactorGradeSlice 2976 48 5633047484894917495776 90267630394496736912 cofactorGradePrefix2928 cofactorGradeChunk2976
private theorem cofactorGradeChunk3024 : (∑ k∈Finset.range 48,cofactorGradeSlice (3024+k))=90184225402221713808 := by decide +kernel
private theorem cofactorGradePrefix3024 : (∑ k∈Finset.range 3072,cofactorGradeSlice k)=5813499340691635946496 :=
  join cofactorGradeSlice 3024 48 5723315115289414232688 90184225402221713808 cofactorGradePrefix2976 cofactorGradeChunk3024
private theorem cofactorGradeChunk3072 : (∑ k∈Finset.range 48,cofactorGradeSlice (3072+k))=90097775706404613264 := by decide +kernel
private theorem cofactorGradePrefix3072 : (∑ k∈Finset.range 3120,cofactorGradeSlice k)=5903597116398040559760 :=
  join cofactorGradeSlice 3072 48 5813499340691635946496 90097775706404613264 cofactorGradePrefix3024 cofactorGradeChunk3072
private theorem cofactorGradeChunk3120 : (∑ k∈Finset.range 48,cofactorGradeSlice (3120+k))=90008280688206223248 := by decide +kernel
private theorem cofactorGradePrefix3120 : (∑ k∈Finset.range 3168,cofactorGradeSlice k)=5993605397086246783008 :=
  join cofactorGradeSlice 3120 48 5903597116398040559760 90008280688206223248 cofactorGradePrefix3072 cofactorGradeChunk3120
private theorem cofactorGradeChunk3168 : (∑ k∈Finset.range 48,cofactorGradeSlice (3168+k))=89915739728787331728 := by decide +kernel
private theorem cofactorGradePrefix3168 : (∑ k∈Finset.range 3216,cofactorGradeSlice k)=6083521136815034114736 :=
  join cofactorGradeSlice 3168 48 5993605397086246783008 89915739728787331728 cofactorGradePrefix3120 cofactorGradeChunk3168
private theorem cofactorGradeChunk3216 : (∑ k∈Finset.range 48,cofactorGradeSlice (3216+k))=89820158239122599867 := by decide +kernel
private theorem cofactorGradePrefix3216 : (∑ k∈Finset.range 3264,cofactorGradeSlice k)=6173341295054156714603 :=
  join cofactorGradeSlice 3216 48 6083521136815034114736 89820158239122599867 cofactorGradePrefix3168 cofactorGradeChunk3216
private theorem cofactorGradeChunk3264 : (∑ k∈Finset.range 48,cofactorGradeSlice (3264+k))=88788037508348035408 := by decide +kernel
private theorem cofactorGradePrefix3264 : (∑ k∈Finset.range 3312,cofactorGradeSlice k)=6262129332562504750011 :=
  join cofactorGradeSlice 3264 48 6173341295054156714603 88788037508348035408 cofactorGradePrefix3216 cofactorGradeChunk3264
private theorem cofactorGrade : gradedMoment 1048575 29531365744 3311 24551 116577 1 0=6262129332562504750011 :=
  (fastGradedMoment_eq 1048575 29531365744 3311 24551 116577 1 0 (by decide)).trans (show fastGradedMoment 1048575 29531365744 3311 24551 116577 1 0=6262129332562504750011 from cofactorGradePrefix3264)

private def cofactorPowerSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 29531365744 3311 24551 116577 k r 0 1
private theorem cofactorPowerChunk0 : (∑ k∈Finset.range 48,cofactorPowerSlice (0+k))=34635621281440 := by decide +kernel
private theorem cofactorPowerPrefix0 : (∑ k∈Finset.range 48,cofactorPowerSlice k)=34635621281440 :=
  by simpa only [Nat.zero_add] using cofactorPowerChunk0
private theorem cofactorPowerChunk48 : (∑ k∈Finset.range 48,cofactorPowerSlice (48+k))=240478107588256 := by decide +kernel
private theorem cofactorPowerPrefix48 : (∑ k∈Finset.range 96,cofactorPowerSlice k)=275113728869696 :=
  join cofactorPowerSlice 48 48 34635621281440 240478107588256 cofactorPowerPrefix0 cofactorPowerChunk48
private theorem cofactorPowerChunk96 : (∑ k∈Finset.range 48,cofactorPowerSlice (96+k))=646493178232480 := by decide +kernel
private theorem cofactorPowerPrefix96 : (∑ k∈Finset.range 144,cofactorPowerSlice k)=921606907102176 :=
  join cofactorPowerSlice 96 48 275113728869696 646493178232480 cofactorPowerPrefix48 cofactorPowerChunk96
private theorem cofactorPowerChunk144 : (∑ k∈Finset.range 48,cofactorPowerSlice (144+k))=1246495729657504 := by decide +kernel
private theorem cofactorPowerPrefix144 : (∑ k∈Finset.range 192,cofactorPowerSlice k)=2168102636759680 :=
  join cofactorPowerSlice 144 48 921606907102176 1246495729657504 cofactorPowerPrefix96 cofactorPowerChunk144
private theorem cofactorPowerChunk192 : (∑ k∈Finset.range 48,cofactorPowerSlice (192+k))=2034300658306720 := by decide +kernel
private theorem cofactorPowerPrefix192 : (∑ k∈Finset.range 240,cofactorPowerSlice k)=4202403295066400 :=
  join cofactorPowerSlice 192 48 2168102636759680 2034300658306720 cofactorPowerPrefix144 cofactorPowerChunk192
private theorem cofactorPowerChunk240 : (∑ k∈Finset.range 48,cofactorPowerSlice (240+k))=3003722860623520 := by decide +kernel
private theorem cofactorPowerPrefix240 : (∑ k∈Finset.range 288,cofactorPowerSlice k)=7206126155689920 :=
  join cofactorPowerSlice 240 48 4202403295066400 3003722860623520 cofactorPowerPrefix192 cofactorPowerChunk240
private theorem cofactorPowerChunk288 : (∑ k∈Finset.range 48,cofactorPowerSlice (288+k))=4148577233051296 := by decide +kernel
private theorem cofactorPowerPrefix288 : (∑ k∈Finset.range 336,cofactorPowerSlice k)=11354703388741216 :=
  join cofactorPowerSlice 288 48 7206126155689920 4148577233051296 cofactorPowerPrefix240 cofactorPowerChunk288
private theorem cofactorPowerChunk336 : (∑ k∈Finset.range 48,cofactorPowerSlice (336+k))=5462678672033440 := by decide +kernel
private theorem cofactorPowerPrefix336 : (∑ k∈Finset.range 384,cofactorPowerSlice k)=16817382060774656 :=
  join cofactorPowerSlice 336 48 11354703388741216 5462678672033440 cofactorPowerPrefix288 cofactorPowerChunk336
private theorem cofactorPowerChunk384 : (∑ k∈Finset.range 48,cofactorPowerSlice (384+k))=6939842074013344 := by decide +kernel
private theorem cofactorPowerPrefix384 : (∑ k∈Finset.range 432,cofactorPowerSlice k)=23757224134788000 :=
  join cofactorPowerSlice 384 48 16817382060774656 6939842074013344 cofactorPowerPrefix336 cofactorPowerChunk384
private theorem cofactorPowerChunk432 : (∑ k∈Finset.range 48,cofactorPowerSlice (432+k))=8573882335434400 := by decide +kernel
private theorem cofactorPowerPrefix432 : (∑ k∈Finset.range 480,cofactorPowerSlice k)=32331106470222400 :=
  join cofactorPowerSlice 432 48 23757224134788000 8573882335434400 cofactorPowerPrefix384 cofactorPowerChunk432
private theorem cofactorPowerChunk480 : (∑ k∈Finset.range 48,cofactorPowerSlice (480+k))=10358614352740000 := by decide +kernel
private theorem cofactorPowerPrefix480 : (∑ k∈Finset.range 528,cofactorPowerSlice k)=42689720822962400 :=
  join cofactorPowerSlice 480 48 32331106470222400 10358614352740000 cofactorPowerPrefix432 cofactorPowerChunk480
private theorem cofactorPowerChunk528 : (∑ k∈Finset.range 48,cofactorPowerSlice (528+k))=12287853022373536 := by decide +kernel
private theorem cofactorPowerPrefix528 : (∑ k∈Finset.range 576,cofactorPowerSlice k)=54977573845335936 :=
  join cofactorPowerSlice 528 48 42689720822962400 12287853022373536 cofactorPowerPrefix480 cofactorPowerChunk528
private theorem cofactorPowerChunk576 : (∑ k∈Finset.range 48,cofactorPowerSlice (576+k))=14355413240778400 := by decide +kernel
private theorem cofactorPowerPrefix576 : (∑ k∈Finset.range 624,cofactorPowerSlice k)=69332987086114336 :=
  join cofactorPowerSlice 576 48 54977573845335936 14355413240778400 cofactorPowerPrefix528 cofactorPowerChunk576
private theorem cofactorPowerChunk624 : (∑ k∈Finset.range 48,cofactorPowerSlice (624+k))=16555109904397984 := by decide +kernel
private theorem cofactorPowerPrefix624 : (∑ k∈Finset.range 672,cofactorPowerSlice k)=85888096990512320 :=
  join cofactorPowerSlice 624 48 69332987086114336 16555109904397984 cofactorPowerPrefix576 cofactorPowerChunk624
private theorem cofactorPowerChunk672 : (∑ k∈Finset.range 48,cofactorPowerSlice (672+k))=18880757909675680 := by decide +kernel
private theorem cofactorPowerPrefix672 : (∑ k∈Finset.range 720,cofactorPowerSlice k)=104768854900188000 :=
  join cofactorPowerSlice 672 48 85888096990512320 18880757909675680 cofactorPowerPrefix624 cofactorPowerChunk672
private theorem cofactorPowerChunk720 : (∑ k∈Finset.range 48,cofactorPowerSlice (720+k))=21326172153054880 := by decide +kernel
private theorem cofactorPowerPrefix720 : (∑ k∈Finset.range 768,cofactorPowerSlice k)=126095027053242880 :=
  join cofactorPowerSlice 720 48 104768854900188000 21326172153054880 cofactorPowerPrefix672 cofactorPowerChunk720
private theorem cofactorPowerChunk768 : (∑ k∈Finset.range 48,cofactorPowerSlice (768+k))=23885167530978976 := by decide +kernel
private theorem cofactorPowerPrefix768 : (∑ k∈Finset.range 816,cofactorPowerSlice k)=149980194584221856 :=
  join cofactorPowerSlice 768 48 126095027053242880 23885167530978976 cofactorPowerPrefix720 cofactorPowerChunk768
private theorem cofactorPowerChunk816 : (∑ k∈Finset.range 48,cofactorPowerSlice (816+k))=26551558939891360 := by decide +kernel
private theorem cofactorPowerPrefix816 : (∑ k∈Finset.range 864,cofactorPowerSlice k)=176531753524113216 :=
  join cofactorPowerSlice 816 48 149980194584221856 26551558939891360 cofactorPowerPrefix768 cofactorPowerChunk816
private theorem cofactorPowerChunk864 : (∑ k∈Finset.range 48,cofactorPowerSlice (864+k))=29319161276235424 := by decide +kernel
private theorem cofactorPowerPrefix864 : (∑ k∈Finset.range 912,cofactorPowerSlice k)=205850914800348640 :=
  join cofactorPowerSlice 864 48 176531753524113216 29319161276235424 cofactorPowerPrefix816 cofactorPowerChunk864
private theorem cofactorPowerChunk912 : (∑ k∈Finset.range 48,cofactorPowerSlice (912+k))=32181789436454560 := by decide +kernel
private theorem cofactorPowerPrefix912 : (∑ k∈Finset.range 960,cofactorPowerSlice k)=238032704236803200 :=
  join cofactorPowerSlice 912 48 205850914800348640 32181789436454560 cofactorPowerPrefix864 cofactorPowerChunk912
private theorem cofactorPowerChunk960 : (∑ k∈Finset.range 48,cofactorPowerSlice (960+k))=35133258316992160 := by decide +kernel
private theorem cofactorPowerPrefix960 : (∑ k∈Finset.range 1008,cofactorPowerSlice k)=273165962553795360 :=
  join cofactorPowerSlice 960 48 238032704236803200 35133258316992160 cofactorPowerPrefix912 cofactorPowerChunk960
private theorem cofactorPowerChunk1008 : (∑ k∈Finset.range 48,cofactorPowerSlice (1008+k))=38167382814291616 := by decide +kernel
private theorem cofactorPowerPrefix1008 : (∑ k∈Finset.range 1056,cofactorPowerSlice k)=311333345368086976 :=
  join cofactorPowerSlice 1008 48 273165962553795360 38167382814291616 cofactorPowerPrefix960 cofactorPowerChunk1008
private theorem cofactorPowerChunk1056 : (∑ k∈Finset.range 48,cofactorPowerSlice (1056+k))=41277977824796320 := by decide +kernel
private theorem cofactorPowerPrefix1056 : (∑ k∈Finset.range 1104,cofactorPowerSlice k)=352611323192883296 :=
  join cofactorPowerSlice 1056 48 311333345368086976 41277977824796320 cofactorPowerPrefix1008 cofactorPowerChunk1056
private theorem cofactorPowerChunk1104 : (∑ k∈Finset.range 48,cofactorPowerSlice (1104+k))=44458858244949664 := by decide +kernel
private theorem cofactorPowerPrefix1104 : (∑ k∈Finset.range 1152,cofactorPowerSlice k)=397070181437832960 :=
  join cofactorPowerSlice 1104 48 352611323192883296 44458858244949664 cofactorPowerPrefix1056 cofactorPowerChunk1104
private theorem cofactorPowerChunk1152 : (∑ k∈Finset.range 48,cofactorPowerSlice (1152+k))=47703838971195040 := by decide +kernel
private theorem cofactorPowerPrefix1152 : (∑ k∈Finset.range 1200,cofactorPowerSlice k)=444774020409028000 :=
  join cofactorPowerSlice 1152 48 397070181437832960 47703838971195040 cofactorPowerPrefix1104 cofactorPowerChunk1152
private theorem cofactorPowerChunk1200 : (∑ k∈Finset.range 48,cofactorPowerSlice (1200+k))=51006734899975840 := by decide +kernel
private theorem cofactorPowerPrefix1200 : (∑ k∈Finset.range 1248,cofactorPowerSlice k)=495780755309003840 :=
  join cofactorPowerSlice 1200 48 444774020409028000 51006734899975840 cofactorPowerPrefix1152 cofactorPowerChunk1200
private theorem cofactorPowerChunk1248 : (∑ k∈Finset.range 48,cofactorPowerSlice (1248+k))=54361360927735456 := by decide +kernel
private theorem cofactorPowerPrefix1248 : (∑ k∈Finset.range 1296,cofactorPowerSlice k)=550142116236739296 :=
  join cofactorPowerSlice 1248 48 495780755309003840 54361360927735456 cofactorPowerPrefix1200 cofactorPowerChunk1248
private theorem cofactorPowerChunk1296 : (∑ k∈Finset.range 48,cofactorPowerSlice (1296+k))=57761531950917280 := by decide +kernel
private theorem cofactorPowerPrefix1296 : (∑ k∈Finset.range 1344,cofactorPowerSlice k)=607903648187656576 :=
  join cofactorPowerSlice 1296 48 550142116236739296 57761531950917280 cofactorPowerPrefix1248 cofactorPowerChunk1296
private theorem cofactorPowerChunk1344 : (∑ k∈Finset.range 48,cofactorPowerSlice (1344+k))=61201062865964704 := by decide +kernel
private theorem cofactorPowerPrefix1344 : (∑ k∈Finset.range 1392,cofactorPowerSlice k)=669104711053621280 :=
  join cofactorPowerSlice 1344 48 607903648187656576 61201062865964704 cofactorPowerPrefix1296 cofactorPowerChunk1344
private theorem cofactorPowerChunk1392 : (∑ k∈Finset.range 48,cofactorPowerSlice (1392+k))=64673768569321120 := by decide +kernel
private theorem cofactorPowerPrefix1392 : (∑ k∈Finset.range 1440,cofactorPowerSlice k)=733778479622942400 :=
  join cofactorPowerSlice 1392 48 669104711053621280 64673768569321120 cofactorPowerPrefix1344 cofactorPowerChunk1392
private theorem cofactorPowerChunk1440 : (∑ k∈Finset.range 48,cofactorPowerSlice (1440+k))=68173463957429920 := by decide +kernel
private theorem cofactorPowerPrefix1440 : (∑ k∈Finset.range 1488,cofactorPowerSlice k)=801951943580372320 :=
  join cofactorPowerSlice 1440 48 733778479622942400 68173463957429920 cofactorPowerPrefix1392 cofactorPowerChunk1440
private theorem cofactorPowerChunk1488 : (∑ k∈Finset.range 48,cofactorPowerSlice (1488+k))=71693963926734496 := by decide +kernel
private theorem cofactorPowerPrefix1488 : (∑ k∈Finset.range 1536,cofactorPowerSlice k)=873645907507106816 :=
  join cofactorPowerSlice 1488 48 801951943580372320 71693963926734496 cofactorPowerPrefix1440 cofactorPowerChunk1488
private theorem cofactorPowerChunk1536 : (∑ k∈Finset.range 48,cofactorPowerSlice (1536+k))=75229083373678240 := by decide +kernel
private theorem cofactorPowerPrefix1536 : (∑ k∈Finset.range 1584,cofactorPowerSlice k)=948874990880785056 :=
  join cofactorPowerSlice 1536 48 873645907507106816 75229083373678240 cofactorPowerPrefix1488 cofactorPowerChunk1536
private theorem cofactorPowerChunk1584 : (∑ k∈Finset.range 48,cofactorPowerSlice (1584+k))=78772637194704544 := by decide +kernel
private theorem cofactorPowerPrefix1584 : (∑ k∈Finset.range 1632,cofactorPowerSlice k)=1027647628075489600 :=
  join cofactorPowerSlice 1584 48 948874990880785056 78772637194704544 cofactorPowerPrefix1536 cofactorPowerChunk1584
private theorem cofactorPowerChunk1632 : (∑ k∈Finset.range 48,cofactorPowerSlice (1632+k))=82318440286256800 := by decide +kernel
private theorem cofactorPowerPrefix1632 : (∑ k∈Finset.range 1680,cofactorPowerSlice k)=1109966068361746400 :=
  join cofactorPowerSlice 1632 48 1027647628075489600 82318440286256800 cofactorPowerPrefix1584 cofactorPowerChunk1632
private theorem cofactorPowerChunk1680 : (∑ k∈Finset.range 48,cofactorPowerSlice (1680+k))=85860307544778400 := by decide +kernel
private theorem cofactorPowerPrefix1680 : (∑ k∈Finset.range 1728,cofactorPowerSlice k)=1195826375906524800 :=
  join cofactorPowerSlice 1680 48 1109966068361746400 85860307544778400 cofactorPowerPrefix1632 cofactorPowerChunk1680
private theorem cofactorPowerChunk1728 : (∑ k∈Finset.range 48,cofactorPowerSlice (1728+k))=89392053866712736 := by decide +kernel
private theorem cofactorPowerPrefix1728 : (∑ k∈Finset.range 1776,cofactorPowerSlice k)=1285218429773237536 :=
  join cofactorPowerSlice 1728 48 1195826375906524800 89392053866712736 cofactorPowerPrefix1680 cofactorPowerChunk1728
private theorem cofactorPowerChunk1776 : (∑ k∈Finset.range 48,cofactorPowerSlice (1776+k))=92907494148503200 := by decide +kernel
private theorem cofactorPowerPrefix1776 : (∑ k∈Finset.range 1824,cofactorPowerSlice k)=1378125923921740736 :=
  join cofactorPowerSlice 1776 48 1285218429773237536 92907494148503200 cofactorPowerPrefix1728 cofactorPowerChunk1776
private theorem cofactorPowerChunk1824 : (∑ k∈Finset.range 48,cofactorPowerSlice (1824+k))=96400443286593184 := by decide +kernel
private theorem cofactorPowerPrefix1824 : (∑ k∈Finset.range 1872,cofactorPowerSlice k)=1474526367208333920 :=
  join cofactorPowerSlice 1824 48 1378125923921740736 96400443286593184 cofactorPowerPrefix1776 cofactorPowerChunk1824
private theorem cofactorPowerChunk1872 : (∑ k∈Finset.range 48,cofactorPowerSlice (1872+k))=99864716177426080 := by decide +kernel
private theorem cofactorPowerPrefix1872 : (∑ k∈Finset.range 1920,cofactorPowerSlice k)=1574391083385760000 :=
  join cofactorPowerSlice 1872 48 1474526367208333920 99864716177426080 cofactorPowerPrefix1824 cofactorPowerChunk1872
private theorem cofactorPowerChunk1920 : (∑ k∈Finset.range 48,cofactorPowerSlice (1920+k))=103294127717445280 := by decide +kernel
private theorem cofactorPowerPrefix1920 : (∑ k∈Finset.range 1968,cofactorPowerSlice k)=1677685211103205280 :=
  join cofactorPowerSlice 1920 48 1574391083385760000 103294127717445280 cofactorPowerPrefix1872 cofactorPowerChunk1920
private theorem cofactorPowerChunk1968 : (∑ k∈Finset.range 48,cofactorPowerSlice (1968+k))=106682492803094176 := by decide +kernel
private theorem cofactorPowerPrefix1968 : (∑ k∈Finset.range 2016,cofactorPowerSlice k)=1784367703906299456 :=
  join cofactorPowerSlice 1968 48 1677685211103205280 106682492803094176 cofactorPowerPrefix1920 cofactorPowerChunk1968
private theorem cofactorPowerChunk2016 : (∑ k∈Finset.range 48,cofactorPowerSlice (2016+k))=110023626330816160 := by decide +kernel
private theorem cofactorPowerPrefix2016 : (∑ k∈Finset.range 2064,cofactorPowerSlice k)=1894391330237115616 :=
  join cofactorPowerSlice 2016 48 1784367703906299456 110023626330816160 cofactorPowerPrefix1968 cofactorPowerChunk2016
private theorem cofactorPowerChunk2064 : (∑ k∈Finset.range 48,cofactorPowerSlice (2064+k))=113311343197054624 := by decide +kernel
private theorem cofactorPowerPrefix2064 : (∑ k∈Finset.range 2112,cofactorPowerSlice k)=2007702673434170240 :=
  join cofactorPowerSlice 2064 48 1894391330237115616 113311343197054624 cofactorPowerPrefix2016 cofactorPowerChunk2064
private theorem cofactorPowerChunk2112 : (∑ k∈Finset.range 48,cofactorPowerSlice (2112+k))=116539458298252960 := by decide +kernel
private theorem cofactorPowerPrefix2112 : (∑ k∈Finset.range 2160,cofactorPowerSlice k)=2124242131732423200 :=
  join cofactorPowerSlice 2112 48 2007702673434170240 116539458298252960 cofactorPowerPrefix2064 cofactorPowerChunk2112
private theorem cofactorPowerChunk2160 : (∑ k∈Finset.range 48,cofactorPowerSlice (2160+k))=119701786530854560 := by decide +kernel
private theorem cofactorPowerPrefix2160 : (∑ k∈Finset.range 2208,cofactorPowerSlice k)=2243943918263277760 :=
  join cofactorPowerSlice 2160 48 2124242131732423200 119701786530854560 cofactorPowerPrefix2112 cofactorPowerChunk2160
private theorem cofactorPowerChunk2208 : (∑ k∈Finset.range 48,cofactorPowerSlice (2208+k))=122792142791302816 := by decide +kernel
private theorem cofactorPowerPrefix2208 : (∑ k∈Finset.range 2256,cofactorPowerSlice k)=2366736061054580576 :=
  join cofactorPowerSlice 2208 48 2243943918263277760 122792142791302816 cofactorPowerPrefix2160 cofactorPowerChunk2208
private theorem cofactorPowerChunk2256 : (∑ k∈Finset.range 48,cofactorPowerSlice (2256+k))=125804341976041120 := by decide +kernel
private theorem cofactorPowerPrefix2256 : (∑ k∈Finset.range 2304,cofactorPowerSlice k)=2492540403030621696 :=
  join cofactorPowerSlice 2256 48 2366736061054580576 125804341976041120 cofactorPowerPrefix2208 cofactorPowerChunk2256
private theorem cofactorPowerChunk2304 : (∑ k∈Finset.range 48,cofactorPowerSlice (2304+k))=128732198981512864 := by decide +kernel
private theorem cofactorPowerPrefix2304 : (∑ k∈Finset.range 2352,cofactorPowerSlice k)=2621272602012134560 :=
  join cofactorPowerSlice 2304 48 2492540403030621696 128732198981512864 cofactorPowerPrefix2256 cofactorPowerChunk2304
private theorem cofactorPowerChunk2352 : (∑ k∈Finset.range 48,cofactorPowerSlice (2352+k))=131569528704161440 := by decide +kernel
private theorem cofactorPowerPrefix2352 : (∑ k∈Finset.range 2400,cofactorPowerSlice k)=2752842130716296000 :=
  join cofactorPowerSlice 2352 48 2621272602012134560 131569528704161440 cofactorPowerPrefix2304 cofactorPowerChunk2352
private theorem cofactorPowerChunk2400 : (∑ k∈Finset.range 48,cofactorPowerSlice (2400+k))=134310146040430240 := by decide +kernel
private theorem cofactorPowerPrefix2400 : (∑ k∈Finset.range 2448,cofactorPowerSlice k)=2887152276756726240 :=
  join cofactorPowerSlice 2400 48 2752842130716296000 134310146040430240 cofactorPowerPrefix2352 cofactorPowerChunk2400
private theorem cofactorPowerChunk2448 : (∑ k∈Finset.range 48,cofactorPowerSlice (2448+k))=136947865886762656 := by decide +kernel
private theorem cofactorPowerPrefix2448 : (∑ k∈Finset.range 2496,cofactorPowerSlice k)=3024100142643488896 :=
  join cofactorPowerSlice 2448 48 2887152276756726240 136947865886762656 cofactorPowerPrefix2400 cofactorPowerChunk2448
private theorem cofactorPowerChunk2496 : (∑ k∈Finset.range 48,cofactorPowerSlice (2496+k))=139476503139602080 := by decide +kernel
private theorem cofactorPowerPrefix2496 : (∑ k∈Finset.range 2544,cofactorPowerSlice k)=3163576645783090976 :=
  join cofactorPowerSlice 2496 48 3024100142643488896 139476503139602080 cofactorPowerPrefix2448 cofactorPowerChunk2496
private theorem cofactorPowerChunk2544 : (∑ k∈Finset.range 48,cofactorPowerSlice (2544+k))=141889872695391904 := by decide +kernel
private theorem cofactorPowerPrefix2544 : (∑ k∈Finset.range 2592,cofactorPowerSlice k)=3305466518478482880 :=
  join cofactorPowerSlice 2544 48 3163576645783090976 141889872695391904 cofactorPowerPrefix2496 cofactorPowerChunk2544
private theorem cofactorPowerChunk2592 : (∑ k∈Finset.range 48,cofactorPowerSlice (2592+k))=144181789450575520 := by decide +kernel
private theorem cofactorPowerPrefix2592 : (∑ k∈Finset.range 2640,cofactorPowerSlice k)=3449648307929058400 :=
  join cofactorPowerSlice 2592 48 3305466518478482880 144181789450575520 cofactorPowerPrefix2544 cofactorPowerChunk2592
private theorem cofactorPowerChunk2640 : (∑ k∈Finset.range 48,cofactorPowerSlice (2640+k))=146346068301596320 := by decide +kernel
private theorem cofactorPowerPrefix2640 : (∑ k∈Finset.range 2688,cofactorPowerSlice k)=3595994376230654720 :=
  join cofactorPowerSlice 2640 48 3449648307929058400 146346068301596320 cofactorPowerPrefix2592 cofactorPowerChunk2640
private theorem cofactorPowerChunk2688 : (∑ k∈Finset.range 48,cofactorPowerSlice (2688+k))=148376524144897696 := by decide +kernel
private theorem cofactorPowerPrefix2688 : (∑ k∈Finset.range 2736,cofactorPowerSlice k)=3744370900375552416 :=
  join cofactorPowerSlice 2688 48 3595994376230654720 148376524144897696 cofactorPowerPrefix2640 cofactorPowerChunk2688
private theorem cofactorPowerChunk2736 : (∑ k∈Finset.range 48,cofactorPowerSlice (2736+k))=150266971876923040 := by decide +kernel
private theorem cofactorPowerPrefix2736 : (∑ k∈Finset.range 2784,cofactorPowerSlice k)=3894637872252475456 :=
  join cofactorPowerSlice 2736 48 3744370900375552416 150266971876923040 cofactorPowerPrefix2688 cofactorPowerChunk2736
private theorem cofactorPowerChunk2784 : (∑ k∈Finset.range 48,cofactorPowerSlice (2784+k))=152011226394115744 := by decide +kernel
private theorem cofactorPowerPrefix2784 : (∑ k∈Finset.range 2832,cofactorPowerSlice k)=4046649098646591200 :=
  join cofactorPowerSlice 2784 48 3894637872252475456 152011226394115744 cofactorPowerPrefix2736 cofactorPowerChunk2784
private theorem cofactorPowerChunk2832 : (∑ k∈Finset.range 48,cofactorPowerSlice (2832+k))=153603102592919200 := by decide +kernel
private theorem cofactorPowerPrefix2832 : (∑ k∈Finset.range 2880,cofactorPowerSlice k)=4200252201239510400 :=
  join cofactorPowerSlice 2832 48 4046649098646591200 153603102592919200 cofactorPowerPrefix2784 cofactorPowerChunk2832
private theorem cofactorPowerChunk2880 : (∑ k∈Finset.range 48,cofactorPowerSlice (2880+k))=155036415369776800 := by decide +kernel
private theorem cofactorPowerPrefix2880 : (∑ k∈Finset.range 2928,cofactorPowerSlice k)=4355288616609287200 :=
  join cofactorPowerSlice 2880 48 4200252201239510400 155036415369776800 cofactorPowerPrefix2832 cofactorPowerChunk2880
private theorem cofactorPowerChunk2928 : (∑ k∈Finset.range 48,cofactorPowerSlice (2928+k))=156304979621131936 := by decide +kernel
private theorem cofactorPowerPrefix2928 : (∑ k∈Finset.range 2976,cofactorPowerSlice k)=4511593596230419136 :=
  join cofactorPowerSlice 2928 48 4355288616609287200 156304979621131936 cofactorPowerPrefix2880 cofactorPowerChunk2928
private theorem cofactorPowerChunk2976 : (∑ k∈Finset.range 48,cofactorPowerSlice (2976+k))=157402610243428000 := by decide +kernel
private theorem cofactorPowerPrefix2976 : (∑ k∈Finset.range 3024,cofactorPowerSlice k)=4668996206473847136 :=
  join cofactorPowerSlice 2976 48 4511593596230419136 157402610243428000 cofactorPowerPrefix2928 cofactorPowerChunk2976
private theorem cofactorPowerChunk3024 : (∑ k∈Finset.range 48,cofactorPowerSlice (3024+k))=158323122133108384 := by decide +kernel
private theorem cofactorPowerPrefix3024 : (∑ k∈Finset.range 3072,cofactorPowerSlice k)=4827319328606955520 :=
  join cofactorPowerSlice 3024 48 4668996206473847136 158323122133108384 cofactorPowerPrefix2976 cofactorPowerChunk3024
private theorem cofactorPowerChunk3072 : (∑ k∈Finset.range 48,cofactorPowerSlice (3072+k))=159060330186616480 := by decide +kernel
private theorem cofactorPowerPrefix3072 : (∑ k∈Finset.range 3120,cofactorPowerSlice k)=4986379658793572000 :=
  join cofactorPowerSlice 3072 48 4827319328606955520 159060330186616480 cofactorPowerPrefix3024 cofactorPowerChunk3072
private theorem cofactorPowerChunk3120 : (∑ k∈Finset.range 48,cofactorPowerSlice (3120+k))=159608049300395680 := by decide +kernel
private theorem cofactorPowerPrefix3120 : (∑ k∈Finset.range 3168,cofactorPowerSlice k)=5145987708093967680 :=
  join cofactorPowerSlice 3120 48 4986379658793572000 159608049300395680 cofactorPowerPrefix3072 cofactorPowerChunk3120
private theorem cofactorPowerChunk3168 : (∑ k∈Finset.range 48,cofactorPowerSlice (3168+k))=159960094370889376 := by decide +kernel
private theorem cofactorPowerPrefix3168 : (∑ k∈Finset.range 3216,cofactorPowerSlice k)=5305947802464857056 :=
  join cofactorPowerSlice 3168 48 5145987708093967680 159960094370889376 cofactorPowerPrefix3120 cofactorPowerChunk3168
private theorem cofactorPowerChunk3216 : (∑ k∈Finset.range 48,cofactorPowerSlice (3216+k))=160110986619065194 := by decide +kernel
private theorem cofactorPowerPrefix3216 : (∑ k∈Finset.range 3264,cofactorPowerSlice k)=5466058789083922250 :=
  join cofactorPowerSlice 3216 48 5305947802464857056 160110986619065194 cofactorPowerPrefix3168 cofactorPowerChunk3216
private theorem cofactorPowerChunk3264 : (∑ k∈Finset.range 48,cofactorPowerSlice (3264+k))=158456379599511500 := by decide +kernel
private theorem cofactorPowerPrefix3264 : (∑ k∈Finset.range 3312,cofactorPowerSlice k)=5624515168683433750 :=
  join cofactorPowerSlice 3264 48 5466058789083922250 158456379599511500 cofactorPowerPrefix3216 cofactorPowerChunk3264
private theorem cofactorPower : gradedMoment 1048575 29531365744 3311 24551 116577 0 1=5624515168683433750 :=
  (fastGradedMoment_eq 1048575 29531365744 3311 24551 116577 0 1 (by decide)).trans (show fastGradedMoment 1048575 29531365744 3311 24551 116577 0 1=5624515168683433750 from cofactorPowerPrefix3264)

private def primaryMomentSlice (k : ℕ) : ℕ := let n := 9500-k; basic k n+(if k+1≤3312 then basic (k+1) n else 0)+(if k+2≤3312 then high k n (3312-k+1-2) else 0)
private theorem primaryMomentChunk0 : (∑ k∈Finset.range 48,primaryMomentSlice (0+k))=44001544734996 := by decide +kernel
private theorem primaryMomentPrefix0 : (∑ k∈Finset.range 48,primaryMomentSlice k)=44001544734996 :=
  by simpa only [Nat.zero_add] using primaryMomentChunk0
private theorem primaryMomentChunk48 : (∑ k∈Finset.range 48,primaryMomentSlice (48+k))=43431927296724 := by decide +kernel
private theorem primaryMomentPrefix48 : (∑ k∈Finset.range 96,primaryMomentSlice k)=87433472031720 :=
  join primaryMomentSlice 48 48 44001544734996 43431927296724 primaryMomentPrefix0 primaryMomentChunk48
private theorem primaryMomentChunk96 : (∑ k∈Finset.range 48,primaryMomentSlice (96+k))=42866186163348 := by decide +kernel
private theorem primaryMomentPrefix96 : (∑ k∈Finset.range 144,primaryMomentSlice k)=130299658195068 :=
  join primaryMomentSlice 96 48 87433472031720 42866186163348 primaryMomentPrefix48 primaryMomentChunk96
private theorem primaryMomentChunk144 : (∑ k∈Finset.range 48,primaryMomentSlice (144+k))=42304316026452 := by decide +kernel
private theorem primaryMomentPrefix144 : (∑ k∈Finset.range 192,primaryMomentSlice k)=172603974221520 :=
  join primaryMomentSlice 144 48 130299658195068 42304316026452 primaryMomentPrefix96 primaryMomentChunk144
private theorem primaryMomentChunk192 : (∑ k∈Finset.range 48,primaryMomentSlice (192+k))=41746311577620 := by decide +kernel
private theorem primaryMomentPrefix192 : (∑ k∈Finset.range 240,primaryMomentSlice k)=214350285799140 :=
  join primaryMomentSlice 192 48 172603974221520 41746311577620 primaryMomentPrefix144 primaryMomentChunk192
private theorem primaryMomentChunk240 : (∑ k∈Finset.range 48,primaryMomentSlice (240+k))=41192167508436 := by decide +kernel
private theorem primaryMomentPrefix240 : (∑ k∈Finset.range 288,primaryMomentSlice k)=255542453307576 :=
  join primaryMomentSlice 240 48 214350285799140 41192167508436 primaryMomentPrefix192 primaryMomentChunk240
private theorem primaryMomentChunk288 : (∑ k∈Finset.range 48,primaryMomentSlice (288+k))=40641878510484 := by decide +kernel
private theorem primaryMomentPrefix288 : (∑ k∈Finset.range 336,primaryMomentSlice k)=296184331818060 :=
  join primaryMomentSlice 288 48 255542453307576 40641878510484 primaryMomentPrefix240 primaryMomentChunk288
private theorem primaryMomentChunk336 : (∑ k∈Finset.range 48,primaryMomentSlice (336+k))=40095439275348 := by decide +kernel
private theorem primaryMomentPrefix336 : (∑ k∈Finset.range 384,primaryMomentSlice k)=336279771093408 :=
  join primaryMomentSlice 336 48 296184331818060 40095439275348 primaryMomentPrefix288 primaryMomentChunk336
private theorem primaryMomentChunk384 : (∑ k∈Finset.range 48,primaryMomentSlice (384+k))=39552844494612 := by decide +kernel
private theorem primaryMomentPrefix384 : (∑ k∈Finset.range 432,primaryMomentSlice k)=375832615588020 :=
  join primaryMomentSlice 384 48 336279771093408 39552844494612 primaryMomentPrefix336 primaryMomentChunk384
private theorem primaryMomentChunk432 : (∑ k∈Finset.range 48,primaryMomentSlice (432+k))=39014088859860 := by decide +kernel
private theorem primaryMomentPrefix432 : (∑ k∈Finset.range 480,primaryMomentSlice k)=414846704447880 :=
  join primaryMomentSlice 432 48 375832615588020 39014088859860 primaryMomentPrefix384 primaryMomentChunk432
private theorem primaryMomentChunk480 : (∑ k∈Finset.range 48,primaryMomentSlice (480+k))=38479167062676 := by decide +kernel
private theorem primaryMomentPrefix480 : (∑ k∈Finset.range 528,primaryMomentSlice k)=453325871510556 :=
  join primaryMomentSlice 480 48 414846704447880 38479167062676 primaryMomentPrefix432 primaryMomentChunk480
private theorem primaryMomentChunk528 : (∑ k∈Finset.range 48,primaryMomentSlice (528+k))=37948073794644 := by decide +kernel
private theorem primaryMomentPrefix528 : (∑ k∈Finset.range 576,primaryMomentSlice k)=491273945305200 :=
  join primaryMomentSlice 528 48 453325871510556 37948073794644 primaryMomentPrefix480 primaryMomentChunk528
private theorem primaryMomentChunk576 : (∑ k∈Finset.range 48,primaryMomentSlice (576+k))=37420803747348 := by decide +kernel
private theorem primaryMomentPrefix576 : (∑ k∈Finset.range 624,primaryMomentSlice k)=528694749052548 :=
  join primaryMomentSlice 576 48 491273945305200 37420803747348 primaryMomentPrefix528 primaryMomentChunk576
private theorem primaryMomentChunk624 : (∑ k∈Finset.range 48,primaryMomentSlice (624+k))=36897351612372 := by decide +kernel
private theorem primaryMomentPrefix624 : (∑ k∈Finset.range 672,primaryMomentSlice k)=565592100664920 :=
  join primaryMomentSlice 624 48 528694749052548 36897351612372 primaryMomentPrefix576 primaryMomentChunk624
private theorem primaryMomentChunk672 : (∑ k∈Finset.range 48,primaryMomentSlice (672+k))=36377712081300 := by decide +kernel
private theorem primaryMomentPrefix672 : (∑ k∈Finset.range 720,primaryMomentSlice k)=601969812746220 :=
  join primaryMomentSlice 672 48 565592100664920 36377712081300 primaryMomentPrefix624 primaryMomentChunk672
private theorem primaryMomentChunk720 : (∑ k∈Finset.range 48,primaryMomentSlice (720+k))=35861879845716 := by decide +kernel
private theorem primaryMomentPrefix720 : (∑ k∈Finset.range 768,primaryMomentSlice k)=637831692591936 :=
  join primaryMomentSlice 720 48 601969812746220 35861879845716 primaryMomentPrefix672 primaryMomentChunk720
private theorem primaryMomentChunk768 : (∑ k∈Finset.range 48,primaryMomentSlice (768+k))=35349849597204 := by decide +kernel
private theorem primaryMomentPrefix768 : (∑ k∈Finset.range 816,primaryMomentSlice k)=673181542189140 :=
  join primaryMomentSlice 768 48 637831692591936 35349849597204 primaryMomentPrefix720 primaryMomentChunk768
private theorem primaryMomentChunk816 : (∑ k∈Finset.range 48,primaryMomentSlice (816+k))=34841616027348 := by decide +kernel
private theorem primaryMomentPrefix816 : (∑ k∈Finset.range 864,primaryMomentSlice k)=708023158216488 :=
  join primaryMomentSlice 816 48 673181542189140 34841616027348 primaryMomentPrefix768 primaryMomentChunk816
private theorem primaryMomentChunk864 : (∑ k∈Finset.range 48,primaryMomentSlice (864+k))=34337173827732 := by decide +kernel
private theorem primaryMomentPrefix864 : (∑ k∈Finset.range 912,primaryMomentSlice k)=742360332044220 :=
  join primaryMomentSlice 864 48 708023158216488 34337173827732 primaryMomentPrefix816 primaryMomentChunk864
private theorem primaryMomentChunk912 : (∑ k∈Finset.range 48,primaryMomentSlice (912+k))=33836517689940 := by decide +kernel
private theorem primaryMomentPrefix912 : (∑ k∈Finset.range 960,primaryMomentSlice k)=776196849734160 :=
  join primaryMomentSlice 912 48 742360332044220 33836517689940 primaryMomentPrefix864 primaryMomentChunk912
private theorem primaryMomentChunk960 : (∑ k∈Finset.range 48,primaryMomentSlice (960+k))=33339642305556 := by decide +kernel
private theorem primaryMomentPrefix960 : (∑ k∈Finset.range 1008,primaryMomentSlice k)=809536492039716 :=
  join primaryMomentSlice 960 48 776196849734160 33339642305556 primaryMomentPrefix912 primaryMomentChunk960
private theorem primaryMomentChunk1008 : (∑ k∈Finset.range 48,primaryMomentSlice (1008+k))=32846542366164 := by decide +kernel
private theorem primaryMomentPrefix1008 : (∑ k∈Finset.range 1056,primaryMomentSlice k)=842383034405880 :=
  join primaryMomentSlice 1008 48 809536492039716 32846542366164 primaryMomentPrefix960 primaryMomentChunk1008
private theorem primaryMomentChunk1056 : (∑ k∈Finset.range 48,primaryMomentSlice (1056+k))=32357212563348 := by decide +kernel
private theorem primaryMomentPrefix1056 : (∑ k∈Finset.range 1104,primaryMomentSlice k)=874740246969228 :=
  join primaryMomentSlice 1056 48 842383034405880 32357212563348 primaryMomentPrefix1008 primaryMomentChunk1056
private theorem primaryMomentChunk1104 : (∑ k∈Finset.range 48,primaryMomentSlice (1104+k))=31871647588692 := by decide +kernel
private theorem primaryMomentPrefix1104 : (∑ k∈Finset.range 1152,primaryMomentSlice k)=906611894557920 :=
  join primaryMomentSlice 1104 48 874740246969228 31871647588692 primaryMomentPrefix1056 primaryMomentChunk1104
private theorem primaryMomentChunk1152 : (∑ k∈Finset.range 48,primaryMomentSlice (1152+k))=31389842133780 := by decide +kernel
private theorem primaryMomentPrefix1152 : (∑ k∈Finset.range 1200,primaryMomentSlice k)=938001736691700 :=
  join primaryMomentSlice 1152 48 906611894557920 31389842133780 primaryMomentPrefix1104 primaryMomentChunk1152
private theorem primaryMomentChunk1200 : (∑ k∈Finset.range 48,primaryMomentSlice (1200+k))=30911790890196 := by decide +kernel
private theorem primaryMomentPrefix1200 : (∑ k∈Finset.range 1248,primaryMomentSlice k)=968913527581896 :=
  join primaryMomentSlice 1200 48 938001736691700 30911790890196 primaryMomentPrefix1152 primaryMomentChunk1200
private theorem primaryMomentChunk1248 : (∑ k∈Finset.range 48,primaryMomentSlice (1248+k))=30437488549524 := by decide +kernel
private theorem primaryMomentPrefix1248 : (∑ k∈Finset.range 1296,primaryMomentSlice k)=999351016131420 :=
  join primaryMomentSlice 1248 48 968913527581896 30437488549524 primaryMomentPrefix1200 primaryMomentChunk1248
private theorem primaryMomentChunk1296 : (∑ k∈Finset.range 48,primaryMomentSlice (1296+k))=29966929803348 := by decide +kernel
private theorem primaryMomentPrefix1296 : (∑ k∈Finset.range 1344,primaryMomentSlice k)=1029317945934768 :=
  join primaryMomentSlice 1296 48 999351016131420 29966929803348 primaryMomentPrefix1248 primaryMomentChunk1296
private theorem primaryMomentChunk1344 : (∑ k∈Finset.range 48,primaryMomentSlice (1344+k))=29500109343252 := by decide +kernel
private theorem primaryMomentPrefix1344 : (∑ k∈Finset.range 1392,primaryMomentSlice k)=1058818055278020 :=
  join primaryMomentSlice 1344 48 1029317945934768 29500109343252 primaryMomentPrefix1296 primaryMomentChunk1344
private theorem primaryMomentChunk1392 : (∑ k∈Finset.range 48,primaryMomentSlice (1392+k))=29037021860820 := by decide +kernel
private theorem primaryMomentPrefix1392 : (∑ k∈Finset.range 1440,primaryMomentSlice k)=1087855077138840 :=
  join primaryMomentSlice 1392 48 1058818055278020 29037021860820 primaryMomentPrefix1344 primaryMomentChunk1392
private theorem primaryMomentChunk1440 : (∑ k∈Finset.range 48,primaryMomentSlice (1440+k))=28577662047636 := by decide +kernel
private theorem primaryMomentPrefix1440 : (∑ k∈Finset.range 1488,primaryMomentSlice k)=1116432739186476 :=
  join primaryMomentSlice 1440 48 1087855077138840 28577662047636 primaryMomentPrefix1392 primaryMomentChunk1440
private theorem primaryMomentChunk1488 : (∑ k∈Finset.range 48,primaryMomentSlice (1488+k))=28122024595284 := by decide +kernel
private theorem primaryMomentPrefix1488 : (∑ k∈Finset.range 1536,primaryMomentSlice k)=1144554763781760 :=
  join primaryMomentSlice 1488 48 1116432739186476 28122024595284 primaryMomentPrefix1440 primaryMomentChunk1488
private theorem primaryMomentChunk1536 : (∑ k∈Finset.range 48,primaryMomentSlice (1536+k))=27670104195348 := by decide +kernel
private theorem primaryMomentPrefix1536 : (∑ k∈Finset.range 1584,primaryMomentSlice k)=1172224867977108 :=
  join primaryMomentSlice 1536 48 1144554763781760 27670104195348 primaryMomentPrefix1488 primaryMomentChunk1536
private theorem primaryMomentChunk1584 : (∑ k∈Finset.range 48,primaryMomentSlice (1584+k))=27221895539412 := by decide +kernel
private theorem primaryMomentPrefix1584 : (∑ k∈Finset.range 1632,primaryMomentSlice k)=1199446763516520 :=
  join primaryMomentSlice 1584 48 1172224867977108 27221895539412 primaryMomentPrefix1536 primaryMomentChunk1584
private theorem primaryMomentChunk1632 : (∑ k∈Finset.range 48,primaryMomentSlice (1632+k))=26777393319060 := by decide +kernel
private theorem primaryMomentPrefix1632 : (∑ k∈Finset.range 1680,primaryMomentSlice k)=1226224156835580 :=
  join primaryMomentSlice 1632 48 1199446763516520 26777393319060 primaryMomentPrefix1584 primaryMomentChunk1632
private theorem primaryMomentChunk1680 : (∑ k∈Finset.range 48,primaryMomentSlice (1680+k))=26336592225876 := by decide +kernel
private theorem primaryMomentPrefix1680 : (∑ k∈Finset.range 1728,primaryMomentSlice k)=1252560749061456 :=
  join primaryMomentSlice 1680 48 1226224156835580 26336592225876 primaryMomentPrefix1632 primaryMomentChunk1680
private theorem primaryMomentChunk1728 : (∑ k∈Finset.range 48,primaryMomentSlice (1728+k))=25899486951444 := by decide +kernel
private theorem primaryMomentPrefix1728 : (∑ k∈Finset.range 1776,primaryMomentSlice k)=1278460236012900 :=
  join primaryMomentSlice 1728 48 1252560749061456 25899486951444 primaryMomentPrefix1680 primaryMomentChunk1728
private theorem primaryMomentChunk1776 : (∑ k∈Finset.range 48,primaryMomentSlice (1776+k))=25466072187348 := by decide +kernel
private theorem primaryMomentPrefix1776 : (∑ k∈Finset.range 1824,primaryMomentSlice k)=1303926308200248 :=
  join primaryMomentSlice 1776 48 1278460236012900 25466072187348 primaryMomentPrefix1728 primaryMomentChunk1776
private theorem primaryMomentChunk1824 : (∑ k∈Finset.range 48,primaryMomentSlice (1824+k))=25036342625172 := by decide +kernel
private theorem primaryMomentPrefix1824 : (∑ k∈Finset.range 1872,primaryMomentSlice k)=1328962650825420 :=
  join primaryMomentSlice 1824 48 1303926308200248 25036342625172 primaryMomentPrefix1776 primaryMomentChunk1824
private theorem primaryMomentChunk1872 : (∑ k∈Finset.range 48,primaryMomentSlice (1872+k))=24610292956500 := by decide +kernel
private theorem primaryMomentPrefix1872 : (∑ k∈Finset.range 1920,primaryMomentSlice k)=1353572943781920 :=
  join primaryMomentSlice 1872 48 1328962650825420 24610292956500 primaryMomentPrefix1824 primaryMomentChunk1872
private theorem primaryMomentChunk1920 : (∑ k∈Finset.range 48,primaryMomentSlice (1920+k))=24187917872916 := by decide +kernel
private theorem primaryMomentPrefix1920 : (∑ k∈Finset.range 1968,primaryMomentSlice k)=1377760861654836 :=
  join primaryMomentSlice 1920 48 1353572943781920 24187917872916 primaryMomentPrefix1872 primaryMomentChunk1920
private theorem primaryMomentChunk1968 : (∑ k∈Finset.range 48,primaryMomentSlice (1968+k))=23769212066004 := by decide +kernel
private theorem primaryMomentPrefix1968 : (∑ k∈Finset.range 2016,primaryMomentSlice k)=1401530073720840 :=
  join primaryMomentSlice 1968 48 1377760861654836 23769212066004 primaryMomentPrefix1920 primaryMomentChunk1968
private theorem primaryMomentChunk2016 : (∑ k∈Finset.range 48,primaryMomentSlice (2016+k))=23354170227348 := by decide +kernel
private theorem primaryMomentPrefix2016 : (∑ k∈Finset.range 2064,primaryMomentSlice k)=1424884243948188 :=
  join primaryMomentSlice 2016 48 1401530073720840 23354170227348 primaryMomentPrefix1968 primaryMomentChunk2016
private theorem primaryMomentChunk2064 : (∑ k∈Finset.range 48,primaryMomentSlice (2064+k))=22942787048532 := by decide +kernel
private theorem primaryMomentPrefix2064 : (∑ k∈Finset.range 2112,primaryMomentSlice k)=1447827030996720 :=
  join primaryMomentSlice 2064 48 1424884243948188 22942787048532 primaryMomentPrefix2016 primaryMomentChunk2064
private theorem primaryMomentChunk2112 : (∑ k∈Finset.range 48,primaryMomentSlice (2112+k))=22535057221140 := by decide +kernel
private theorem primaryMomentPrefix2112 : (∑ k∈Finset.range 2160,primaryMomentSlice k)=1470362088217860 :=
  join primaryMomentSlice 2112 48 1447827030996720 22535057221140 primaryMomentPrefix2064 primaryMomentChunk2112
private theorem primaryMomentChunk2160 : (∑ k∈Finset.range 48,primaryMomentSlice (2160+k))=22130975436756 := by decide +kernel
private theorem primaryMomentPrefix2160 : (∑ k∈Finset.range 2208,primaryMomentSlice k)=1492493063654616 :=
  join primaryMomentSlice 2160 48 1470362088217860 22130975436756 primaryMomentPrefix2112 primaryMomentChunk2160
private theorem primaryMomentChunk2208 : (∑ k∈Finset.range 48,primaryMomentSlice (2208+k))=21730536386964 := by decide +kernel
private theorem primaryMomentPrefix2208 : (∑ k∈Finset.range 2256,primaryMomentSlice k)=1514223600041580 :=
  join primaryMomentSlice 2208 48 1492493063654616 21730536386964 primaryMomentPrefix2160 primaryMomentChunk2208
private theorem primaryMomentChunk2256 : (∑ k∈Finset.range 48,primaryMomentSlice (2256+k))=21333734763348 := by decide +kernel
private theorem primaryMomentPrefix2256 : (∑ k∈Finset.range 2304,primaryMomentSlice k)=1535557334804928 :=
  join primaryMomentSlice 2256 48 1514223600041580 21333734763348 primaryMomentPrefix2208 primaryMomentChunk2256
private theorem primaryMomentChunk2304 : (∑ k∈Finset.range 48,primaryMomentSlice (2304+k))=20940565257492 := by decide +kernel
private theorem primaryMomentPrefix2304 : (∑ k∈Finset.range 2352,primaryMomentSlice k)=1556497900062420 :=
  join primaryMomentSlice 2304 48 1535557334804928 20940565257492 primaryMomentPrefix2256 primaryMomentChunk2304
private theorem primaryMomentChunk2352 : (∑ k∈Finset.range 48,primaryMomentSlice (2352+k))=20551022560980 := by decide +kernel
private theorem primaryMomentPrefix2352 : (∑ k∈Finset.range 2400,primaryMomentSlice k)=1577048922623400 :=
  join primaryMomentSlice 2352 48 1556497900062420 20551022560980 primaryMomentPrefix2304 primaryMomentChunk2352
private theorem primaryMomentChunk2400 : (∑ k∈Finset.range 48,primaryMomentSlice (2400+k))=20165101365396 := by decide +kernel
private theorem primaryMomentPrefix2400 : (∑ k∈Finset.range 2448,primaryMomentSlice k)=1597214023988796 :=
  join primaryMomentSlice 2400 48 1577048922623400 20165101365396 primaryMomentPrefix2352 primaryMomentChunk2400
private theorem primaryMomentChunk2448 : (∑ k∈Finset.range 48,primaryMomentSlice (2448+k))=19782796362324 := by decide +kernel
private theorem primaryMomentPrefix2448 : (∑ k∈Finset.range 2496,primaryMomentSlice k)=1616996820351120 :=
  join primaryMomentSlice 2448 48 1597214023988796 19782796362324 primaryMomentPrefix2400 primaryMomentChunk2448
private theorem primaryMomentChunk2496 : (∑ k∈Finset.range 48,primaryMomentSlice (2496+k))=19404102243348 := by decide +kernel
private theorem primaryMomentPrefix2496 : (∑ k∈Finset.range 2544,primaryMomentSlice k)=1636400922594468 :=
  join primaryMomentSlice 2496 48 1616996820351120 19404102243348 primaryMomentPrefix2448 primaryMomentChunk2496
private theorem primaryMomentChunk2544 : (∑ k∈Finset.range 48,primaryMomentSlice (2544+k))=19029013700052 := by decide +kernel
private theorem primaryMomentPrefix2544 : (∑ k∈Finset.range 2592,primaryMomentSlice k)=1655429936294520 :=
  join primaryMomentSlice 2544 48 1636400922594468 19029013700052 primaryMomentPrefix2496 primaryMomentChunk2544
private theorem primaryMomentChunk2592 : (∑ k∈Finset.range 48,primaryMomentSlice (2592+k))=18657525424020 := by decide +kernel
private theorem primaryMomentPrefix2592 : (∑ k∈Finset.range 2640,primaryMomentSlice k)=1674087461718540 :=
  join primaryMomentSlice 2592 48 1655429936294520 18657525424020 primaryMomentPrefix2544 primaryMomentChunk2592
private theorem primaryMomentChunk2640 : (∑ k∈Finset.range 48,primaryMomentSlice (2640+k))=18289632106836 := by decide +kernel
private theorem primaryMomentPrefix2640 : (∑ k∈Finset.range 2688,primaryMomentSlice k)=1692377093825376 :=
  join primaryMomentSlice 2640 48 1674087461718540 18289632106836 primaryMomentPrefix2592 primaryMomentChunk2640
private theorem primaryMomentChunk2688 : (∑ k∈Finset.range 48,primaryMomentSlice (2688+k))=17925328440084 := by decide +kernel
private theorem primaryMomentPrefix2688 : (∑ k∈Finset.range 2736,primaryMomentSlice k)=1710302422265460 :=
  join primaryMomentSlice 2688 48 1692377093825376 17925328440084 primaryMomentPrefix2640 primaryMomentChunk2688
private theorem primaryMomentChunk2736 : (∑ k∈Finset.range 48,primaryMomentSlice (2736+k))=17564609115348 := by decide +kernel
private theorem primaryMomentPrefix2736 : (∑ k∈Finset.range 2784,primaryMomentSlice k)=1727867031380808 :=
  join primaryMomentSlice 2736 48 1710302422265460 17564609115348 primaryMomentPrefix2688 primaryMomentChunk2736
private theorem primaryMomentChunk2784 : (∑ k∈Finset.range 48,primaryMomentSlice (2784+k))=17207468824212 := by decide +kernel
private theorem primaryMomentPrefix2784 : (∑ k∈Finset.range 2832,primaryMomentSlice k)=1745074500205020 :=
  join primaryMomentSlice 2784 48 1727867031380808 17207468824212 primaryMomentPrefix2736 primaryMomentChunk2784
private theorem primaryMomentChunk2832 : (∑ k∈Finset.range 48,primaryMomentSlice (2832+k))=16853902258260 := by decide +kernel
private theorem primaryMomentPrefix2832 : (∑ k∈Finset.range 2880,primaryMomentSlice k)=1761928402463280 :=
  join primaryMomentSlice 2832 48 1745074500205020 16853902258260 primaryMomentPrefix2784 primaryMomentChunk2832
private theorem primaryMomentChunk2880 : (∑ k∈Finset.range 48,primaryMomentSlice (2880+k))=16503904109076 := by decide +kernel
private theorem primaryMomentPrefix2880 : (∑ k∈Finset.range 2928,primaryMomentSlice k)=1778432306572356 :=
  join primaryMomentSlice 2880 48 1761928402463280 16503904109076 primaryMomentPrefix2832 primaryMomentChunk2880
private theorem primaryMomentChunk2928 : (∑ k∈Finset.range 48,primaryMomentSlice (2928+k))=16157469068244 := by decide +kernel
private theorem primaryMomentPrefix2928 : (∑ k∈Finset.range 2976,primaryMomentSlice k)=1794589775640600 :=
  join primaryMomentSlice 2928 48 1778432306572356 16157469068244 primaryMomentPrefix2880 primaryMomentChunk2928
private theorem primaryMomentChunk2976 : (∑ k∈Finset.range 48,primaryMomentSlice (2976+k))=15814591827348 := by decide +kernel
private theorem primaryMomentPrefix2976 : (∑ k∈Finset.range 3024,primaryMomentSlice k)=1810404367467948 :=
  join primaryMomentSlice 2976 48 1794589775640600 15814591827348 primaryMomentPrefix2928 primaryMomentChunk2976
private theorem primaryMomentChunk3024 : (∑ k∈Finset.range 48,primaryMomentSlice (3024+k))=15475267077972 := by decide +kernel
private theorem primaryMomentPrefix3024 : (∑ k∈Finset.range 3072,primaryMomentSlice k)=1825879634545920 :=
  join primaryMomentSlice 3024 48 1810404367467948 15475267077972 primaryMomentPrefix2976 primaryMomentChunk3024
private theorem primaryMomentChunk3072 : (∑ k∈Finset.range 48,primaryMomentSlice (3072+k))=15139489511700 := by decide +kernel
private theorem primaryMomentPrefix3072 : (∑ k∈Finset.range 3120,primaryMomentSlice k)=1841019124057620 :=
  join primaryMomentSlice 3072 48 1825879634545920 15139489511700 primaryMomentPrefix3024 primaryMomentChunk3072
private theorem primaryMomentChunk3120 : (∑ k∈Finset.range 48,primaryMomentSlice (3120+k))=14807253820116 := by decide +kernel
private theorem primaryMomentPrefix3120 : (∑ k∈Finset.range 3168,primaryMomentSlice k)=1855826377877736 :=
  join primaryMomentSlice 3120 48 1841019124057620 14807253820116 primaryMomentPrefix3072 primaryMomentChunk3120
private theorem primaryMomentChunk3168 : (∑ k∈Finset.range 48,primaryMomentSlice (3168+k))=14478554694804 := by decide +kernel
private theorem primaryMomentPrefix3168 : (∑ k∈Finset.range 3216,primaryMomentSlice k)=1870304932572540 :=
  join primaryMomentSlice 3168 48 1855826377877736 14478554694804 primaryMomentPrefix3120 primaryMomentChunk3168
private theorem primaryMomentChunk3216 : (∑ k∈Finset.range 48,primaryMomentSlice (3216+k))=14153386827348 := by decide +kernel
private theorem primaryMomentPrefix3216 : (∑ k∈Finset.range 3264,primaryMomentSlice k)=1884458319399888 :=
  join primaryMomentSlice 3216 48 1870304932572540 14153386827348 primaryMomentPrefix3168 primaryMomentChunk3216
private theorem primaryMomentChunk3264 : (∑ k∈Finset.range 48,primaryMomentSlice (3264+k))=13831744909332 := by decide +kernel
private theorem primaryMomentPrefix3264 : (∑ k∈Finset.range 3312,primaryMomentSlice k)=1898290064309220 :=
  join primaryMomentSlice 3264 48 1884458319399888 13831744909332 primaryMomentPrefix3216 primaryMomentChunk3264
private theorem primaryMomentChunk3312 : (∑ k∈Finset.range 1,primaryMomentSlice (3312+k))=142402989820 := by decide +kernel
private theorem primaryMomentPrefix3312 : (∑ k∈Finset.range 3313,primaryMomentSlice k)=1898432467299040 :=
  join primaryMomentSlice 3312 1 1898290064309220 142402989820 primaryMomentPrefix3264 primaryMomentChunk3312
private theorem primaryMoment : localMoment 9500 3312=1898432467299040 := primaryMomentPrefix3312
private theorem primaryRank : rankKerD 9500 3312=252919555086 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private def auxiliaryMomentSlice (k : ℕ) : ℕ := let n := 9498-k; basic k n+(if k+1≤3311 then basic (k+1) n else 0)+(if k+2≤3311 then high k n (3311-k+1-2) else 0)
private theorem auxiliaryMomentChunk0 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (0+k))=43971940477444 := by decide +kernel
private theorem auxiliaryMomentPrefix0 : (∑ k∈Finset.range 48,auxiliaryMomentSlice k)=43971940477444 :=
  by simpa only [Nat.zero_add] using auxiliaryMomentChunk0
private theorem auxiliaryMomentChunk48 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (48+k))=43402579161028 := by decide +kernel
private theorem auxiliaryMomentPrefix48 : (∑ k∈Finset.range 96,auxiliaryMomentSlice k)=87374519638472 :=
  join auxiliaryMomentSlice 48 48 43971940477444 43402579161028 auxiliaryMomentPrefix0 auxiliaryMomentChunk48
private theorem auxiliaryMomentChunk96 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (96+k))=42837093264772 := by decide +kernel
private theorem auxiliaryMomentPrefix96 : (∑ k∈Finset.range 144,auxiliaryMomentSlice k)=130211612903244 :=
  join auxiliaryMomentSlice 96 48 87374519638472 42837093264772 auxiliaryMomentPrefix48 auxiliaryMomentChunk96
private theorem auxiliaryMomentChunk144 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (144+k))=42275477480260 := by decide +kernel
private theorem auxiliaryMomentPrefix144 : (∑ k∈Finset.range 192,auxiliaryMomentSlice k)=172487090383504 :=
  join auxiliaryMomentSlice 144 48 130211612903244 42275477480260 auxiliaryMomentPrefix96 auxiliaryMomentChunk144
private theorem auxiliaryMomentChunk192 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (192+k))=41717726499076 := by decide +kernel
private theorem auxiliaryMomentPrefix192 : (∑ k∈Finset.range 240,auxiliaryMomentSlice k)=214204816882580 :=
  join auxiliaryMomentSlice 192 48 172487090383504 41717726499076 auxiliaryMomentPrefix144 auxiliaryMomentChunk192
private theorem auxiliaryMomentChunk240 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (240+k))=41163835012804 := by decide +kernel
private theorem auxiliaryMomentPrefix240 : (∑ k∈Finset.range 288,auxiliaryMomentSlice k)=255368651895384 :=
  join auxiliaryMomentSlice 240 48 214204816882580 41163835012804 auxiliaryMomentPrefix192 auxiliaryMomentChunk240
private theorem auxiliaryMomentChunk288 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (288+k))=40613797713028 := by decide +kernel
private theorem auxiliaryMomentPrefix288 : (∑ k∈Finset.range 336,auxiliaryMomentSlice k)=295982449608412 :=
  join auxiliaryMomentSlice 288 48 255368651895384 40613797713028 auxiliaryMomentPrefix240 auxiliaryMomentChunk288
private theorem auxiliaryMomentChunk336 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (336+k))=40067609291332 := by decide +kernel
private theorem auxiliaryMomentPrefix336 : (∑ k∈Finset.range 384,auxiliaryMomentSlice k)=336050058899744 :=
  join auxiliaryMomentSlice 336 48 295982449608412 40067609291332 auxiliaryMomentPrefix288 auxiliaryMomentChunk336
private theorem auxiliaryMomentChunk384 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (384+k))=39525264439300 := by decide +kernel
private theorem auxiliaryMomentPrefix384 : (∑ k∈Finset.range 432,auxiliaryMomentSlice k)=375575323339044 :=
  join auxiliaryMomentSlice 384 48 336050058899744 39525264439300 auxiliaryMomentPrefix336 auxiliaryMomentChunk384
private theorem auxiliaryMomentChunk432 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (432+k))=38986757848516 := by decide +kernel
private theorem auxiliaryMomentPrefix432 : (∑ k∈Finset.range 480,auxiliaryMomentSlice k)=414562081187560 :=
  join auxiliaryMomentSlice 432 48 375575323339044 38986757848516 auxiliaryMomentPrefix384 auxiliaryMomentChunk432
private theorem auxiliaryMomentChunk480 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (480+k))=38452084210564 := by decide +kernel
private theorem auxiliaryMomentPrefix480 : (∑ k∈Finset.range 528,auxiliaryMomentSlice k)=453014165398124 :=
  join auxiliaryMomentSlice 480 48 414562081187560 38452084210564 auxiliaryMomentPrefix432 auxiliaryMomentChunk480
private theorem auxiliaryMomentChunk528 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (528+k))=37921238217028 := by decide +kernel
private theorem auxiliaryMomentPrefix528 : (∑ k∈Finset.range 576,auxiliaryMomentSlice k)=490935403615152 :=
  join auxiliaryMomentSlice 528 48 453014165398124 37921238217028 auxiliaryMomentPrefix480 auxiliaryMomentChunk528
private theorem auxiliaryMomentChunk576 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (576+k))=37394214559492 := by decide +kernel
private theorem auxiliaryMomentPrefix576 : (∑ k∈Finset.range 624,auxiliaryMomentSlice k)=528329618174644 :=
  join auxiliaryMomentSlice 576 48 490935403615152 37394214559492 auxiliaryMomentPrefix528 auxiliaryMomentChunk576
private theorem auxiliaryMomentChunk624 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (624+k))=36871007929540 := by decide +kernel
private theorem auxiliaryMomentPrefix624 : (∑ k∈Finset.range 672,auxiliaryMomentSlice k)=565200626104184 :=
  join auxiliaryMomentSlice 624 48 528329618174644 36871007929540 auxiliaryMomentPrefix576 auxiliaryMomentChunk624
private theorem auxiliaryMomentChunk672 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (672+k))=36351613018756 := by decide +kernel
private theorem auxiliaryMomentPrefix672 : (∑ k∈Finset.range 720,auxiliaryMomentSlice k)=601552239122940 :=
  join auxiliaryMomentSlice 672 48 565200626104184 36351613018756 auxiliaryMomentPrefix624 auxiliaryMomentChunk672
private theorem auxiliaryMomentChunk720 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (720+k))=35836024518724 := by decide +kernel
private theorem auxiliaryMomentPrefix720 : (∑ k∈Finset.range 768,auxiliaryMomentSlice k)=637388263641664 :=
  join auxiliaryMomentSlice 720 48 601552239122940 35836024518724 auxiliaryMomentPrefix672 auxiliaryMomentChunk720
private theorem auxiliaryMomentChunk768 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (768+k))=35324237121028 := by decide +kernel
private theorem auxiliaryMomentPrefix768 : (∑ k∈Finset.range 816,auxiliaryMomentSlice k)=672712500762692 :=
  join auxiliaryMomentSlice 768 48 637388263641664 35324237121028 auxiliaryMomentPrefix720 auxiliaryMomentChunk768
private theorem auxiliaryMomentChunk816 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (816+k))=34816245517252 := by decide +kernel
private theorem auxiliaryMomentPrefix816 : (∑ k∈Finset.range 864,auxiliaryMomentSlice k)=707528746279944 :=
  join auxiliaryMomentSlice 816 48 672712500762692 34816245517252 auxiliaryMomentPrefix768 auxiliaryMomentChunk816
private theorem auxiliaryMomentChunk864 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (864+k))=34312044398980 := by decide +kernel
private theorem auxiliaryMomentPrefix864 : (∑ k∈Finset.range 912,auxiliaryMomentSlice k)=741840790678924 :=
  join auxiliaryMomentSlice 864 48 707528746279944 34312044398980 auxiliaryMomentPrefix816 auxiliaryMomentChunk864
private theorem auxiliaryMomentChunk912 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (912+k))=33811628457796 := by decide +kernel
private theorem auxiliaryMomentPrefix912 : (∑ k∈Finset.range 960,auxiliaryMomentSlice k)=775652419136720 :=
  join auxiliaryMomentSlice 912 48 741840790678924 33811628457796 auxiliaryMomentPrefix864 auxiliaryMomentChunk912
private theorem auxiliaryMomentChunk960 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (960+k))=33314992385284 := by decide +kernel
private theorem auxiliaryMomentPrefix960 : (∑ k∈Finset.range 1008,auxiliaryMomentSlice k)=808967411522004 :=
  join auxiliaryMomentSlice 960 48 775652419136720 33314992385284 auxiliaryMomentPrefix912 auxiliaryMomentChunk960
private theorem auxiliaryMomentChunk1008 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1008+k))=32822130873028 := by decide +kernel
private theorem auxiliaryMomentPrefix1008 : (∑ k∈Finset.range 1056,auxiliaryMomentSlice k)=841789542395032 :=
  join auxiliaryMomentSlice 1008 48 808967411522004 32822130873028 auxiliaryMomentPrefix960 auxiliaryMomentChunk1008
private theorem auxiliaryMomentChunk1056 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1056+k))=32333038612612 := by decide +kernel
private theorem auxiliaryMomentPrefix1056 : (∑ k∈Finset.range 1104,auxiliaryMomentSlice k)=874122581007644 :=
  join auxiliaryMomentSlice 1056 48 841789542395032 32333038612612 auxiliaryMomentPrefix1008 auxiliaryMomentChunk1056
private theorem auxiliaryMomentChunk1104 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1104+k))=31847710295620 := by decide +kernel
private theorem auxiliaryMomentPrefix1104 : (∑ k∈Finset.range 1152,auxiliaryMomentSlice k)=905970291303264 :=
  join auxiliaryMomentSlice 1104 48 874122581007644 31847710295620 auxiliaryMomentPrefix1056 auxiliaryMomentChunk1104
private theorem auxiliaryMomentChunk1152 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1152+k))=31366140613636 := by decide +kernel
private theorem auxiliaryMomentPrefix1152 : (∑ k∈Finset.range 1200,auxiliaryMomentSlice k)=937336431916900 :=
  join auxiliaryMomentSlice 1152 48 905970291303264 31366140613636 auxiliaryMomentPrefix1104 auxiliaryMomentChunk1152
private theorem auxiliaryMomentChunk1200 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1200+k))=30888324258244 := by decide +kernel
private theorem auxiliaryMomentPrefix1200 : (∑ k∈Finset.range 1248,auxiliaryMomentSlice k)=968224756175144 :=
  join auxiliaryMomentSlice 1200 48 937336431916900 30888324258244 auxiliaryMomentPrefix1152 auxiliaryMomentChunk1200
private theorem auxiliaryMomentChunk1248 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1248+k))=30414255921028 := by decide +kernel
private theorem auxiliaryMomentPrefix1248 : (∑ k∈Finset.range 1296,auxiliaryMomentSlice k)=998639012096172 :=
  join auxiliaryMomentSlice 1248 48 968224756175144 30414255921028 auxiliaryMomentPrefix1200 auxiliaryMomentChunk1248
private theorem auxiliaryMomentChunk1296 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1296+k))=29943930293572 := by decide +kernel
private theorem auxiliaryMomentPrefix1296 : (∑ k∈Finset.range 1344,auxiliaryMomentSlice k)=1028582942389744 :=
  join auxiliaryMomentSlice 1296 48 998639012096172 29943930293572 auxiliaryMomentPrefix1248 auxiliaryMomentChunk1296
private theorem auxiliaryMomentChunk1344 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1344+k))=29477342067460 := by decide +kernel
private theorem auxiliaryMomentPrefix1344 : (∑ k∈Finset.range 1392,auxiliaryMomentSlice k)=1058060284457204 :=
  join auxiliaryMomentSlice 1344 48 1028582942389744 29477342067460 auxiliaryMomentPrefix1296 auxiliaryMomentChunk1344
private theorem auxiliaryMomentChunk1392 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1392+k))=29014485934276 := by decide +kernel
private theorem auxiliaryMomentPrefix1392 : (∑ k∈Finset.range 1440,auxiliaryMomentSlice k)=1087074770391480 :=
  join auxiliaryMomentSlice 1392 48 1058060284457204 29014485934276 auxiliaryMomentPrefix1344 auxiliaryMomentChunk1392
private theorem auxiliaryMomentChunk1440 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1440+k))=28555356585604 := by decide +kernel
private theorem auxiliaryMomentPrefix1440 : (∑ k∈Finset.range 1488,auxiliaryMomentSlice k)=1115630126977084 :=
  join auxiliaryMomentSlice 1440 48 1087074770391480 28555356585604 auxiliaryMomentPrefix1392 auxiliaryMomentChunk1440
private theorem auxiliaryMomentChunk1488 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1488+k))=28099948713028 := by decide +kernel
private theorem auxiliaryMomentPrefix1488 : (∑ k∈Finset.range 1536,auxiliaryMomentSlice k)=1143730075690112 :=
  join auxiliaryMomentSlice 1488 48 1115630126977084 28099948713028 auxiliaryMomentPrefix1440 auxiliaryMomentChunk1488
private theorem auxiliaryMomentChunk1536 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1536+k))=27648257008132 := by decide +kernel
private theorem auxiliaryMomentPrefix1536 : (∑ k∈Finset.range 1584,auxiliaryMomentSlice k)=1171378332698244 :=
  join auxiliaryMomentSlice 1536 48 1143730075690112 27648257008132 auxiliaryMomentPrefix1488 auxiliaryMomentChunk1536
private theorem auxiliaryMomentChunk1584 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1584+k))=27200276162500 := by decide +kernel
private theorem auxiliaryMomentPrefix1584 : (∑ k∈Finset.range 1632,auxiliaryMomentSlice k)=1198578608860744 :=
  join auxiliaryMomentSlice 1584 48 1171378332698244 27200276162500 auxiliaryMomentPrefix1536 auxiliaryMomentChunk1584
private theorem auxiliaryMomentChunk1632 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1632+k))=26756000867716 := by decide +kernel
private theorem auxiliaryMomentPrefix1632 : (∑ k∈Finset.range 1680,auxiliaryMomentSlice k)=1225334609728460 :=
  join auxiliaryMomentSlice 1632 48 1198578608860744 26756000867716 auxiliaryMomentPrefix1584 auxiliaryMomentChunk1632
private theorem auxiliaryMomentChunk1680 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1680+k))=26315425815364 := by decide +kernel
private theorem auxiliaryMomentPrefix1680 : (∑ k∈Finset.range 1728,auxiliaryMomentSlice k)=1251650035543824 :=
  join auxiliaryMomentSlice 1680 48 1225334609728460 26315425815364 auxiliaryMomentPrefix1632 auxiliaryMomentChunk1680
private theorem auxiliaryMomentChunk1728 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1728+k))=25878545697028 := by decide +kernel
private theorem auxiliaryMomentPrefix1728 : (∑ k∈Finset.range 1776,auxiliaryMomentSlice k)=1277528581240852 :=
  join auxiliaryMomentSlice 1728 48 1251650035543824 25878545697028 auxiliaryMomentPrefix1680 auxiliaryMomentChunk1728
private theorem auxiliaryMomentChunk1776 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1776+k))=25445355204292 := by decide +kernel
private theorem auxiliaryMomentPrefix1776 : (∑ k∈Finset.range 1824,auxiliaryMomentSlice k)=1302973936445144 :=
  join auxiliaryMomentSlice 1776 48 1277528581240852 25445355204292 auxiliaryMomentPrefix1728 auxiliaryMomentChunk1776
private theorem auxiliaryMomentChunk1824 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1824+k))=25015849028740 := by decide +kernel
private theorem auxiliaryMomentPrefix1824 : (∑ k∈Finset.range 1872,auxiliaryMomentSlice k)=1327989785473884 :=
  join auxiliaryMomentSlice 1824 48 1302973936445144 25015849028740 auxiliaryMomentPrefix1776 auxiliaryMomentChunk1824
private theorem auxiliaryMomentChunk1872 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1872+k))=24590021861956 := by decide +kernel
private theorem auxiliaryMomentPrefix1872 : (∑ k∈Finset.range 1920,auxiliaryMomentSlice k)=1352579807335840 :=
  join auxiliaryMomentSlice 1872 48 1327989785473884 24590021861956 auxiliaryMomentPrefix1824 auxiliaryMomentChunk1872
private theorem auxiliaryMomentChunk1920 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1920+k))=24167868395524 := by decide +kernel
private theorem auxiliaryMomentPrefix1920 : (∑ k∈Finset.range 1968,auxiliaryMomentSlice k)=1376747675731364 :=
  join auxiliaryMomentSlice 1920 48 1352579807335840 24167868395524 auxiliaryMomentPrefix1872 auxiliaryMomentChunk1920
private theorem auxiliaryMomentChunk1968 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (1968+k))=23749383321028 := by decide +kernel
private theorem auxiliaryMomentPrefix1968 : (∑ k∈Finset.range 2016,auxiliaryMomentSlice k)=1400497059052392 :=
  join auxiliaryMomentSlice 1968 48 1376747675731364 23749383321028 auxiliaryMomentPrefix1920 auxiliaryMomentChunk1968
private theorem auxiliaryMomentChunk2016 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2016+k))=23334561330052 := by decide +kernel
private theorem auxiliaryMomentPrefix2016 : (∑ k∈Finset.range 2064,auxiliaryMomentSlice k)=1423831620382444 :=
  join auxiliaryMomentSlice 2016 48 1400497059052392 23334561330052 auxiliaryMomentPrefix1968 auxiliaryMomentChunk2016
private theorem auxiliaryMomentChunk2064 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2064+k))=22923397114180 := by decide +kernel
private theorem auxiliaryMomentPrefix2064 : (∑ k∈Finset.range 2112,auxiliaryMomentSlice k)=1446755017496624 :=
  join auxiliaryMomentSlice 2064 48 1423831620382444 22923397114180 auxiliaryMomentPrefix2016 auxiliaryMomentChunk2064
private theorem auxiliaryMomentChunk2112 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2112+k))=22515885364996 := by decide +kernel
private theorem auxiliaryMomentPrefix2112 : (∑ k∈Finset.range 2160,auxiliaryMomentSlice k)=1469270902861620 :=
  join auxiliaryMomentSlice 2112 48 1446755017496624 22515885364996 auxiliaryMomentPrefix2064 auxiliaryMomentChunk2112
private theorem auxiliaryMomentChunk2160 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2160+k))=22112020774084 := by decide +kernel
private theorem auxiliaryMomentPrefix2160 : (∑ k∈Finset.range 2208,auxiliaryMomentSlice k)=1491382923635704 :=
  join auxiliaryMomentSlice 2160 48 1469270902861620 22112020774084 auxiliaryMomentPrefix2112 auxiliaryMomentChunk2160
private theorem auxiliaryMomentChunk2208 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2208+k))=21711798033028 := by decide +kernel
private theorem auxiliaryMomentPrefix2208 : (∑ k∈Finset.range 2256,auxiliaryMomentSlice k)=1513094721668732 :=
  join auxiliaryMomentSlice 2208 48 1491382923635704 21711798033028 auxiliaryMomentPrefix2160 auxiliaryMomentChunk2208
private theorem auxiliaryMomentChunk2256 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2256+k))=21315211833412 := by decide +kernel
private theorem auxiliaryMomentPrefix2256 : (∑ k∈Finset.range 2304,auxiliaryMomentSlice k)=1534409933502144 :=
  join auxiliaryMomentSlice 2256 48 1513094721668732 21315211833412 auxiliaryMomentPrefix2208 auxiliaryMomentChunk2256
private theorem auxiliaryMomentChunk2304 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2304+k))=20922256866820 := by decide +kernel
private theorem auxiliaryMomentPrefix2304 : (∑ k∈Finset.range 2352,auxiliaryMomentSlice k)=1555332190368964 :=
  join auxiliaryMomentSlice 2304 48 1534409933502144 20922256866820 auxiliaryMomentPrefix2256 auxiliaryMomentChunk2304
private theorem auxiliaryMomentChunk2352 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2352+k))=20532927824836 := by decide +kernel
private theorem auxiliaryMomentPrefix2352 : (∑ k∈Finset.range 2400,auxiliaryMomentSlice k)=1575865118193800 :=
  join auxiliaryMomentSlice 2352 48 1555332190368964 20532927824836 auxiliaryMomentPrefix2304 auxiliaryMomentChunk2352
private theorem auxiliaryMomentChunk2400 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2400+k))=20147219399044 := by decide +kernel
private theorem auxiliaryMomentPrefix2400 : (∑ k∈Finset.range 2448,auxiliaryMomentSlice k)=1596012337592844 :=
  join auxiliaryMomentSlice 2400 48 1575865118193800 20147219399044 auxiliaryMomentPrefix2352 auxiliaryMomentChunk2400
private theorem auxiliaryMomentChunk2448 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2448+k))=19765126281028 := by decide +kernel
private theorem auxiliaryMomentPrefix2448 : (∑ k∈Finset.range 2496,auxiliaryMomentSlice k)=1615777463873872 :=
  join auxiliaryMomentSlice 2448 48 1596012337592844 19765126281028 auxiliaryMomentPrefix2400 auxiliaryMomentChunk2448
private theorem auxiliaryMomentChunk2496 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2496+k))=19386643162372 := by decide +kernel
private theorem auxiliaryMomentPrefix2496 : (∑ k∈Finset.range 2544,auxiliaryMomentSlice k)=1635164107036244 :=
  join auxiliaryMomentSlice 2496 48 1615777463873872 19386643162372 auxiliaryMomentPrefix2448 auxiliaryMomentChunk2496
private theorem auxiliaryMomentChunk2544 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2544+k))=19011764734660 := by decide +kernel
private theorem auxiliaryMomentPrefix2544 : (∑ k∈Finset.range 2592,auxiliaryMomentSlice k)=1654175871770904 :=
  join auxiliaryMomentSlice 2544 48 1635164107036244 19011764734660 auxiliaryMomentPrefix2496 auxiliaryMomentChunk2544
private theorem auxiliaryMomentChunk2592 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2592+k))=18640485689476 := by decide +kernel
private theorem auxiliaryMomentPrefix2592 : (∑ k∈Finset.range 2640,auxiliaryMomentSlice k)=1672816357460380 :=
  join auxiliaryMomentSlice 2592 48 1654175871770904 18640485689476 auxiliaryMomentPrefix2544 auxiliaryMomentChunk2592
private theorem auxiliaryMomentChunk2640 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2640+k))=18272800718404 := by decide +kernel
private theorem auxiliaryMomentPrefix2640 : (∑ k∈Finset.range 2688,auxiliaryMomentSlice k)=1691089158178784 :=
  join auxiliaryMomentSlice 2640 48 1672816357460380 18272800718404 auxiliaryMomentPrefix2592 auxiliaryMomentChunk2640
private theorem auxiliaryMomentChunk2688 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2688+k))=17908704513028 := by decide +kernel
private theorem auxiliaryMomentPrefix2688 : (∑ k∈Finset.range 2736,auxiliaryMomentSlice k)=1708997862691812 :=
  join auxiliaryMomentSlice 2688 48 1691089158178784 17908704513028 auxiliaryMomentPrefix2640 auxiliaryMomentChunk2688
private theorem auxiliaryMomentChunk2736 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2736+k))=17548191764932 := by decide +kernel
private theorem auxiliaryMomentPrefix2736 : (∑ k∈Finset.range 2784,auxiliaryMomentSlice k)=1726546054456744 :=
  join auxiliaryMomentSlice 2736 48 1708997862691812 17548191764932 auxiliaryMomentPrefix2688 auxiliaryMomentChunk2736
private theorem auxiliaryMomentChunk2784 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2784+k))=17191257165700 := by decide +kernel
private theorem auxiliaryMomentPrefix2784 : (∑ k∈Finset.range 2832,auxiliaryMomentSlice k)=1743737311622444 :=
  join auxiliaryMomentSlice 2784 48 1726546054456744 17191257165700 auxiliaryMomentPrefix2736 auxiliaryMomentChunk2784
private theorem auxiliaryMomentChunk2832 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2832+k))=16837895406916 := by decide +kernel
private theorem auxiliaryMomentPrefix2832 : (∑ k∈Finset.range 2880,auxiliaryMomentSlice k)=1760575207029360 :=
  join auxiliaryMomentSlice 2832 48 1743737311622444 16837895406916 auxiliaryMomentPrefix2784 auxiliaryMomentChunk2832
private theorem auxiliaryMomentChunk2880 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2880+k))=16488101180164 := by decide +kernel
private theorem auxiliaryMomentPrefix2880 : (∑ k∈Finset.range 2928,auxiliaryMomentSlice k)=1777063308209524 :=
  join auxiliaryMomentSlice 2880 48 1760575207029360 16488101180164 auxiliaryMomentPrefix2832 auxiliaryMomentChunk2880
private theorem auxiliaryMomentChunk2928 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2928+k))=16141869177028 := by decide +kernel
private theorem auxiliaryMomentPrefix2928 : (∑ k∈Finset.range 2976,auxiliaryMomentSlice k)=1793205177386552 :=
  join auxiliaryMomentSlice 2928 48 1777063308209524 16141869177028 auxiliaryMomentPrefix2880 auxiliaryMomentChunk2928
private theorem auxiliaryMomentChunk2976 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (2976+k))=15799194089092 := by decide +kernel
private theorem auxiliaryMomentPrefix2976 : (∑ k∈Finset.range 3024,auxiliaryMomentSlice k)=1809004371475644 :=
  join auxiliaryMomentSlice 2976 48 1793205177386552 15799194089092 auxiliaryMomentPrefix2928 auxiliaryMomentChunk2976
private theorem auxiliaryMomentChunk3024 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (3024+k))=15460070607940 := by decide +kernel
private theorem auxiliaryMomentPrefix3024 : (∑ k∈Finset.range 3072,auxiliaryMomentSlice k)=1824464442083584 :=
  join auxiliaryMomentSlice 3024 48 1809004371475644 15460070607940 auxiliaryMomentPrefix2976 auxiliaryMomentChunk3024
private theorem auxiliaryMomentChunk3072 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (3072+k))=15124493425156 := by decide +kernel
private theorem auxiliaryMomentPrefix3072 : (∑ k∈Finset.range 3120,auxiliaryMomentSlice k)=1839588935508740 :=
  join auxiliaryMomentSlice 3072 48 1824464442083584 15124493425156 auxiliaryMomentPrefix3024 auxiliaryMomentChunk3072
private theorem auxiliaryMomentChunk3120 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (3120+k))=14792457232324 := by decide +kernel
private theorem auxiliaryMomentPrefix3120 : (∑ k∈Finset.range 3168,auxiliaryMomentSlice k)=1854381392741064 :=
  join auxiliaryMomentSlice 3120 48 1839588935508740 14792457232324 auxiliaryMomentPrefix3072 auxiliaryMomentChunk3120
private theorem auxiliaryMomentChunk3168 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (3168+k))=14463956721028 := by decide +kernel
private theorem auxiliaryMomentPrefix3168 : (∑ k∈Finset.range 3216,auxiliaryMomentSlice k)=1868845349462092 :=
  join auxiliaryMomentSlice 3168 48 1854381392741064 14463956721028 auxiliaryMomentPrefix3120 auxiliaryMomentChunk3168
private theorem auxiliaryMomentChunk3216 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (3216+k))=14138986582852 := by decide +kernel
private theorem auxiliaryMomentPrefix3216 : (∑ k∈Finset.range 3264,auxiliaryMomentSlice k)=1882984336044944 :=
  join auxiliaryMomentSlice 3216 48 1868845349462092 14138986582852 auxiliaryMomentPrefix3168 auxiliaryMomentChunk3216
private theorem auxiliaryMomentChunk3264 : (∑ k∈Finset.range 48,auxiliaryMomentSlice (3264+k))=13675256063498 := by decide +kernel
private theorem auxiliaryMomentPrefix3264 : (∑ k∈Finset.range 3312,auxiliaryMomentSlice k)=1896659592108442 :=
  join auxiliaryMomentSlice 3264 48 1882984336044944 13675256063498 auxiliaryMomentPrefix3216 auxiliaryMomentChunk3264
private theorem auxiliaryMoment : localMoment 9498 3311=1896659592108442 := auxiliaryMomentPrefix3264
private theorem auxiliaryRank : rankKerD 9498 3311=252740412225 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel
private theorem literal (q H h : ℕ) (hq : q=1 ∨ q=2)
    (ht : H≤106*q) (hh : 5*q+h≤H) :
    2097152*(252919555086*((1500000000*q)+1)+11141028*((1500000000*q)+3312*H+1))+
      606334505582121349*((1500000000*q)-H+1)+q*6267465367092968010150+h*5631818757222479021+2097152*(q*1896659592108442) <
    606733562418394472*((1500000000*q)+1)+2097152*(252740412225*((1500000000*q)-H+1))+
      q*6262129332562504750011+h*5624515168683433750+2097152*(q*1898432467299040) := by
  have hT : H≤(1500000000*q) := by omega
  have zt : (H:ℤ)≤106*(q:ℤ) := by exact_mod_cast ht
  have zh : 5*(q:ℤ)+h≤H := by exact_mod_cast hh
  have zq : (1:ℤ)≤q := by omega
  apply Int.ofNat_lt.mp
  push_cast [Nat.cast_sub hT]
  linarith only [zt,zh,zq]

theorem endpoint1 (q H h : ℕ) (hq : q=1 ∨ q=2)
    (ht : H≤106*q) (hh : 5*q+h≤H) :
    EndpointFee 2097152 1048575 29536871295 5505551 3312 q (1500000000*q) H 9500 1116 24555 116577 h :=
  receipts 2097152 1048575 29536871295 5505551 3312 q (1500000000*q) H 9500 1116 24555 116577 h
    29531365744 3311 9498 24551 (by decide) (by decide) (by decide) (by decide)
    (sv:=606733562418394472) (cv:=606334505582121349) (sg:=6267465367092968010150) (cg:=6262129332562504750011) (sp:=5631818757222479021) (cp:=5624515168683433750) (rp:=252919555086) (ra:=252740412225) (pm:=1898432467299040) (am:=1896659592108442)
    sourceSize sourceGrade sourcePower cofactorSize cofactorGrade cofactorPower
    primaryMoment primaryRank auxiliaryMoment auxiliaryRank (literal q H h hq ht hh)
end ProximityPrize.SubmissionBinaryLower.B6407ZeroP0P64Numbers
