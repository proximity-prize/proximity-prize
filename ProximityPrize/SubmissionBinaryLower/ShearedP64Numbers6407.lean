import ProximityPrize.SubmissionBinaryLower.ZeroP0P64Numbers06407
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ShearedP64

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

private def p64SourceSizeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityShear 1048575 17849944535 1224 15588 213090 k r
private theorem p64SourceSize0 : (∑ k∈Finset.range 24,p64SourceSizeSlice (0+k))=1808066670917208 := by
  decide +kernel
private theorem p64SourceSizePrefix0 : (∑ k∈Finset.range 24,p64SourceSizeSlice k)=1808066670917208 :=
  by simpa only [Nat.zero_add] using p64SourceSize0
private theorem p64SourceSize1 : (∑ k∈Finset.range 24,p64SourceSizeSlice (24+k))=1803357486654360 := by
  decide +kernel
private theorem p64SourceSizePrefix1 : (∑ k∈Finset.range 48,p64SourceSizeSlice k)=3611424157571568 :=
  join p64SourceSizeSlice 24 24 1808066670917208 1803357486654360 p64SourceSizePrefix0 p64SourceSize1
private theorem p64SourceSize2 : (∑ k∈Finset.range 24,p64SourceSizeSlice (48+k))=1798646829513432 := by
  decide +kernel
private theorem p64SourceSizePrefix2 : (∑ k∈Finset.range 72,p64SourceSizeSlice k)=5410070987085000 :=
  join p64SourceSizeSlice 48 24 3611424157571568 1798646829513432 p64SourceSizePrefix1 p64SourceSize2
private theorem p64SourceSize3 : (∑ k∈Finset.range 24,p64SourceSizeSlice (72+k))=1793934699494424 := by
  decide +kernel
private theorem p64SourceSizePrefix3 : (∑ k∈Finset.range 96,p64SourceSizeSlice k)=7204005686579424 :=
  join p64SourceSizeSlice 72 24 5410070987085000 1793934699494424 p64SourceSizePrefix2 p64SourceSize3
private theorem p64SourceSize4 : (∑ k∈Finset.range 24,p64SourceSizeSlice (96+k))=1789221096597336 := by
  decide +kernel
private theorem p64SourceSizePrefix4 : (∑ k∈Finset.range 120,p64SourceSizeSlice k)=8993226783176760 :=
  join p64SourceSizeSlice 96 24 7204005686579424 1789221096597336 p64SourceSizePrefix3 p64SourceSize4
private theorem p64SourceSize5 : (∑ k∈Finset.range 24,p64SourceSizeSlice (120+k))=1784506020822168 := by
  decide +kernel
private theorem p64SourceSizePrefix5 : (∑ k∈Finset.range 144,p64SourceSizeSlice k)=10777732803998928 :=
  join p64SourceSizeSlice 120 24 8993226783176760 1784506020822168 p64SourceSizePrefix4 p64SourceSize5
private theorem p64SourceSize6 : (∑ k∈Finset.range 24,p64SourceSizeSlice (144+k))=1779789472168920 := by
  decide +kernel
private theorem p64SourceSizePrefix6 : (∑ k∈Finset.range 168,p64SourceSizeSlice k)=12557522276167848 :=
  join p64SourceSizeSlice 144 24 10777732803998928 1779789472168920 p64SourceSizePrefix5 p64SourceSize6
private theorem p64SourceSize7 : (∑ k∈Finset.range 24,p64SourceSizeSlice (168+k))=1775071450637592 := by
  decide +kernel
private theorem p64SourceSizePrefix7 : (∑ k∈Finset.range 192,p64SourceSizeSlice k)=14332593726805440 :=
  join p64SourceSizeSlice 168 24 12557522276167848 1775071450637592 p64SourceSizePrefix6 p64SourceSize7
private theorem p64SourceSize8 : (∑ k∈Finset.range 24,p64SourceSizeSlice (192+k))=1770351956228184 := by
  decide +kernel
private theorem p64SourceSizePrefix8 : (∑ k∈Finset.range 216,p64SourceSizeSlice k)=16102945683033624 :=
  join p64SourceSizeSlice 192 24 14332593726805440 1770351956228184 p64SourceSizePrefix7 p64SourceSize8
private theorem p64SourceSize9 : (∑ k∈Finset.range 24,p64SourceSizeSlice (216+k))=1765630988940696 := by
  decide +kernel
private theorem p64SourceSizePrefix9 : (∑ k∈Finset.range 240,p64SourceSizeSlice k)=17868576671974320 :=
  join p64SourceSizeSlice 216 24 16102945683033624 1765630988940696 p64SourceSizePrefix8 p64SourceSize9
private theorem p64SourceSize10 : (∑ k∈Finset.range 24,p64SourceSizeSlice (240+k))=1760908548775128 := by
  decide +kernel
private theorem p64SourceSizePrefix10 : (∑ k∈Finset.range 264,p64SourceSizeSlice k)=19629485220749448 :=
  join p64SourceSizeSlice 240 24 17868576671974320 1760908548775128 p64SourceSizePrefix9 p64SourceSize10
private theorem p64SourceSize11 : (∑ k∈Finset.range 24,p64SourceSizeSlice (264+k))=1756184635731480 := by
  decide +kernel
private theorem p64SourceSizePrefix11 : (∑ k∈Finset.range 288,p64SourceSizeSlice k)=21385669856480928 :=
  join p64SourceSizeSlice 264 24 19629485220749448 1756184635731480 p64SourceSizePrefix10 p64SourceSize11
private theorem p64SourceSize12 : (∑ k∈Finset.range 24,p64SourceSizeSlice (288+k))=1751459249809752 := by
  decide +kernel
private theorem p64SourceSizePrefix12 : (∑ k∈Finset.range 312,p64SourceSizeSlice k)=23137129106290680 :=
  join p64SourceSizeSlice 288 24 21385669856480928 1751459249809752 p64SourceSizePrefix11 p64SourceSize12
private theorem p64SourceSize13 : (∑ k∈Finset.range 24,p64SourceSizeSlice (312+k))=1746732391009944 := by
  decide +kernel
private theorem p64SourceSizePrefix13 : (∑ k∈Finset.range 336,p64SourceSizeSlice k)=24883861497300624 :=
  join p64SourceSizeSlice 312 24 23137129106290680 1746732391009944 p64SourceSizePrefix12 p64SourceSize13
private theorem p64SourceSize14 : (∑ k∈Finset.range 24,p64SourceSizeSlice (336+k))=1742004059332056 := by
  decide +kernel
private theorem p64SourceSizePrefix14 : (∑ k∈Finset.range 360,p64SourceSizeSlice k)=26625865556632680 :=
  join p64SourceSizeSlice 336 24 24883861497300624 1742004059332056 p64SourceSizePrefix13 p64SourceSize14
private theorem p64SourceSize15 : (∑ k∈Finset.range 24,p64SourceSizeSlice (360+k))=1737274254776088 := by
  decide +kernel
private theorem p64SourceSizePrefix15 : (∑ k∈Finset.range 384,p64SourceSizeSlice k)=28363139811408768 :=
  join p64SourceSizeSlice 360 24 26625865556632680 1737274254776088 p64SourceSizePrefix14 p64SourceSize15
private theorem p64SourceSize16 : (∑ k∈Finset.range 24,p64SourceSizeSlice (384+k))=1732542977342040 := by
  decide +kernel
private theorem p64SourceSizePrefix16 : (∑ k∈Finset.range 408,p64SourceSizeSlice k)=30095682788750808 :=
  join p64SourceSizeSlice 384 24 28363139811408768 1732542977342040 p64SourceSizePrefix15 p64SourceSize16
private theorem p64SourceSize17 : (∑ k∈Finset.range 24,p64SourceSizeSlice (408+k))=1727810227029912 := by
  decide +kernel
private theorem p64SourceSizePrefix17 : (∑ k∈Finset.range 432,p64SourceSizeSlice k)=31823493015780720 :=
  join p64SourceSizeSlice 408 24 30095682788750808 1727810227029912 p64SourceSizePrefix16 p64SourceSize17
private theorem p64SourceSize18 : (∑ k∈Finset.range 24,p64SourceSizeSlice (432+k))=1723076003839704 := by
  decide +kernel
private theorem p64SourceSizePrefix18 : (∑ k∈Finset.range 456,p64SourceSizeSlice k)=33546569019620424 :=
  join p64SourceSizeSlice 432 24 31823493015780720 1723076003839704 p64SourceSizePrefix17 p64SourceSize18
private theorem p64SourceSize19 : (∑ k∈Finset.range 24,p64SourceSizeSlice (456+k))=1718340307771416 := by
  decide +kernel
private theorem p64SourceSizePrefix19 : (∑ k∈Finset.range 480,p64SourceSizeSlice k)=35264909327391840 :=
  join p64SourceSizeSlice 456 24 33546569019620424 1718340307771416 p64SourceSizePrefix18 p64SourceSize19
private theorem p64SourceSize20 : (∑ k∈Finset.range 24,p64SourceSizeSlice (480+k))=1713603138825048 := by
  decide +kernel
private theorem p64SourceSizePrefix20 : (∑ k∈Finset.range 504,p64SourceSizeSlice k)=36978512466216888 :=
  join p64SourceSizeSlice 480 24 35264909327391840 1713603138825048 p64SourceSizePrefix19 p64SourceSize20
private theorem p64SourceSize21 : (∑ k∈Finset.range 24,p64SourceSizeSlice (504+k))=1708864497000600 := by
  decide +kernel
private theorem p64SourceSizePrefix21 : (∑ k∈Finset.range 528,p64SourceSizeSlice k)=38687376963217488 :=
  join p64SourceSizeSlice 504 24 36978512466216888 1708864497000600 p64SourceSizePrefix20 p64SourceSize21
private theorem p64SourceSize22 : (∑ k∈Finset.range 24,p64SourceSizeSlice (528+k))=1704124382298072 := by
  decide +kernel
private theorem p64SourceSizePrefix22 : (∑ k∈Finset.range 552,p64SourceSizeSlice k)=40391501345515560 :=
  join p64SourceSizeSlice 528 24 38687376963217488 1704124382298072 p64SourceSizePrefix21 p64SourceSize22
private theorem p64SourceSize23 : (∑ k∈Finset.range 24,p64SourceSizeSlice (552+k))=1699382794717464 := by
  decide +kernel
private theorem p64SourceSizePrefix23 : (∑ k∈Finset.range 576,p64SourceSizeSlice k)=42090884140233024 :=
  join p64SourceSizeSlice 552 24 40391501345515560 1699382794717464 p64SourceSizePrefix22 p64SourceSize23
private theorem p64SourceSize24 : (∑ k∈Finset.range 24,p64SourceSizeSlice (576+k))=1694639734258776 := by
  decide +kernel
private theorem p64SourceSizePrefix24 : (∑ k∈Finset.range 600,p64SourceSizeSlice k)=43785523874491800 :=
  join p64SourceSizeSlice 576 24 42090884140233024 1694639734258776 p64SourceSizePrefix23 p64SourceSize24
private theorem p64SourceSize25 : (∑ k∈Finset.range 24,p64SourceSizeSlice (600+k))=1689895200922008 := by
  decide +kernel
private theorem p64SourceSizePrefix25 : (∑ k∈Finset.range 624,p64SourceSizeSlice k)=45475419075413808 :=
  join p64SourceSizeSlice 600 24 43785523874491800 1689895200922008 p64SourceSizePrefix24 p64SourceSize25
private theorem p64SourceSize26 : (∑ k∈Finset.range 24,p64SourceSizeSlice (624+k))=1685149194707160 := by
  decide +kernel
private theorem p64SourceSizePrefix26 : (∑ k∈Finset.range 648,p64SourceSizeSlice k)=47160568270120968 :=
  join p64SourceSizeSlice 624 24 45475419075413808 1685149194707160 p64SourceSizePrefix25 p64SourceSize26
private theorem p64SourceSize27 : (∑ k∈Finset.range 24,p64SourceSizeSlice (648+k))=1680401715614232 := by
  decide +kernel
private theorem p64SourceSizePrefix27 : (∑ k∈Finset.range 672,p64SourceSizeSlice k)=48840969985735200 :=
  join p64SourceSizeSlice 648 24 47160568270120968 1680401715614232 p64SourceSizePrefix26 p64SourceSize27
private theorem p64SourceSize28 : (∑ k∈Finset.range 24,p64SourceSizeSlice (672+k))=1675652763643224 := by
  decide +kernel
private theorem p64SourceSizePrefix28 : (∑ k∈Finset.range 696,p64SourceSizeSlice k)=50516622749378424 :=
  join p64SourceSizeSlice 672 24 48840969985735200 1675652763643224 p64SourceSizePrefix27 p64SourceSize28
private theorem p64SourceSize29 : (∑ k∈Finset.range 24,p64SourceSizeSlice (696+k))=1670902338794136 := by
  decide +kernel
private theorem p64SourceSizePrefix29 : (∑ k∈Finset.range 720,p64SourceSizeSlice k)=52187525088172560 :=
  join p64SourceSizeSlice 696 24 50516622749378424 1670902338794136 p64SourceSizePrefix28 p64SourceSize29
private theorem p64SourceSize30 : (∑ k∈Finset.range 24,p64SourceSizeSlice (720+k))=1666150441066968 := by
  decide +kernel
private theorem p64SourceSizePrefix30 : (∑ k∈Finset.range 744,p64SourceSizeSlice k)=53853675529239528 :=
  join p64SourceSizeSlice 720 24 52187525088172560 1666150441066968 p64SourceSizePrefix29 p64SourceSize30
private theorem p64SourceSize31 : (∑ k∈Finset.range 24,p64SourceSizeSlice (744+k))=1661397070461720 := by
  decide +kernel
private theorem p64SourceSizePrefix31 : (∑ k∈Finset.range 768,p64SourceSizeSlice k)=55515072599701248 :=
  join p64SourceSizeSlice 744 24 53853675529239528 1661397070461720 p64SourceSizePrefix30 p64SourceSize31
private theorem p64SourceSize32 : (∑ k∈Finset.range 24,p64SourceSizeSlice (768+k))=1656642226978392 := by
  decide +kernel
private theorem p64SourceSizePrefix32 : (∑ k∈Finset.range 792,p64SourceSizeSlice k)=57171714826679640 :=
  join p64SourceSizeSlice 768 24 55515072599701248 1656642226978392 p64SourceSizePrefix31 p64SourceSize32
private theorem p64SourceSize33 : (∑ k∈Finset.range 24,p64SourceSizeSlice (792+k))=1651885910616984 := by
  decide +kernel
private theorem p64SourceSizePrefix33 : (∑ k∈Finset.range 816,p64SourceSizeSlice k)=58823600737296624 :=
  join p64SourceSizeSlice 792 24 57171714826679640 1651885910616984 p64SourceSizePrefix32 p64SourceSize33
private theorem p64SourceSize34 : (∑ k∈Finset.range 24,p64SourceSizeSlice (816+k))=1647128121377496 := by
  decide +kernel
private theorem p64SourceSizePrefix34 : (∑ k∈Finset.range 840,p64SourceSizeSlice k)=60470728858674120 :=
  join p64SourceSizeSlice 816 24 58823600737296624 1647128121377496 p64SourceSizePrefix33 p64SourceSize34
private theorem p64SourceSize35 : (∑ k∈Finset.range 24,p64SourceSizeSlice (840+k))=1642368859259928 := by
  decide +kernel
private theorem p64SourceSizePrefix35 : (∑ k∈Finset.range 864,p64SourceSizeSlice k)=62113097717934048 :=
  join p64SourceSizeSlice 840 24 60470728858674120 1642368859259928 p64SourceSizePrefix34 p64SourceSize35
private theorem p64SourceSize36 : (∑ k∈Finset.range 24,p64SourceSizeSlice (864+k))=1637608124264280 := by
  decide +kernel
private theorem p64SourceSizePrefix36 : (∑ k∈Finset.range 888,p64SourceSizeSlice k)=63750705842198328 :=
  join p64SourceSizeSlice 864 24 62113097717934048 1637608124264280 p64SourceSizePrefix35 p64SourceSize36
private theorem p64SourceSize37 : (∑ k∈Finset.range 24,p64SourceSizeSlice (888+k))=1632845916390552 := by
  decide +kernel
private theorem p64SourceSizePrefix37 : (∑ k∈Finset.range 912,p64SourceSizeSlice k)=65383551758588880 :=
  join p64SourceSizeSlice 888 24 63750705842198328 1632845916390552 p64SourceSizePrefix36 p64SourceSize37
private theorem p64SourceSize38 : (∑ k∈Finset.range 24,p64SourceSizeSlice (912+k))=1628082235638744 := by
  decide +kernel
private theorem p64SourceSizePrefix38 : (∑ k∈Finset.range 936,p64SourceSizeSlice k)=67011633994227624 :=
  join p64SourceSizeSlice 912 24 65383551758588880 1628082235638744 p64SourceSizePrefix37 p64SourceSize38
private theorem p64SourceSize39 : (∑ k∈Finset.range 24,p64SourceSizeSlice (936+k))=1623317082008856 := by
  decide +kernel
private theorem p64SourceSizePrefix39 : (∑ k∈Finset.range 960,p64SourceSizeSlice k)=68634951076236480 :=
  join p64SourceSizeSlice 936 24 67011633994227624 1623317082008856 p64SourceSizePrefix38 p64SourceSize39
private theorem p64SourceSize40 : (∑ k∈Finset.range 24,p64SourceSizeSlice (960+k))=1618550455500888 := by
  decide +kernel
private theorem p64SourceSizePrefix40 : (∑ k∈Finset.range 984,p64SourceSizeSlice k)=70253501531737368 :=
  join p64SourceSizeSlice 960 24 68634951076236480 1618550455500888 p64SourceSizePrefix39 p64SourceSize40
private theorem p64SourceSize41 : (∑ k∈Finset.range 24,p64SourceSizeSlice (984+k))=1613782356114840 := by
  decide +kernel
private theorem p64SourceSizePrefix41 : (∑ k∈Finset.range 1008,p64SourceSizeSlice k)=71867283887852208 :=
  join p64SourceSizeSlice 984 24 70253501531737368 1613782356114840 p64SourceSizePrefix40 p64SourceSize41
private theorem p64SourceSize42 : (∑ k∈Finset.range 24,p64SourceSizeSlice (1008+k))=1609012783850712 := by
  decide +kernel
private theorem p64SourceSizePrefix42 : (∑ k∈Finset.range 1032,p64SourceSizeSlice k)=73476296671702920 :=
  join p64SourceSizeSlice 1008 24 71867283887852208 1609012783850712 p64SourceSizePrefix41 p64SourceSize42
private theorem p64SourceSize43 : (∑ k∈Finset.range 24,p64SourceSizeSlice (1032+k))=1604241738708504 := by
  decide +kernel
private theorem p64SourceSizePrefix43 : (∑ k∈Finset.range 1056,p64SourceSizeSlice k)=75080538410411424 :=
  join p64SourceSizeSlice 1032 24 73476296671702920 1604241738708504 p64SourceSizePrefix42 p64SourceSize43
private theorem p64SourceSize44 : (∑ k∈Finset.range 24,p64SourceSizeSlice (1056+k))=1599469220688216 := by
  decide +kernel
private theorem p64SourceSizePrefix44 : (∑ k∈Finset.range 1080,p64SourceSizeSlice k)=76680007631099640 :=
  join p64SourceSizeSlice 1056 24 75080538410411424 1599469220688216 p64SourceSizePrefix43 p64SourceSize44
private theorem p64SourceSize45 : (∑ k∈Finset.range 24,p64SourceSizeSlice (1080+k))=1594695229789848 := by
  decide +kernel
private theorem p64SourceSizePrefix45 : (∑ k∈Finset.range 1104,p64SourceSizeSlice k)=78274702860889488 :=
  join p64SourceSizeSlice 1080 24 76680007631099640 1594695229789848 p64SourceSizePrefix44 p64SourceSize45
private theorem p64SourceSize46 : (∑ k∈Finset.range 24,p64SourceSizeSlice (1104+k))=1589919766013400 := by
  decide +kernel
private theorem p64SourceSizePrefix46 : (∑ k∈Finset.range 1128,p64SourceSizeSlice k)=79864622626902888 :=
  join p64SourceSizeSlice 1104 24 78274702860889488 1589919766013400 p64SourceSizePrefix45 p64SourceSize46
private theorem p64SourceSize47 : (∑ k∈Finset.range 24,p64SourceSizeSlice (1128+k))=1585142829358872 := by
  decide +kernel
private theorem p64SourceSizePrefix47 : (∑ k∈Finset.range 1152,p64SourceSizeSlice k)=81449765456261760 :=
  join p64SourceSizeSlice 1128 24 79864622626902888 1585142829358872 p64SourceSizePrefix46 p64SourceSize47
private theorem p64SourceSize48 : (∑ k∈Finset.range 24,p64SourceSizeSlice (1152+k))=1580364419826264 := by
  decide +kernel
private theorem p64SourceSizePrefix48 : (∑ k∈Finset.range 1176,p64SourceSizeSlice k)=83030129876088024 :=
  join p64SourceSizeSlice 1152 24 81449765456261760 1580364419826264 p64SourceSizePrefix47 p64SourceSize48
private theorem p64SourceSize49 : (∑ k∈Finset.range 24,p64SourceSizeSlice (1176+k))=1575584578450158 := by
  decide +kernel
private theorem p64SourceSizePrefix49 : (∑ k∈Finset.range 1200,p64SourceSizeSlice k)=84605714454538182 :=
  join p64SourceSizeSlice 1176 24 83030129876088024 1575584578450158 p64SourceSizePrefix48 p64SourceSize49
private theorem p64SourceSize50 : (∑ k∈Finset.range 24,p64SourceSizeSlice (1200+k))=1570806371129914 := by
  decide +kernel
private theorem p64SourceSizePrefix50 : (∑ k∈Finset.range 1224,p64SourceSizeSlice k)=86176520825668096 :=
  join p64SourceSizeSlice 1200 24 84605714454538182 1570806371129914 p64SourceSizePrefix49 p64SourceSize50
private theorem p64SourceSize51 : (∑ k∈Finset.range 1,p64SourceSizeSlice (1224+k))=32675405016555 := by
  decide +kernel
private theorem p64SourceSizePrefix51 : (∑ k∈Finset.range 1225,p64SourceSizeSlice k)=86209196230684651 :=
  join p64SourceSizeSlice 1224 1 86176520825668096 32675405016555 p64SourceSizePrefix50 p64SourceSize51
private theorem p64SourceSizeFast : fastShearCount 1048575 17849944535 1224 15588 213090=86209196230684651 := p64SourceSizePrefix51
private theorem p64SourceSize : shearCount 1048575 17849944535 1224 15588 213090=86209196230684651 :=
  (fastShearCount_eq 1048575 17849944535 1224 15588 213090 (by decide)).trans p64SourceSizeFast

private def p64SourceGradeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 17849944535 1224 15588 213090 k r 1 0
private theorem p64SourceGrade0 : (∑ k∈Finset.range 24,p64SourceGradeSlice (0+k))=10140441243365590844 := by
  decide +kernel
private theorem p64SourceGradePrefix0 : (∑ k∈Finset.range 24,p64SourceGradeSlice k)=10140441243365590844 :=
  by simpa only [Nat.zero_add] using p64SourceGrade0
private theorem p64SourceGrade1 : (∑ k∈Finset.range 24,p64SourceGradeSlice (24+k))=10146952822607977820 := by
  decide +kernel
private theorem p64SourceGradePrefix1 : (∑ k∈Finset.range 48,p64SourceGradeSlice k)=20287394065973568664 :=
  join p64SourceGradeSlice 24 24 10140441243365590844 10146952822607977820 p64SourceGradePrefix0 p64SourceGrade1
private theorem p64SourceGrade2 : (∑ k∈Finset.range 24,p64SourceGradeSlice (48+k))=10153215366433163132 := by
  decide +kernel
private theorem p64SourceGradePrefix2 : (∑ k∈Finset.range 72,p64SourceGradeSlice k)=30440609432406731796 :=
  join p64SourceGradeSlice 48 24 20287394065973568664 10153215366433163132 p64SourceGradePrefix1 p64SourceGrade2
private theorem p64SourceGrade3 : (∑ k∈Finset.range 24,p64SourceGradeSlice (72+k))=10159228804142998940 := by
  decide +kernel
private theorem p64SourceGradePrefix3 : (∑ k∈Finset.range 96,p64SourceGradeSlice k)=40599838236549730736 :=
  join p64SourceGradeSlice 72 24 30440609432406731796 10159228804142998940 p64SourceGradePrefix2 p64SourceGrade3
private theorem p64SourceGrade4 : (∑ k∈Finset.range 24,p64SourceGradeSlice (96+k))=10164993065039337404 := by
  decide +kernel
private theorem p64SourceGradePrefix4 : (∑ k∈Finset.range 120,p64SourceGradeSlice k)=50764831301589068140 :=
  join p64SourceGradeSlice 96 24 40599838236549730736 10164993065039337404 p64SourceGradePrefix3 p64SourceGrade4
private theorem p64SourceGrade5 : (∑ k∈Finset.range 24,p64SourceGradeSlice (120+k))=10170508078424030684 := by
  decide +kernel
private theorem p64SourceGradePrefix5 : (∑ k∈Finset.range 144,p64SourceGradeSlice k)=60935339380013098824 :=
  join p64SourceGradeSlice 120 24 50764831301589068140 10170508078424030684 p64SourceGradePrefix4 p64SourceGrade5
private theorem p64SourceGrade6 : (∑ k∈Finset.range 24,p64SourceGradeSlice (144+k))=10175773773598930940 := by
  decide +kernel
private theorem p64SourceGradePrefix6 : (∑ k∈Finset.range 168,p64SourceGradeSlice k)=71111113153612029764 :=
  join p64SourceGradeSlice 144 24 60935339380013098824 10175773773598930940 p64SourceGradePrefix5 p64SourceGrade6
private theorem p64SourceGrade7 : (∑ k∈Finset.range 24,p64SourceGradeSlice (168+k))=10180790079865890332 := by
  decide +kernel
private theorem p64SourceGradePrefix7 : (∑ k∈Finset.range 192,p64SourceGradeSlice k)=81291903233477920096 :=
  join p64SourceGradeSlice 168 24 71111113153612029764 10180790079865890332 p64SourceGradePrefix6 p64SourceGrade7
private theorem p64SourceGrade8 : (∑ k∈Finset.range 24,p64SourceGradeSlice (192+k))=10185556926526761020 := by
  decide +kernel
private theorem p64SourceGradePrefix8 : (∑ k∈Finset.range 216,p64SourceGradeSlice k)=91477460160004681116 :=
  join p64SourceGradeSlice 192 24 81291903233477920096 10185556926526761020 p64SourceGradePrefix7 p64SourceGrade8
private theorem p64SourceGrade9 : (∑ k∈Finset.range 24,p64SourceGradeSlice (216+k))=10190074242883395164 := by
  decide +kernel
private theorem p64SourceGradePrefix9 : (∑ k∈Finset.range 240,p64SourceGradeSlice k)=101667534402888076280 :=
  join p64SourceGradeSlice 216 24 91477460160004681116 10190074242883395164 p64SourceGradePrefix8 p64SourceGrade9
private theorem p64SourceGrade10 : (∑ k∈Finset.range 24,p64SourceGradeSlice (240+k))=10194341958237644924 := by
  decide +kernel
private theorem p64SourceGradePrefix10 : (∑ k∈Finset.range 264,p64SourceGradeSlice k)=111861876361125721204 :=
  join p64SourceGradeSlice 240 24 101667534402888076280 10194341958237644924 p64SourceGradePrefix9 p64SourceGrade10
private theorem p64SourceGrade11 : (∑ k∈Finset.range 24,p64SourceGradeSlice (264+k))=10198360001891362460 := by
  decide +kernel
private theorem p64SourceGradePrefix11 : (∑ k∈Finset.range 288,p64SourceGradeSlice k)=122060236363017083664 :=
  join p64SourceGradeSlice 264 24 111861876361125721204 10198360001891362460 p64SourceGradePrefix10 p64SourceGrade11
private theorem p64SourceGrade12 : (∑ k∈Finset.range 24,p64SourceGradeSlice (288+k))=10202128303146399932 := by
  decide +kernel
private theorem p64SourceGradePrefix12 : (∑ k∈Finset.range 312,p64SourceGradeSlice k)=132262364666163483596 :=
  join p64SourceGradeSlice 288 24 122060236363017083664 10202128303146399932 p64SourceGradePrefix11 p64SourceGrade12
private theorem p64SourceGrade13 : (∑ k∈Finset.range 24,p64SourceGradeSlice (312+k))=10205646791304609500 := by
  decide +kernel
private theorem p64SourceGradePrefix13 : (∑ k∈Finset.range 336,p64SourceGradeSlice k)=142468011457468093096 :=
  join p64SourceGradeSlice 312 24 132262364666163483596 10205646791304609500 p64SourceGradePrefix12 p64SourceGrade13
private theorem p64SourceGrade14 : (∑ k∈Finset.range 24,p64SourceGradeSlice (336+k))=10208915395667843324 := by
  decide +kernel
private theorem p64SourceGradePrefix14 : (∑ k∈Finset.range 360,p64SourceGradeSlice k)=152676926853135936420 :=
  join p64SourceGradeSlice 336 24 142468011457468093096 10208915395667843324 p64SourceGradePrefix13 p64SourceGrade14
private theorem p64SourceGrade15 : (∑ k∈Finset.range 24,p64SourceGradeSlice (360+k))=10211934045537953564 := by
  decide +kernel
private theorem p64SourceGradePrefix15 : (∑ k∈Finset.range 384,p64SourceGradeSlice k)=162888860898673889984 :=
  join p64SourceGradeSlice 360 24 152676926853135936420 10211934045537953564 p64SourceGradePrefix14 p64SourceGrade15
private theorem p64SourceGrade16 : (∑ k∈Finset.range 24,p64SourceGradeSlice (384+k))=10214702670216792380 := by
  decide +kernel
private theorem p64SourceGradePrefix16 : (∑ k∈Finset.range 408,p64SourceGradeSlice k)=173103563568890682364 :=
  join p64SourceGradeSlice 384 24 162888860898673889984 10214702670216792380 p64SourceGradePrefix15 p64SourceGrade16
private theorem p64SourceGrade17 : (∑ k∈Finset.range 24,p64SourceGradeSlice (408+k))=10217221199006211932 := by
  decide +kernel
private theorem p64SourceGradePrefix17 : (∑ k∈Finset.range 432,p64SourceGradeSlice k)=183320784767896894296 :=
  join p64SourceGradeSlice 408 24 173103563568890682364 10217221199006211932 p64SourceGradePrefix16 p64SourceGrade17
private theorem p64SourceGrade18 : (∑ k∈Finset.range 24,p64SourceGradeSlice (432+k))=10219489561208064380 := by
  decide +kernel
private theorem p64SourceGradePrefix18 : (∑ k∈Finset.range 456,p64SourceGradeSlice k)=193540274329104958676 :=
  join p64SourceGradeSlice 432 24 183320784767896894296 10219489561208064380 p64SourceGradePrefix17 p64SourceGrade18
private theorem p64SourceGrade19 : (∑ k∈Finset.range 24,p64SourceGradeSlice (456+k))=10221507686124201884 := by
  decide +kernel
private theorem p64SourceGradePrefix19 : (∑ k∈Finset.range 480,p64SourceGradeSlice k)=203761782015229160560 :=
  join p64SourceGradeSlice 456 24 193540274329104958676 10221507686124201884 p64SourceGradePrefix18 p64SourceGrade19
private theorem p64SourceGrade20 : (∑ k∈Finset.range 24,p64SourceGradeSlice (480+k))=10223275503056476604 := by
  decide +kernel
private theorem p64SourceGradePrefix20 : (∑ k∈Finset.range 504,p64SourceGradeSlice k)=213985057518285637164 :=
  join p64SourceGradeSlice 480 24 203761782015229160560 10223275503056476604 p64SourceGradePrefix19 p64SourceGrade20
private theorem p64SourceGrade21 : (∑ k∈Finset.range 24,p64SourceGradeSlice (504+k))=10224792941306740700 := by
  decide +kernel
private theorem p64SourceGradePrefix21 : (∑ k∈Finset.range 528,p64SourceGradeSlice k)=224209850459592377864 :=
  join p64SourceGradeSlice 504 24 213985057518285637164 10224792941306740700 p64SourceGradePrefix20 p64SourceGrade21
private theorem p64SourceGrade22 : (∑ k∈Finset.range 24,p64SourceGradeSlice (528+k))=10226059930176846332 := by
  decide +kernel
private theorem p64SourceGradePrefix22 : (∑ k∈Finset.range 552,p64SourceGradeSlice k)=234435910389769224196 :=
  join p64SourceGradeSlice 528 24 224209850459592377864 10226059930176846332 p64SourceGradePrefix21 p64SourceGrade22
private theorem p64SourceGrade23 : (∑ k∈Finset.range 24,p64SourceGradeSlice (552+k))=10227076398968645660 := by
  decide +kernel
private theorem p64SourceGradePrefix23 : (∑ k∈Finset.range 576,p64SourceGradeSlice k)=244662986788737869856 :=
  join p64SourceGradeSlice 552 24 234435910389769224196 10227076398968645660 p64SourceGradePrefix22 p64SourceGrade23
private theorem p64SourceGrade24 : (∑ k∈Finset.range 24,p64SourceGradeSlice (576+k))=10227842276983990844 := by
  decide +kernel
private theorem p64SourceGradePrefix24 : (∑ k∈Finset.range 600,p64SourceGradeSlice k)=254890829065721860700 :=
  join p64SourceGradeSlice 576 24 244662986788737869856 10227842276983990844 p64SourceGradePrefix23 p64SourceGrade24
private theorem p64SourceGrade25 : (∑ k∈Finset.range 24,p64SourceGradeSlice (600+k))=10228357493524734044 := by
  decide +kernel
private theorem p64SourceGradePrefix25 : (∑ k∈Finset.range 624,p64SourceGradeSlice k)=265119186559246594744 :=
  join p64SourceGradeSlice 600 24 254890829065721860700 10228357493524734044 p64SourceGradePrefix24 p64SourceGrade25
private theorem p64SourceGrade26 : (∑ k∈Finset.range 24,p64SourceGradeSlice (624+k))=10228621977892727420 := by
  decide +kernel
private theorem p64SourceGradePrefix26 : (∑ k∈Finset.range 648,p64SourceGradeSlice k)=275347808537139322164 :=
  join p64SourceGradeSlice 624 24 265119186559246594744 10228621977892727420 p64SourceGradePrefix25 p64SourceGrade26
private theorem p64SourceGrade27 : (∑ k∈Finset.range 24,p64SourceGradeSlice (648+k))=10228635659389823132 := by
  decide +kernel
private theorem p64SourceGradePrefix27 : (∑ k∈Finset.range 672,p64SourceGradeSlice k)=285576444196529145296 :=
  join p64SourceGradeSlice 648 24 275347808537139322164 10228635659389823132 p64SourceGradePrefix26 p64SourceGrade27
private theorem p64SourceGrade28 : (∑ k∈Finset.range 24,p64SourceGradeSlice (672+k))=10228398467317873340 := by
  decide +kernel
private theorem p64SourceGradePrefix28 : (∑ k∈Finset.range 696,p64SourceGradeSlice k)=295804842663847018636 :=
  join p64SourceGradeSlice 672 24 285576444196529145296 10228398467317873340 p64SourceGradePrefix27 p64SourceGrade28
private theorem p64SourceGrade29 : (∑ k∈Finset.range 24,p64SourceGradeSlice (696+k))=10227910330978730204 := by
  decide +kernel
private theorem p64SourceGradePrefix29 : (∑ k∈Finset.range 720,p64SourceGradeSlice k)=306032752994825748840 :=
  join p64SourceGradeSlice 696 24 295804842663847018636 10227910330978730204 p64SourceGradePrefix28 p64SourceGrade29
private theorem p64SourceGrade30 : (∑ k∈Finset.range 24,p64SourceGradeSlice (720+k))=10227171179674245884 := by
  decide +kernel
private theorem p64SourceGradePrefix30 : (∑ k∈Finset.range 744,p64SourceGradeSlice k)=316259924174499994724 :=
  join p64SourceGradeSlice 720 24 306032752994825748840 10227171179674245884 p64SourceGradePrefix29 p64SourceGrade30
private theorem p64SourceGrade31 : (∑ k∈Finset.range 24,p64SourceGradeSlice (744+k))=10226180942706272540 := by
  decide +kernel
private theorem p64SourceGradePrefix31 : (∑ k∈Finset.range 768,p64SourceGradeSlice k)=326486105117206267264 :=
  join p64SourceGradeSlice 744 24 316259924174499994724 10226180942706272540 p64SourceGradePrefix30 p64SourceGrade31
private theorem p64SourceGrade32 : (∑ k∈Finset.range 24,p64SourceGradeSlice (768+k))=10224939549376662332 := by
  decide +kernel
private theorem p64SourceGradePrefix32 : (∑ k∈Finset.range 792,p64SourceGradeSlice k)=336711044666582929596 :=
  join p64SourceGradeSlice 768 24 326486105117206267264 10224939549376662332 p64SourceGradePrefix31 p64SourceGrade32
private theorem p64SourceGrade33 : (∑ k∈Finset.range 24,p64SourceGradeSlice (792+k))=10223446928987267420 := by
  decide +kernel
private theorem p64SourceGradePrefix33 : (∑ k∈Finset.range 816,p64SourceGradeSlice k)=346934491595570197016 :=
  join p64SourceGradeSlice 792 24 336711044666582929596 10223446928987267420 p64SourceGradePrefix32 p64SourceGrade33
private theorem p64SourceGrade34 : (∑ k∈Finset.range 24,p64SourceGradeSlice (816+k))=10221703010839939964 := by
  decide +kernel
private theorem p64SourceGradePrefix34 : (∑ k∈Finset.range 840,p64SourceGradeSlice k)=357156194606410136980 :=
  join p64SourceGradeSlice 816 24 346934491595570197016 10221703010839939964 p64SourceGradePrefix33 p64SourceGrade34
private theorem p64SourceGrade35 : (∑ k∈Finset.range 24,p64SourceGradeSlice (840+k))=10219707724236532124 := by
  decide +kernel
private theorem p64SourceGradePrefix35 : (∑ k∈Finset.range 864,p64SourceGradeSlice k)=367375902330646669104 :=
  join p64SourceGradeSlice 840 24 357156194606410136980 10219707724236532124 p64SourceGradePrefix34 p64SourceGrade35
private theorem p64SourceGrade36 : (∑ k∈Finset.range 24,p64SourceGradeSlice (864+k))=10217460998478896060 := by
  decide +kernel
private theorem p64SourceGradePrefix36 : (∑ k∈Finset.range 888,p64SourceGradeSlice k)=377593363329125565164 :=
  join p64SourceGradeSlice 864 24 367375902330646669104 10217460998478896060 p64SourceGradePrefix35 p64SourceGrade36
private theorem p64SourceGrade37 : (∑ k∈Finset.range 24,p64SourceGradeSlice (888+k))=10214962762868883932 := by
  decide +kernel
private theorem p64SourceGradePrefix37 : (∑ k∈Finset.range 912,p64SourceGradeSlice k)=387808326091994449096 :=
  join p64SourceGradeSlice 888 24 377593363329125565164 10214962762868883932 p64SourceGradePrefix36 p64SourceGrade37
private theorem p64SourceGrade38 : (∑ k∈Finset.range 24,p64SourceGradeSlice (912+k))=10212212946708347900 := by
  decide +kernel
private theorem p64SourceGradePrefix38 : (∑ k∈Finset.range 936,p64SourceGradeSlice k)=398020539038702796996 :=
  join p64SourceGradeSlice 912 24 387808326091994449096 10212212946708347900 p64SourceGradePrefix37 p64SourceGrade38
private theorem p64SourceGrade39 : (∑ k∈Finset.range 24,p64SourceGradeSlice (936+k))=10209211479299140124 := by
  decide +kernel
private theorem p64SourceGradePrefix39 : (∑ k∈Finset.range 960,p64SourceGradeSlice k)=408229750518001937120 :=
  join p64SourceGradeSlice 936 24 398020539038702796996 10209211479299140124 p64SourceGradePrefix38 p64SourceGrade39
private theorem p64SourceGrade40 : (∑ k∈Finset.range 24,p64SourceGradeSlice (960+k))=10205958289943112764 := by
  decide +kernel
private theorem p64SourceGradePrefix40 : (∑ k∈Finset.range 984,p64SourceGradeSlice k)=418435708807945049884 :=
  join p64SourceGradeSlice 960 24 408229750518001937120 10205958289943112764 p64SourceGradePrefix39 p64SourceGrade40
private theorem p64SourceGrade41 : (∑ k∈Finset.range 24,p64SourceGradeSlice (984+k))=10202453307942117980 := by
  decide +kernel
private theorem p64SourceGradePrefix41 : (∑ k∈Finset.range 1008,p64SourceGradeSlice k)=428638162115887167864 :=
  join p64SourceGradeSlice 984 24 418435708807945049884 10202453307942117980 p64SourceGradePrefix40 p64SourceGrade41
private theorem p64SourceGrade42 : (∑ k∈Finset.range 24,p64SourceGradeSlice (1008+k))=10198696462598007932 := by
  decide +kernel
private theorem p64SourceGradePrefix42 : (∑ k∈Finset.range 1032,p64SourceGradeSlice k)=438836858578485175796 :=
  join p64SourceGradeSlice 1008 24 428638162115887167864 10198696462598007932 p64SourceGradePrefix41 p64SourceGrade42
private theorem p64SourceGrade43 : (∑ k∈Finset.range 24,p64SourceGradeSlice (1032+k))=10194687683212634780 := by
  decide +kernel
private theorem p64SourceGradePrefix43 : (∑ k∈Finset.range 1056,p64SourceGradeSlice k)=449031546261697810576 :=
  join p64SourceGradeSlice 1032 24 438836858578485175796 10194687683212634780 p64SourceGradePrefix42 p64SourceGrade43
private theorem p64SourceGrade44 : (∑ k∈Finset.range 24,p64SourceGradeSlice (1056+k))=10190426899087850684 := by
  decide +kernel
private theorem p64SourceGradePrefix44 : (∑ k∈Finset.range 1080,p64SourceGradeSlice k)=459221973160785661260 :=
  join p64SourceGradeSlice 1056 24 449031546261697810576 10190426899087850684 p64SourceGradePrefix43 p64SourceGrade44
private theorem p64SourceGrade45 : (∑ k∈Finset.range 24,p64SourceGradeSlice (1080+k))=10185914039525507804 := by
  decide +kernel
private theorem p64SourceGradePrefix45 : (∑ k∈Finset.range 1104,p64SourceGradeSlice k)=469407887200311169064 :=
  join p64SourceGradeSlice 1080 24 459221973160785661260 10185914039525507804 p64SourceGradePrefix44 p64SourceGrade45
private theorem p64SourceGrade46 : (∑ k∈Finset.range 24,p64SourceGradeSlice (1104+k))=10181149033827458300 := by
  decide +kernel
private theorem p64SourceGradePrefix46 : (∑ k∈Finset.range 1128,p64SourceGradeSlice k)=479589036234138627364 :=
  join p64SourceGradeSlice 1104 24 469407887200311169064 10181149033827458300 p64SourceGradePrefix45 p64SourceGrade46
private theorem p64SourceGrade47 : (∑ k∈Finset.range 24,p64SourceGradeSlice (1128+k))=10176131811295554332 := by
  decide +kernel
private theorem p64SourceGradePrefix47 : (∑ k∈Finset.range 1152,p64SourceGradeSlice k)=489765168045434181696 :=
  join p64SourceGradeSlice 1128 24 479589036234138627364 10176131811295554332 p64SourceGradePrefix46 p64SourceGrade47
private theorem p64SourceGrade48 : (∑ k∈Finset.range 24,p64SourceGradeSlice (1152+k))=10170862301231648060 := by
  decide +kernel
private theorem p64SourceGradePrefix48 : (∑ k∈Finset.range 1176,p64SourceGradeSlice k)=499936030346665829756 :=
  join p64SourceGradeSlice 1152 24 489765168045434181696 10170862301231648060 p64SourceGradePrefix47 p64SourceGrade48
private theorem p64SourceGrade49 : (∑ k∈Finset.range 24,p64SourceGradeSlice (1176+k))=10165341121673971260 := by
  decide +kernel
private theorem p64SourceGradePrefix49 : (∑ k∈Finset.range 1200,p64SourceGradeSlice k)=510101371468339801016 :=
  join p64SourceGradeSlice 1176 24 499936030346665829756 10165341121673971260 p64SourceGradePrefix48 p64SourceGrade49
private theorem p64SourceGrade50 : (∑ k∈Finset.range 24,p64SourceGradeSlice (1200+k))=10159619699750780636 := by
  decide +kernel
private theorem p64SourceGradePrefix50 : (∑ k∈Finset.range 1224,p64SourceGradeSlice k)=520260991168090581652 :=
  join p64SourceGradeSlice 1200 24 510101371468339801016 10159619699750780636 p64SourceGradePrefix49 p64SourceGrade50
private theorem p64SourceGrade51 : (∑ k∈Finset.range 1,p64SourceGradeSlice (1224+k))=211598326004880690 := by
  decide +kernel
private theorem p64SourceGradePrefix51 : (∑ k∈Finset.range 1225,p64SourceGradeSlice k)=520472589494095462342 :=
  join p64SourceGradeSlice 1224 1 520260991168090581652 211598326004880690 p64SourceGradePrefix50 p64SourceGrade51
private theorem p64SourceGradeFast : fastGradedMoment 1048575 17849944535 1224 15588 213090 1 0=520472589494095462342 := p64SourceGradePrefix51
private theorem p64SourceGrade : gradedMoment 1048575 17849944535 1224 15588 213090 1 0=520472589494095462342 :=
  (fastGradedMoment_eq 1048575 17849944535 1224 15588 213090 1 0 (by decide)).trans p64SourceGradeFast

private def p64SourcePowerSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 17849944535 1224 15588 213090 k r 0 1
private theorem p64SourcePower0 : (∑ k∈Finset.range 24,p64SourcePowerSlice (0+k))=1713060095064 := by
  decide +kernel
private theorem p64SourcePowerPrefix0 : (∑ k∈Finset.range 24,p64SourcePowerSlice k)=1713060095064 :=
  by simpa only [Nat.zero_add] using p64SourcePower0
private theorem p64SourcePower1 : (∑ k∈Finset.range 24,p64SourcePowerSlice (24+k))=11869826745336 := by
  decide +kernel
private theorem p64SourcePowerPrefix1 : (∑ k∈Finset.range 48,p64SourcePowerSlice k)=13582886840400 :=
  join p64SourcePowerSlice 24 24 1713060095064 11869826745336 p64SourcePowerPrefix0 p64SourcePower1
private theorem p64SourcePower2 : (∑ k∈Finset.range 24,p64SourcePowerSlice (48+k))=31799592289176 := by
  decide +kernel
private theorem p64SourcePowerPrefix2 : (∑ k∈Finset.range 72,p64SourcePowerSlice k)=45382479129576 :=
  join p64SourcePowerSlice 48 24 13582886840400 31799592289176 p64SourcePowerPrefix1 p64SourcePower2
private theorem p64SourcePower3 : (∑ k∈Finset.range 24,p64SourcePowerSlice (72+k))=61083767057208 := by
  decide +kernel
private theorem p64SourcePowerPrefix3 : (∑ k∈Finset.range 96,p64SourcePowerSlice k)=106466246186784 :=
  join p64SourcePowerSlice 72 24 45382479129576 61083767057208 p64SourcePowerPrefix2 p64SourcePower3
private theorem p64SourcePower4 : (∑ k∈Finset.range 24,p64SourcePowerSlice (96+k))=99303761380056 := by
  decide +kernel
private theorem p64SourcePowerPrefix4 : (∑ k∈Finset.range 120,p64SourcePowerSlice k)=205770007566840 :=
  join p64SourcePowerSlice 96 24 106466246186784 99303761380056 p64SourcePowerPrefix3 p64SourcePower4
private theorem p64SourcePower5 : (∑ k∈Finset.range 24,p64SourcePowerSlice (120+k))=146040985588344 := by
  decide +kernel
private theorem p64SourcePowerPrefix5 : (∑ k∈Finset.range 144,p64SourcePowerSlice k)=351810993155184 :=
  join p64SourcePowerSlice 120 24 205770007566840 146040985588344 p64SourcePowerPrefix4 p64SourcePower5
private theorem p64SourcePower6 : (∑ k∈Finset.range 24,p64SourcePowerSlice (144+k))=200876850012696 := by
  decide +kernel
private theorem p64SourcePowerPrefix6 : (∑ k∈Finset.range 168,p64SourcePowerSlice k)=552687843167880 :=
  join p64SourcePowerSlice 144 24 351810993155184 200876850012696 p64SourcePowerPrefix5 p64SourcePower6
private theorem p64SourcePower7 : (∑ k∈Finset.range 24,p64SourcePowerSlice (168+k))=263392764983736 := by
  decide +kernel
private theorem p64SourcePowerPrefix7 : (∑ k∈Finset.range 192,p64SourcePowerSlice k)=816080608151616 :=
  join p64SourcePowerSlice 168 24 552687843167880 263392764983736 p64SourcePowerPrefix6 p64SourcePower7
private theorem p64SourcePower8 : (∑ k∈Finset.range 24,p64SourcePowerSlice (192+k))=333170140832088 := by
  decide +kernel
private theorem p64SourcePowerPrefix8 : (∑ k∈Finset.range 216,p64SourcePowerSlice k)=1149250748983704 :=
  join p64SourcePowerSlice 192 24 816080608151616 333170140832088 p64SourcePowerPrefix7 p64SourcePower8
private theorem p64SourcePower9 : (∑ k∈Finset.range 24,p64SourcePowerSlice (216+k))=409790387888376 := by
  decide +kernel
private theorem p64SourcePowerPrefix9 : (∑ k∈Finset.range 240,p64SourcePowerSlice k)=1559041136872080 :=
  join p64SourcePowerSlice 216 24 1149250748983704 409790387888376 p64SourcePowerPrefix8 p64SourcePower9
private theorem p64SourcePower10 : (∑ k∈Finset.range 24,p64SourcePowerSlice (240+k))=492834916483224 := by
  decide +kernel
private theorem p64SourcePowerPrefix10 : (∑ k∈Finset.range 264,p64SourcePowerSlice k)=2051876053355304 :=
  join p64SourcePowerSlice 240 24 1559041136872080 492834916483224 p64SourcePowerPrefix9 p64SourcePower10
private theorem p64SourcePower11 : (∑ k∈Finset.range 24,p64SourcePowerSlice (264+k))=581885136947256 := by
  decide +kernel
private theorem p64SourcePowerPrefix11 : (∑ k∈Finset.range 288,p64SourcePowerSlice k)=2633761190302560 :=
  join p64SourcePowerSlice 264 24 2051876053355304 581885136947256 p64SourcePowerPrefix10 p64SourcePower11
private theorem p64SourcePower12 : (∑ k∈Finset.range 24,p64SourcePowerSlice (288+k))=676522459611096 := by
  decide +kernel
private theorem p64SourcePowerPrefix12 : (∑ k∈Finset.range 312,p64SourcePowerSlice k)=3310283649913656 :=
  join p64SourcePowerSlice 288 24 2633761190302560 676522459611096 p64SourcePowerPrefix11 p64SourcePower12
private theorem p64SourcePower13 : (∑ k∈Finset.range 24,p64SourcePowerSlice (312+k))=776328294805368 := by
  decide +kernel
private theorem p64SourcePowerPrefix13 : (∑ k∈Finset.range 336,p64SourcePowerSlice k)=4086611944719024 :=
  join p64SourcePowerSlice 312 24 3310283649913656 776328294805368 p64SourcePowerPrefix12 p64SourcePower13
private theorem p64SourcePower14 : (∑ k∈Finset.range 24,p64SourcePowerSlice (336+k))=880884052860696 := by
  decide +kernel
private theorem p64SourcePowerPrefix14 : (∑ k∈Finset.range 360,p64SourcePowerSlice k)=4967495997579720 :=
  join p64SourcePowerSlice 336 24 4086611944719024 880884052860696 p64SourcePowerPrefix13 p64SourcePower14
private theorem p64SourcePower15 : (∑ k∈Finset.range 24,p64SourcePowerSlice (360+k))=989771144107704 := by
  decide +kernel
private theorem p64SourcePowerPrefix15 : (∑ k∈Finset.range 384,p64SourcePowerSlice k)=5957267141687424 :=
  join p64SourcePowerSlice 360 24 4967495997579720 989771144107704 p64SourcePowerPrefix14 p64SourcePower15
private theorem p64SourcePower16 : (∑ k∈Finset.range 24,p64SourcePowerSlice (384+k))=1102570978877016 := by
  decide +kernel
private theorem p64SourcePowerPrefix16 : (∑ k∈Finset.range 408,p64SourcePowerSlice k)=7059838120564440 :=
  join p64SourcePowerSlice 384 24 5957267141687424 1102570978877016 p64SourcePowerPrefix15 p64SourcePower16
private theorem p64SourcePower17 : (∑ k∈Finset.range 24,p64SourcePowerSlice (408+k))=1218864967499256 := by
  decide +kernel
private theorem p64SourcePowerPrefix17 : (∑ k∈Finset.range 432,p64SourcePowerSlice k)=8278703088063696 :=
  join p64SourcePowerSlice 408 24 7059838120564440 1218864967499256 p64SourcePowerPrefix16 p64SourcePower17
private theorem p64SourcePower18 : (∑ k∈Finset.range 24,p64SourcePowerSlice (432+k))=1338234520305048 := by
  decide +kernel
private theorem p64SourcePowerPrefix18 : (∑ k∈Finset.range 456,p64SourcePowerSlice k)=9616937608368744 :=
  join p64SourcePowerSlice 432 24 8278703088063696 1338234520305048 p64SourcePowerPrefix17 p64SourcePower18
private theorem p64SourcePower19 : (∑ k∈Finset.range 24,p64SourcePowerSlice (456+k))=1460261047625016 := by
  decide +kernel
private theorem p64SourcePowerPrefix19 : (∑ k∈Finset.range 480,p64SourcePowerSlice k)=11077198655993760 :=
  join p64SourcePowerSlice 456 24 9616937608368744 1460261047625016 p64SourcePowerPrefix18 p64SourcePower19
private theorem p64SourcePower20 : (∑ k∈Finset.range 24,p64SourcePowerSlice (480+k))=1584525959789784 := by
  decide +kernel
private theorem p64SourcePowerPrefix20 : (∑ k∈Finset.range 504,p64SourcePowerSlice k)=12661724615783544 :=
  join p64SourcePowerSlice 480 24 11077198655993760 1584525959789784 p64SourcePowerPrefix19 p64SourcePower20
private theorem p64SourcePower21 : (∑ k∈Finset.range 24,p64SourcePowerSlice (504+k))=1710610667129976 := by
  decide +kernel
private theorem p64SourcePowerPrefix21 : (∑ k∈Finset.range 528,p64SourcePowerSlice k)=14372335282913520 :=
  join p64SourcePowerSlice 504 24 12661724615783544 1710610667129976 p64SourcePowerPrefix20 p64SourcePower21
private theorem p64SourcePower22 : (∑ k∈Finset.range 24,p64SourcePowerSlice (528+k))=1838096579976216 := by
  decide +kernel
private theorem p64SourcePowerPrefix22 : (∑ k∈Finset.range 552,p64SourcePowerSlice k)=16210431862889736 :=
  join p64SourcePowerSlice 528 24 14372335282913520 1838096579976216 p64SourcePowerPrefix21 p64SourcePower22
private theorem p64SourcePower23 : (∑ k∈Finset.range 24,p64SourcePowerSlice (552+k))=1966565108659128 := by
  decide +kernel
private theorem p64SourcePowerPrefix23 : (∑ k∈Finset.range 576,p64SourcePowerSlice k)=18176996971548864 :=
  join p64SourcePowerSlice 552 24 16210431862889736 1966565108659128 p64SourcePowerPrefix22 p64SourcePower23
private theorem p64SourcePower24 : (∑ k∈Finset.range 24,p64SourcePowerSlice (576+k))=2095597663509336 := by
  decide +kernel
private theorem p64SourcePowerPrefix24 : (∑ k∈Finset.range 600,p64SourcePowerSlice k)=20272594635058200 :=
  join p64SourcePowerSlice 576 24 18176996971548864 2095597663509336 p64SourcePowerPrefix23 p64SourcePower24
private theorem p64SourcePower25 : (∑ k∈Finset.range 24,p64SourcePowerSlice (600+k))=2224775654857464 := by
  decide +kernel
private theorem p64SourcePowerPrefix25 : (∑ k∈Finset.range 624,p64SourcePowerSlice k)=22497370289915664 :=
  join p64SourcePowerSlice 600 24 20272594635058200 2224775654857464 p64SourcePowerPrefix24 p64SourcePower25
private theorem p64SourcePower26 : (∑ k∈Finset.range 24,p64SourcePowerSlice (624+k))=2353680493034136 := by
  decide +kernel
private theorem p64SourcePowerPrefix26 : (∑ k∈Finset.range 648,p64SourcePowerSlice k)=24851050782949800 :=
  join p64SourcePowerSlice 624 24 22497370289915664 2353680493034136 p64SourcePowerPrefix25 p64SourcePower26
private theorem p64SourcePower27 : (∑ k∈Finset.range 24,p64SourcePowerSlice (648+k))=2481893588369976 := by
  decide +kernel
private theorem p64SourcePowerPrefix27 : (∑ k∈Finset.range 672,p64SourcePowerSlice k)=27332944371319776 :=
  join p64SourcePowerSlice 648 24 24851050782949800 2481893588369976 p64SourcePowerPrefix26 p64SourcePower27
private theorem p64SourcePower28 : (∑ k∈Finset.range 24,p64SourcePowerSlice (672+k))=2608996351195608 := by
  decide +kernel
private theorem p64SourcePowerPrefix28 : (∑ k∈Finset.range 696,p64SourcePowerSlice k)=29941940722515384 :=
  join p64SourcePowerSlice 672 24 27332944371319776 2608996351195608 p64SourcePowerPrefix27 p64SourcePower28
private theorem p64SourcePower29 : (∑ k∈Finset.range 24,p64SourcePowerSlice (696+k))=2734570191841656 := by
  decide +kernel
private theorem p64SourcePowerPrefix29 : (∑ k∈Finset.range 720,p64SourcePowerSlice k)=32676510914357040 :=
  join p64SourcePowerSlice 696 24 29941940722515384 2734570191841656 p64SourcePowerPrefix28 p64SourcePower29
private theorem p64SourcePower30 : (∑ k∈Finset.range 24,p64SourcePowerSlice (720+k))=2858196520638744 := by
  decide +kernel
private theorem p64SourcePowerPrefix30 : (∑ k∈Finset.range 744,p64SourcePowerSlice k)=35534707434995784 :=
  join p64SourcePowerSlice 720 24 32676510914357040 2858196520638744 p64SourcePowerPrefix29 p64SourcePower30
private theorem p64SourcePower31 : (∑ k∈Finset.range 24,p64SourcePowerSlice (744+k))=2979456747917496 := by
  decide +kernel
private theorem p64SourcePowerPrefix31 : (∑ k∈Finset.range 768,p64SourcePowerSlice k)=38514164182913280 :=
  join p64SourcePowerSlice 744 24 35534707434995784 2979456747917496 p64SourcePowerPrefix30 p64SourcePower31
private theorem p64SourcePower32 : (∑ k∈Finset.range 24,p64SourcePowerSlice (768+k))=3097932284008536 := by
  decide +kernel
private theorem p64SourcePowerPrefix32 : (∑ k∈Finset.range 792,p64SourcePowerSlice k)=41612096466921816 :=
  join p64SourcePowerSlice 768 24 38514164182913280 3097932284008536 p64SourcePowerPrefix31 p64SourcePower32
private theorem p64SourcePower33 : (∑ k∈Finset.range 24,p64SourcePowerSlice (792+k))=3213204539242488 := by
  decide +kernel
private theorem p64SourcePowerPrefix33 : (∑ k∈Finset.range 816,p64SourcePowerSlice k)=44825301006164304 :=
  join p64SourcePowerSlice 792 24 41612096466921816 3213204539242488 p64SourcePowerPrefix32 p64SourcePower33
private theorem p64SourcePower34 : (∑ k∈Finset.range 24,p64SourcePowerSlice (816+k))=3324854923949976 := by
  decide +kernel
private theorem p64SourcePowerPrefix34 : (∑ k∈Finset.range 840,p64SourcePowerSlice k)=48150155930114280 :=
  join p64SourcePowerSlice 816 24 44825301006164304 3324854923949976 p64SourcePowerPrefix33 p64SourcePower34
private theorem p64SourcePower35 : (∑ k∈Finset.range 24,p64SourcePowerSlice (840+k))=3432464848461624 := by
  decide +kernel
private theorem p64SourcePowerPrefix35 : (∑ k∈Finset.range 864,p64SourcePowerSlice k)=51582620778575904 :=
  join p64SourcePowerSlice 840 24 48150155930114280 3432464848461624 p64SourcePowerPrefix34 p64SourcePower35
private theorem p64SourcePower36 : (∑ k∈Finset.range 24,p64SourcePowerSlice (864+k))=3535615723108056 := by
  decide +kernel
private theorem p64SourcePowerPrefix36 : (∑ k∈Finset.range 888,p64SourcePowerSlice k)=55118236501683960 :=
  join p64SourcePowerSlice 864 24 51582620778575904 3535615723108056 p64SourcePowerPrefix35 p64SourcePower36
private theorem p64SourcePower37 : (∑ k∈Finset.range 24,p64SourcePowerSlice (888+k))=3633888958219896 := by
  decide +kernel
private theorem p64SourcePowerPrefix37 : (∑ k∈Finset.range 912,p64SourcePowerSlice k)=58752125459903856 :=
  join p64SourcePowerSlice 888 24 55118236501683960 3633888958219896 p64SourcePowerPrefix36 p64SourcePower37
private theorem p64SourcePower38 : (∑ k∈Finset.range 24,p64SourcePowerSlice (912+k))=3726865964127768 := by
  decide +kernel
private theorem p64SourcePowerPrefix38 : (∑ k∈Finset.range 936,p64SourcePowerSlice k)=62478991424031624 :=
  join p64SourcePowerSlice 912 24 58752125459903856 3726865964127768 p64SourcePowerPrefix37 p64SourcePower38
private theorem p64SourcePower39 : (∑ k∈Finset.range 24,p64SourcePowerSlice (936+k))=3814128151162296 := by
  decide +kernel
private theorem p64SourcePowerPrefix39 : (∑ k∈Finset.range 960,p64SourcePowerSlice k)=66293119575193920 :=
  join p64SourcePowerSlice 936 24 62478991424031624 3814128151162296 p64SourcePowerPrefix38 p64SourcePower39
private theorem p64SourcePower40 : (∑ k∈Finset.range 24,p64SourcePowerSlice (960+k))=3895256929654104 := by
  decide +kernel
private theorem p64SourcePowerPrefix40 : (∑ k∈Finset.range 984,p64SourcePowerSlice k)=70188376504848024 :=
  join p64SourcePowerSlice 960 24 66293119575193920 3895256929654104 p64SourcePowerPrefix39 p64SourcePower40
private theorem p64SourcePower41 : (∑ k∈Finset.range 24,p64SourcePowerSlice (984+k))=3969833709933816 := by
  decide +kernel
private theorem p64SourcePowerPrefix41 : (∑ k∈Finset.range 1008,p64SourcePowerSlice k)=74158210214781840 :=
  join p64SourcePowerSlice 984 24 70188376504848024 3969833709933816 p64SourcePowerPrefix40 p64SourcePower41
private theorem p64SourcePower42 : (∑ k∈Finset.range 24,p64SourcePowerSlice (1008+k))=4037439902332056 := by
  decide +kernel
private theorem p64SourcePowerPrefix42 : (∑ k∈Finset.range 1032,p64SourcePowerSlice k)=78195650117113896 :=
  join p64SourcePowerSlice 1008 24 74158210214781840 4037439902332056 p64SourcePowerPrefix41 p64SourcePower42
private theorem p64SourcePower43 : (∑ k∈Finset.range 24,p64SourcePowerSlice (1032+k))=4097656917179448 := by
  decide +kernel
private theorem p64SourcePowerPrefix43 : (∑ k∈Finset.range 1056,p64SourcePowerSlice k)=82293307034293344 :=
  join p64SourcePowerSlice 1032 24 78195650117113896 4097656917179448 p64SourcePowerPrefix42 p64SourcePower43
private theorem p64SourcePower44 : (∑ k∈Finset.range 24,p64SourcePowerSlice (1056+k))=4150066164806616 := by
  decide +kernel
private theorem p64SourcePowerPrefix44 : (∑ k∈Finset.range 1080,p64SourcePowerSlice k)=86443373199099960 :=
  join p64SourcePowerSlice 1056 24 82293307034293344 4150066164806616 p64SourcePowerPrefix43 p64SourcePower44
private theorem p64SourcePower45 : (∑ k∈Finset.range 24,p64SourcePowerSlice (1080+k))=4194249055544184 := by
  decide +kernel
private theorem p64SourcePowerPrefix45 : (∑ k∈Finset.range 1104,p64SourcePowerSlice k)=90637622254644144 :=
  join p64SourcePowerSlice 1080 24 86443373199099960 4194249055544184 p64SourcePowerPrefix44 p64SourcePower45
private theorem p64SourcePower46 : (∑ k∈Finset.range 24,p64SourcePowerSlice (1104+k))=4229786999722776 := by
  decide +kernel
private theorem p64SourcePowerPrefix46 : (∑ k∈Finset.range 1128,p64SourcePowerSlice k)=94867409254366920 :=
  join p64SourcePowerSlice 1104 24 90637622254644144 4229786999722776 p64SourcePowerPrefix45 p64SourcePower46
private theorem p64SourcePower47 : (∑ k∈Finset.range 24,p64SourcePowerSlice (1128+k))=4256261407673016 := by
  decide +kernel
private theorem p64SourcePowerPrefix47 : (∑ k∈Finset.range 1152,p64SourcePowerSlice k)=99123670662039936 :=
  join p64SourcePowerSlice 1128 24 94867409254366920 4256261407673016 p64SourcePowerPrefix46 p64SourcePower47
private theorem p64SourcePower48 : (∑ k∈Finset.range 24,p64SourcePowerSlice (1152+k))=4273253689725528 := by
  decide +kernel
private theorem p64SourcePowerPrefix48 : (∑ k∈Finset.range 1176,p64SourcePowerSlice k)=103396924351765464 :=
  join p64SourcePowerSlice 1152 24 99123670662039936 4273253689725528 p64SourcePowerPrefix47 p64SourcePower48
private theorem p64SourcePower49 : (∑ k∈Finset.range 24,p64SourcePowerSlice (1176+k))=4280394345526336 := by
  decide +kernel
private theorem p64SourcePowerPrefix49 : (∑ k∈Finset.range 1200,p64SourcePowerSlice k)=107677318697291800 :=
  join p64SourcePowerSlice 1176 24 103396924351765464 4280394345526336 p64SourcePowerPrefix48 p64SourcePower49
private theorem p64SourcePower50 : (∑ k∈Finset.range 24,p64SourcePowerSlice (1200+k))=4280971372586928 := by
  decide +kernel
private theorem p64SourcePowerPrefix50 : (∑ k∈Finset.range 1224,p64SourcePowerSlice k)=111958290069878728 :=
  join p64SourcePowerSlice 1200 24 107677318697291800 4280971372586928 p64SourcePowerPrefix49 p64SourcePower50
private theorem p64SourcePower51 : (∑ k∈Finset.range 1,p64SourcePowerSlice (1224+k))=89186844983580 := by
  decide +kernel
private theorem p64SourcePowerPrefix51 : (∑ k∈Finset.range 1225,p64SourcePowerSlice k)=112047476914862308 :=
  join p64SourcePowerSlice 1224 1 111958290069878728 89186844983580 p64SourcePowerPrefix50 p64SourcePower51
private theorem p64SourcePowerFast : fastGradedMoment 1048575 17849944535 1224 15588 213090 0 1=112047476914862308 := p64SourcePowerPrefix51
private theorem p64SourcePower : gradedMoment 1048575 17849944535 1224 15588 213090 0 1=112047476914862308 :=
  (fastGradedMoment_eq 1048575 17849944535 1224 15588 213090 0 1 (by decide)).trans p64SourcePowerFast

private def p64CofactorSizeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityShear 1048575 17844434535 1223 15584 213090 k r
private theorem p64CofactorSize0 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (0+k))=1806964465675704 := by
  decide +kernel
private theorem p64CofactorSizePrefix0 : (∑ k∈Finset.range 24,p64CofactorSizeSlice k)=1806964465675704 :=
  by simpa only [Nat.zero_add] using p64CofactorSize0
private theorem p64CofactorSize1 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (24+k))=1802256489370104 := by
  decide +kernel
private theorem p64CofactorSizePrefix1 : (∑ k∈Finset.range 48,p64CofactorSizeSlice k)=3609220955045808 :=
  join p64CofactorSizeSlice 24 24 1806964465675704 1802256489370104 p64CofactorSizePrefix0 p64CofactorSize1
private theorem p64CofactorSize2 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (48+k))=1797547040186424 := by
  decide +kernel
private theorem p64CofactorSizePrefix2 : (∑ k∈Finset.range 72,p64CofactorSizeSlice k)=5406767995232232 :=
  join p64CofactorSizeSlice 48 24 3609220955045808 1797547040186424 p64CofactorSizePrefix1 p64CofactorSize2
private theorem p64CofactorSize3 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (72+k))=1792836118124664 := by
  decide +kernel
private theorem p64CofactorSizePrefix3 : (∑ k∈Finset.range 96,p64CofactorSizeSlice k)=7199604113356896 :=
  join p64CofactorSizeSlice 72 24 5406767995232232 1792836118124664 p64CofactorSizePrefix2 p64CofactorSize3
private theorem p64CofactorSize4 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (96+k))=1788123723184824 := by
  decide +kernel
private theorem p64CofactorSizePrefix4 : (∑ k∈Finset.range 120,p64CofactorSizeSlice k)=8987727836541720 :=
  join p64CofactorSizeSlice 96 24 7199604113356896 1788123723184824 p64CofactorSizePrefix3 p64CofactorSize4
private theorem p64CofactorSize5 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (120+k))=1783409855366904 := by
  decide +kernel
private theorem p64CofactorSizePrefix5 : (∑ k∈Finset.range 144,p64CofactorSizeSlice k)=10771137691908624 :=
  join p64CofactorSizeSlice 120 24 8987727836541720 1783409855366904 p64CofactorSizePrefix4 p64CofactorSize5
private theorem p64CofactorSize6 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (144+k))=1778694514670904 := by
  decide +kernel
private theorem p64CofactorSizePrefix6 : (∑ k∈Finset.range 168,p64CofactorSizeSlice k)=12549832206579528 :=
  join p64CofactorSizeSlice 144 24 10771137691908624 1778694514670904 p64CofactorSizePrefix5 p64CofactorSize6
private theorem p64CofactorSize7 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (168+k))=1773977701096824 := by
  decide +kernel
private theorem p64CofactorSizePrefix7 : (∑ k∈Finset.range 192,p64CofactorSizeSlice k)=14323809907676352 :=
  join p64CofactorSizeSlice 168 24 12549832206579528 1773977701096824 p64CofactorSizePrefix6 p64CofactorSize7
private theorem p64CofactorSize8 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (192+k))=1769259414644664 := by
  decide +kernel
private theorem p64CofactorSizePrefix8 : (∑ k∈Finset.range 216,p64CofactorSizeSlice k)=16093069322321016 :=
  join p64CofactorSizeSlice 192 24 14323809907676352 1769259414644664 p64CofactorSizePrefix7 p64CofactorSize8
private theorem p64CofactorSize9 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (216+k))=1764539655314424 := by
  decide +kernel
private theorem p64CofactorSizePrefix9 : (∑ k∈Finset.range 240,p64CofactorSizeSlice k)=17857608977635440 :=
  join p64CofactorSizeSlice 216 24 16093069322321016 1764539655314424 p64CofactorSizePrefix8 p64CofactorSize9
private theorem p64CofactorSize10 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (240+k))=1759818423106104 := by
  decide +kernel
private theorem p64CofactorSizePrefix10 : (∑ k∈Finset.range 264,p64CofactorSizeSlice k)=19617427400741544 :=
  join p64CofactorSizeSlice 240 24 17857608977635440 1759818423106104 p64CofactorSizePrefix9 p64CofactorSize10
private theorem p64CofactorSize11 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (264+k))=1755095718019704 := by
  decide +kernel
private theorem p64CofactorSizePrefix11 : (∑ k∈Finset.range 288,p64CofactorSizeSlice k)=21372523118761248 :=
  join p64CofactorSizeSlice 264 24 19617427400741544 1755095718019704 p64CofactorSizePrefix10 p64CofactorSize11
private theorem p64CofactorSize12 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (288+k))=1750371540055224 := by
  decide +kernel
private theorem p64CofactorSizePrefix12 : (∑ k∈Finset.range 312,p64CofactorSizeSlice k)=23122894658816472 :=
  join p64CofactorSizeSlice 288 24 21372523118761248 1750371540055224 p64CofactorSizePrefix11 p64CofactorSize12
private theorem p64CofactorSize13 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (312+k))=1745645889212664 := by
  decide +kernel
private theorem p64CofactorSizePrefix13 : (∑ k∈Finset.range 336,p64CofactorSizeSlice k)=24868540548029136 :=
  join p64CofactorSizeSlice 312 24 23122894658816472 1745645889212664 p64CofactorSizePrefix12 p64CofactorSize13
private theorem p64CofactorSize14 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (336+k))=1740918765492024 := by
  decide +kernel
private theorem p64CofactorSizePrefix14 : (∑ k∈Finset.range 360,p64CofactorSizeSlice k)=26609459313521160 :=
  join p64CofactorSizeSlice 336 24 24868540548029136 1740918765492024 p64CofactorSizePrefix13 p64CofactorSize14
private theorem p64CofactorSize15 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (360+k))=1736190168893304 := by
  decide +kernel
private theorem p64CofactorSizePrefix15 : (∑ k∈Finset.range 384,p64CofactorSizeSlice k)=28345649482414464 :=
  join p64CofactorSizeSlice 360 24 26609459313521160 1736190168893304 p64CofactorSizePrefix14 p64CofactorSize15
private theorem p64CofactorSize16 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (384+k))=1731460099416504 := by
  decide +kernel
private theorem p64CofactorSizePrefix16 : (∑ k∈Finset.range 408,p64CofactorSizeSlice k)=30077109581830968 :=
  join p64CofactorSizeSlice 384 24 28345649482414464 1731460099416504 p64CofactorSizePrefix15 p64CofactorSize16
private theorem p64CofactorSize17 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (408+k))=1726728557061624 := by
  decide +kernel
private theorem p64CofactorSizePrefix17 : (∑ k∈Finset.range 432,p64CofactorSizeSlice k)=31803838138892592 :=
  join p64CofactorSizeSlice 408 24 30077109581830968 1726728557061624 p64CofactorSizePrefix16 p64CofactorSize17
private theorem p64CofactorSize18 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (432+k))=1721995541828664 := by
  decide +kernel
private theorem p64CofactorSizePrefix18 : (∑ k∈Finset.range 456,p64CofactorSizeSlice k)=33525833680721256 :=
  join p64CofactorSizeSlice 432 24 31803838138892592 1721995541828664 p64CofactorSizePrefix17 p64CofactorSize18
private theorem p64CofactorSize19 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (456+k))=1717261053717624 := by
  decide +kernel
private theorem p64CofactorSizePrefix19 : (∑ k∈Finset.range 480,p64CofactorSizeSlice k)=35243094734438880 :=
  join p64CofactorSizeSlice 456 24 33525833680721256 1717261053717624 p64CofactorSizePrefix18 p64CofactorSize19
private theorem p64CofactorSize20 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (480+k))=1712525092728504 := by
  decide +kernel
private theorem p64CofactorSizePrefix20 : (∑ k∈Finset.range 504,p64CofactorSizeSlice k)=36955619827167384 :=
  join p64CofactorSizeSlice 480 24 35243094734438880 1712525092728504 p64CofactorSizePrefix19 p64CofactorSize20
private theorem p64CofactorSize21 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (504+k))=1707787658861304 := by
  decide +kernel
private theorem p64CofactorSizePrefix21 : (∑ k∈Finset.range 528,p64CofactorSizeSlice k)=38663407486028688 :=
  join p64CofactorSizeSlice 504 24 36955619827167384 1707787658861304 p64CofactorSizePrefix20 p64CofactorSize21
private theorem p64CofactorSize22 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (528+k))=1703048752116024 := by
  decide +kernel
private theorem p64CofactorSizePrefix22 : (∑ k∈Finset.range 552,p64CofactorSizeSlice k)=40366456238144712 :=
  join p64CofactorSizeSlice 528 24 38663407486028688 1703048752116024 p64CofactorSizePrefix21 p64CofactorSize22
private theorem p64CofactorSize23 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (552+k))=1698308372492664 := by
  decide +kernel
private theorem p64CofactorSizePrefix23 : (∑ k∈Finset.range 576,p64CofactorSizeSlice k)=42064764610637376 :=
  join p64CofactorSizeSlice 552 24 40366456238144712 1698308372492664 p64CofactorSizePrefix22 p64CofactorSize23
private theorem p64CofactorSize24 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (576+k))=1693566519991224 := by
  decide +kernel
private theorem p64CofactorSizePrefix24 : (∑ k∈Finset.range 600,p64CofactorSizeSlice k)=43758331130628600 :=
  join p64CofactorSizeSlice 576 24 42064764610637376 1693566519991224 p64CofactorSizePrefix23 p64CofactorSize24
private theorem p64CofactorSize25 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (600+k))=1688823194611704 := by
  decide +kernel
private theorem p64CofactorSizePrefix25 : (∑ k∈Finset.range 624,p64CofactorSizeSlice k)=45447154325240304 :=
  join p64CofactorSizeSlice 600 24 43758331130628600 1688823194611704 p64CofactorSizePrefix24 p64CofactorSize25
private theorem p64CofactorSize26 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (624+k))=1684078396354104 := by
  decide +kernel
private theorem p64CofactorSizePrefix26 : (∑ k∈Finset.range 648,p64CofactorSizeSlice k)=47131232721594408 :=
  join p64CofactorSizeSlice 624 24 45447154325240304 1684078396354104 p64CofactorSizePrefix25 p64CofactorSize26
private theorem p64CofactorSize27 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (648+k))=1679332125218424 := by
  decide +kernel
private theorem p64CofactorSizePrefix27 : (∑ k∈Finset.range 672,p64CofactorSizeSlice k)=48810564846812832 :=
  join p64CofactorSizeSlice 648 24 47131232721594408 1679332125218424 p64CofactorSizePrefix26 p64CofactorSize27
private theorem p64CofactorSize28 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (672+k))=1674584381204664 := by
  decide +kernel
private theorem p64CofactorSizePrefix28 : (∑ k∈Finset.range 696,p64CofactorSizeSlice k)=50485149228017496 :=
  join p64CofactorSizeSlice 672 24 48810564846812832 1674584381204664 p64CofactorSizePrefix27 p64CofactorSize28
private theorem p64CofactorSize29 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (696+k))=1669835164312824 := by
  decide +kernel
private theorem p64CofactorSizePrefix29 : (∑ k∈Finset.range 720,p64CofactorSizeSlice k)=52154984392330320 :=
  join p64CofactorSizeSlice 696 24 50485149228017496 1669835164312824 p64CofactorSizePrefix28 p64CofactorSize29
private theorem p64CofactorSize30 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (720+k))=1665084474542904 := by
  decide +kernel
private theorem p64CofactorSizePrefix30 : (∑ k∈Finset.range 744,p64CofactorSizeSlice k)=53820068866873224 :=
  join p64CofactorSizeSlice 720 24 52154984392330320 1665084474542904 p64CofactorSizePrefix29 p64CofactorSize30
private theorem p64CofactorSize31 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (744+k))=1660332311894904 := by
  decide +kernel
private theorem p64CofactorSizePrefix31 : (∑ k∈Finset.range 768,p64CofactorSizeSlice k)=55480401178768128 :=
  join p64CofactorSizeSlice 744 24 53820068866873224 1660332311894904 p64CofactorSizePrefix30 p64CofactorSize31
private theorem p64CofactorSize32 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (768+k))=1655578676368824 := by
  decide +kernel
private theorem p64CofactorSizePrefix32 : (∑ k∈Finset.range 792,p64CofactorSizeSlice k)=57135979855136952 :=
  join p64CofactorSizeSlice 768 24 55480401178768128 1655578676368824 p64CofactorSizePrefix31 p64CofactorSize32
private theorem p64CofactorSize33 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (792+k))=1650823567964664 := by
  decide +kernel
private theorem p64CofactorSizePrefix33 : (∑ k∈Finset.range 816,p64CofactorSizeSlice k)=58786803423101616 :=
  join p64CofactorSizeSlice 792 24 57135979855136952 1650823567964664 p64CofactorSizePrefix32 p64CofactorSize33
private theorem p64CofactorSize34 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (816+k))=1646066986682424 := by
  decide +kernel
private theorem p64CofactorSizePrefix34 : (∑ k∈Finset.range 840,p64CofactorSizeSlice k)=60432870409784040 :=
  join p64CofactorSizeSlice 816 24 58786803423101616 1646066986682424 p64CofactorSizePrefix33 p64CofactorSize34
private theorem p64CofactorSize35 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (840+k))=1641308932522104 := by
  decide +kernel
private theorem p64CofactorSizePrefix35 : (∑ k∈Finset.range 864,p64CofactorSizeSlice k)=62074179342306144 :=
  join p64CofactorSizeSlice 840 24 60432870409784040 1641308932522104 p64CofactorSizePrefix34 p64CofactorSize35
private theorem p64CofactorSize36 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (864+k))=1636549405483704 := by
  decide +kernel
private theorem p64CofactorSizePrefix36 : (∑ k∈Finset.range 888,p64CofactorSizeSlice k)=63710728747789848 :=
  join p64CofactorSizeSlice 864 24 62074179342306144 1636549405483704 p64CofactorSizePrefix35 p64CofactorSize36
private theorem p64CofactorSize37 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (888+k))=1631788405567224 := by
  decide +kernel
private theorem p64CofactorSizePrefix37 : (∑ k∈Finset.range 912,p64CofactorSizeSlice k)=65342517153357072 :=
  join p64CofactorSizeSlice 888 24 63710728747789848 1631788405567224 p64CofactorSizePrefix36 p64CofactorSize37
private theorem p64CofactorSize38 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (912+k))=1627025932772664 := by
  decide +kernel
private theorem p64CofactorSizePrefix38 : (∑ k∈Finset.range 936,p64CofactorSizeSlice k)=66969543086129736 :=
  join p64CofactorSizeSlice 912 24 65342517153357072 1627025932772664 p64CofactorSizePrefix37 p64CofactorSize38
private theorem p64CofactorSize39 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (936+k))=1622261987100024 := by
  decide +kernel
private theorem p64CofactorSizePrefix39 : (∑ k∈Finset.range 960,p64CofactorSizeSlice k)=68591805073229760 :=
  join p64CofactorSizeSlice 936 24 66969543086129736 1622261987100024 p64CofactorSizePrefix38 p64CofactorSize39
private theorem p64CofactorSize40 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (960+k))=1617496568549304 := by
  decide +kernel
private theorem p64CofactorSizePrefix40 : (∑ k∈Finset.range 984,p64CofactorSizeSlice k)=70209301641779064 :=
  join p64CofactorSizeSlice 960 24 68591805073229760 1617496568549304 p64CofactorSizePrefix39 p64CofactorSize40
private theorem p64CofactorSize41 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (984+k))=1612729677120504 := by
  decide +kernel
private theorem p64CofactorSizePrefix41 : (∑ k∈Finset.range 1008,p64CofactorSizeSlice k)=71822031318899568 :=
  join p64CofactorSizeSlice 984 24 70209301641779064 1612729677120504 p64CofactorSizePrefix40 p64CofactorSize41
private theorem p64CofactorSize42 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (1008+k))=1607961312813624 := by
  decide +kernel
private theorem p64CofactorSizePrefix42 : (∑ k∈Finset.range 1032,p64CofactorSizeSlice k)=73429992631713192 :=
  join p64CofactorSizeSlice 1008 24 71822031318899568 1607961312813624 p64CofactorSizePrefix41 p64CofactorSize42
private theorem p64CofactorSize43 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (1032+k))=1603191475628664 := by
  decide +kernel
private theorem p64CofactorSizePrefix43 : (∑ k∈Finset.range 1056,p64CofactorSizeSlice k)=75033184107341856 :=
  join p64CofactorSizeSlice 1032 24 73429992631713192 1603191475628664 p64CofactorSizePrefix42 p64CofactorSize43
private theorem p64CofactorSize44 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (1056+k))=1598420165565624 := by
  decide +kernel
private theorem p64CofactorSizePrefix44 : (∑ k∈Finset.range 1080,p64CofactorSizeSlice k)=76631604272907480 :=
  join p64CofactorSizeSlice 1056 24 75033184107341856 1598420165565624 p64CofactorSizePrefix43 p64CofactorSize44
private theorem p64CofactorSize45 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (1080+k))=1593647382624504 := by
  decide +kernel
private theorem p64CofactorSizePrefix45 : (∑ k∈Finset.range 1104,p64CofactorSizeSlice k)=78225251655531984 :=
  join p64CofactorSizeSlice 1080 24 76631604272907480 1593647382624504 p64CofactorSizePrefix44 p64CofactorSize45
private theorem p64CofactorSize46 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (1104+k))=1588873126805304 := by
  decide +kernel
private theorem p64CofactorSizePrefix46 : (∑ k∈Finset.range 1128,p64CofactorSizeSlice k)=79814124782337288 :=
  join p64CofactorSizeSlice 1104 24 78225251655531984 1588873126805304 p64CofactorSizePrefix45 p64CofactorSize46
private theorem p64CofactorSize47 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (1128+k))=1584097398108024 := by
  decide +kernel
private theorem p64CofactorSizePrefix47 : (∑ k∈Finset.range 1152,p64CofactorSizeSlice k)=81398222180445312 :=
  join p64CofactorSizeSlice 1128 24 79814124782337288 1584097398108024 p64CofactorSizePrefix46 p64CofactorSize47
private theorem p64CofactorSize48 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (1152+k))=1579320196532664 := by
  decide +kernel
private theorem p64CofactorSizePrefix48 : (∑ k∈Finset.range 1176,p64CofactorSizeSlice k)=82977542376977976 :=
  join p64CofactorSizeSlice 1152 24 81398222180445312 1579320196532664 p64CofactorSizePrefix47 p64CofactorSize48
private theorem p64CofactorSize49 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (1176+k))=1574541583380598 := by
  decide +kernel
private theorem p64CofactorSizePrefix49 : (∑ k∈Finset.range 1200,p64CofactorSizeSlice k)=84552083960358574 :=
  join p64CofactorSizeSlice 1176 24 82977542376977976 1574541583380598 p64CofactorSizePrefix48 p64CofactorSize49
private theorem p64CofactorSize50 : (∑ k∈Finset.range 24,p64CofactorSizeSlice (1200+k))=1537111153458814 := by
  decide +kernel
private theorem p64CofactorSizePrefix50 : (∑ k∈Finset.range 1224,p64CofactorSizeSlice k)=86089195113817388 :=
  join p64CofactorSizeSlice 1200 24 84552083960358574 1537111153458814 p64CofactorSizePrefix49 p64CofactorSize50
private theorem p64CofactorSizeFast : fastShearCount 1048575 17844434535 1223 15584 213090=86089195113817388 := p64CofactorSizePrefix50
private theorem p64CofactorSize : shearCount 1048575 17844434535 1223 15584 213090=86089195113817388 :=
  (fastShearCount_eq 1048575 17844434535 1223 15584 213090 (by decide)).trans p64CofactorSizeFast

private def p64CofactorGradeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 17844434535 1223 15584 213090 k r 1 0
private theorem p64CofactorGrade0 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (0+k))=10131281127382360164 := by
  decide +kernel
private theorem p64CofactorGradePrefix0 : (∑ k∈Finset.range 24,p64CofactorGradeSlice k)=10131281127382360164 :=
  by simpa only [Nat.zero_add] using p64CofactorGrade0
private theorem p64CofactorGrade1 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (24+k))=10137785130298591620 := by
  decide +kernel
private theorem p64CofactorGradePrefix1 : (∑ k∈Finset.range 48,p64CofactorGradeSlice k)=20269066257680951784 :=
  join p64CofactorGradeSlice 24 24 10131281127382360164 10137785130298591620 p64CofactorGradePrefix0 p64CofactorGrade1
private theorem p64CofactorGrade2 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (48+k))=10144040161671081636 := by
  decide +kernel
private theorem p64CofactorGradePrefix2 : (∑ k∈Finset.range 72,p64CofactorGradeSlice k)=30413106419352033420 :=
  join p64CofactorGradeSlice 48 24 20269066257680951784 10144040161671081636 p64CofactorGradePrefix1 p64CofactorGrade2
private theorem p64CofactorGrade3 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (72+k))=10150046150801682372 := by
  decide +kernel
private theorem p64CofactorGradePrefix3 : (∑ k∈Finset.range 96,p64CofactorGradeSlice k)=40563152570153715792 :=
  join p64CofactorGradeSlice 72 24 30413106419352033420 10150046150801682372 p64CofactorGradePrefix2 p64CofactorGrade3
private theorem p64CofactorGrade4 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (96+k))=10155803026992245988 := by
  decide +kernel
private theorem p64CofactorGradePrefix4 : (∑ k∈Finset.range 120,p64CofactorGradeSlice k)=50718955597145961780 :=
  join p64CofactorGradeSlice 96 24 40563152570153715792 10155803026992245988 p64CofactorGradePrefix3 p64CofactorGrade4
private theorem p64CofactorGrade5 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (120+k))=10161310719544624644 := by
  decide +kernel
private theorem p64CofactorGradePrefix5 : (∑ k∈Finset.range 144,p64CofactorGradeSlice k)=60880266316690586424 :=
  join p64CofactorGradeSlice 120 24 50718955597145961780 10161310719544624644 p64CofactorGradePrefix4 p64CofactorGrade5
private theorem p64CofactorGrade6 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (144+k))=10166569157760670500 := by
  decide +kernel
private theorem p64CofactorGradePrefix6 : (∑ k∈Finset.range 168,p64CofactorGradeSlice k)=71046835474451256924 :=
  join p64CofactorGradeSlice 144 24 60880266316690586424 10166569157760670500 p64CofactorGradePrefix5 p64CofactorGrade6
private theorem p64CofactorGrade7 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (168+k))=10171578270942235716 := by
  decide +kernel
private theorem p64CofactorGradePrefix7 : (∑ k∈Finset.range 192,p64CofactorGradeSlice k)=81218413745393492640 :=
  join p64CofactorGradeSlice 168 24 71046835474451256924 10171578270942235716 p64CofactorGradePrefix6 p64CofactorGrade7
private theorem p64CofactorGrade8 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (192+k))=10176337988391172452 := by
  decide +kernel
private theorem p64CofactorGradePrefix8 : (∑ k∈Finset.range 216,p64CofactorGradeSlice k)=91394751733784665092 :=
  join p64CofactorGradeSlice 192 24 81218413745393492640 10176337988391172452 p64CofactorGradePrefix7 p64CofactorGrade8
private theorem p64CofactorGrade9 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (216+k))=10180848239409332868 := by
  decide +kernel
private theorem p64CofactorGradePrefix9 : (∑ k∈Finset.range 240,p64CofactorGradeSlice k)=101575599973193997960 :=
  join p64CofactorGradeSlice 216 24 91394751733784665092 10180848239409332868 p64CofactorGradePrefix8 p64CofactorGrade9
private theorem p64CofactorGrade10 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (240+k))=10185108953298569124 := by
  decide +kernel
private theorem p64CofactorGradePrefix10 : (∑ k∈Finset.range 264,p64CofactorGradeSlice k)=111760708926492567084 :=
  join p64CofactorGradeSlice 240 24 101575599973193997960 10185108953298569124 p64CofactorGradePrefix9 p64CofactorGrade10
private theorem p64CofactorGrade11 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (264+k))=10189120059360733380 := by
  decide +kernel
private theorem p64CofactorGradePrefix11 : (∑ k∈Finset.range 288,p64CofactorGradeSlice k)=121949828985853300464 :=
  join p64CofactorGradeSlice 264 24 111760708926492567084 10189120059360733380 p64CofactorGradePrefix10 p64CofactorGrade11
private theorem p64CofactorGrade12 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (288+k))=10192881486897677796 := by
  decide +kernel
private theorem p64CofactorGradePrefix12 : (∑ k∈Finset.range 312,p64CofactorGradeSlice k)=132142710472750978260 :=
  join p64CofactorGradeSlice 288 24 121949828985853300464 10192881486897677796 p64CofactorGradePrefix11 p64CofactorGrade12
private theorem p64CofactorGrade13 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (312+k))=10196393165211254532 := by
  decide +kernel
private theorem p64CofactorGradePrefix13 : (∑ k∈Finset.range 336,p64CofactorGradeSlice k)=142339103637962232792 :=
  join p64CofactorGradeSlice 312 24 132142710472750978260 10196393165211254532 p64CofactorGradePrefix12 p64CofactorGrade13
private theorem p64CofactorGrade14 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (336+k))=10199655023603315748 := by
  decide +kernel
private theorem p64CofactorGradePrefix14 : (∑ k∈Finset.range 360,p64CofactorGradeSlice k)=152538758661565548540 :=
  join p64CofactorGradeSlice 336 24 142339103637962232792 10199655023603315748 p64CofactorGradePrefix13 p64CofactorGrade14
private theorem p64CofactorGrade15 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (360+k))=10202666991375713604 := by
  decide +kernel
private theorem p64CofactorGradePrefix15 : (∑ k∈Finset.range 384,p64CofactorGradeSlice k)=162741425652941262144 :=
  join p64CofactorGradeSlice 360 24 152538758661565548540 10202666991375713604 p64CofactorGradePrefix14 p64CofactorGrade15
private theorem p64CofactorGrade16 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (384+k))=10205428997830300260 := by
  decide +kernel
private theorem p64CofactorGradePrefix16 : (∑ k∈Finset.range 408,p64CofactorGradeSlice k)=172946854650771562404 :=
  join p64CofactorGradeSlice 384 24 162741425652941262144 10205428997830300260 p64CofactorGradePrefix15 p64CofactorGrade16
private theorem p64CofactorGrade17 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (408+k))=10207940972268927876 := by
  decide +kernel
private theorem p64CofactorGradePrefix17 : (∑ k∈Finset.range 432,p64CofactorGradeSlice k)=183154795623040490280 :=
  join p64CofactorGradeSlice 408 24 172946854650771562404 10207940972268927876 p64CofactorGradePrefix16 p64CofactorGrade17
private theorem p64CofactorGrade18 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (432+k))=10210202843993448612 := by
  decide +kernel
private theorem p64CofactorGradePrefix18 : (∑ k∈Finset.range 456,p64CofactorGradeSlice k)=193364998467033938892 :=
  join p64CofactorGradeSlice 432 24 183154795623040490280 10210202843993448612 p64CofactorGradePrefix17 p64CofactorGrade18
private theorem p64CofactorGrade19 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (456+k))=10212214542305714628 := by
  decide +kernel
private theorem p64CofactorGradePrefix19 : (∑ k∈Finset.range 480,p64CofactorGradeSlice k)=203577213009339653520 :=
  join p64CofactorGradeSlice 456 24 193364998467033938892 10212214542305714628 p64CofactorGradePrefix18 p64CofactorGrade19
private theorem p64CofactorGrade20 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (480+k))=10213975996507578084 := by
  decide +kernel
private theorem p64CofactorGradePrefix20 : (∑ k∈Finset.range 504,p64CofactorGradeSlice k)=213791189005847231604 :=
  join p64CofactorGradeSlice 480 24 203577213009339653520 10213975996507578084 p64CofactorGradePrefix19 p64CofactorGrade20
private theorem p64CofactorGrade21 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (504+k))=10215487135900891140 := by
  decide +kernel
private theorem p64CofactorGradePrefix21 : (∑ k∈Finset.range 528,p64CofactorGradeSlice k)=224006676141748122744 :=
  join p64CofactorGradeSlice 504 24 213791189005847231604 10215487135900891140 p64CofactorGradePrefix20 p64CofactorGrade21
private theorem p64CofactorGrade22 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (528+k))=10216747889787505956 := by
  decide +kernel
private theorem p64CofactorGradePrefix22 : (∑ k∈Finset.range 552,p64CofactorGradeSlice k)=234223424031535628700 :=
  join p64CofactorGradeSlice 528 24 224006676141748122744 10216747889787505956 p64CofactorGradePrefix21 p64CofactorGrade22
private theorem p64CofactorGrade23 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (552+k))=10217758187469274692 := by
  decide +kernel
private theorem p64CofactorGradePrefix23 : (∑ k∈Finset.range 576,p64CofactorGradeSlice k)=244441182219004903392 :=
  join p64CofactorGradeSlice 552 24 234223424031535628700 10217758187469274692 p64CofactorGradePrefix22 p64CofactorGrade23
private theorem p64CofactorGrade24 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (576+k))=10218517958248049508 := by
  decide +kernel
private theorem p64CofactorGradePrefix24 : (∑ k∈Finset.range 600,p64CofactorGradeSlice k)=254659700177252952900 :=
  join p64CofactorGradeSlice 576 24 244441182219004903392 10218517958248049508 p64CofactorGradePrefix23 p64CofactorGrade24
private theorem p64CofactorGrade25 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (600+k))=10219027131425682564 := by
  decide +kernel
private theorem p64CofactorGradePrefix25 : (∑ k∈Finset.range 624,p64CofactorGradeSlice k)=264878727308678635464 :=
  join p64CofactorGradeSlice 600 24 254659700177252952900 10219027131425682564 p64CofactorGradePrefix24 p64CofactorGrade25
private theorem p64CofactorGrade26 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (624+k))=10219285636304026020 := by
  decide +kernel
private theorem p64CofactorGradePrefix26 : (∑ k∈Finset.range 648,p64CofactorGradeSlice k)=275098012944982661484 :=
  join p64CofactorGradeSlice 624 24 264878727308678635464 10219285636304026020 p64CofactorGradePrefix25 p64CofactorGrade26
private theorem p64CofactorGrade27 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (648+k))=10219293402184932036 := by
  decide +kernel
private theorem p64CofactorGradePrefix27 : (∑ k∈Finset.range 672,p64CofactorGradeSlice k)=285317306347167593520 :=
  join p64CofactorGradeSlice 648 24 275098012944982661484 10219293402184932036 p64CofactorGradePrefix26 p64CofactorGrade27
private theorem p64CofactorGrade28 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (672+k))=10219050358370252772 := by
  decide +kernel
private theorem p64CofactorGradePrefix28 : (∑ k∈Finset.range 696,p64CofactorGradeSlice k)=295536356705537846292 :=
  join p64CofactorGradeSlice 672 24 285317306347167593520 10219050358370252772 p64CofactorGradePrefix27 p64CofactorGrade28
private theorem p64CofactorGrade29 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (696+k))=10218556434161840388 := by
  decide +kernel
private theorem p64CofactorGradePrefix29 : (∑ k∈Finset.range 720,p64CofactorGradeSlice k)=305754913139699686680 :=
  join p64CofactorGradeSlice 696 24 295536356705537846292 10218556434161840388 p64CofactorGradePrefix28 p64CofactorGrade29
private theorem p64CofactorGrade30 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (720+k))=10217811558861547044 := by
  decide +kernel
private theorem p64CofactorGradePrefix30 : (∑ k∈Finset.range 744,p64CofactorGradeSlice k)=315972724698561233724 :=
  join p64CofactorGradeSlice 720 24 305754913139699686680 10217811558861547044 p64CofactorGradePrefix29 p64CofactorGrade30
private theorem p64CofactorGrade31 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (744+k))=10216815661771224900 := by
  decide +kernel
private theorem p64CofactorGradePrefix31 : (∑ k∈Finset.range 768,p64CofactorGradeSlice k)=326189540360332458624 :=
  join p64CofactorGradeSlice 744 24 315972724698561233724 10216815661771224900 p64CofactorGradePrefix30 p64CofactorGrade31
private theorem p64CofactorGrade32 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (768+k))=10215568672192726116 := by
  decide +kernel
private theorem p64CofactorGradePrefix32 : (∑ k∈Finset.range 792,p64CofactorGradeSlice k)=336405109032525184740 :=
  join p64CofactorGradeSlice 768 24 326189540360332458624 10215568672192726116 p64CofactorGradePrefix31 p64CofactorGrade32
private theorem p64CofactorGrade33 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (792+k))=10214070519427902852 := by
  decide +kernel
private theorem p64CofactorGradePrefix33 : (∑ k∈Finset.range 816,p64CofactorGradeSlice k)=346619179551953087592 :=
  join p64CofactorGradeSlice 792 24 336405109032525184740 10214070519427902852 p64CofactorGradePrefix32 p64CofactorGrade33
private theorem p64CofactorGrade34 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (816+k))=10212321132778607268 := by
  decide +kernel
private theorem p64CofactorGradePrefix34 : (∑ k∈Finset.range 840,p64CofactorGradeSlice k)=356831500684731694860 :=
  join p64CofactorGradeSlice 816 24 346619179551953087592 10212321132778607268 p64CofactorGradePrefix33 p64CofactorGrade34
private theorem p64CofactorGrade35 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (840+k))=10210320441546691524 := by
  decide +kernel
private theorem p64CofactorGradePrefix35 : (∑ k∈Finset.range 864,p64CofactorGradeSlice k)=367041821126278386384 :=
  join p64CofactorGradeSlice 840 24 356831500684731694860 10210320441546691524 p64CofactorGradePrefix34 p64CofactorGrade35
private theorem p64CofactorGrade36 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (864+k))=10208068375034007780 := by
  decide +kernel
private theorem p64CofactorGradePrefix36 : (∑ k∈Finset.range 888,p64CofactorGradeSlice k)=377249889501312394164 :=
  join p64CofactorGradeSlice 864 24 367041821126278386384 10208068375034007780 p64CofactorGradePrefix35 p64CofactorGrade36
private theorem p64CofactorGrade37 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (888+k))=10205564862542408196 := by
  decide +kernel
private theorem p64CofactorGradePrefix37 : (∑ k∈Finset.range 912,p64CofactorGradeSlice k)=387455454363854802360 :=
  join p64CofactorGradeSlice 888 24 377249889501312394164 10205564862542408196 p64CofactorGradePrefix36 p64CofactorGrade37
private theorem p64CofactorGrade38 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (912+k))=10202809833373744932 := by
  decide +kernel
private theorem p64CofactorGradePrefix38 : (∑ k∈Finset.range 936,p64CofactorGradeSlice k)=397658264197228547292 :=
  join p64CofactorGradeSlice 912 24 387455454363854802360 10202809833373744932 p64CofactorGradePrefix37 p64CofactorGrade38
private theorem p64CofactorGrade39 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (936+k))=10199803216829870148 := by
  decide +kernel
private theorem p64CofactorGradePrefix39 : (∑ k∈Finset.range 960,p64CofactorGradeSlice k)=407858067414058417440 :=
  join p64CofactorGradeSlice 936 24 397658264197228547292 10199803216829870148 p64CofactorGradePrefix38 p64CofactorGrade39
private theorem p64CofactorGrade40 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (960+k))=10196544942212636004 := by
  decide +kernel
private theorem p64CofactorGradePrefix40 : (∑ k∈Finset.range 984,p64CofactorGradeSlice k)=418054612356271053444 :=
  join p64CofactorGradeSlice 960 24 407858067414058417440 10196544942212636004 p64CofactorGradePrefix39 p64CofactorGrade40
private theorem p64CofactorGrade41 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (984+k))=10193034938823894660 := by
  decide +kernel
private theorem p64CofactorGradePrefix41 : (∑ k∈Finset.range 1008,p64CofactorGradeSlice k)=428247647295094948104 :=
  join p64CofactorGradeSlice 984 24 418054612356271053444 10193034938823894660 p64CofactorGradePrefix40 p64CofactorGrade41
private theorem p64CofactorGrade42 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (1008+k))=10189273135965498276 := by
  decide +kernel
private theorem p64CofactorGradePrefix42 : (∑ k∈Finset.range 1032,p64CofactorGradeSlice k)=438436920431060446380 :=
  join p64CofactorGradeSlice 1008 24 428247647295094948104 10189273135965498276 p64CofactorGradePrefix41 p64CofactorGrade42
private theorem p64CofactorGrade43 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (1032+k))=10185259462939299012 := by
  decide +kernel
private theorem p64CofactorGradePrefix43 : (∑ k∈Finset.range 1056,p64CofactorGradeSlice k)=448622179893999745392 :=
  join p64CofactorGradeSlice 1032 24 438436920431060446380 10185259462939299012 p64CofactorGradePrefix42 p64CofactorGrade43
private theorem p64CofactorGrade44 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (1056+k))=10180993849047149028 := by
  decide +kernel
private theorem p64CofactorGradePrefix44 : (∑ k∈Finset.range 1080,p64CofactorGradeSlice k)=458803173743046894420 :=
  join p64CofactorGradeSlice 1056 24 448622179893999745392 10180993849047149028 p64CofactorGradePrefix43 p64CofactorGrade44
private theorem p64CofactorGrade45 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (1080+k))=10176476223590900484 := by
  decide +kernel
private theorem p64CofactorGradePrefix45 : (∑ k∈Finset.range 1104,p64CofactorGradeSlice k)=468979649966637794904 :=
  join p64CofactorGradeSlice 1080 24 458803173743046894420 10176476223590900484 p64CofactorGradePrefix44 p64CofactorGrade45
private theorem p64CofactorGrade46 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (1104+k))=10171706515872405540 := by
  decide +kernel
private theorem p64CofactorGradePrefix46 : (∑ k∈Finset.range 1128,p64CofactorGradeSlice k)=479151356482510200444 :=
  join p64CofactorGradeSlice 1104 24 468979649966637794904 10171706515872405540 p64CofactorGradePrefix45 p64CofactorGrade46
private theorem p64CofactorGrade47 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (1128+k))=10166684655193516356 := by
  decide +kernel
private theorem p64CofactorGradePrefix47 : (∑ k∈Finset.range 1152,p64CofactorGradeSlice k)=489318041137703716800 :=
  join p64CofactorGradeSlice 1128 24 479151356482510200444 10166684655193516356 p64CofactorGradePrefix46 p64CofactorGrade47
private theorem p64CofactorGrade48 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (1152+k))=10161410570856085092 := by
  decide +kernel
private theorem p64CofactorGradePrefix48 : (∑ k∈Finset.range 1176,p64CofactorGradeSlice k)=499479451708559801892 :=
  join p64CofactorGradeSlice 1152 24 489318041137703716800 10161410570856085092 p64CofactorGradePrefix47 p64CofactorGrade48
private theorem p64CofactorGrade49 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (1176+k))=10155885220785167188 := by
  decide +kernel
private theorem p64CofactorGradePrefix49 : (∑ k∈Finset.range 1200,p64CofactorGradeSlice k)=509635336929344969080 :=
  join p64CofactorGradeSlice 1176 24 499479451708559801892 10155885220785167188 p64CofactorGradePrefix48 p64CofactorGrade49
private theorem p64CofactorGrade50 : (∑ k∈Finset.range 24,p64CofactorGradeSlice (1200+k))=9938762904109777996 := by
  decide +kernel
private theorem p64CofactorGradePrefix50 : (∑ k∈Finset.range 1224,p64CofactorGradeSlice k)=519574099833454747076 :=
  join p64CofactorGradeSlice 1200 24 509635336929344969080 9938762904109777996 p64CofactorGradePrefix49 p64CofactorGrade50
private theorem p64CofactorGradeFast : fastGradedMoment 1048575 17844434535 1223 15584 213090 1 0=519574099833454747076 := p64CofactorGradePrefix50
private theorem p64CofactorGrade : gradedMoment 1048575 17844434535 1223 15584 213090 1 0=519574099833454747076 :=
  (fastGradedMoment_eq 1048575 17844434535 1223 15584 213090 1 0 (by decide)).trans p64CofactorGradeFast

private def p64CofactorPowerSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 17844434535 1223 15584 213090 k r 0 1
private theorem p64CofactorPower0 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (0+k))=1711547040064 := by
  decide +kernel
private theorem p64CofactorPowerPrefix0 : (∑ k∈Finset.range 24,p64CofactorPowerSlice k)=1711547040064 :=
  by simpa only [Nat.zero_add] using p64CofactorPower0
private theorem p64CofactorPower1 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (24+k))=11859219571936 := by
  decide +kernel
private theorem p64CofactorPowerPrefix1 : (∑ k∈Finset.range 48,p64CofactorPowerSlice k)=13570766612000 :=
  join p64CofactorPowerSlice 24 24 1711547040064 11859219571936 p64CofactorPowerPrefix0 p64CofactorPower1
private theorem p64CofactorPower2 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (48+k))=31770796878976 := by
  decide +kernel
private theorem p64CofactorPowerPrefix2 : (∑ k∈Finset.range 72,p64CofactorPowerSlice k)=45341563490976 :=
  join p64CofactorPowerSlice 48 24 13570766612000 31770796878976 p64CofactorPowerPrefix1 p64CofactorPower2
private theorem p64CofactorPower3 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (72+k))=61027689291808 := by
  decide +kernel
private theorem p64CofactorPowerPrefix3 : (∑ k∈Finset.range 96,p64CofactorPowerSlice k)=106369252782784 :=
  join p64CofactorPowerSlice 72 24 45341563490976 61027689291808 p64CofactorPowerPrefix2 p64CofactorPower3
private theorem p64CofactorPower4 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (96+k))=99211307141056 := by
  decide +kernel
private theorem p64CofactorPowerPrefix4 : (∑ k∈Finset.range 120,p64CofactorPowerSlice k)=205580559923840 :=
  join p64CofactorPowerSlice 96 24 106369252782784 99211307141056 p64CofactorPowerPrefix3 p64CofactorPower4
private theorem p64CofactorPower5 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (120+k))=145903060757344 := by
  decide +kernel
private theorem p64CofactorPowerPrefix5 : (∑ k∈Finset.range 144,p64CofactorPowerSlice k)=351483620681184 :=
  join p64CofactorPowerSlice 120 24 205580559923840 145903060757344 p64CofactorPowerPrefix4 p64CofactorPower5
private theorem p64CofactorPower6 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (144+k))=200684360471296 := by
  decide +kernel
private theorem p64CofactorPowerPrefix6 : (∑ k∈Finset.range 168,p64CofactorPowerSlice k)=552167981152480 :=
  join p64CofactorPowerSlice 144 24 351483620681184 200684360471296 p64CofactorPowerPrefix5 p64CofactorPower6
private theorem p64CofactorPower7 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (168+k))=263136616613536 := by
  decide +kernel
private theorem p64CofactorPowerPrefix7 : (∑ k∈Finset.range 192,p64CofactorPowerSlice k)=815304597766016 :=
  join p64CofactorPowerSlice 168 24 552167981152480 263136616613536 p64CofactorPowerPrefix6 p64CofactorPower7
private theorem p64CofactorPower8 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (192+k))=332841239514688 := by
  decide +kernel
private theorem p64CofactorPowerPrefix8 : (∑ k∈Finset.range 216,p64CofactorPowerSlice k)=1148145837280704 :=
  join p64CofactorPowerSlice 192 24 815304597766016 332841239514688 p64CofactorPowerPrefix7 p64CofactorPower8
private theorem p64CofactorPower9 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (216+k))=409379639505376 := by
  decide +kernel
private theorem p64CofactorPowerPrefix9 : (∑ k∈Finset.range 240,p64CofactorPowerSlice k)=1557525476786080 :=
  join p64CofactorPowerSlice 216 24 1148145837280704 409379639505376 p64CofactorPowerPrefix8 p64CofactorPower9
private theorem p64CofactorPower10 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (240+k))=492333226916224 := by
  decide +kernel
private theorem p64CofactorPowerPrefix10 : (∑ k∈Finset.range 264,p64CofactorPowerSlice k)=2049858703702304 :=
  join p64CofactorPowerSlice 240 24 1557525476786080 492333226916224 p64CofactorPowerPrefix9 p64CofactorPower10
private theorem p64CofactorPower11 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (264+k))=581283412077856 := by
  decide +kernel
private theorem p64CofactorPowerPrefix11 : (∑ k∈Finset.range 288,p64CofactorPowerSlice k)=2631142115780160 :=
  join p64CofactorPowerSlice 264 24 2049858703702304 581283412077856 p64CofactorPowerPrefix10 p64CofactorPower11
private theorem p64CofactorPower12 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (288+k))=675811605320896 := by
  decide +kernel
private theorem p64CofactorPowerPrefix12 : (∑ k∈Finset.range 312,p64CofactorPowerSlice k)=3306953721101056 :=
  join p64CofactorPowerSlice 288 24 2631142115780160 675811605320896 p64CofactorPowerPrefix11 p64CofactorPower12
private theorem p64CofactorPower13 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (312+k))=775499216975968 := by
  decide +kernel
private theorem p64CofactorPowerPrefix13 : (∑ k∈Finset.range 336,p64CofactorPowerSlice k)=4082452938077024 :=
  join p64CofactorPowerSlice 312 24 3306953721101056 775499216975968 p64CofactorPowerPrefix12 p64CofactorPower13
private theorem p64CofactorPower14 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (336+k))=879927657373696 := by
  decide +kernel
private theorem p64CofactorPowerPrefix14 : (∑ k∈Finset.range 360,p64CofactorPowerSlice k)=4962380595450720 :=
  join p64CofactorPowerSlice 336 24 4082452938077024 879927657373696 p64CofactorPowerPrefix13 p64CofactorPower14
private theorem p64CofactorPower15 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (360+k))=988678336844704 := by
  decide +kernel
private theorem p64CofactorPowerPrefix15 : (∑ k∈Finset.range 384,p64CofactorPowerSlice k)=5951058932295424 :=
  join p64CofactorPowerSlice 360 24 4962380595450720 988678336844704 p64CofactorPowerPrefix14 p64CofactorPower15
private theorem p64CofactorPower16 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (384+k))=1101332665719616 := by
  decide +kernel
private theorem p64CofactorPowerPrefix16 : (∑ k∈Finset.range 408,p64CofactorPowerSlice k)=7052391598015040 :=
  join p64CofactorPowerSlice 384 24 5951058932295424 1101332665719616 p64CofactorPowerPrefix15 p64CofactorPower16
private theorem p64CofactorPower17 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (408+k))=1217472054329056 := by
  decide +kernel
private theorem p64CofactorPowerPrefix17 : (∑ k∈Finset.range 432,p64CofactorPowerSlice k)=8269863652344096 :=
  join p64CofactorPowerSlice 408 24 7052391598015040 1217472054329056 p64CofactorPowerPrefix16 p64CofactorPower17
private theorem p64CofactorPower18 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (432+k))=1336677913003648 := by
  decide +kernel
private theorem p64CofactorPowerPrefix18 : (∑ k∈Finset.range 456,p64CofactorPowerSlice k)=9606541565347744 :=
  join p64CofactorPowerSlice 432 24 8269863652344096 1336677913003648 p64CofactorPowerPrefix17 p64CofactorPower18
private theorem p64CofactorPower19 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (456+k))=1458531652074016 := by
  decide +kernel
private theorem p64CofactorPowerPrefix19 : (∑ k∈Finset.range 480,p64CofactorPowerSlice k)=11065073217421760 :=
  join p64CofactorPowerSlice 456 24 9606541565347744 1458531652074016 p64CofactorPowerPrefix18 p64CofactorPower19
private theorem p64CofactorPower20 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (480+k))=1582614681870784 := by
  decide +kernel
private theorem p64CofactorPowerPrefix20 : (∑ k∈Finset.range 504,p64CofactorPowerSlice k)=12647687899292544 :=
  join p64CofactorPowerSlice 480 24 11065073217421760 1582614681870784 p64CofactorPowerPrefix19 p64CofactorPower20
private theorem p64CofactorPower21 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (504+k))=1708508412724576 := by
  decide +kernel
private theorem p64CofactorPowerPrefix21 : (∑ k∈Finset.range 528,p64CofactorPowerSlice k)=14356196312017120 :=
  join p64CofactorPowerSlice 504 24 12647687899292544 1708508412724576 p64CofactorPowerPrefix20 p64CofactorPower21
private theorem p64CofactorPower22 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (528+k))=1835794254966016 := by
  decide +kernel
private theorem p64CofactorPowerPrefix22 : (∑ k∈Finset.range 552,p64CofactorPowerSlice k)=16191990566983136 :=
  join p64CofactorPowerSlice 528 24 14356196312017120 1835794254966016 p64CofactorPowerPrefix21 p64CofactorPower22
private theorem p64CofactorPower23 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (552+k))=1964053618925728 := by
  decide +kernel
private theorem p64CofactorPowerPrefix23 : (∑ k∈Finset.range 576,p64CofactorPowerSlice k)=18156044185908864 :=
  join p64CofactorPowerSlice 552 24 16191990566983136 1964053618925728 p64CofactorPowerPrefix22 p64CofactorPower23
private theorem p64CofactorPower24 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (576+k))=2092867914934336 := by
  decide +kernel
private theorem p64CofactorPowerPrefix24 : (∑ k∈Finset.range 600,p64CofactorPowerSlice k)=20248912100843200 :=
  join p64CofactorPowerSlice 576 24 18156044185908864 2092867914934336 p64CofactorPowerPrefix23 p64CofactorPower24
private theorem p64CofactorPower25 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (600+k))=2221818553322464 := by
  decide +kernel
private theorem p64CofactorPowerPrefix25 : (∑ k∈Finset.range 624,p64CofactorPowerSlice k)=22470730654165664 :=
  join p64CofactorPowerSlice 600 24 20248912100843200 2221818553322464 p64CofactorPowerPrefix24 p64CofactorPower25
private theorem p64CofactorPower26 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (624+k))=2350486944420736 := by
  decide +kernel
private theorem p64CofactorPowerPrefix26 : (∑ k∈Finset.range 648,p64CofactorPowerSlice k)=24821217598586400 :=
  join p64CofactorPowerSlice 624 24 22470730654165664 2350486944420736 p64CofactorPowerPrefix25 p64CofactorPower26
private theorem p64CofactorPower27 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (648+k))=2478454498559776 := by
  decide +kernel
private theorem p64CofactorPowerPrefix27 : (∑ k∈Finset.range 672,p64CofactorPowerSlice k)=27299672097146176 :=
  join p64CofactorPowerSlice 648 24 24821217598586400 2478454498559776 p64CofactorPowerPrefix26 p64CofactorPower27
private theorem p64CofactorPower28 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (672+k))=2605302626070208 := by
  decide +kernel
private theorem p64CofactorPowerPrefix28 : (∑ k∈Finset.range 696,p64CofactorPowerSlice k)=29904974723216384 :=
  join p64CofactorPowerSlice 672 24 27299672097146176 2605302626070208 p64CofactorPowerPrefix27 p64CofactorPower28
private theorem p64CofactorPower29 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (696+k))=2730612737282656 := by
  decide +kernel
private theorem p64CofactorPowerPrefix29 : (∑ k∈Finset.range 720,p64CofactorPowerSlice k)=32635587460499040 :=
  join p64CofactorPowerSlice 696 24 29904974723216384 2730612737282656 p64CofactorPowerPrefix28 p64CofactorPower29
private theorem p64CofactorPower30 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (720+k))=2853966242527744 := by
  decide +kernel
private theorem p64CofactorPowerPrefix30 : (∑ k∈Finset.range 744,p64CofactorPowerSlice k)=35489553703026784 :=
  join p64CofactorPowerSlice 720 24 32635587460499040 2853966242527744 p64CofactorPowerPrefix29 p64CofactorPower30
private theorem p64CofactorPower31 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (744+k))=2974944552136096 := by
  decide +kernel
private theorem p64CofactorPowerPrefix31 : (∑ k∈Finset.range 768,p64CofactorPowerSlice k)=38464498255162880 :=
  join p64CofactorPowerSlice 744 24 35489553703026784 2974944552136096 p64CofactorPowerPrefix30 p64CofactorPower31
private theorem p64CofactorPower32 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (768+k))=3093129076438336 := by
  decide +kernel
private theorem p64CofactorPowerPrefix32 : (∑ k∈Finset.range 792,p64CofactorPowerSlice k)=41557627331601216 :=
  join p64CofactorPowerSlice 768 24 38464498255162880 3093129076438336 p64CofactorPowerPrefix31 p64CofactorPower32
private theorem p64CofactorPower33 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (792+k))=3208101225765088 := by
  decide +kernel
private theorem p64CofactorPowerPrefix33 : (∑ k∈Finset.range 816,p64CofactorPowerSlice k)=44765728557366304 :=
  join p64CofactorPowerSlice 792 24 41557627331601216 3208101225765088 p64CofactorPowerPrefix32 p64CofactorPower33
private theorem p64CofactorPower34 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (816+k))=3319442410446976 := by
  decide +kernel
private theorem p64CofactorPowerPrefix34 : (∑ k∈Finset.range 840,p64CofactorPowerSlice k)=48085170967813280 :=
  join p64CofactorPowerSlice 816 24 44765728557366304 3319442410446976 p64CofactorPowerPrefix33 p64CofactorPower34
private theorem p64CofactorPower35 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (840+k))=3426734040814624 := by
  decide +kernel
private theorem p64CofactorPowerPrefix35 : (∑ k∈Finset.range 864,p64CofactorPowerSlice k)=51511905008627904 :=
  join p64CofactorPowerSlice 840 24 48085170967813280 3426734040814624 p64CofactorPowerPrefix34 p64CofactorPower35
private theorem p64CofactorPower36 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (864+k))=3529557527198656 := by
  decide +kernel
private theorem p64CofactorPowerPrefix36 : (∑ k∈Finset.range 888,p64CofactorPowerSlice k)=55041462535826560 :=
  join p64CofactorPowerSlice 864 24 51511905008627904 3529557527198656 p64CofactorPowerPrefix35 p64CofactorPower36
private theorem p64CofactorPower37 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (888+k))=3627494279929696 := by
  decide +kernel
private theorem p64CofactorPowerPrefix37 : (∑ k∈Finset.range 912,p64CofactorPowerSlice k)=58668956815756256 :=
  join p64CofactorPowerSlice 888 24 55041462535826560 3627494279929696 p64CofactorPowerPrefix36 p64CofactorPower37
private theorem p64CofactorPower38 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (912+k))=3720125709338368 := by
  decide +kernel
private theorem p64CofactorPowerPrefix38 : (∑ k∈Finset.range 936,p64CofactorPowerSlice k)=62389082525094624 :=
  join p64CofactorPowerSlice 912 24 58668956815756256 3720125709338368 p64CofactorPowerPrefix37 p64CofactorPower38
private theorem p64CofactorPower39 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (936+k))=3807033225755296 := by
  decide +kernel
private theorem p64CofactorPowerPrefix39 : (∑ k∈Finset.range 960,p64CofactorPowerSlice k)=66196115750849920 :=
  join p64CofactorPowerSlice 936 24 62389082525094624 3807033225755296 p64CofactorPowerPrefix38 p64CofactorPower39
private theorem p64CofactorPower40 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (960+k))=3887798239511104 := by
  decide +kernel
private theorem p64CofactorPowerPrefix40 : (∑ k∈Finset.range 984,p64CofactorPowerSlice k)=70083913990361024 :=
  join p64CofactorPowerSlice 960 24 66196115750849920 3887798239511104 p64CofactorPowerPrefix39 p64CofactorPower40
private theorem p64CofactorPower41 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (984+k))=3962002160936416 := by
  decide +kernel
private theorem p64CofactorPowerPrefix41 : (∑ k∈Finset.range 1008,p64CofactorPowerSlice k)=74045916151297440 :=
  join p64CofactorPowerSlice 984 24 70083913990361024 3962002160936416 p64CofactorPowerPrefix40 p64CofactorPower41
private theorem p64CofactorPower42 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (1008+k))=4029226400361856 := by
  decide +kernel
private theorem p64CofactorPowerPrefix42 : (∑ k∈Finset.range 1032,p64CofactorPowerSlice k)=78075142551659296 :=
  join p64CofactorPowerSlice 1008 24 74045916151297440 4029226400361856 p64CofactorPowerPrefix41 p64CofactorPower42
private theorem p64CofactorPower43 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (1032+k))=4089052368118048 := by
  decide +kernel
private theorem p64CofactorPowerPrefix43 : (∑ k∈Finset.range 1056,p64CofactorPowerSlice k)=82164194919777344 :=
  join p64CofactorPowerSlice 1032 24 78075142551659296 4089052368118048 p64CofactorPowerPrefix42 p64CofactorPower43
private theorem p64CofactorPower44 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (1056+k))=4141061474535616 := by
  decide +kernel
private theorem p64CofactorPowerPrefix44 : (∑ k∈Finset.range 1080,p64CofactorPowerSlice k)=86305256394312960 :=
  join p64CofactorPowerSlice 1056 24 82164194919777344 4141061474535616 p64CofactorPowerPrefix43 p64CofactorPower44
private theorem p64CofactorPower45 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (1080+k))=4184835129945184 := by
  decide +kernel
private theorem p64CofactorPowerPrefix45 : (∑ k∈Finset.range 1104,p64CofactorPowerSlice k)=90490091524258144 :=
  join p64CofactorPowerSlice 1080 24 86305256394312960 4184835129945184 p64CofactorPowerPrefix44 p64CofactorPower45
private theorem p64CofactorPower46 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (1104+k))=4219954744677376 := by
  decide +kernel
private theorem p64CofactorPowerPrefix46 : (∑ k∈Finset.range 1128,p64CofactorPowerSlice k)=94710046268935520 :=
  join p64CofactorPowerSlice 1104 24 90490091524258144 4219954744677376 p64CofactorPowerPrefix45 p64CofactorPower46
private theorem p64CofactorPower47 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (1128+k))=4246001729062816 := by
  decide +kernel
private theorem p64CofactorPowerPrefix47 : (∑ k∈Finset.range 1152,p64CofactorPowerSlice k)=98956047997998336 :=
  join p64CofactorPowerSlice 1128 24 94710046268935520 4246001729062816 p64CofactorPowerPrefix46 p64CofactorPower47
private theorem p64CofactorPower48 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (1152+k))=4262557493432128 := by
  decide +kernel
private theorem p64CofactorPowerPrefix48 : (∑ k∈Finset.range 1176,p64CofactorPowerSlice k)=103218605491430464 :=
  join p64CofactorPowerSlice 1152 24 98956047997998336 4262557493432128 p64CofactorPowerPrefix47 p64CofactorPower48
private theorem p64CofactorPower49 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (1176+k))=4269276750706800 := by
  decide +kernel
private theorem p64CofactorPowerPrefix49 : (∑ k∈Finset.range 1200,p64CofactorPowerSlice k)=107487882242137264 :=
  join p64CofactorPowerSlice 1176 24 103218605491430464 4269276750706800 p64CofactorPowerPrefix48 p64CofactorPower49
private theorem p64CofactorPower50 : (∑ k∈Finset.range 24,p64CofactorPowerSlice (1200+k))=4180798933481756 := by
  decide +kernel
private theorem p64CofactorPowerPrefix50 : (∑ k∈Finset.range 1224,p64CofactorPowerSlice k)=111668681175619020 :=
  join p64CofactorPowerSlice 1200 24 107487882242137264 4180798933481756 p64CofactorPowerPrefix49 p64CofactorPower50
private theorem p64CofactorPowerFast : fastGradedMoment 1048575 17844434535 1223 15584 213090 0 1=111668681175619020 := p64CofactorPowerPrefix50
private theorem p64CofactorPower : gradedMoment 1048575 17844434535 1223 15584 213090 0 1=111668681175619020 :=
  (fastGradedMoment_eq 1048575 17844434535 1223 15584 213090 0 1 (by decide)).trans p64CofactorPowerFast

private def p64PrimaryMomentSlice (q : ℕ) : ℕ :=
  let n := 5840-q
  basic q n+(if q+1≤1224 then basic (q+1) n else 0)+
    (if q+2≤1224 then high q n (1224-q+1-2) else 0)
private theorem p64PrimaryMoment0 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (0+k))=4270277391906 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix0 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice k)=4270277391906 :=
  by simpa only [Nat.zero_add] using p64PrimaryMoment0
private theorem p64PrimaryMoment1 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (24+k))=4222597057170 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix1 : (∑ k∈Finset.range 48,p64PrimaryMomentSlice k)=8492874449076 :=
  join p64PrimaryMomentSlice 24 24 4270277391906 4222597057170 p64PrimaryMomentPrefix0 p64PrimaryMoment1
private theorem p64PrimaryMoment2 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (48+k))=4175192241666 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix2 : (∑ k∈Finset.range 72,p64PrimaryMomentSlice k)=12668066690742 :=
  join p64PrimaryMomentSlice 48 24 8492874449076 4175192241666 p64PrimaryMomentPrefix1 p64PrimaryMoment2
private theorem p64PrimaryMoment3 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (72+k))=4128062613618 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix3 : (∑ k∈Finset.range 96,p64PrimaryMomentSlice k)=16796129304360 :=
  join p64PrimaryMomentSlice 72 24 12668066690742 4128062613618 p64PrimaryMomentPrefix2 p64PrimaryMoment3
private theorem p64PrimaryMoment4 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (96+k))=4081207841250 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix4 : (∑ k∈Finset.range 120,p64PrimaryMomentSlice k)=20877337145610 :=
  join p64PrimaryMomentSlice 96 24 16796129304360 4081207841250 p64PrimaryMomentPrefix3 p64PrimaryMoment4
private theorem p64PrimaryMoment5 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (120+k))=4034627592786 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix5 : (∑ k∈Finset.range 144,p64PrimaryMomentSlice k)=24911964738396 :=
  join p64PrimaryMomentSlice 120 24 20877337145610 4034627592786 p64PrimaryMomentPrefix4 p64PrimaryMoment5
private theorem p64PrimaryMoment6 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (144+k))=3988321536450 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix6 : (∑ k∈Finset.range 168,p64PrimaryMomentSlice k)=28900286274846 :=
  join p64PrimaryMomentSlice 144 24 24911964738396 3988321536450 p64PrimaryMomentPrefix5 p64PrimaryMoment6
private theorem p64PrimaryMoment7 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (168+k))=3942289340466 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix7 : (∑ k∈Finset.range 192,p64PrimaryMomentSlice k)=32842575615312 :=
  join p64PrimaryMomentSlice 168 24 28900286274846 3942289340466 p64PrimaryMomentPrefix6 p64PrimaryMoment7
private theorem p64PrimaryMoment8 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (192+k))=3896530673058 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix8 : (∑ k∈Finset.range 216,p64PrimaryMomentSlice k)=36739106288370 :=
  join p64PrimaryMomentSlice 192 24 32842575615312 3896530673058 p64PrimaryMomentPrefix7 p64PrimaryMoment8
private theorem p64PrimaryMoment9 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (216+k))=3851045202450 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix9 : (∑ k∈Finset.range 240,p64PrimaryMomentSlice k)=40590151490820 :=
  join p64PrimaryMomentSlice 216 24 36739106288370 3851045202450 p64PrimaryMomentPrefix8 p64PrimaryMoment9
private theorem p64PrimaryMoment10 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (240+k))=3805832596866 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix10 : (∑ k∈Finset.range 264,p64PrimaryMomentSlice k)=44395984087686 :=
  join p64PrimaryMomentSlice 240 24 40590151490820 3805832596866 p64PrimaryMomentPrefix9 p64PrimaryMoment10
private theorem p64PrimaryMoment11 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (264+k))=3760892524530 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix11 : (∑ k∈Finset.range 288,p64PrimaryMomentSlice k)=48156876612216 :=
  join p64PrimaryMomentSlice 264 24 44395984087686 3760892524530 p64PrimaryMomentPrefix10 p64PrimaryMoment11
private theorem p64PrimaryMoment12 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (288+k))=3716224653666 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix12 : (∑ k∈Finset.range 312,p64PrimaryMomentSlice k)=51873101265882 :=
  join p64PrimaryMomentSlice 288 24 48156876612216 3716224653666 p64PrimaryMomentPrefix11 p64PrimaryMoment12
private theorem p64PrimaryMoment13 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (312+k))=3671828652498 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix13 : (∑ k∈Finset.range 336,p64PrimaryMomentSlice k)=55544929918380 :=
  join p64PrimaryMomentSlice 312 24 51873101265882 3671828652498 p64PrimaryMomentPrefix12 p64PrimaryMoment13
private theorem p64PrimaryMoment14 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (336+k))=3627704189250 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix14 : (∑ k∈Finset.range 360,p64PrimaryMomentSlice k)=59172634107630 :=
  join p64PrimaryMomentSlice 336 24 55544929918380 3627704189250 p64PrimaryMomentPrefix13 p64PrimaryMoment14
private theorem p64PrimaryMoment15 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (360+k))=3583850932146 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix15 : (∑ k∈Finset.range 384,p64PrimaryMomentSlice k)=62756485039776 :=
  join p64PrimaryMomentSlice 360 24 59172634107630 3583850932146 p64PrimaryMomentPrefix14 p64PrimaryMoment15
private theorem p64PrimaryMoment16 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (384+k))=3540268549410 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix16 : (∑ k∈Finset.range 408,p64PrimaryMomentSlice k)=66296753589186 :=
  join p64PrimaryMomentSlice 384 24 62756485039776 3540268549410 p64PrimaryMomentPrefix15 p64PrimaryMoment16
private theorem p64PrimaryMoment17 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (408+k))=3496956709266 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix17 : (∑ k∈Finset.range 432,p64PrimaryMomentSlice k)=69793710298452 :=
  join p64PrimaryMomentSlice 408 24 66296753589186 3496956709266 p64PrimaryMomentPrefix16 p64PrimaryMoment17
private theorem p64PrimaryMoment18 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (432+k))=3453915079938 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix18 : (∑ k∈Finset.range 456,p64PrimaryMomentSlice k)=73247625378390 :=
  join p64PrimaryMomentSlice 432 24 69793710298452 3453915079938 p64PrimaryMomentPrefix17 p64PrimaryMoment18
private theorem p64PrimaryMoment19 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (456+k))=3411143329650 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix19 : (∑ k∈Finset.range 480,p64PrimaryMomentSlice k)=76658768708040 :=
  join p64PrimaryMomentSlice 456 24 73247625378390 3411143329650 p64PrimaryMomentPrefix18 p64PrimaryMoment19
private theorem p64PrimaryMoment20 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (480+k))=3368641126626 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix20 : (∑ k∈Finset.range 504,p64PrimaryMomentSlice k)=80027409834666 :=
  join p64PrimaryMomentSlice 480 24 76658768708040 3368641126626 p64PrimaryMomentPrefix19 p64PrimaryMoment20
private theorem p64PrimaryMoment21 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (504+k))=3326408139090 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix21 : (∑ k∈Finset.range 528,p64PrimaryMomentSlice k)=83353817973756 :=
  join p64PrimaryMomentSlice 504 24 80027409834666 3326408139090 p64PrimaryMomentPrefix20 p64PrimaryMoment21
private theorem p64PrimaryMoment22 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (528+k))=3284444035266 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix22 : (∑ k∈Finset.range 552,p64PrimaryMomentSlice k)=86638262009022 :=
  join p64PrimaryMomentSlice 528 24 83353817973756 3284444035266 p64PrimaryMomentPrefix21 p64PrimaryMoment22
private theorem p64PrimaryMoment23 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (552+k))=3242748483378 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix23 : (∑ k∈Finset.range 576,p64PrimaryMomentSlice k)=89881010492400 :=
  join p64PrimaryMomentSlice 552 24 86638262009022 3242748483378 p64PrimaryMomentPrefix22 p64PrimaryMoment23
private theorem p64PrimaryMoment24 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (576+k))=3201321151650 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix24 : (∑ k∈Finset.range 600,p64PrimaryMomentSlice k)=93082331644050 :=
  join p64PrimaryMomentSlice 576 24 89881010492400 3201321151650 p64PrimaryMomentPrefix23 p64PrimaryMoment24
private theorem p64PrimaryMoment25 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (600+k))=3160161708306 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix25 : (∑ k∈Finset.range 624,p64PrimaryMomentSlice k)=96242493352356 :=
  join p64PrimaryMomentSlice 600 24 93082331644050 3160161708306 p64PrimaryMomentPrefix24 p64PrimaryMoment25
private theorem p64PrimaryMoment26 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (624+k))=3119269821570 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix26 : (∑ k∈Finset.range 648,p64PrimaryMomentSlice k)=99361763173926 :=
  join p64PrimaryMomentSlice 624 24 96242493352356 3119269821570 p64PrimaryMomentPrefix25 p64PrimaryMoment26
private theorem p64PrimaryMoment27 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (648+k))=3078645159666 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix27 : (∑ k∈Finset.range 672,p64PrimaryMomentSlice k)=102440408333592 :=
  join p64PrimaryMomentSlice 648 24 99361763173926 3078645159666 p64PrimaryMomentPrefix26 p64PrimaryMoment27
private theorem p64PrimaryMoment28 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (672+k))=3038287390818 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix28 : (∑ k∈Finset.range 696,p64PrimaryMomentSlice k)=105478695724410 :=
  join p64PrimaryMomentSlice 672 24 102440408333592 3038287390818 p64PrimaryMomentPrefix27 p64PrimaryMoment28
private theorem p64PrimaryMoment29 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (696+k))=2998196183250 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix29 : (∑ k∈Finset.range 720,p64PrimaryMomentSlice k)=108476891907660 :=
  join p64PrimaryMomentSlice 696 24 105478695724410 2998196183250 p64PrimaryMomentPrefix28 p64PrimaryMoment29
private theorem p64PrimaryMoment30 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (720+k))=2958371205186 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix30 : (∑ k∈Finset.range 744,p64PrimaryMomentSlice k)=111435263112846 :=
  join p64PrimaryMomentSlice 720 24 108476891907660 2958371205186 p64PrimaryMomentPrefix29 p64PrimaryMoment30
private theorem p64PrimaryMoment31 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (744+k))=2918812124850 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix31 : (∑ k∈Finset.range 768,p64PrimaryMomentSlice k)=114354075237696 :=
  join p64PrimaryMomentSlice 744 24 111435263112846 2918812124850 p64PrimaryMomentPrefix30 p64PrimaryMoment31
private theorem p64PrimaryMoment32 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (768+k))=2879518610466 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix32 : (∑ k∈Finset.range 792,p64PrimaryMomentSlice k)=117233593848162 :=
  join p64PrimaryMomentSlice 768 24 114354075237696 2879518610466 p64PrimaryMomentPrefix31 p64PrimaryMoment32
private theorem p64PrimaryMoment33 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (792+k))=2840490330258 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix33 : (∑ k∈Finset.range 816,p64PrimaryMomentSlice k)=120074084178420 :=
  join p64PrimaryMomentSlice 792 24 117233593848162 2840490330258 p64PrimaryMomentPrefix32 p64PrimaryMoment33
private theorem p64PrimaryMoment34 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (816+k))=2801726952450 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix34 : (∑ k∈Finset.range 840,p64PrimaryMomentSlice k)=122875811130870 :=
  join p64PrimaryMomentSlice 816 24 120074084178420 2801726952450 p64PrimaryMomentPrefix33 p64PrimaryMoment34
private theorem p64PrimaryMoment35 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (840+k))=2763228145266 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix35 : (∑ k∈Finset.range 864,p64PrimaryMomentSlice k)=125639039276136 :=
  join p64PrimaryMomentSlice 840 24 122875811130870 2763228145266 p64PrimaryMomentPrefix34 p64PrimaryMoment35
private theorem p64PrimaryMoment36 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (864+k))=2724993576930 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix36 : (∑ k∈Finset.range 888,p64PrimaryMomentSlice k)=128364032853066 :=
  join p64PrimaryMomentSlice 864 24 125639039276136 2724993576930 p64PrimaryMomentPrefix35 p64PrimaryMoment36
private theorem p64PrimaryMoment37 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (888+k))=2687022915666 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix37 : (∑ k∈Finset.range 912,p64PrimaryMomentSlice k)=131051055768732 :=
  join p64PrimaryMomentSlice 888 24 128364032853066 2687022915666 p64PrimaryMomentPrefix36 p64PrimaryMoment37
private theorem p64PrimaryMoment38 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (912+k))=2649315829698 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix38 : (∑ k∈Finset.range 936,p64PrimaryMomentSlice k)=133700371598430 :=
  join p64PrimaryMomentSlice 912 24 131051055768732 2649315829698 p64PrimaryMomentPrefix37 p64PrimaryMoment38
private theorem p64PrimaryMoment39 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (936+k))=2611871987250 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix39 : (∑ k∈Finset.range 960,p64PrimaryMomentSlice k)=136312243585680 :=
  join p64PrimaryMomentSlice 936 24 133700371598430 2611871987250 p64PrimaryMomentPrefix38 p64PrimaryMoment39
private theorem p64PrimaryMoment40 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (960+k))=2574691056546 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix40 : (∑ k∈Finset.range 984,p64PrimaryMomentSlice k)=138886934642226 :=
  join p64PrimaryMomentSlice 960 24 136312243585680 2574691056546 p64PrimaryMomentPrefix39 p64PrimaryMoment40
private theorem p64PrimaryMoment41 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (984+k))=2537772705810 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix41 : (∑ k∈Finset.range 1008,p64PrimaryMomentSlice k)=141424707348036 :=
  join p64PrimaryMomentSlice 984 24 138886934642226 2537772705810 p64PrimaryMomentPrefix40 p64PrimaryMoment41
private theorem p64PrimaryMoment42 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (1008+k))=2501116603266 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix42 : (∑ k∈Finset.range 1032,p64PrimaryMomentSlice k)=143925823951302 :=
  join p64PrimaryMomentSlice 1008 24 141424707348036 2501116603266 p64PrimaryMomentPrefix41 p64PrimaryMoment42
private theorem p64PrimaryMoment43 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (1032+k))=2464722417138 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix43 : (∑ k∈Finset.range 1056,p64PrimaryMomentSlice k)=146390546368440 :=
  join p64PrimaryMomentSlice 1032 24 143925823951302 2464722417138 p64PrimaryMomentPrefix42 p64PrimaryMoment43
private theorem p64PrimaryMoment44 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (1056+k))=2428589815650 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix44 : (∑ k∈Finset.range 1080,p64PrimaryMomentSlice k)=148819136184090 :=
  join p64PrimaryMomentSlice 1056 24 146390546368440 2428589815650 p64PrimaryMomentPrefix43 p64PrimaryMoment44
private theorem p64PrimaryMoment45 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (1080+k))=2392718467026 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix45 : (∑ k∈Finset.range 1104,p64PrimaryMomentSlice k)=151211854651116 :=
  join p64PrimaryMomentSlice 1080 24 148819136184090 2392718467026 p64PrimaryMomentPrefix44 p64PrimaryMoment45
private theorem p64PrimaryMoment46 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (1104+k))=2357108039490 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix46 : (∑ k∈Finset.range 1128,p64PrimaryMomentSlice k)=153568962690606 :=
  join p64PrimaryMomentSlice 1104 24 151211854651116 2357108039490 p64PrimaryMomentPrefix45 p64PrimaryMoment46
private theorem p64PrimaryMoment47 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (1128+k))=2321758201266 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix47 : (∑ k∈Finset.range 1152,p64PrimaryMomentSlice k)=155890720891872 :=
  join p64PrimaryMomentSlice 1128 24 153568962690606 2321758201266 p64PrimaryMomentPrefix46 p64PrimaryMoment47
private theorem p64PrimaryMoment48 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (1152+k))=2286668620578 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix48 : (∑ k∈Finset.range 1176,p64PrimaryMomentSlice k)=158177389512450 :=
  join p64PrimaryMomentSlice 1152 24 155890720891872 2286668620578 p64PrimaryMomentPrefix47 p64PrimaryMoment48
private theorem p64PrimaryMoment49 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (1176+k))=2251838965650 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix49 : (∑ k∈Finset.range 1200,p64PrimaryMomentSlice k)=160429228478100 :=
  join p64PrimaryMomentSlice 1176 24 158177389512450 2251838965650 p64PrimaryMomentPrefix48 p64PrimaryMoment49
private theorem p64PrimaryMoment50 : (∑ k∈Finset.range 24,p64PrimaryMomentSlice (1200+k))=2217268904706 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix50 : (∑ k∈Finset.range 1224,p64PrimaryMomentSlice k)=162646497382806 :=
  join p64PrimaryMomentSlice 1200 24 160429228478100 2217268904706 p64PrimaryMomentPrefix49 p64PrimaryMoment50
private theorem p64PrimaryMoment51 : (∑ k∈Finset.range 1,p64PrimaryMomentSlice (1224+k))=45828058824 := by
  decide +kernel
private theorem p64PrimaryMomentPrefix51 : (∑ k∈Finset.range 1225,p64PrimaryMomentSlice k)=162692325441630 :=
  join p64PrimaryMomentSlice 1224 1 162646497382806 45828058824 p64PrimaryMomentPrefix50 p64PrimaryMoment51
private theorem p64PrimaryMoment : localMoment 5840 1224=162692325441630 := p64PrimaryMomentPrefix51
private theorem p64PrimaryRank : rankKerD 5840 1224=37696837980 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def p64AuxiliaryMomentSlice (q : ℕ) : ℕ :=
  let n := 5838-q
  basic q n+(if q+1≤1223 then basic (q+1) n else 0)+
    (if q+2≤1223 then high q n (1223-q+1-2) else 0)
private theorem p64AuxiliaryMoment0 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (0+k))=4265311078010 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix0 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice k)=4265311078010 :=
  by simpa only [Nat.zero_add] using p64AuxiliaryMoment0
private theorem p64AuxiliaryMoment1 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (24+k))=4217667789290 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix1 : (∑ k∈Finset.range 48,p64AuxiliaryMomentSlice k)=8482978867300 :=
  join p64AuxiliaryMomentSlice 24 24 4265311078010 4217667789290 p64AuxiliaryMomentPrefix0 p64AuxiliaryMoment1
private theorem p64AuxiliaryMoment2 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (48+k))=4170299909210 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix2 : (∑ k∈Finset.range 72,p64AuxiliaryMomentSlice k)=12653278776510 :=
  join p64AuxiliaryMomentSlice 48 24 8482978867300 4170299909210 p64AuxiliaryMomentPrefix1 p64AuxiliaryMoment2
private theorem p64AuxiliaryMoment3 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (72+k))=4123207105994 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix3 : (∑ k∈Finset.range 96,p64AuxiliaryMomentSlice k)=16776485882504 :=
  join p64AuxiliaryMomentSlice 72 24 12653278776510 4123207105994 p64AuxiliaryMomentPrefix2 p64AuxiliaryMoment3
private theorem p64AuxiliaryMoment4 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (96+k))=4076389047866 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix4 : (∑ k∈Finset.range 120,p64AuxiliaryMomentSlice k)=20852874930370 :=
  join p64AuxiliaryMomentSlice 96 24 16776485882504 4076389047866 p64AuxiliaryMomentPrefix3 p64AuxiliaryMoment4
private theorem p64AuxiliaryMoment5 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (120+k))=4029845403050 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix5 : (∑ k∈Finset.range 144,p64AuxiliaryMomentSlice k)=24882720333420 :=
  join p64AuxiliaryMomentSlice 120 24 20852874930370 4029845403050 p64AuxiliaryMomentPrefix4 p64AuxiliaryMoment5
private theorem p64AuxiliaryMoment6 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (144+k))=3983575839770 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix6 : (∑ k∈Finset.range 168,p64AuxiliaryMomentSlice k)=28866296173190 :=
  join p64AuxiliaryMomentSlice 144 24 24882720333420 3983575839770 p64AuxiliaryMomentPrefix5 p64AuxiliaryMoment6
private theorem p64AuxiliaryMoment7 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (168+k))=3937580026250 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix7 : (∑ k∈Finset.range 192,p64AuxiliaryMomentSlice k)=32803876199440 :=
  join p64AuxiliaryMomentSlice 168 24 28866296173190 3937580026250 p64AuxiliaryMomentPrefix6 p64AuxiliaryMoment7
private theorem p64AuxiliaryMoment8 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (192+k))=3891857630714 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix8 : (∑ k∈Finset.range 216,p64AuxiliaryMomentSlice k)=36695733830154 :=
  join p64AuxiliaryMomentSlice 192 24 32803876199440 3891857630714 p64AuxiliaryMomentPrefix7 p64AuxiliaryMoment8
private theorem p64AuxiliaryMoment9 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (216+k))=3846408321386 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix9 : (∑ k∈Finset.range 240,p64AuxiliaryMomentSlice k)=40542142151540 :=
  join p64AuxiliaryMomentSlice 216 24 36695733830154 3846408321386 p64AuxiliaryMomentPrefix8 p64AuxiliaryMoment9
private theorem p64AuxiliaryMoment10 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (240+k))=3801231766490 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix10 : (∑ k∈Finset.range 264,p64AuxiliaryMomentSlice k)=44343373918030 :=
  join p64AuxiliaryMomentSlice 240 24 40542142151540 3801231766490 p64AuxiliaryMomentPrefix9 p64AuxiliaryMoment10
private theorem p64AuxiliaryMoment11 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (264+k))=3756327634250 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix11 : (∑ k∈Finset.range 288,p64AuxiliaryMomentSlice k)=48099701552280 :=
  join p64AuxiliaryMomentSlice 264 24 44343373918030 3756327634250 p64AuxiliaryMomentPrefix10 p64AuxiliaryMoment11
private theorem p64AuxiliaryMoment12 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (288+k))=3711695592890 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix12 : (∑ k∈Finset.range 312,p64AuxiliaryMomentSlice k)=51811397145170 :=
  join p64AuxiliaryMomentSlice 288 24 48099701552280 3711695592890 p64AuxiliaryMomentPrefix11 p64AuxiliaryMoment12
private theorem p64AuxiliaryMoment13 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (312+k))=3667335310634 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix13 : (∑ k∈Finset.range 336,p64AuxiliaryMomentSlice k)=55478732455804 :=
  join p64AuxiliaryMomentSlice 312 24 51811397145170 3667335310634 p64AuxiliaryMomentPrefix12 p64AuxiliaryMoment13
private theorem p64AuxiliaryMoment14 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (336+k))=3623246455706 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix14 : (∑ k∈Finset.range 360,p64AuxiliaryMomentSlice k)=59101978911510 :=
  join p64AuxiliaryMomentSlice 336 24 55478732455804 3623246455706 p64AuxiliaryMomentPrefix13 p64AuxiliaryMoment14
private theorem p64AuxiliaryMoment15 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (360+k))=3579428696330 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix15 : (∑ k∈Finset.range 384,p64AuxiliaryMomentSlice k)=62681407607840 :=
  join p64AuxiliaryMomentSlice 360 24 59101978911510 3579428696330 p64AuxiliaryMomentPrefix14 p64AuxiliaryMoment15
private theorem p64AuxiliaryMoment16 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (384+k))=3535881700730 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix16 : (∑ k∈Finset.range 408,p64AuxiliaryMomentSlice k)=66217289308570 :=
  join p64AuxiliaryMomentSlice 384 24 62681407607840 3535881700730 p64AuxiliaryMomentPrefix15 p64AuxiliaryMoment16
private theorem p64AuxiliaryMoment17 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (408+k))=3492605137130 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix17 : (∑ k∈Finset.range 432,p64AuxiliaryMomentSlice k)=69709894445700 :=
  join p64AuxiliaryMomentSlice 408 24 66217289308570 3492605137130 p64AuxiliaryMomentPrefix16 p64AuxiliaryMoment17
private theorem p64AuxiliaryMoment18 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (432+k))=3449598673754 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix18 : (∑ k∈Finset.range 456,p64AuxiliaryMomentSlice k)=73159493119454 :=
  join p64AuxiliaryMomentSlice 432 24 69709894445700 3449598673754 p64AuxiliaryMomentPrefix17 p64AuxiliaryMoment18
private theorem p64AuxiliaryMoment19 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (456+k))=3406861978826 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix19 : (∑ k∈Finset.range 480,p64AuxiliaryMomentSlice k)=76566355098280 :=
  join p64AuxiliaryMomentSlice 456 24 73159493119454 3406861978826 p64AuxiliaryMomentPrefix18 p64AuxiliaryMoment19
private theorem p64AuxiliaryMoment20 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (480+k))=3364394720570 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix20 : (∑ k∈Finset.range 504,p64AuxiliaryMomentSlice k)=79930749818850 :=
  join p64AuxiliaryMomentSlice 480 24 76566355098280 3364394720570 p64AuxiliaryMomentPrefix19 p64AuxiliaryMoment20
private theorem p64AuxiliaryMoment21 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (504+k))=3322196567210 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix21 : (∑ k∈Finset.range 528,p64AuxiliaryMomentSlice k)=83252946386060 :=
  join p64AuxiliaryMomentSlice 504 24 79930749818850 3322196567210 p64AuxiliaryMomentPrefix20 p64AuxiliaryMoment21
private theorem p64AuxiliaryMoment22 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (528+k))=3280267186970 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix22 : (∑ k∈Finset.range 552,p64AuxiliaryMomentSlice k)=86533213573030 :=
  join p64AuxiliaryMomentSlice 528 24 83252946386060 3280267186970 p64AuxiliaryMomentPrefix21 p64AuxiliaryMoment22
private theorem p64AuxiliaryMoment23 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (552+k))=3238606248074 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix23 : (∑ k∈Finset.range 576,p64AuxiliaryMomentSlice k)=89771819821104 :=
  join p64AuxiliaryMomentSlice 552 24 86533213573030 3238606248074 p64AuxiliaryMomentPrefix22 p64AuxiliaryMoment23
private theorem p64AuxiliaryMoment24 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (576+k))=3197213418746 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix24 : (∑ k∈Finset.range 600,p64AuxiliaryMomentSlice k)=92969033239850 :=
  join p64AuxiliaryMomentSlice 576 24 89771819821104 3197213418746 p64AuxiliaryMomentPrefix23 p64AuxiliaryMoment24
private theorem p64AuxiliaryMoment25 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (600+k))=3156088367210 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix25 : (∑ k∈Finset.range 624,p64AuxiliaryMomentSlice k)=96125121607060 :=
  join p64AuxiliaryMomentSlice 600 24 92969033239850 3156088367210 p64AuxiliaryMomentPrefix24 p64AuxiliaryMoment25
private theorem p64AuxiliaryMoment26 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (624+k))=3115230761690 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix26 : (∑ k∈Finset.range 648,p64AuxiliaryMomentSlice k)=99240352368750 :=
  join p64AuxiliaryMomentSlice 624 24 96125121607060 3115230761690 p64AuxiliaryMomentPrefix25 p64AuxiliaryMoment26
private theorem p64AuxiliaryMoment27 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (648+k))=3074640270410 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix27 : (∑ k∈Finset.range 672,p64AuxiliaryMomentSlice k)=102314992639160 :=
  join p64AuxiliaryMomentSlice 648 24 99240352368750 3074640270410 p64AuxiliaryMomentPrefix26 p64AuxiliaryMoment27
private theorem p64AuxiliaryMoment28 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (672+k))=3034316561594 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix28 : (∑ k∈Finset.range 696,p64AuxiliaryMomentSlice k)=105349309200754 :=
  join p64AuxiliaryMomentSlice 672 24 102314992639160 3034316561594 p64AuxiliaryMomentPrefix27 p64AuxiliaryMoment28
private theorem p64AuxiliaryMoment29 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (696+k))=2994259303466 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix29 : (∑ k∈Finset.range 720,p64AuxiliaryMomentSlice k)=108343568504220 :=
  join p64AuxiliaryMomentSlice 696 24 105349309200754 2994259303466 p64AuxiliaryMomentPrefix28 p64AuxiliaryMoment29
private theorem p64AuxiliaryMoment30 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (720+k))=2954468164250 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix30 : (∑ k∈Finset.range 744,p64AuxiliaryMomentSlice k)=111298036668470 :=
  join p64AuxiliaryMomentSlice 720 24 108343568504220 2954468164250 p64AuxiliaryMomentPrefix29 p64AuxiliaryMoment30
private theorem p64AuxiliaryMoment31 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (744+k))=2914942812170 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix31 : (∑ k∈Finset.range 768,p64AuxiliaryMomentSlice k)=114212979480640 :=
  join p64AuxiliaryMomentSlice 744 24 111298036668470 2914942812170 p64AuxiliaryMomentPrefix30 p64AuxiliaryMoment31
private theorem p64AuxiliaryMoment32 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (768+k))=2875682915450 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix32 : (∑ k∈Finset.range 792,p64AuxiliaryMomentSlice k)=117088662396090 :=
  join p64AuxiliaryMomentSlice 768 24 114212979480640 2875682915450 p64AuxiliaryMomentPrefix31 p64AuxiliaryMoment32
private theorem p64AuxiliaryMoment33 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (792+k))=2836688142314 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix33 : (∑ k∈Finset.range 816,p64AuxiliaryMomentSlice k)=119925350538404 :=
  join p64AuxiliaryMomentSlice 792 24 117088662396090 2836688142314 p64AuxiliaryMomentPrefix32 p64AuxiliaryMoment33
private theorem p64AuxiliaryMoment34 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (816+k))=2797958160986 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix34 : (∑ k∈Finset.range 840,p64AuxiliaryMomentSlice k)=122723308699390 :=
  join p64AuxiliaryMomentSlice 816 24 119925350538404 2797958160986 p64AuxiliaryMomentPrefix33 p64AuxiliaryMoment34
private theorem p64AuxiliaryMoment35 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (840+k))=2759492639690 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix35 : (∑ k∈Finset.range 864,p64AuxiliaryMomentSlice k)=125482801339080 :=
  join p64AuxiliaryMomentSlice 840 24 122723308699390 2759492639690 p64AuxiliaryMomentPrefix34 p64AuxiliaryMoment35
private theorem p64AuxiliaryMoment36 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (864+k))=2721291246650 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix36 : (∑ k∈Finset.range 888,p64AuxiliaryMomentSlice k)=128204092585730 :=
  join p64AuxiliaryMomentSlice 864 24 125482801339080 2721291246650 p64AuxiliaryMomentPrefix35 p64AuxiliaryMoment36
private theorem p64AuxiliaryMoment37 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (888+k))=2683353650090 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix37 : (∑ k∈Finset.range 912,p64AuxiliaryMomentSlice k)=130887446235820 :=
  join p64AuxiliaryMomentSlice 888 24 128204092585730 2683353650090 p64AuxiliaryMomentPrefix36 p64AuxiliaryMoment37
private theorem p64AuxiliaryMoment38 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (912+k))=2645679518234 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix38 : (∑ k∈Finset.range 936,p64AuxiliaryMomentSlice k)=133533125754054 :=
  join p64AuxiliaryMomentSlice 912 24 130887446235820 2645679518234 p64AuxiliaryMomentPrefix37 p64AuxiliaryMoment38
private theorem p64AuxiliaryMoment39 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (936+k))=2608268519306 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix39 : (∑ k∈Finset.range 960,p64AuxiliaryMomentSlice k)=136141394273360 :=
  join p64AuxiliaryMomentSlice 936 24 133533125754054 2608268519306 p64AuxiliaryMomentPrefix38 p64AuxiliaryMoment39
private theorem p64AuxiliaryMoment40 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (960+k))=2571120321530 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix40 : (∑ k∈Finset.range 984,p64AuxiliaryMomentSlice k)=138712514594890 :=
  join p64AuxiliaryMomentSlice 960 24 136141394273360 2571120321530 p64AuxiliaryMomentPrefix39 p64AuxiliaryMoment40
private theorem p64AuxiliaryMoment41 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (984+k))=2534234593130 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix41 : (∑ k∈Finset.range 1008,p64AuxiliaryMomentSlice k)=141246749188020 :=
  join p64AuxiliaryMomentSlice 984 24 138712514594890 2534234593130 p64AuxiliaryMomentPrefix40 p64AuxiliaryMoment41
private theorem p64AuxiliaryMoment42 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (1008+k))=2497611002330 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix42 : (∑ k∈Finset.range 1032,p64AuxiliaryMomentSlice k)=143744360190350 :=
  join p64AuxiliaryMomentSlice 1008 24 141246749188020 2497611002330 p64AuxiliaryMomentPrefix41 p64AuxiliaryMoment42
private theorem p64AuxiliaryMoment43 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (1032+k))=2461249217354 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix43 : (∑ k∈Finset.range 1056,p64AuxiliaryMomentSlice k)=146205609407704 :=
  join p64AuxiliaryMomentSlice 1032 24 143744360190350 2461249217354 p64AuxiliaryMomentPrefix42 p64AuxiliaryMoment43
private theorem p64AuxiliaryMoment44 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (1056+k))=2425148906426 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix44 : (∑ k∈Finset.range 1080,p64AuxiliaryMomentSlice k)=148630758314130 :=
  join p64AuxiliaryMomentSlice 1056 24 146205609407704 2425148906426 p64AuxiliaryMomentPrefix43 p64AuxiliaryMoment44
private theorem p64AuxiliaryMoment45 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (1080+k))=2389309737770 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix45 : (∑ k∈Finset.range 1104,p64AuxiliaryMomentSlice k)=151020068051900 :=
  join p64AuxiliaryMomentSlice 1080 24 148630758314130 2389309737770 p64AuxiliaryMomentPrefix44 p64AuxiliaryMoment45
private theorem p64AuxiliaryMoment46 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (1104+k))=2353731379610 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix46 : (∑ k∈Finset.range 1128,p64AuxiliaryMomentSlice k)=153373799431510 :=
  join p64AuxiliaryMomentSlice 1104 24 151020068051900 2353731379610 p64AuxiliaryMomentPrefix45 p64AuxiliaryMoment46
private theorem p64AuxiliaryMoment47 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (1128+k))=2318413500170 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix47 : (∑ k∈Finset.range 1152,p64AuxiliaryMomentSlice k)=155692212931680 :=
  join p64AuxiliaryMomentSlice 1128 24 153373799431510 2318413500170 p64AuxiliaryMomentPrefix46 p64AuxiliaryMoment47
private theorem p64AuxiliaryMoment48 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (1152+k))=2283355767674 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix48 : (∑ k∈Finset.range 1176,p64AuxiliaryMomentSlice k)=157975568699354 :=
  join p64AuxiliaryMomentSlice 1152 24 155692212931680 2283355767674 p64AuxiliaryMomentPrefix47 p64AuxiliaryMoment48
private theorem p64AuxiliaryMoment49 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (1176+k))=2248557850346 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix49 : (∑ k∈Finset.range 1200,p64AuxiliaryMomentSlice k)=160224126549700 :=
  join p64AuxiliaryMomentSlice 1176 24 157975568699354 2248557850346 p64AuxiliaryMomentPrefix48 p64AuxiliaryMoment49
private theorem p64AuxiliaryMoment50 : (∑ k∈Finset.range 24,p64AuxiliaryMomentSlice (1200+k))=2168245252780 := by
  decide +kernel
private theorem p64AuxiliaryMomentPrefix50 : (∑ k∈Finset.range 1224,p64AuxiliaryMomentSlice k)=162392371802480 :=
  join p64AuxiliaryMomentSlice 1200 24 160224126549700 2168245252780 p64AuxiliaryMomentPrefix49 p64AuxiliaryMoment50
private theorem p64AuxiliaryMoment : localMoment 5838 1223=162392371802480 := p64AuxiliaryMomentPrefix50
private theorem p64AuxiliaryRank : rankKerD 5838 1223=37642044663 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel


abbrev auxSeed (q : ℕ) : ℕ := 4760000000*q
abbrev finalSeed (q : ℕ) : ℕ := (4760129744:ℕ)*q

private theorem p64_literal (q H h : ℕ) (hq : q=1 ∨ q=2)
    (ht : H≤106*q) (hh : 5*q+h≤H) :
    2097152*(37696837980*(auxSeed q+1)+2427648*(auxSeed q+1224*H+1))+
      86089195113817388*(auxSeed q-H+1)+q*520472589494095462342+h*112047476914862308+2097152*(q*162392371802480) <
    86209196230684651*(auxSeed q+1)+2097152*(37642044663*(auxSeed q-H+1))+
      q*519574099833454747076+h*111668681175619020+2097152*(q*162692325441630) := by
  have hT : H≤auxSeed q := by unfold auxSeed; omega
  have zt : (H:ℤ)≤106*(q:ℤ) := by exact_mod_cast ht
  have zh : 5*(q:ℤ)+h≤H := by exact_mod_cast hh
  have zq : (1:ℤ)≤q := by omega
  apply Int.ofNat_lt.mp
  push_cast [Nat.cast_sub hT]
  linarith only [zt,zh,zq]

theorem p64_endpoint (q H h : ℕ) (hq : q=1 ∨ q=2)
    (ht : H≤106*q) (hh : 5*q+h≤H) :
    EndpointFee 2097152 1048575 17849944535 5510000 1224 q (auxSeed q) H 5840 436 15588 213090 h :=
  receipts 2097152 1048575 17849944535 5510000 1224 q (auxSeed q) H 5840 436 15588 213090 h
    17844434535 1223 5838 15584 (by decide) (by decide) (by decide) (by decide)
    (sv:=86209196230684651) (cv:=86089195113817388) (sg:=520472589494095462342) (cg:=519574099833454747076) (sp:=112047476914862308) (cp:=111668681175619020) (rp:=37696837980) (ra:=37642044663) (pm:=162692325441630) (am:=162392371802480)
    p64SourceSize p64SourceGrade p64SourcePower p64CofactorSize
    p64CofactorGrade p64CofactorPower p64PrimaryMoment p64PrimaryRank
    p64AuxiliaryMoment p64AuxiliaryRank (p64_literal q H h hq ht hh)
end ProximityPrize.SubmissionBinaryLower.B6407ShearedP64
