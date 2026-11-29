import ProximityPrize.SubmissionBinaryLower.ZeroP0P64Numbers06407
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

-- merged module ZeroMiddleLiteral6407
section Merged_ZeroMiddleLiteral6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500

theorem low_literal (q H h : ℕ) (hq : q=1 ∨ q=2)
    (ht : H≤106*q) (hh : 5*q+h≤H) :
    2097152*(10828521279*(37300000*q+1)+1512720*(37300000*q+1278*H+1))+
      26416034036780575*(37300000*q-H+1)+q*93624548927876277884+h*136163789805505470+2097152*(q*27968356091209) <
    26464691379164486*(37300000*q+1)+2097152*(10806834237*(37300000*q-H+1))+
      q*93399726355525369615+h*135716251298628948+2097152*(q*28042847918401) := by
  have hT : H≤37300000*q := by omega
  have zt : (H:ℤ)≤106*(q:ℤ) := by exact_mod_cast ht
  have zh : 5*(q:ℤ)+h≤H := by exact_mod_cast hh
  have zq : (1:ℤ)≤q := by omega
  apply Int.ofNat_lt.mp
  push_cast [Nat.cast_sub hT]
  linarith only [zt,zh,zq]

theorem mid_literal (q H h : ℕ) (hq : q=1 ∨ q=2)
    (ht : H≤106*q) (hh : 5*q+h≤H) :
    2097152*(364662925*(5100000*q+1)+146900*(5100000*q+450*H+1))+
      885996220587695*(5100000*q-H+1)+q*998410691584810928+h*1468856649918728+2097152*(q*299658689352) <
    891017764716722*(5100000*q+1)+2097152*(362415849*(5100000*q-H+1))+
      q*991012962334209405+h*1453600919876105+2097152*(q*302135499600) := by
  have hT : H≤5100000*q := by omega
  have zt : (H:ℤ)≤106*(q:ℤ) := by exact_mod_cast ht
  have zh : 5*(q:ℤ)+h≤H := by exact_mod_cast hh
  have zq : (1:ℤ)≤q := by omega
  apply Int.ofNat_lt.mp
  push_cast [Nat.cast_sub hT]
  linarith only [zt,zh,zq]

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle

end Merged_ZeroMiddleLiteral6407

-- merged module ZeroMiddleNumbers6407
section Merged_ZeroMiddleNumbers6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle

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

private def lowSourceSizeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityShear 1048575 10028060239 1278 8120 96127 k r
private theorem lowSourceSize0 : (∑ k∈Finset.range 24,lowSourceSizeSlice (0+k))=561205213772504 := by
  decide +kernel
private theorem lowSourceSizePrefix0 : (∑ k∈Finset.range 24,lowSourceSizeSlice k)=561205213772504 :=
  by simpa only [Nat.zero_add] using lowSourceSize0
private theorem lowSourceSize1 : (∑ k∈Finset.range 24,lowSourceSizeSlice (24+k))=558752094139928 := by
  decide +kernel
private theorem lowSourceSizePrefix1 : (∑ k∈Finset.range 48,lowSourceSizeSlice k)=1119957307912432 :=
  join lowSourceSizeSlice 24 24 561205213772504 558752094139928 lowSourceSizePrefix0 lowSourceSize1
private theorem lowSourceSize2 : (∑ k∈Finset.range 24,lowSourceSizeSlice (48+k))=556298310077528 := by
  decide +kernel
private theorem lowSourceSizePrefix2 : (∑ k∈Finset.range 72,lowSourceSizeSlice k)=1676255617989960 :=
  join lowSourceSizeSlice 48 24 1119957307912432 556298310077528 lowSourceSizePrefix1 lowSourceSize2
private theorem lowSourceSize3 : (∑ k∈Finset.range 24,lowSourceSizeSlice (72+k))=553843861585304 := by
  decide +kernel
private theorem lowSourceSizePrefix3 : (∑ k∈Finset.range 96,lowSourceSizeSlice k)=2230099479575264 :=
  join lowSourceSizeSlice 72 24 1676255617989960 553843861585304 lowSourceSizePrefix2 lowSourceSize3
private theorem lowSourceSize4 : (∑ k∈Finset.range 24,lowSourceSizeSlice (96+k))=551388748663256 := by
  decide +kernel
private theorem lowSourceSizePrefix4 : (∑ k∈Finset.range 120,lowSourceSizeSlice k)=2781488228238520 :=
  join lowSourceSizeSlice 96 24 2230099479575264 551388748663256 lowSourceSizePrefix3 lowSourceSize4
private theorem lowSourceSize5 : (∑ k∈Finset.range 24,lowSourceSizeSlice (120+k))=548932971311384 := by
  decide +kernel
private theorem lowSourceSizePrefix5 : (∑ k∈Finset.range 144,lowSourceSizeSlice k)=3330421199549904 :=
  join lowSourceSizeSlice 120 24 2781488228238520 548932971311384 lowSourceSizePrefix4 lowSourceSize5
private theorem lowSourceSize6 : (∑ k∈Finset.range 24,lowSourceSizeSlice (144+k))=546476529529688 := by
  decide +kernel
private theorem lowSourceSizePrefix6 : (∑ k∈Finset.range 168,lowSourceSizeSlice k)=3876897729079592 :=
  join lowSourceSizeSlice 144 24 3330421199549904 546476529529688 lowSourceSizePrefix5 lowSourceSize6
private theorem lowSourceSize7 : (∑ k∈Finset.range 24,lowSourceSizeSlice (168+k))=544019423318168 := by
  decide +kernel
private theorem lowSourceSizePrefix7 : (∑ k∈Finset.range 192,lowSourceSizeSlice k)=4420917152397760 :=
  join lowSourceSizeSlice 168 24 3876897729079592 544019423318168 lowSourceSizePrefix6 lowSourceSize7
private theorem lowSourceSize8 : (∑ k∈Finset.range 24,lowSourceSizeSlice (192+k))=541561652676824 := by
  decide +kernel
private theorem lowSourceSizePrefix8 : (∑ k∈Finset.range 216,lowSourceSizeSlice k)=4962478805074584 :=
  join lowSourceSizeSlice 192 24 4420917152397760 541561652676824 lowSourceSizePrefix7 lowSourceSize8
private theorem lowSourceSize9 : (∑ k∈Finset.range 24,lowSourceSizeSlice (216+k))=539103217605656 := by
  decide +kernel
private theorem lowSourceSizePrefix9 : (∑ k∈Finset.range 240,lowSourceSizeSlice k)=5501582022680240 :=
  join lowSourceSizeSlice 216 24 4962478805074584 539103217605656 lowSourceSizePrefix8 lowSourceSize9
private theorem lowSourceSize10 : (∑ k∈Finset.range 24,lowSourceSizeSlice (240+k))=536644118104664 := by
  decide +kernel
private theorem lowSourceSizePrefix10 : (∑ k∈Finset.range 264,lowSourceSizeSlice k)=6038226140784904 :=
  join lowSourceSizeSlice 240 24 5501582022680240 536644118104664 lowSourceSizePrefix9 lowSourceSize10
private theorem lowSourceSize11 : (∑ k∈Finset.range 24,lowSourceSizeSlice (264+k))=534184354173848 := by
  decide +kernel
private theorem lowSourceSizePrefix11 : (∑ k∈Finset.range 288,lowSourceSizeSlice k)=6572410494958752 :=
  join lowSourceSizeSlice 264 24 6038226140784904 534184354173848 lowSourceSizePrefix10 lowSourceSize11
private theorem lowSourceSize12 : (∑ k∈Finset.range 24,lowSourceSizeSlice (288+k))=531723925813208 := by
  decide +kernel
private theorem lowSourceSizePrefix12 : (∑ k∈Finset.range 312,lowSourceSizeSlice k)=7104134420771960 :=
  join lowSourceSizeSlice 288 24 6572410494958752 531723925813208 lowSourceSizePrefix11 lowSourceSize12
private theorem lowSourceSize13 : (∑ k∈Finset.range 24,lowSourceSizeSlice (312+k))=529262833022744 := by
  decide +kernel
private theorem lowSourceSizePrefix13 : (∑ k∈Finset.range 336,lowSourceSizeSlice k)=7633397253794704 :=
  join lowSourceSizeSlice 312 24 7104134420771960 529262833022744 lowSourceSizePrefix12 lowSourceSize13
private theorem lowSourceSize14 : (∑ k∈Finset.range 24,lowSourceSizeSlice (336+k))=526801075802456 := by
  decide +kernel
private theorem lowSourceSizePrefix14 : (∑ k∈Finset.range 360,lowSourceSizeSlice k)=8160198329597160 :=
  join lowSourceSizeSlice 336 24 7633397253794704 526801075802456 lowSourceSizePrefix13 lowSourceSize14
private theorem lowSourceSize15 : (∑ k∈Finset.range 24,lowSourceSizeSlice (360+k))=524338654152344 := by
  decide +kernel
private theorem lowSourceSizePrefix15 : (∑ k∈Finset.range 384,lowSourceSizeSlice k)=8684536983749504 :=
  join lowSourceSizeSlice 360 24 8160198329597160 524338654152344 lowSourceSizePrefix14 lowSourceSize15
private theorem lowSourceSize16 : (∑ k∈Finset.range 24,lowSourceSizeSlice (384+k))=521875568072408 := by
  decide +kernel
private theorem lowSourceSizePrefix16 : (∑ k∈Finset.range 408,lowSourceSizeSlice k)=9206412551821912 :=
  join lowSourceSizeSlice 384 24 8684536983749504 521875568072408 lowSourceSizePrefix15 lowSourceSize16
private theorem lowSourceSize17 : (∑ k∈Finset.range 24,lowSourceSizeSlice (408+k))=519411817562648 := by
  decide +kernel
private theorem lowSourceSizePrefix17 : (∑ k∈Finset.range 432,lowSourceSizeSlice k)=9725824369384560 :=
  join lowSourceSizeSlice 408 24 9206412551821912 519411817562648 lowSourceSizePrefix16 lowSourceSize17
private theorem lowSourceSize18 : (∑ k∈Finset.range 24,lowSourceSizeSlice (432+k))=516947402623064 := by
  decide +kernel
private theorem lowSourceSizePrefix18 : (∑ k∈Finset.range 456,lowSourceSizeSlice k)=10242771772007624 :=
  join lowSourceSizeSlice 432 24 9725824369384560 516947402623064 lowSourceSizePrefix17 lowSourceSize18
private theorem lowSourceSize19 : (∑ k∈Finset.range 24,lowSourceSizeSlice (456+k))=514482323253656 := by
  decide +kernel
private theorem lowSourceSizePrefix19 : (∑ k∈Finset.range 480,lowSourceSizeSlice k)=10757254095261280 :=
  join lowSourceSizeSlice 456 24 10242771772007624 514482323253656 lowSourceSizePrefix18 lowSourceSize19
private theorem lowSourceSize20 : (∑ k∈Finset.range 24,lowSourceSizeSlice (480+k))=512016579454424 := by
  decide +kernel
private theorem lowSourceSizePrefix20 : (∑ k∈Finset.range 504,lowSourceSizeSlice k)=11269270674715704 :=
  join lowSourceSizeSlice 480 24 10757254095261280 512016579454424 lowSourceSizePrefix19 lowSourceSize20
private theorem lowSourceSize21 : (∑ k∈Finset.range 24,lowSourceSizeSlice (504+k))=509550171225368 := by
  decide +kernel
private theorem lowSourceSizePrefix21 : (∑ k∈Finset.range 528,lowSourceSizeSlice k)=11778820845941072 :=
  join lowSourceSizeSlice 504 24 11269270674715704 509550171225368 lowSourceSizePrefix20 lowSourceSize21
private theorem lowSourceSize22 : (∑ k∈Finset.range 24,lowSourceSizeSlice (528+k))=507083098566488 := by
  decide +kernel
private theorem lowSourceSizePrefix22 : (∑ k∈Finset.range 552,lowSourceSizeSlice k)=12285903944507560 :=
  join lowSourceSizeSlice 528 24 11778820845941072 507083098566488 lowSourceSizePrefix21 lowSourceSize22
private theorem lowSourceSize23 : (∑ k∈Finset.range 24,lowSourceSizeSlice (552+k))=504615361477784 := by
  decide +kernel
private theorem lowSourceSizePrefix23 : (∑ k∈Finset.range 576,lowSourceSizeSlice k)=12790519305985344 :=
  join lowSourceSizeSlice 552 24 12285903944507560 504615361477784 lowSourceSizePrefix22 lowSourceSize23
private theorem lowSourceSize24 : (∑ k∈Finset.range 24,lowSourceSizeSlice (576+k))=502146959959256 := by
  decide +kernel
private theorem lowSourceSizePrefix24 : (∑ k∈Finset.range 600,lowSourceSizeSlice k)=13292666265944600 :=
  join lowSourceSizeSlice 576 24 12790519305985344 502146959959256 lowSourceSizePrefix23 lowSourceSize24
private theorem lowSourceSize25 : (∑ k∈Finset.range 24,lowSourceSizeSlice (600+k))=499677894010904 := by
  decide +kernel
private theorem lowSourceSizePrefix25 : (∑ k∈Finset.range 624,lowSourceSizeSlice k)=13792344159955504 :=
  join lowSourceSizeSlice 600 24 13292666265944600 499677894010904 lowSourceSizePrefix24 lowSourceSize25
private theorem lowSourceSize26 : (∑ k∈Finset.range 24,lowSourceSizeSlice (624+k))=497208163632728 := by
  decide +kernel
private theorem lowSourceSizePrefix26 : (∑ k∈Finset.range 648,lowSourceSizeSlice k)=14289552323588232 :=
  join lowSourceSizeSlice 624 24 13792344159955504 497208163632728 lowSourceSizePrefix25 lowSourceSize26
private theorem lowSourceSize27 : (∑ k∈Finset.range 24,lowSourceSizeSlice (648+k))=494737768824728 := by
  decide +kernel
private theorem lowSourceSizePrefix27 : (∑ k∈Finset.range 672,lowSourceSizeSlice k)=14784290092412960 :=
  join lowSourceSizeSlice 648 24 14289552323588232 494737768824728 lowSourceSizePrefix26 lowSourceSize27
private theorem lowSourceSize28 : (∑ k∈Finset.range 24,lowSourceSizeSlice (672+k))=492266709586904 := by
  decide +kernel
private theorem lowSourceSizePrefix28 : (∑ k∈Finset.range 696,lowSourceSizeSlice k)=15276556801999864 :=
  join lowSourceSizeSlice 672 24 14784290092412960 492266709586904 lowSourceSizePrefix27 lowSourceSize28
private theorem lowSourceSize29 : (∑ k∈Finset.range 24,lowSourceSizeSlice (696+k))=489794985919256 := by
  decide +kernel
private theorem lowSourceSizePrefix29 : (∑ k∈Finset.range 720,lowSourceSizeSlice k)=15766351787919120 :=
  join lowSourceSizeSlice 696 24 15276556801999864 489794985919256 lowSourceSizePrefix28 lowSourceSize29
private theorem lowSourceSize30 : (∑ k∈Finset.range 24,lowSourceSizeSlice (720+k))=487322597821784 := by
  decide +kernel
private theorem lowSourceSizePrefix30 : (∑ k∈Finset.range 744,lowSourceSizeSlice k)=16253674385740904 :=
  join lowSourceSizeSlice 720 24 15766351787919120 487322597821784 lowSourceSizePrefix29 lowSourceSize30
private theorem lowSourceSize31 : (∑ k∈Finset.range 24,lowSourceSizeSlice (744+k))=484849545294488 := by
  decide +kernel
private theorem lowSourceSizePrefix31 : (∑ k∈Finset.range 768,lowSourceSizeSlice k)=16738523931035392 :=
  join lowSourceSizeSlice 744 24 16253674385740904 484849545294488 lowSourceSizePrefix30 lowSourceSize31
private theorem lowSourceSize32 : (∑ k∈Finset.range 24,lowSourceSizeSlice (768+k))=482375828337368 := by
  decide +kernel
private theorem lowSourceSizePrefix32 : (∑ k∈Finset.range 792,lowSourceSizeSlice k)=17220899759372760 :=
  join lowSourceSizeSlice 768 24 16738523931035392 482375828337368 lowSourceSizePrefix31 lowSourceSize32
private theorem lowSourceSize33 : (∑ k∈Finset.range 24,lowSourceSizeSlice (792+k))=479901446950424 := by
  decide +kernel
private theorem lowSourceSizePrefix33 : (∑ k∈Finset.range 816,lowSourceSizeSlice k)=17700801206323184 :=
  join lowSourceSizeSlice 792 24 17220899759372760 479901446950424 lowSourceSizePrefix32 lowSourceSize33
private theorem lowSourceSize34 : (∑ k∈Finset.range 24,lowSourceSizeSlice (816+k))=477426401133656 := by
  decide +kernel
private theorem lowSourceSizePrefix34 : (∑ k∈Finset.range 840,lowSourceSizeSlice k)=18178227607456840 :=
  join lowSourceSizeSlice 816 24 17700801206323184 477426401133656 lowSourceSizePrefix33 lowSourceSize34
private theorem lowSourceSize35 : (∑ k∈Finset.range 24,lowSourceSizeSlice (840+k))=474950690887064 := by
  decide +kernel
private theorem lowSourceSizePrefix35 : (∑ k∈Finset.range 864,lowSourceSizeSlice k)=18653178298343904 :=
  join lowSourceSizeSlice 840 24 18178227607456840 474950690887064 lowSourceSizePrefix34 lowSourceSize35
private theorem lowSourceSize36 : (∑ k∈Finset.range 24,lowSourceSizeSlice (864+k))=472474316210648 := by
  decide +kernel
private theorem lowSourceSizePrefix36 : (∑ k∈Finset.range 888,lowSourceSizeSlice k)=19125652614554552 :=
  join lowSourceSizeSlice 864 24 18653178298343904 472474316210648 lowSourceSizePrefix35 lowSourceSize36
private theorem lowSourceSize37 : (∑ k∈Finset.range 24,lowSourceSizeSlice (888+k))=469997277104408 := by
  decide +kernel
private theorem lowSourceSizePrefix37 : (∑ k∈Finset.range 912,lowSourceSizeSlice k)=19595649891658960 :=
  join lowSourceSizeSlice 888 24 19125652614554552 469997277104408 lowSourceSizePrefix36 lowSourceSize37
private theorem lowSourceSize38 : (∑ k∈Finset.range 24,lowSourceSizeSlice (912+k))=467519573568344 := by
  decide +kernel
private theorem lowSourceSizePrefix38 : (∑ k∈Finset.range 936,lowSourceSizeSlice k)=20063169465227304 :=
  join lowSourceSizeSlice 912 24 19595649891658960 467519573568344 lowSourceSizePrefix37 lowSourceSize38
private theorem lowSourceSize39 : (∑ k∈Finset.range 24,lowSourceSizeSlice (936+k))=465041205602456 := by
  decide +kernel
private theorem lowSourceSizePrefix39 : (∑ k∈Finset.range 960,lowSourceSizeSlice k)=20528210670829760 :=
  join lowSourceSizeSlice 936 24 20063169465227304 465041205602456 lowSourceSizePrefix38 lowSourceSize39
private theorem lowSourceSize40 : (∑ k∈Finset.range 24,lowSourceSizeSlice (960+k))=462562173206744 := by
  decide +kernel
private theorem lowSourceSizePrefix40 : (∑ k∈Finset.range 984,lowSourceSizeSlice k)=20990772844036504 :=
  join lowSourceSizeSlice 960 24 20528210670829760 462562173206744 lowSourceSizePrefix39 lowSourceSize40
private theorem lowSourceSize41 : (∑ k∈Finset.range 24,lowSourceSizeSlice (984+k))=460082476381208 := by
  decide +kernel
private theorem lowSourceSizePrefix41 : (∑ k∈Finset.range 1008,lowSourceSizeSlice k)=21450855320417712 :=
  join lowSourceSizeSlice 984 24 20990772844036504 460082476381208 lowSourceSizePrefix40 lowSourceSize41
private theorem lowSourceSize42 : (∑ k∈Finset.range 24,lowSourceSizeSlice (1008+k))=457602115125848 := by
  decide +kernel
private theorem lowSourceSizePrefix42 : (∑ k∈Finset.range 1032,lowSourceSizeSlice k)=21908457435543560 :=
  join lowSourceSizeSlice 1008 24 21450855320417712 457602115125848 lowSourceSizePrefix41 lowSourceSize42
private theorem lowSourceSize43 : (∑ k∈Finset.range 24,lowSourceSizeSlice (1032+k))=455121089440664 := by
  decide +kernel
private theorem lowSourceSizePrefix43 : (∑ k∈Finset.range 1056,lowSourceSizeSlice k)=22363578524984224 :=
  join lowSourceSizeSlice 1032 24 21908457435543560 455121089440664 lowSourceSizePrefix42 lowSourceSize43
private theorem lowSourceSize44 : (∑ k∈Finset.range 24,lowSourceSizeSlice (1056+k))=452639399325656 := by
  decide +kernel
private theorem lowSourceSizePrefix44 : (∑ k∈Finset.range 1080,lowSourceSizeSlice k)=22816217924309880 :=
  join lowSourceSizeSlice 1056 24 22363578524984224 452639399325656 lowSourceSizePrefix43 lowSourceSize44
private theorem lowSourceSize45 : (∑ k∈Finset.range 24,lowSourceSizeSlice (1080+k))=450157044780824 := by
  decide +kernel
private theorem lowSourceSizePrefix45 : (∑ k∈Finset.range 1104,lowSourceSizeSlice k)=23266374969090704 :=
  join lowSourceSizeSlice 1080 24 22816217924309880 450157044780824 lowSourceSizePrefix44 lowSourceSize45
private theorem lowSourceSize46 : (∑ k∈Finset.range 24,lowSourceSizeSlice (1104+k))=447674025806168 := by
  decide +kernel
private theorem lowSourceSizePrefix46 : (∑ k∈Finset.range 1128,lowSourceSizeSlice k)=23714048994896872 :=
  join lowSourceSizeSlice 1104 24 23266374969090704 447674025806168 lowSourceSizePrefix45 lowSourceSize46
private theorem lowSourceSize47 : (∑ k∈Finset.range 24,lowSourceSizeSlice (1128+k))=445190342401688 := by
  decide +kernel
private theorem lowSourceSizePrefix47 : (∑ k∈Finset.range 1152,lowSourceSizeSlice k)=24159239337298560 :=
  join lowSourceSizeSlice 1128 24 23714048994896872 445190342401688 lowSourceSizePrefix46 lowSourceSize47
private theorem lowSourceSize48 : (∑ k∈Finset.range 24,lowSourceSizeSlice (1152+k))=442705994567384 := by
  decide +kernel
private theorem lowSourceSizePrefix48 : (∑ k∈Finset.range 1176,lowSourceSizeSlice k)=24601945331865944 :=
  join lowSourceSizeSlice 1152 24 24159239337298560 442705994567384 lowSourceSizePrefix47 lowSourceSize48
private theorem lowSourceSize49 : (∑ k∈Finset.range 24,lowSourceSizeSlice (1176+k))=440220982303256 := by
  decide +kernel
private theorem lowSourceSizePrefix49 : (∑ k∈Finset.range 1200,lowSourceSizeSlice k)=25042166314169200 :=
  join lowSourceSizeSlice 1176 24 24601945331865944 440220982303256 lowSourceSizePrefix48 lowSourceSize49
private theorem lowSourceSize50 : (∑ k∈Finset.range 24,lowSourceSizeSlice (1200+k))=437735305609304 := by
  decide +kernel
private theorem lowSourceSizePrefix50 : (∑ k∈Finset.range 1224,lowSourceSizeSlice k)=25479901619778504 :=
  join lowSourceSizeSlice 1200 24 25042166314169200 437735305609304 lowSourceSizePrefix49 lowSourceSize50
private theorem lowSourceSize51 : (∑ k∈Finset.range 24,lowSourceSizeSlice (1224+k))=435248964485528 := by
  decide +kernel
private theorem lowSourceSizePrefix51 : (∑ k∈Finset.range 1248,lowSourceSizeSlice k)=25915150584264032 :=
  join lowSourceSizeSlice 1224 24 25479901619778504 435248964485528 lowSourceSizePrefix50 lowSourceSize51
private theorem lowSourceSize52 : (∑ k∈Finset.range 24,lowSourceSizeSlice (1248+k))=432761958931928 := by
  decide +kernel
private theorem lowSourceSizePrefix52 : (∑ k∈Finset.range 1272,lowSourceSizeSlice k)=26347912543195960 :=
  join lowSourceSizeSlice 1248 24 25915150584264032 432761958931928 lowSourceSizePrefix51 lowSourceSize52
private theorem lowSourceSize53 : (∑ k∈Finset.range 7,lowSourceSizeSlice (1272+k))=116778835968526 := by
  decide +kernel
private theorem lowSourceSizePrefix53 : (∑ k∈Finset.range 1279,lowSourceSizeSlice k)=26464691379164486 :=
  join lowSourceSizeSlice 1272 7 26347912543195960 116778835968526 lowSourceSizePrefix52 lowSourceSize53
private theorem lowSourceSizeFast : fastShearCount 1048575 10028060239 1278 8120 96127=26464691379164486 := lowSourceSizePrefix53
private theorem lowSourceSize : shearCount 1048575 10028060239 1278 8120 96127=26464691379164486 :=
  (fastShearCount_eq 1048575 10028060239 1278 8120 96127 (by decide)).trans lowSourceSizeFast

private def lowSourceGradeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 10028060239 1278 8120 96127 k r 1 0
private theorem lowSourceGrade0 : (∑ k∈Finset.range 24,lowSourceGradeSlice (0+k))=1723340486630704324 := by
  decide +kernel
private theorem lowSourceGradePrefix0 : (∑ k∈Finset.range 24,lowSourceGradeSlice k)=1723340486630704324 :=
  by simpa only [Nat.zero_add] using lowSourceGrade0
private theorem lowSourceGrade1 : (∑ k∈Finset.range 24,lowSourceGradeSlice (24+k))=1726759970361886948 := by
  decide +kernel
private theorem lowSourceGradePrefix1 : (∑ k∈Finset.range 48,lowSourceGradeSlice k)=3450100456992591272 :=
  join lowSourceGradeSlice 24 24 1723340486630704324 1726759970361886948 lowSourceGradePrefix0 lowSourceGrade1
private theorem lowSourceGrade2 : (∑ k∈Finset.range 24,lowSourceGradeSlice (48+k))=1730056293234219268 := by
  decide +kernel
private theorem lowSourceGradePrefix2 : (∑ k∈Finset.range 72,lowSourceGradeSlice k)=5180156750226810540 :=
  join lowSourceGradeSlice 48 24 3450100456992591272 1730056293234219268 lowSourceGradePrefix1 lowSourceGrade2
private theorem lowSourceGrade3 : (∑ k∈Finset.range 24,lowSourceGradeSlice (72+k))=1733229423355069732 := by
  decide +kernel
private theorem lowSourceGradePrefix3 : (∑ k∈Finset.range 96,lowSourceGradeSlice k)=6913386173581880272 :=
  join lowSourceGradeSlice 72 24 5180156750226810540 1733229423355069732 lowSourceGradePrefix2 lowSourceGrade3
private theorem lowSourceGrade4 : (∑ k∈Finset.range 24,lowSourceGradeSlice (96+k))=1736279328831806788 := by
  decide +kernel
private theorem lowSourceGradePrefix4 : (∑ k∈Finset.range 120,lowSourceGradeSlice k)=8649665502413687060 :=
  join lowSourceGradeSlice 96 24 6913386173581880272 1736279328831806788 lowSourceGradePrefix3 lowSourceGrade4
private theorem lowSourceGrade5 : (∑ k∈Finset.range 24,lowSourceGradeSlice (120+k))=1739205977771798884 := by
  decide +kernel
private theorem lowSourceGradePrefix5 : (∑ k∈Finset.range 144,lowSourceGradeSlice k)=10388871480185485944 :=
  join lowSourceGradeSlice 120 24 8649665502413687060 1739205977771798884 lowSourceGradePrefix4 lowSourceGrade5
private theorem lowSourceGrade6 : (∑ k∈Finset.range 24,lowSourceGradeSlice (144+k))=1742009338282414468 := by
  decide +kernel
private theorem lowSourceGradePrefix6 : (∑ k∈Finset.range 168,lowSourceGradeSlice k)=12130880818467900412 :=
  join lowSourceGradeSlice 144 24 10388871480185485944 1742009338282414468 lowSourceGradePrefix5 lowSourceGrade6
private theorem lowSourceGrade7 : (∑ k∈Finset.range 24,lowSourceGradeSlice (168+k))=1744689378471021988 := by
  decide +kernel
private theorem lowSourceGradePrefix7 : (∑ k∈Finset.range 192,lowSourceGradeSlice k)=13875570196938922400 :=
  join lowSourceGradeSlice 168 24 12130880818467900412 1744689378471021988 lowSourceGradePrefix6 lowSourceGrade7
private theorem lowSourceGrade8 : (∑ k∈Finset.range 24,lowSourceGradeSlice (192+k))=1747246066444989892 := by
  decide +kernel
private theorem lowSourceGradePrefix8 : (∑ k∈Finset.range 216,lowSourceGradeSlice k)=15622816263383912292 :=
  join lowSourceGradeSlice 192 24 13875570196938922400 1747246066444989892 lowSourceGradePrefix7 lowSourceGrade8
private theorem lowSourceGrade9 : (∑ k∈Finset.range 24,lowSourceGradeSlice (216+k))=1749679370311686628 := by
  decide +kernel
private theorem lowSourceGradePrefix9 : (∑ k∈Finset.range 240,lowSourceGradeSlice k)=17372495633695598920 :=
  join lowSourceGradeSlice 216 24 15622816263383912292 1749679370311686628 lowSourceGradePrefix8 lowSourceGrade9
private theorem lowSourceGrade10 : (∑ k∈Finset.range 24,lowSourceGradeSlice (240+k))=1751989258178480644 := by
  decide +kernel
private theorem lowSourceGradePrefix10 : (∑ k∈Finset.range 264,lowSourceGradeSlice k)=19124484891874079564 :=
  join lowSourceGradeSlice 240 24 17372495633695598920 1751989258178480644 lowSourceGradePrefix9 lowSourceGrade10
private theorem lowSourceGrade11 : (∑ k∈Finset.range 24,lowSourceGradeSlice (264+k))=1754175698152740388 := by
  decide +kernel
private theorem lowSourceGradePrefix11 : (∑ k∈Finset.range 288,lowSourceGradeSlice k)=20878660590026819952 :=
  join lowSourceGradeSlice 264 24 19124484891874079564 1754175698152740388 lowSourceGradePrefix10 lowSourceGrade11
private theorem lowSourceGrade12 : (∑ k∈Finset.range 24,lowSourceGradeSlice (288+k))=1756238658341834308 := by
  decide +kernel
private theorem lowSourceGradePrefix12 : (∑ k∈Finset.range 312,lowSourceGradeSlice k)=22634899248368654260 :=
  join lowSourceGradeSlice 288 24 20878660590026819952 1756238658341834308 lowSourceGradePrefix11 lowSourceGrade12
private theorem lowSourceGrade13 : (∑ k∈Finset.range 24,lowSourceGradeSlice (312+k))=1758178106853130852 := by
  decide +kernel
private theorem lowSourceGradePrefix13 : (∑ k∈Finset.range 336,lowSourceGradeSlice k)=24393077355221785112 :=
  join lowSourceGradeSlice 312 24 22634899248368654260 1758178106853130852 lowSourceGradePrefix12 lowSourceGrade13
private theorem lowSourceGrade14 : (∑ k∈Finset.range 24,lowSourceGradeSlice (336+k))=1759994011793998468 := by
  decide +kernel
private theorem lowSourceGradePrefix14 : (∑ k∈Finset.range 360,lowSourceGradeSlice k)=26153071367015783580 :=
  join lowSourceGradeSlice 336 24 24393077355221785112 1759994011793998468 lowSourceGradePrefix13 lowSourceGrade14
private theorem lowSourceGrade15 : (∑ k∈Finset.range 24,lowSourceGradeSlice (360+k))=1761686341271805604 := by
  decide +kernel
private theorem lowSourceGradePrefix15 : (∑ k∈Finset.range 384,lowSourceGradeSlice k)=27914757708287589184 :=
  join lowSourceGradeSlice 360 24 26153071367015783580 1761686341271805604 lowSourceGradePrefix14 lowSourceGrade15
private theorem lowSourceGrade16 : (∑ k∈Finset.range 24,lowSourceGradeSlice (384+k))=1763255063393920708 := by
  decide +kernel
private theorem lowSourceGradePrefix16 : (∑ k∈Finset.range 408,lowSourceGradeSlice k)=29678012771681509892 :=
  join lowSourceGradeSlice 384 24 27914757708287589184 1763255063393920708 lowSourceGradePrefix15 lowSourceGrade16
private theorem lowSourceGrade17 : (∑ k∈Finset.range 24,lowSourceGradeSlice (408+k))=1764700146267712228 := by
  decide +kernel
private theorem lowSourceGradePrefix17 : (∑ k∈Finset.range 432,lowSourceGradeSlice k)=31442712917949222120 :=
  join lowSourceGradeSlice 408 24 29678012771681509892 1764700146267712228 lowSourceGradePrefix16 lowSourceGrade17
private theorem lowSourceGrade18 : (∑ k∈Finset.range 24,lowSourceGradeSlice (432+k))=1766021558000548612 := by
  decide +kernel
private theorem lowSourceGradePrefix18 : (∑ k∈Finset.range 456,lowSourceGradeSlice k)=33208734475949770732 :=
  join lowSourceGradeSlice 432 24 31442712917949222120 1766021558000548612 lowSourceGradePrefix17 lowSourceGrade18
private theorem lowSourceGrade19 : (∑ k∈Finset.range 24,lowSourceGradeSlice (456+k))=1767219266699798308 := by
  decide +kernel
private theorem lowSourceGradePrefix19 : (∑ k∈Finset.range 480,lowSourceGradeSlice k)=34975953742649569040 :=
  join lowSourceGradeSlice 456 24 33208734475949770732 1767219266699798308 lowSourceGradePrefix18 lowSourceGrade19
private theorem lowSourceGrade20 : (∑ k∈Finset.range 24,lowSourceGradeSlice (480+k))=1768293240472829764 := by
  decide +kernel
private theorem lowSourceGradePrefix20 : (∑ k∈Finset.range 504,lowSourceGradeSlice k)=36744246983122398804 :=
  join lowSourceGradeSlice 480 24 34975953742649569040 1768293240472829764 lowSourceGradePrefix19 lowSourceGrade20
private theorem lowSourceGrade21 : (∑ k∈Finset.range 24,lowSourceGradeSlice (504+k))=1769243447427011428 := by
  decide +kernel
private theorem lowSourceGradePrefix21 : (∑ k∈Finset.range 528,lowSourceGradeSlice k)=38513490430549410232 :=
  join lowSourceGradeSlice 504 24 36744246983122398804 1769243447427011428 lowSourceGradePrefix20 lowSourceGrade21
private theorem lowSourceGrade22 : (∑ k∈Finset.range 24,lowSourceGradeSlice (528+k))=1770069855669711748 := by
  decide +kernel
private theorem lowSourceGradePrefix22 : (∑ k∈Finset.range 552,lowSourceGradeSlice k)=40283560286219121980 :=
  join lowSourceGradeSlice 528 24 38513490430549410232 1770069855669711748 lowSourceGradePrefix21 lowSourceGrade22
private theorem lowSourceGrade23 : (∑ k∈Finset.range 24,lowSourceGradeSlice (552+k))=1770772433308299172 := by
  decide +kernel
private theorem lowSourceGradePrefix23 : (∑ k∈Finset.range 576,lowSourceGradeSlice k)=42054332719527421152 :=
  join lowSourceGradeSlice 552 24 40283560286219121980 1770772433308299172 lowSourceGradePrefix22 lowSourceGrade23
private theorem lowSourceGrade24 : (∑ k∈Finset.range 24,lowSourceGradeSlice (576+k))=1771351148450142148 := by
  decide +kernel
private theorem lowSourceGradePrefix24 : (∑ k∈Finset.range 600,lowSourceGradeSlice k)=43825683867977563300 :=
  join lowSourceGradeSlice 576 24 42054332719527421152 1771351148450142148 lowSourceGradePrefix23 lowSourceGrade24
private theorem lowSourceGrade25 : (∑ k∈Finset.range 24,lowSourceGradeSlice (600+k))=1771805969202609124 := by
  decide +kernel
private theorem lowSourceGradePrefix25 : (∑ k∈Finset.range 624,lowSourceGradeSlice k)=45597489837180172424 :=
  join lowSourceGradeSlice 600 24 43825683867977563300 1771805969202609124 lowSourceGradePrefix24 lowSourceGrade25
private theorem lowSourceGrade26 : (∑ k∈Finset.range 24,lowSourceGradeSlice (624+k))=1772136863673068548 := by
  decide +kernel
private theorem lowSourceGradePrefix26 : (∑ k∈Finset.range 648,lowSourceGradeSlice k)=47369626700853240972 :=
  join lowSourceGradeSlice 624 24 45597489837180172424 1772136863673068548 lowSourceGradePrefix25 lowSourceGrade26
private theorem lowSourceGrade27 : (∑ k∈Finset.range 24,lowSourceGradeSlice (648+k))=1772343799968888868 := by
  decide +kernel
private theorem lowSourceGradePrefix27 : (∑ k∈Finset.range 672,lowSourceGradeSlice k)=49141970500822129840 :=
  join lowSourceGradeSlice 648 24 47369626700853240972 1772343799968888868 lowSourceGradePrefix26 lowSourceGrade27
private theorem lowSourceGrade28 : (∑ k∈Finset.range 24,lowSourceGradeSlice (672+k))=1772426746197438532 := by
  decide +kernel
private theorem lowSourceGradePrefix28 : (∑ k∈Finset.range 696,lowSourceGradeSlice k)=50914397247019568372 :=
  join lowSourceGradeSlice 672 24 49141970500822129840 1772426746197438532 lowSourceGradePrefix27 lowSourceGrade28
private theorem lowSourceGrade29 : (∑ k∈Finset.range 24,lowSourceGradeSlice (696+k))=1772385670466085988 := by
  decide +kernel
private theorem lowSourceGradePrefix29 : (∑ k∈Finset.range 720,lowSourceGradeSlice k)=52686782917485654360 :=
  join lowSourceGradeSlice 696 24 50914397247019568372 1772385670466085988 lowSourceGradePrefix28 lowSourceGrade29
private theorem lowSourceGrade30 : (∑ k∈Finset.range 24,lowSourceGradeSlice (720+k))=1772220540882199684 := by
  decide +kernel
private theorem lowSourceGradePrefix30 : (∑ k∈Finset.range 744,lowSourceGradeSlice k)=54459003458367854044 :=
  join lowSourceGradeSlice 720 24 52686782917485654360 1772220540882199684 lowSourceGradePrefix29 lowSourceGrade30
private theorem lowSourceGrade31 : (∑ k∈Finset.range 24,lowSourceGradeSlice (744+k))=1771931325553148068 := by
  decide +kernel
private theorem lowSourceGradePrefix31 : (∑ k∈Finset.range 768,lowSourceGradeSlice k)=56230934783921002112 :=
  join lowSourceGradeSlice 744 24 54459003458367854044 1771931325553148068 lowSourceGradePrefix30 lowSourceGrade31
private theorem lowSourceGrade32 : (∑ k∈Finset.range 24,lowSourceGradeSlice (768+k))=1771517992586299588 := by
  decide +kernel
private theorem lowSourceGradePrefix32 : (∑ k∈Finset.range 792,lowSourceGradeSlice k)=58002452776507301700 :=
  join lowSourceGradeSlice 768 24 56230934783921002112 1771517992586299588 lowSourceGradePrefix31 lowSourceGrade32
private theorem lowSourceGrade33 : (∑ k∈Finset.range 24,lowSourceGradeSlice (792+k))=1770980510089022692 := by
  decide +kernel
private theorem lowSourceGradePrefix33 : (∑ k∈Finset.range 816,lowSourceGradeSlice k)=59773433286596324392 :=
  join lowSourceGradeSlice 792 24 58002452776507301700 1770980510089022692 lowSourceGradePrefix32 lowSourceGrade33
private theorem lowSourceGrade34 : (∑ k∈Finset.range 24,lowSourceGradeSlice (816+k))=1770318846168685828 := by
  decide +kernel
private theorem lowSourceGradePrefix34 : (∑ k∈Finset.range 840,lowSourceGradeSlice k)=61543752132765010220 :=
  join lowSourceGradeSlice 816 24 59773433286596324392 1770318846168685828 lowSourceGradePrefix33 lowSourceGrade34
private theorem lowSourceGrade35 : (∑ k∈Finset.range 24,lowSourceGradeSlice (840+k))=1769532968932657444 := by
  decide +kernel
private theorem lowSourceGradePrefix35 : (∑ k∈Finset.range 864,lowSourceGradeSlice k)=63313285101697667664 :=
  join lowSourceGradeSlice 840 24 61543752132765010220 1769532968932657444 lowSourceGradePrefix34 lowSourceGrade35
private theorem lowSourceGrade36 : (∑ k∈Finset.range 24,lowSourceGradeSlice (864+k))=1768622846488305988 := by
  decide +kernel
private theorem lowSourceGradePrefix36 : (∑ k∈Finset.range 888,lowSourceGradeSlice k)=65081907948185973652 :=
  join lowSourceGradeSlice 864 24 63313285101697667664 1768622846488305988 lowSourceGradePrefix35 lowSourceGrade36
private theorem lowSourceGrade37 : (∑ k∈Finset.range 24,lowSourceGradeSlice (888+k))=1767588446942999908 := by
  decide +kernel
private theorem lowSourceGradePrefix37 : (∑ k∈Finset.range 912,lowSourceGradeSlice k)=66849496395128973560 :=
  join lowSourceGradeSlice 888 24 65081907948185973652 1767588446942999908 lowSourceGradePrefix36 lowSourceGrade37
private theorem lowSourceGrade38 : (∑ k∈Finset.range 24,lowSourceGradeSlice (912+k))=1766429738404107652 := by
  decide +kernel
private theorem lowSourceGradePrefix38 : (∑ k∈Finset.range 936,lowSourceGradeSlice k)=68615926133533081212 :=
  join lowSourceGradeSlice 912 24 66849496395128973560 1766429738404107652 lowSourceGradePrefix37 lowSourceGrade38
private theorem lowSourceGrade39 : (∑ k∈Finset.range 24,lowSourceGradeSlice (936+k))=1765146688978997668 := by
  decide +kernel
private theorem lowSourceGradePrefix39 : (∑ k∈Finset.range 960,lowSourceGradeSlice k)=70381072822512078880 :=
  join lowSourceGradeSlice 936 24 68615926133533081212 1765146688978997668 lowSourceGradePrefix38 lowSourceGrade39
private theorem lowSourceGrade40 : (∑ k∈Finset.range 24,lowSourceGradeSlice (960+k))=1763739266775038404 := by
  decide +kernel
private theorem lowSourceGradePrefix40 : (∑ k∈Finset.range 984,lowSourceGradeSlice k)=72144812089287117284 :=
  join lowSourceGradeSlice 960 24 70381072822512078880 1763739266775038404 lowSourceGradePrefix39 lowSourceGrade40
private theorem lowSourceGrade41 : (∑ k∈Finset.range 24,lowSourceGradeSlice (984+k))=1762207439899598308 := by
  decide +kernel
private theorem lowSourceGradePrefix41 : (∑ k∈Finset.range 1008,lowSourceGradeSlice k)=73907019529186715592 :=
  join lowSourceGradeSlice 984 24 72144812089287117284 1762207439899598308 lowSourceGradePrefix40 lowSourceGrade41
private theorem lowSourceGrade42 : (∑ k∈Finset.range 24,lowSourceGradeSlice (1008+k))=1760551176460045828 := by
  decide +kernel
private theorem lowSourceGradePrefix42 : (∑ k∈Finset.range 1032,lowSourceGradeSlice k)=75667570705646761420 :=
  join lowSourceGradeSlice 1008 24 73907019529186715592 1760551176460045828 lowSourceGradePrefix41 lowSourceGrade42
private theorem lowSourceGrade43 : (∑ k∈Finset.range 24,lowSourceGradeSlice (1032+k))=1758770444563749412 := by
  decide +kernel
private theorem lowSourceGradePrefix43 : (∑ k∈Finset.range 1056,lowSourceGradeSlice k)=77426341150210510832 :=
  join lowSourceGradeSlice 1032 24 75667570705646761420 1758770444563749412 lowSourceGradePrefix42 lowSourceGrade43
private theorem lowSourceGrade44 : (∑ k∈Finset.range 24,lowSourceGradeSlice (1056+k))=1756865212318077508 := by
  decide +kernel
private theorem lowSourceGradePrefix44 : (∑ k∈Finset.range 1080,lowSourceGradeSlice k)=79183206362528588340 :=
  join lowSourceGradeSlice 1056 24 77426341150210510832 1756865212318077508 lowSourceGradePrefix43 lowSourceGrade44
private theorem lowSourceGrade45 : (∑ k∈Finset.range 24,lowSourceGradeSlice (1080+k))=1754835447830398564 := by
  decide +kernel
private theorem lowSourceGradePrefix45 : (∑ k∈Finset.range 1104,lowSourceGradeSlice k)=80938041810358986904 :=
  join lowSourceGradeSlice 1080 24 79183206362528588340 1754835447830398564 lowSourceGradePrefix44 lowSourceGrade45
private theorem lowSourceGrade46 : (∑ k∈Finset.range 24,lowSourceGradeSlice (1104+k))=1752681119208081028 := by
  decide +kernel
private theorem lowSourceGradePrefix46 : (∑ k∈Finset.range 1128,lowSourceGradeSlice k)=82690722929567067932 :=
  join lowSourceGradeSlice 1104 24 80938041810358986904 1752681119208081028 lowSourceGradePrefix45 lowSourceGrade46
private theorem lowSourceGrade47 : (∑ k∈Finset.range 24,lowSourceGradeSlice (1128+k))=1750402194558493348 := by
  decide +kernel
private theorem lowSourceGradePrefix47 : (∑ k∈Finset.range 1152,lowSourceGradeSlice k)=84441125124125561280 :=
  join lowSourceGradeSlice 1128 24 82690722929567067932 1750402194558493348 lowSourceGradePrefix46 lowSourceGrade47
private theorem lowSourceGrade48 : (∑ k∈Finset.range 24,lowSourceGradeSlice (1152+k))=1747998641989003972 := by
  decide +kernel
private theorem lowSourceGradePrefix48 : (∑ k∈Finset.range 1176,lowSourceGradeSlice k)=86189123766114565252 :=
  join lowSourceGradeSlice 1152 24 84441125124125561280 1747998641989003972 lowSourceGradePrefix47 lowSourceGrade48
private theorem lowSourceGrade49 : (∑ k∈Finset.range 24,lowSourceGradeSlice (1176+k))=1745470429606981348 := by
  decide +kernel
private theorem lowSourceGradePrefix49 : (∑ k∈Finset.range 1200,lowSourceGradeSlice k)=87934594195721546600 :=
  join lowSourceGradeSlice 1176 24 86189123766114565252 1745470429606981348 lowSourceGradePrefix48 lowSourceGrade49
private theorem lowSourceGrade50 : (∑ k∈Finset.range 24,lowSourceGradeSlice (1200+k))=1742817525519793924 := by
  decide +kernel
private theorem lowSourceGradePrefix50 : (∑ k∈Finset.range 1224,lowSourceGradeSlice k)=89677411721241340524 :=
  join lowSourceGradeSlice 1200 24 87934594195721546600 1742817525519793924 lowSourceGradePrefix49 lowSourceGrade50
private theorem lowSourceGrade51 : (∑ k∈Finset.range 24,lowSourceGradeSlice (1224+k))=1740039897834810148 := by
  decide +kernel
private theorem lowSourceGradePrefix51 : (∑ k∈Finset.range 1248,lowSourceGradeSlice k)=91417451619076150672 :=
  join lowSourceGradeSlice 1224 24 89677411721241340524 1740039897834810148 lowSourceGradePrefix50 lowSourceGrade51
private theorem lowSourceGrade52 : (∑ k∈Finset.range 24,lowSourceGradeSlice (1248+k))=1737137514659398468 := by
  decide +kernel
private theorem lowSourceGradePrefix52 : (∑ k∈Finset.range 1272,lowSourceGradeSlice k)=93154589133735549140 :=
  join lowSourceGradeSlice 1248 24 91417451619076150672 1737137514659398468 lowSourceGradePrefix51 lowSourceGrade52
private theorem lowSourceGrade53 : (∑ k∈Finset.range 7,lowSourceGradeSlice (1272+k))=469959794140728744 := by
  decide +kernel
private theorem lowSourceGradePrefix53 : (∑ k∈Finset.range 1279,lowSourceGradeSlice k)=93624548927876277884 :=
  join lowSourceGradeSlice 1272 7 93154589133735549140 469959794140728744 lowSourceGradePrefix52 lowSourceGrade53
private theorem lowSourceGradeFast : fastGradedMoment 1048575 10028060239 1278 8120 96127 1 0=93624548927876277884 := lowSourceGradePrefix53
private theorem lowSourceGrade : gradedMoment 1048575 10028060239 1278 8120 96127 1 0=93624548927876277884 :=
  (fastGradedMoment_eq 1048575 10028060239 1278 8120 96127 1 0 (by decide)).trans lowSourceGradeFast

private def lowSourcePowerSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 10028060239 1278 8120 96127 k r 0 1
private theorem lowSourcePower0 : (∑ k∈Finset.range 24,lowSourcePowerSlice (0+k))=1724879059136 := by
  decide +kernel
private theorem lowSourcePowerPrefix0 : (∑ k∈Finset.range 24,lowSourcePowerSlice k)=1724879059136 :=
  by simpa only [Nat.zero_add] using lowSourcePower0
private theorem lowSourcePower1 : (∑ k∈Finset.range 24,lowSourcePowerSlice (24+k))=11965612379744 := by
  decide +kernel
private theorem lowSourcePowerPrefix1 : (∑ k∈Finset.range 48,lowSourcePowerSlice k)=13690491438880 :=
  join lowSourcePowerSlice 24 24 1724879059136 11965612379744 lowSourcePowerPrefix0 lowSourcePower1
private theorem lowSourcePower2 : (∑ k∈Finset.range 24,lowSourcePowerSlice (48+k))=32098888601600 := by
  decide +kernel
private theorem lowSourcePowerPrefix2 : (∑ k∈Finset.range 72,lowSourcePowerSlice k)=45789380040480 :=
  join lowSourcePowerSlice 48 24 13690491438880 32098888601600 lowSourcePowerPrefix1 lowSourcePower2
private theorem lowSourcePower3 : (∑ k∈Finset.range 24,lowSourcePowerSlice (72+k))=61744923571616 := by
  decide +kernel
private theorem lowSourcePowerPrefix3 : (∑ k∈Finset.range 96,lowSourcePowerSlice k)=107534303612096 :=
  join lowSourcePowerSlice 72 24 45789380040480 61744923571616 lowSourcePowerPrefix2 lowSourcePower3
private theorem lowSourcePower4 : (∑ k∈Finset.range 24,lowSourcePowerSlice (96+k))=100523933136704 := by
  decide +kernel
private theorem lowSourcePowerPrefix4 : (∑ k∈Finset.range 120,lowSourcePowerSlice k)=208058236748800 :=
  join lowSourcePowerSlice 96 24 107534303612096 100523933136704 lowSourcePowerPrefix3 lowSourcePower4
private theorem lowSourcePower5 : (∑ k∈Finset.range 24,lowSourcePowerSlice (120+k))=148056133143776 := by
  decide +kernel
private theorem lowSourcePowerPrefix5 : (∑ k∈Finset.range 144,lowSourcePowerSlice k)=356114369892576 :=
  join lowSourcePowerSlice 120 24 208058236748800 148056133143776 lowSourcePowerPrefix4 lowSourcePower5
private theorem lowSourcePower6 : (∑ k∈Finset.range 24,lowSourcePowerSlice (144+k))=203961739439744 := by
  decide +kernel
private theorem lowSourcePowerPrefix6 : (∑ k∈Finset.range 168,lowSourcePowerSlice k)=560076109332320 :=
  join lowSourcePowerSlice 144 24 356114369892576 203961739439744 lowSourcePowerPrefix5 lowSourcePower6
private theorem lowSourcePower7 : (∑ k∈Finset.range 24,lowSourcePowerSlice (168+k))=267860967871520 := by
  decide +kernel
private theorem lowSourcePowerPrefix7 : (∑ k∈Finset.range 192,lowSourcePowerSlice k)=827937077203840 :=
  join lowSourcePowerSlice 168 24 560076109332320 267860967871520 lowSourcePowerPrefix6 lowSourcePower7
private theorem lowSourcePower8 : (∑ k∈Finset.range 24,lowSourcePowerSlice (192+k))=339374034286016 := by
  decide +kernel
private theorem lowSourcePowerPrefix8 : (∑ k∈Finset.range 216,lowSourcePowerSlice k)=1167311111489856 :=
  join lowSourcePowerSlice 192 24 827937077203840 339374034286016 lowSourcePowerPrefix7 lowSourcePower8
private theorem lowSourcePower9 : (∑ k∈Finset.range 24,lowSourcePowerSlice (216+k))=418121154530144 := by
  decide +kernel
private theorem lowSourcePowerPrefix9 : (∑ k∈Finset.range 240,lowSourcePowerSlice k)=1585432266020000 :=
  join lowSourcePowerSlice 216 24 1167311111489856 418121154530144 lowSourcePowerPrefix8 lowSourcePower9
private theorem lowSourcePower10 : (∑ k∈Finset.range 24,lowSourcePowerSlice (240+k))=503722544450816 := by
  decide +kernel
private theorem lowSourcePowerPrefix10 : (∑ k∈Finset.range 264,lowSourcePowerSlice k)=2089154810470816 :=
  join lowSourcePowerSlice 240 24 1585432266020000 503722544450816 lowSourcePowerPrefix9 lowSourcePower10
private theorem lowSourcePower11 : (∑ k∈Finset.range 24,lowSourcePowerSlice (264+k))=595798419894944 := by
  decide +kernel
private theorem lowSourcePowerPrefix11 : (∑ k∈Finset.range 288,lowSourcePowerSlice k)=2684953230365760 :=
  join lowSourcePowerSlice 264 24 2089154810470816 595798419894944 lowSourcePowerPrefix10 lowSourcePower11
private theorem lowSourcePower12 : (∑ k∈Finset.range 24,lowSourcePowerSlice (288+k))=693968996709440 := by
  decide +kernel
private theorem lowSourcePowerPrefix12 : (∑ k∈Finset.range 312,lowSourcePowerSlice k)=3378922227075200 :=
  join lowSourcePowerSlice 288 24 2684953230365760 693968996709440 lowSourcePowerPrefix11 lowSourcePower12
private theorem lowSourcePower13 : (∑ k∈Finset.range 24,lowSourcePowerSlice (312+k))=797854490741216 := by
  decide +kernel
private theorem lowSourcePowerPrefix13 : (∑ k∈Finset.range 336,lowSourcePowerSlice k)=4176776717816416 :=
  join lowSourcePowerSlice 312 24 3378922227075200 797854490741216 lowSourcePowerPrefix12 lowSourcePower13
private theorem lowSourcePower14 : (∑ k∈Finset.range 24,lowSourcePowerSlice (336+k))=907075117837184 := by
  decide +kernel
private theorem lowSourcePowerPrefix14 : (∑ k∈Finset.range 360,lowSourcePowerSlice k)=5083851835653600 :=
  join lowSourcePowerSlice 336 24 4176776717816416 907075117837184 lowSourcePowerPrefix13 lowSourcePower14
private theorem lowSourcePower15 : (∑ k∈Finset.range 24,lowSourcePowerSlice (360+k))=1021251093844256 := by
  decide +kernel
private theorem lowSourcePowerPrefix15 : (∑ k∈Finset.range 384,lowSourcePowerSlice k)=6105102929497856 :=
  join lowSourcePowerSlice 360 24 5083851835653600 1021251093844256 lowSourcePowerPrefix14 lowSourcePower15
private theorem lowSourcePower16 : (∑ k∈Finset.range 24,lowSourcePowerSlice (384+k))=1140002634609344 := by
  decide +kernel
private theorem lowSourcePowerPrefix16 : (∑ k∈Finset.range 408,lowSourcePowerSlice k)=7245105564107200 :=
  join lowSourcePowerSlice 384 24 6105102929497856 1140002634609344 lowSourcePowerPrefix15 lowSourcePower16
private theorem lowSourcePower17 : (∑ k∈Finset.range 24,lowSourcePowerSlice (408+k))=1262949955979360 := by
  decide +kernel
private theorem lowSourcePowerPrefix17 : (∑ k∈Finset.range 432,lowSourcePowerSlice k)=8508055520086560 :=
  join lowSourcePowerSlice 408 24 7245105564107200 1262949955979360 lowSourcePowerPrefix16 lowSourcePower17
private theorem lowSourcePower18 : (∑ k∈Finset.range 24,lowSourcePowerSlice (432+k))=1389713273801216 := by
  decide +kernel
private theorem lowSourcePowerPrefix18 : (∑ k∈Finset.range 456,lowSourcePowerSlice k)=9897768793887776 :=
  join lowSourcePowerSlice 432 24 8508055520086560 1389713273801216 lowSourcePowerPrefix17 lowSourcePower18
private theorem lowSourcePower19 : (∑ k∈Finset.range 24,lowSourcePowerSlice (456+k))=1519912803921824 := by
  decide +kernel
private theorem lowSourcePowerPrefix19 : (∑ k∈Finset.range 480,lowSourcePowerSlice k)=11417681597809600 :=
  join lowSourcePowerSlice 456 24 9897768793887776 1519912803921824 lowSourcePowerPrefix18 lowSourcePower19
private theorem lowSourcePower20 : (∑ k∈Finset.range 24,lowSourcePowerSlice (480+k))=1653168762188096 := by
  decide +kernel
private theorem lowSourcePowerPrefix20 : (∑ k∈Finset.range 504,lowSourcePowerSlice k)=13070850359997696 :=
  join lowSourcePowerSlice 480 24 11417681597809600 1653168762188096 lowSourcePowerPrefix19 lowSourcePower20
private theorem lowSourcePower21 : (∑ k∈Finset.range 24,lowSourcePowerSlice (504+k))=1789101364446944 := by
  decide +kernel
private theorem lowSourcePowerPrefix21 : (∑ k∈Finset.range 528,lowSourcePowerSlice k)=14859951724444640 :=
  join lowSourcePowerSlice 504 24 13070850359997696 1789101364446944 lowSourcePowerPrefix20 lowSourcePower21
private theorem lowSourcePower22 : (∑ k∈Finset.range 24,lowSourcePowerSlice (528+k))=1927330826545280 := by
  decide +kernel
private theorem lowSourcePowerPrefix22 : (∑ k∈Finset.range 552,lowSourcePowerSlice k)=16787282550989920 :=
  join lowSourcePowerSlice 528 24 14859951724444640 1927330826545280 lowSourcePowerPrefix21 lowSourcePower22
private theorem lowSourcePower23 : (∑ k∈Finset.range 24,lowSourcePowerSlice (552+k))=2067477364330016 := by
  decide +kernel
private theorem lowSourcePowerPrefix23 : (∑ k∈Finset.range 576,lowSourcePowerSlice k)=18854759915319936 :=
  join lowSourcePowerSlice 552 24 16787282550989920 2067477364330016 lowSourcePowerPrefix22 lowSourcePower23
private theorem lowSourcePower24 : (∑ k∈Finset.range 24,lowSourcePowerSlice (576+k))=2209161193648064 := by
  decide +kernel
private theorem lowSourcePowerPrefix24 : (∑ k∈Finset.range 600,lowSourcePowerSlice k)=21063921108968000 :=
  join lowSourcePowerSlice 576 24 18854759915319936 2209161193648064 lowSourcePowerPrefix23 lowSourcePower24
private theorem lowSourcePower25 : (∑ k∈Finset.range 24,lowSourcePowerSlice (600+k))=2352002530346336 := by
  decide +kernel
private theorem lowSourcePowerPrefix25 : (∑ k∈Finset.range 624,lowSourcePowerSlice k)=23415923639314336 :=
  join lowSourcePowerSlice 600 24 21063921108968000 2352002530346336 lowSourcePowerPrefix24 lowSourcePower25
private theorem lowSourcePower26 : (∑ k∈Finset.range 24,lowSourcePowerSlice (624+k))=2495621590271744 := by
  decide +kernel
private theorem lowSourcePowerPrefix26 : (∑ k∈Finset.range 648,lowSourcePowerSlice k)=25911545229586080 :=
  join lowSourcePowerSlice 624 24 23415923639314336 2495621590271744 lowSourcePowerPrefix25 lowSourcePower26
private theorem lowSourcePower27 : (∑ k∈Finset.range 24,lowSourcePowerSlice (648+k))=2639638589271200 := by
  decide +kernel
private theorem lowSourcePowerPrefix27 : (∑ k∈Finset.range 672,lowSourcePowerSlice k)=28551183818857280 :=
  join lowSourcePowerSlice 648 24 25911545229586080 2639638589271200 lowSourcePowerPrefix26 lowSourcePower27
private theorem lowSourcePower28 : (∑ k∈Finset.range 24,lowSourcePowerSlice (672+k))=2783673743191616 := by
  decide +kernel
private theorem lowSourcePowerPrefix28 : (∑ k∈Finset.range 696,lowSourcePowerSlice k)=31334857562048896 :=
  join lowSourcePowerSlice 672 24 28551183818857280 2783673743191616 lowSourcePowerPrefix27 lowSourcePower28
private theorem lowSourcePower29 : (∑ k∈Finset.range 24,lowSourcePowerSlice (696+k))=2927347267879904 := by
  decide +kernel
private theorem lowSourcePowerPrefix29 : (∑ k∈Finset.range 720,lowSourcePowerSlice k)=34262204829928800 :=
  join lowSourcePowerSlice 696 24 31334857562048896 2927347267879904 lowSourcePowerPrefix28 lowSourcePower29
private theorem lowSourcePower30 : (∑ k∈Finset.range 24,lowSourcePowerSlice (720+k))=3070279379182976 := by
  decide +kernel
private theorem lowSourcePowerPrefix30 : (∑ k∈Finset.range 744,lowSourcePowerSlice k)=37332484209111776 :=
  join lowSourcePowerSlice 720 24 34262204829928800 3070279379182976 lowSourcePowerPrefix29 lowSourcePower30
private theorem lowSourcePower31 : (∑ k∈Finset.range 24,lowSourcePowerSlice (744+k))=3212090292947744 := by
  decide +kernel
private theorem lowSourcePowerPrefix31 : (∑ k∈Finset.range 768,lowSourcePowerSlice k)=40544574502059520 :=
  join lowSourcePowerSlice 744 24 37332484209111776 3212090292947744 lowSourcePowerPrefix30 lowSourcePower31
private theorem lowSourcePower32 : (∑ k∈Finset.range 24,lowSourcePowerSlice (768+k))=3352400225021120 := by
  decide +kernel
private theorem lowSourcePowerPrefix32 : (∑ k∈Finset.range 792,lowSourcePowerSlice k)=43896974727080640 :=
  join lowSourcePowerSlice 768 24 40544574502059520 3352400225021120 lowSourcePowerPrefix31 lowSourcePower32
private theorem lowSourcePower33 : (∑ k∈Finset.range 24,lowSourcePowerSlice (792+k))=3490829391250016 := by
  decide +kernel
private theorem lowSourcePowerPrefix33 : (∑ k∈Finset.range 816,lowSourcePowerSlice k)=47387804118330656 :=
  join lowSourcePowerSlice 792 24 43896974727080640 3490829391250016 lowSourcePowerPrefix32 lowSourcePower33
private theorem lowSourcePower34 : (∑ k∈Finset.range 24,lowSourcePowerSlice (816+k))=3626998007481344 := by
  decide +kernel
private theorem lowSourcePowerPrefix34 : (∑ k∈Finset.range 840,lowSourcePowerSlice k)=51014802125812000 :=
  join lowSourcePowerSlice 816 24 47387804118330656 3626998007481344 lowSourcePowerPrefix33 lowSourcePower34
private theorem lowSourcePower35 : (∑ k∈Finset.range 24,lowSourcePowerSlice (840+k))=3760526289562016 := by
  decide +kernel
private theorem lowSourcePowerPrefix35 : (∑ k∈Finset.range 864,lowSourcePowerSlice k)=54775328415374016 :=
  join lowSourcePowerSlice 840 24 51014802125812000 3760526289562016 lowSourcePowerPrefix34 lowSourcePower35
private theorem lowSourcePower36 : (∑ k∈Finset.range 24,lowSourcePowerSlice (864+k))=3891034453338944 := by
  decide +kernel
private theorem lowSourcePowerPrefix36 : (∑ k∈Finset.range 888,lowSourcePowerSlice k)=58666362868712960 :=
  join lowSourcePowerSlice 864 24 54775328415374016 3891034453338944 lowSourcePowerPrefix35 lowSourcePower36
private theorem lowSourcePower37 : (∑ k∈Finset.range 24,lowSourcePowerSlice (888+k))=4018142714659040 := by
  decide +kernel
private theorem lowSourcePowerPrefix37 : (∑ k∈Finset.range 912,lowSourcePowerSlice k)=62684505583372000 :=
  join lowSourcePowerSlice 888 24 58666362868712960 4018142714659040 lowSourcePowerPrefix36 lowSourcePower37
private theorem lowSourcePower38 : (∑ k∈Finset.range 24,lowSourcePowerSlice (912+k))=4141471289369216 := by
  decide +kernel
private theorem lowSourcePowerPrefix38 : (∑ k∈Finset.range 936,lowSourcePowerSlice k)=66825976872741216 :=
  join lowSourcePowerSlice 912 24 62684505583372000 4141471289369216 lowSourcePowerPrefix37 lowSourcePower38
private theorem lowSourcePower39 : (∑ k∈Finset.range 24,lowSourcePowerSlice (936+k))=4260640393316384 := by
  decide +kernel
private theorem lowSourcePowerPrefix39 : (∑ k∈Finset.range 960,lowSourcePowerSlice k)=71086617266057600 :=
  join lowSourcePowerSlice 936 24 66825976872741216 4260640393316384 lowSourcePowerPrefix38 lowSourcePower39
private theorem lowSourcePower40 : (∑ k∈Finset.range 24,lowSourcePowerSlice (960+k))=4375270242347456 := by
  decide +kernel
private theorem lowSourcePowerPrefix40 : (∑ k∈Finset.range 984,lowSourcePowerSlice k)=75461887508405056 :=
  join lowSourcePowerSlice 960 24 71086617266057600 4375270242347456 lowSourcePowerPrefix39 lowSourcePower40
private theorem lowSourcePower41 : (∑ k∈Finset.range 24,lowSourcePowerSlice (984+k))=4484981052309344 := by
  decide +kernel
private theorem lowSourcePowerPrefix41 : (∑ k∈Finset.range 1008,lowSourcePowerSlice k)=79946868560714400 :=
  join lowSourcePowerSlice 984 24 75461887508405056 4484981052309344 lowSourcePowerPrefix40 lowSourcePower41
private theorem lowSourcePower42 : (∑ k∈Finset.range 24,lowSourcePowerSlice (1008+k))=4589393039048960 := by
  decide +kernel
private theorem lowSourcePowerPrefix42 : (∑ k∈Finset.range 1032,lowSourcePowerSlice k)=84536261599763360 :=
  join lowSourcePowerSlice 1008 24 79946868560714400 4589393039048960 lowSourcePowerPrefix41 lowSourcePower42
private theorem lowSourcePower43 : (∑ k∈Finset.range 24,lowSourcePowerSlice (1032+k))=4688126418413216 := by
  decide +kernel
private theorem lowSourcePowerPrefix43 : (∑ k∈Finset.range 1056,lowSourcePowerSlice k)=89224388018176576 :=
  join lowSourcePowerSlice 1032 24 84536261599763360 4688126418413216 lowSourcePowerPrefix42 lowSourcePower43
private theorem lowSourcePower44 : (∑ k∈Finset.range 24,lowSourcePowerSlice (1056+k))=4780801406249024 := by
  decide +kernel
private theorem lowSourcePowerPrefix44 : (∑ k∈Finset.range 1080,lowSourcePowerSlice k)=94005189424425600 :=
  join lowSourcePowerSlice 1056 24 89224388018176576 4780801406249024 lowSourcePowerPrefix43 lowSourcePower44
private theorem lowSourcePower45 : (∑ k∈Finset.range 24,lowSourcePowerSlice (1080+k))=4867038218403296 := by
  decide +kernel
private theorem lowSourcePowerPrefix45 : (∑ k∈Finset.range 1104,lowSourcePowerSlice k)=98872227642828896 :=
  join lowSourcePowerSlice 1080 24 94005189424425600 4867038218403296 lowSourcePowerPrefix44 lowSourcePower45
private theorem lowSourcePower46 : (∑ k∈Finset.range 24,lowSourcePowerSlice (1104+k))=4946457070722944 := by
  decide +kernel
private theorem lowSourcePowerPrefix46 : (∑ k∈Finset.range 1128,lowSourcePowerSlice k)=103818684713551840 :=
  join lowSourcePowerSlice 1104 24 98872227642828896 4946457070722944 lowSourcePowerPrefix45 lowSourcePower46
private theorem lowSourcePower47 : (∑ k∈Finset.range 24,lowSourcePowerSlice (1128+k))=5018678179054880 := by
  decide +kernel
private theorem lowSourcePowerPrefix47 : (∑ k∈Finset.range 1152,lowSourcePowerSlice k)=108837362892606720 :=
  join lowSourcePowerSlice 1128 24 103818684713551840 5018678179054880 lowSourcePowerPrefix46 lowSourcePower47
private theorem lowSourcePower48 : (∑ k∈Finset.range 24,lowSourcePowerSlice (1152+k))=5083321759246016 := by
  decide +kernel
private theorem lowSourcePowerPrefix48 : (∑ k∈Finset.range 1176,lowSourcePowerSlice k)=113920684651852736 :=
  join lowSourcePowerSlice 1152 24 108837362892606720 5083321759246016 lowSourcePowerPrefix47 lowSourcePower48
private theorem lowSourcePower49 : (∑ k∈Finset.range 24,lowSourcePowerSlice (1176+k))=5140008027143264 := by
  decide +kernel
private theorem lowSourcePowerPrefix49 : (∑ k∈Finset.range 1200,lowSourcePowerSlice k)=119060692678996000 :=
  join lowSourcePowerSlice 1176 24 113920684651852736 5140008027143264 lowSourcePowerPrefix48 lowSourcePower49
private theorem lowSourcePower50 : (∑ k∈Finset.range 24,lowSourcePowerSlice (1200+k))=5188357198593536 := by
  decide +kernel
private theorem lowSourcePowerPrefix50 : (∑ k∈Finset.range 1224,lowSourcePowerSlice k)=124249049877589536 :=
  join lowSourcePowerSlice 1200 24 119060692678996000 5188357198593536 lowSourcePowerPrefix49 lowSourcePower50
private theorem lowSourcePower51 : (∑ k∈Finset.range 24,lowSourcePowerSlice (1224+k))=5227989489443744 := by
  decide +kernel
private theorem lowSourcePowerPrefix51 : (∑ k∈Finset.range 1248,lowSourcePowerSlice k)=129477039367033280 :=
  join lowSourcePowerSlice 1224 24 124249049877589536 5227989489443744 lowSourcePowerPrefix50 lowSourcePower51
private theorem lowSourcePower52 : (∑ k∈Finset.range 24,lowSourcePowerSlice (1248+k))=5258525115540800 := by
  decide +kernel
private theorem lowSourcePowerPrefix52 : (∑ k∈Finset.range 1272,lowSourcePowerSlice k)=134735564482574080 :=
  join lowSourcePowerSlice 1248 24 129477039367033280 5258525115540800 lowSourcePowerPrefix51 lowSourcePower52
private theorem lowSourcePower53 : (∑ k∈Finset.range 7,lowSourcePowerSlice (1272+k))=1428225322931390 := by
  decide +kernel
private theorem lowSourcePowerPrefix53 : (∑ k∈Finset.range 1279,lowSourcePowerSlice k)=136163789805505470 :=
  join lowSourcePowerSlice 1272 7 134735564482574080 1428225322931390 lowSourcePowerPrefix52 lowSourcePower53
private theorem lowSourcePowerFast : fastGradedMoment 1048575 10028060239 1278 8120 96127 0 1=136163789805505470 := lowSourcePowerPrefix53
private theorem lowSourcePower : gradedMoment 1048575 10028060239 1278 8120 96127 0 1=136163789805505470 :=
  (fastGradedMoment_eq 1048575 10028060239 1278 8120 96127 0 1 (by decide)).trans lowSourcePowerFast

private def lowCofactorSizeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityShear 1048575 10022555246 1277 8116 96127 k r
private theorem lowCofactorSize0 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (0+k))=560596854450236 := by
  decide +kernel
private theorem lowCofactorSizePrefix0 : (∑ k∈Finset.range 24,lowCofactorSizeSlice k)=560596854450236 :=
  by simpa only [Nat.zero_add] using lowCofactorSize0
private theorem lowCofactorSize1 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (24+k))=558144942774908 := by
  decide +kernel
private theorem lowCofactorSizePrefix1 : (∑ k∈Finset.range 48,lowCofactorSizeSlice k)=1118741797225144 :=
  join lowCofactorSizeSlice 24 24 560596854450236 558144942774908 lowCofactorSizePrefix0 lowCofactorSize1
private theorem lowCofactorSize2 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (48+k))=555692366669756 := by
  decide +kernel
private theorem lowCofactorSizePrefix2 : (∑ k∈Finset.range 72,lowCofactorSizeSlice k)=1674434163894900 :=
  join lowCofactorSizeSlice 48 24 1118741797225144 555692366669756 lowCofactorSizePrefix1 lowCofactorSize2
private theorem lowCofactorSize3 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (72+k))=553239126134780 := by
  decide +kernel
private theorem lowCofactorSizePrefix3 : (∑ k∈Finset.range 96,lowCofactorSizeSlice k)=2227673290029680 :=
  join lowCofactorSizeSlice 72 24 1674434163894900 553239126134780 lowCofactorSizePrefix2 lowCofactorSize3
private theorem lowCofactorSize4 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (96+k))=550785221169980 := by
  decide +kernel
private theorem lowCofactorSizePrefix4 : (∑ k∈Finset.range 120,lowCofactorSizeSlice k)=2778458511199660 :=
  join lowCofactorSizeSlice 96 24 2227673290029680 550785221169980 lowCofactorSizePrefix3 lowCofactorSize4
private theorem lowCofactorSize5 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (120+k))=548330651775356 := by
  decide +kernel
private theorem lowCofactorSizePrefix5 : (∑ k∈Finset.range 144,lowCofactorSizeSlice k)=3326789162975016 :=
  join lowCofactorSizeSlice 120 24 2778458511199660 548330651775356 lowCofactorSizePrefix4 lowCofactorSize5
private theorem lowCofactorSize6 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (144+k))=545875417950908 := by
  decide +kernel
private theorem lowCofactorSizePrefix6 : (∑ k∈Finset.range 168,lowCofactorSizeSlice k)=3872664580925924 :=
  join lowCofactorSizeSlice 144 24 3326789162975016 545875417950908 lowCofactorSizePrefix5 lowCofactorSize6
private theorem lowCofactorSize7 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (168+k))=543419519696636 := by
  decide +kernel
private theorem lowCofactorSizePrefix7 : (∑ k∈Finset.range 192,lowCofactorSizeSlice k)=4416084100622560 :=
  join lowCofactorSizeSlice 168 24 3872664580925924 543419519696636 lowCofactorSizePrefix6 lowCofactorSize7
private theorem lowCofactorSize8 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (192+k))=540962957012540 := by
  decide +kernel
private theorem lowCofactorSizePrefix8 : (∑ k∈Finset.range 216,lowCofactorSizeSlice k)=4957047057635100 :=
  join lowCofactorSizeSlice 192 24 4416084100622560 540962957012540 lowCofactorSizePrefix7 lowCofactorSize8
private theorem lowCofactorSize9 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (216+k))=538505729898620 := by
  decide +kernel
private theorem lowCofactorSizePrefix9 : (∑ k∈Finset.range 240,lowCofactorSizeSlice k)=5495552787533720 :=
  join lowCofactorSizeSlice 216 24 4957047057635100 538505729898620 lowCofactorSizePrefix8 lowCofactorSize9
private theorem lowCofactorSize10 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (240+k))=536047838354876 := by
  decide +kernel
private theorem lowCofactorSizePrefix10 : (∑ k∈Finset.range 264,lowCofactorSizeSlice k)=6031600625888596 :=
  join lowCofactorSizeSlice 240 24 5495552787533720 536047838354876 lowCofactorSizePrefix9 lowCofactorSize10
private theorem lowCofactorSize11 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (264+k))=533589282381308 := by
  decide +kernel
private theorem lowCofactorSizePrefix11 : (∑ k∈Finset.range 288,lowCofactorSizeSlice k)=6565189908269904 :=
  join lowCofactorSizeSlice 264 24 6031600625888596 533589282381308 lowCofactorSizePrefix10 lowCofactorSize11
private theorem lowCofactorSize12 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (288+k))=531130061977916 := by
  decide +kernel
private theorem lowCofactorSizePrefix12 : (∑ k∈Finset.range 312,lowCofactorSizeSlice k)=7096319970247820 :=
  join lowCofactorSizeSlice 288 24 6565189908269904 531130061977916 lowCofactorSizePrefix11 lowCofactorSize12
private theorem lowCofactorSize13 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (312+k))=528670177144700 := by
  decide +kernel
private theorem lowCofactorSizePrefix13 : (∑ k∈Finset.range 336,lowCofactorSizeSlice k)=7624990147392520 :=
  join lowCofactorSizeSlice 312 24 7096319970247820 528670177144700 lowCofactorSizePrefix12 lowCofactorSize13
private theorem lowCofactorSize14 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (336+k))=526209627881660 := by
  decide +kernel
private theorem lowCofactorSizePrefix14 : (∑ k∈Finset.range 360,lowCofactorSizeSlice k)=8151199775274180 :=
  join lowCofactorSizeSlice 336 24 7624990147392520 526209627881660 lowCofactorSizePrefix13 lowCofactorSize14
private theorem lowCofactorSize15 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (360+k))=523748414188796 := by
  decide +kernel
private theorem lowCofactorSizePrefix15 : (∑ k∈Finset.range 384,lowCofactorSizeSlice k)=8674948189462976 :=
  join lowCofactorSizeSlice 360 24 8151199775274180 523748414188796 lowCofactorSizePrefix14 lowCofactorSize15
private theorem lowCofactorSize16 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (384+k))=521286536066108 := by
  decide +kernel
private theorem lowCofactorSizePrefix16 : (∑ k∈Finset.range 408,lowCofactorSizeSlice k)=9196234725529084 :=
  join lowCofactorSizeSlice 384 24 8674948189462976 521286536066108 lowCofactorSizePrefix15 lowCofactorSize16
private theorem lowCofactorSize17 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (408+k))=518823993513596 := by
  decide +kernel
private theorem lowCofactorSizePrefix17 : (∑ k∈Finset.range 432,lowCofactorSizeSlice k)=9715058719042680 :=
  join lowCofactorSizeSlice 408 24 9196234725529084 518823993513596 lowCofactorSizePrefix16 lowCofactorSize17
private theorem lowCofactorSize18 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (432+k))=516360786531260 := by
  decide +kernel
private theorem lowCofactorSizePrefix18 : (∑ k∈Finset.range 456,lowCofactorSizeSlice k)=10231419505573940 :=
  join lowCofactorSizeSlice 432 24 9715058719042680 516360786531260 lowCofactorSizePrefix17 lowCofactorSize18
private theorem lowCofactorSize19 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (456+k))=513896915119100 := by
  decide +kernel
private theorem lowCofactorSizePrefix19 : (∑ k∈Finset.range 480,lowCofactorSizeSlice k)=10745316420693040 :=
  join lowCofactorSizeSlice 456 24 10231419505573940 513896915119100 lowCofactorSizePrefix18 lowCofactorSize19
private theorem lowCofactorSize20 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (480+k))=511432379277116 := by
  decide +kernel
private theorem lowCofactorSizePrefix20 : (∑ k∈Finset.range 504,lowCofactorSizeSlice k)=11256748799970156 :=
  join lowCofactorSizeSlice 480 24 10745316420693040 511432379277116 lowCofactorSizePrefix19 lowCofactorSize20
private theorem lowCofactorSize21 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (504+k))=508967179005308 := by
  decide +kernel
private theorem lowCofactorSizePrefix21 : (∑ k∈Finset.range 528,lowCofactorSizeSlice k)=11765715978975464 :=
  join lowCofactorSizeSlice 504 24 11256748799970156 508967179005308 lowCofactorSizePrefix20 lowCofactorSize21
private theorem lowCofactorSize22 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (528+k))=506501314303676 := by
  decide +kernel
private theorem lowCofactorSizePrefix22 : (∑ k∈Finset.range 552,lowCofactorSizeSlice k)=12272217293279140 :=
  join lowCofactorSizeSlice 528 24 11765715978975464 506501314303676 lowCofactorSizePrefix21 lowCofactorSize22
private theorem lowCofactorSize23 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (552+k))=504034785172220 := by
  decide +kernel
private theorem lowCofactorSizePrefix23 : (∑ k∈Finset.range 576,lowCofactorSizeSlice k)=12776252078451360 :=
  join lowCofactorSizeSlice 552 24 12272217293279140 504034785172220 lowCofactorSizePrefix22 lowCofactorSize23
private theorem lowCofactorSize24 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (576+k))=501567591610940 := by
  decide +kernel
private theorem lowCofactorSizePrefix24 : (∑ k∈Finset.range 600,lowCofactorSizeSlice k)=13277819670062300 :=
  join lowCofactorSizeSlice 576 24 12776252078451360 501567591610940 lowCofactorSizePrefix23 lowCofactorSize24
private theorem lowCofactorSize25 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (600+k))=499099733619836 := by
  decide +kernel
private theorem lowCofactorSizePrefix25 : (∑ k∈Finset.range 624,lowCofactorSizeSlice k)=13776919403682136 :=
  join lowCofactorSizeSlice 600 24 13277819670062300 499099733619836 lowCofactorSizePrefix24 lowCofactorSize25
private theorem lowCofactorSize26 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (624+k))=496631211198908 := by
  decide +kernel
private theorem lowCofactorSizePrefix26 : (∑ k∈Finset.range 648,lowCofactorSizeSlice k)=14273550614881044 :=
  join lowCofactorSizeSlice 624 24 13776919403682136 496631211198908 lowCofactorSizePrefix25 lowCofactorSize26
private theorem lowCofactorSize27 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (648+k))=494162024348156 := by
  decide +kernel
private theorem lowCofactorSizePrefix27 : (∑ k∈Finset.range 672,lowCofactorSizeSlice k)=14767712639229200 :=
  join lowCofactorSizeSlice 648 24 14273550614881044 494162024348156 lowCofactorSizePrefix26 lowCofactorSize27
private theorem lowCofactorSize28 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (672+k))=491692173067580 := by
  decide +kernel
private theorem lowCofactorSizePrefix28 : (∑ k∈Finset.range 696,lowCofactorSizeSlice k)=15259404812296780 :=
  join lowCofactorSizeSlice 672 24 14767712639229200 491692173067580 lowCofactorSizePrefix27 lowCofactorSize28
private theorem lowCofactorSize29 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (696+k))=489221657357180 := by
  decide +kernel
private theorem lowCofactorSizePrefix29 : (∑ k∈Finset.range 720,lowCofactorSizeSlice k)=15748626469653960 :=
  join lowCofactorSizeSlice 696 24 15259404812296780 489221657357180 lowCofactorSizePrefix28 lowCofactorSize29
private theorem lowCofactorSize30 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (720+k))=486750477216956 := by
  decide +kernel
private theorem lowCofactorSizePrefix30 : (∑ k∈Finset.range 744,lowCofactorSizeSlice k)=16235376946870916 :=
  join lowCofactorSizeSlice 720 24 15748626469653960 486750477216956 lowCofactorSizePrefix29 lowCofactorSize30
private theorem lowCofactorSize31 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (744+k))=484278632646908 := by
  decide +kernel
private theorem lowCofactorSizePrefix31 : (∑ k∈Finset.range 768,lowCofactorSizeSlice k)=16719655579517824 :=
  join lowCofactorSizeSlice 744 24 16235376946870916 484278632646908 lowCofactorSizePrefix30 lowCofactorSize31
private theorem lowCofactorSize32 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (768+k))=481806123647036 := by
  decide +kernel
private theorem lowCofactorSizePrefix32 : (∑ k∈Finset.range 792,lowCofactorSizeSlice k)=17201461703164860 :=
  join lowCofactorSizeSlice 768 24 16719655579517824 481806123647036 lowCofactorSizePrefix31 lowCofactorSize32
private theorem lowCofactorSize33 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (792+k))=479332950217340 := by
  decide +kernel
private theorem lowCofactorSizePrefix33 : (∑ k∈Finset.range 816,lowCofactorSizeSlice k)=17680794653382200 :=
  join lowCofactorSizeSlice 792 24 17201461703164860 479332950217340 lowCofactorSizePrefix32 lowCofactorSize33
private theorem lowCofactorSize34 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (816+k))=476859112357820 := by
  decide +kernel
private theorem lowCofactorSizePrefix34 : (∑ k∈Finset.range 840,lowCofactorSizeSlice k)=18157653765740020 :=
  join lowCofactorSizeSlice 816 24 17680794653382200 476859112357820 lowCofactorSizePrefix33 lowCofactorSize34
private theorem lowCofactorSize35 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (840+k))=474384610068476 := by
  decide +kernel
private theorem lowCofactorSizePrefix35 : (∑ k∈Finset.range 864,lowCofactorSizeSlice k)=18632038375808496 :=
  join lowCofactorSizeSlice 840 24 18157653765740020 474384610068476 lowCofactorSizePrefix34 lowCofactorSize35
private theorem lowCofactorSize36 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (864+k))=471909443349308 := by
  decide +kernel
private theorem lowCofactorSizePrefix36 : (∑ k∈Finset.range 888,lowCofactorSizeSlice k)=19103947819157804 :=
  join lowCofactorSizeSlice 864 24 18632038375808496 471909443349308 lowCofactorSizePrefix35 lowCofactorSize36
private theorem lowCofactorSize37 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (888+k))=469433612200316 := by
  decide +kernel
private theorem lowCofactorSizePrefix37 : (∑ k∈Finset.range 912,lowCofactorSizeSlice k)=19573381431358120 :=
  join lowCofactorSizeSlice 888 24 19103947819157804 469433612200316 lowCofactorSizePrefix36 lowCofactorSize37
private theorem lowCofactorSize38 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (912+k))=466957116621500 := by
  decide +kernel
private theorem lowCofactorSizePrefix38 : (∑ k∈Finset.range 936,lowCofactorSizeSlice k)=20040338547979620 :=
  join lowCofactorSizeSlice 912 24 19573381431358120 466957116621500 lowCofactorSizePrefix37 lowCofactorSize38
private theorem lowCofactorSize39 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (936+k))=464479956612860 := by
  decide +kernel
private theorem lowCofactorSizePrefix39 : (∑ k∈Finset.range 960,lowCofactorSizeSlice k)=20504818504592480 :=
  join lowCofactorSizeSlice 936 24 20040338547979620 464479956612860 lowCofactorSizePrefix38 lowCofactorSize39
private theorem lowCofactorSize40 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (960+k))=462002132174396 := by
  decide +kernel
private theorem lowCofactorSizePrefix40 : (∑ k∈Finset.range 984,lowCofactorSizeSlice k)=20966820636766876 :=
  join lowCofactorSizeSlice 960 24 20504818504592480 462002132174396 lowCofactorSizePrefix39 lowCofactorSize40
private theorem lowCofactorSize41 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (984+k))=459523643306108 := by
  decide +kernel
private theorem lowCofactorSizePrefix41 : (∑ k∈Finset.range 1008,lowCofactorSizeSlice k)=21426344280072984 :=
  join lowCofactorSizeSlice 984 24 20966820636766876 459523643306108 lowCofactorSizePrefix40 lowCofactorSize41
private theorem lowCofactorSize42 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (1008+k))=457044490007996 := by
  decide +kernel
private theorem lowCofactorSizePrefix42 : (∑ k∈Finset.range 1032,lowCofactorSizeSlice k)=21883388770080980 :=
  join lowCofactorSizeSlice 1008 24 21426344280072984 457044490007996 lowCofactorSizePrefix41 lowCofactorSize42
private theorem lowCofactorSize43 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (1032+k))=454564672280060 := by
  decide +kernel
private theorem lowCofactorSizePrefix43 : (∑ k∈Finset.range 1056,lowCofactorSizeSlice k)=22337953442361040 :=
  join lowCofactorSizeSlice 1032 24 21883388770080980 454564672280060 lowCofactorSizePrefix42 lowCofactorSize43
private theorem lowCofactorSize44 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (1056+k))=452084190122300 := by
  decide +kernel
private theorem lowCofactorSizePrefix44 : (∑ k∈Finset.range 1080,lowCofactorSizeSlice k)=22790037632483340 :=
  join lowCofactorSizeSlice 1056 24 22337953442361040 452084190122300 lowCofactorSizePrefix43 lowCofactorSize44
private theorem lowCofactorSize45 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (1080+k))=449603043534716 := by
  decide +kernel
private theorem lowCofactorSizePrefix45 : (∑ k∈Finset.range 1104,lowCofactorSizeSlice k)=23239640676018056 :=
  join lowCofactorSizeSlice 1080 24 22790037632483340 449603043534716 lowCofactorSizePrefix44 lowCofactorSize45
private theorem lowCofactorSize46 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (1104+k))=447121232517308 := by
  decide +kernel
private theorem lowCofactorSizePrefix46 : (∑ k∈Finset.range 1128,lowCofactorSizeSlice k)=23686761908535364 :=
  join lowCofactorSizeSlice 1104 24 23239640676018056 447121232517308 lowCofactorSizePrefix45 lowCofactorSize46
private theorem lowCofactorSize47 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (1128+k))=444638757070076 := by
  decide +kernel
private theorem lowCofactorSizePrefix47 : (∑ k∈Finset.range 1152,lowCofactorSizeSlice k)=24131400665605440 :=
  join lowCofactorSizeSlice 1128 24 23686761908535364 444638757070076 lowCofactorSizePrefix46 lowCofactorSize47
private theorem lowCofactorSize48 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (1152+k))=442155617193020 := by
  decide +kernel
private theorem lowCofactorSizePrefix48 : (∑ k∈Finset.range 1176,lowCofactorSizeSlice k)=24573556282798460 :=
  join lowCofactorSizeSlice 1152 24 24131400665605440 442155617193020 lowCofactorSizePrefix47 lowCofactorSize48
private theorem lowCofactorSize49 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (1176+k))=439671812886140 := by
  decide +kernel
private theorem lowCofactorSizePrefix49 : (∑ k∈Finset.range 1200,lowCofactorSizeSlice k)=25013228095684600 :=
  join lowCofactorSizeSlice 1176 24 24573556282798460 439671812886140 lowCofactorSizePrefix48 lowCofactorSize49
private theorem lowCofactorSize50 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (1200+k))=437187344149436 := by
  decide +kernel
private theorem lowCofactorSizePrefix50 : (∑ k∈Finset.range 1224,lowCofactorSizeSlice k)=25450415439834036 :=
  join lowCofactorSizeSlice 1200 24 25013228095684600 437187344149436 lowCofactorSizePrefix49 lowCofactorSize50
private theorem lowCofactorSize51 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (1224+k))=434702210982908 := by
  decide +kernel
private theorem lowCofactorSizePrefix51 : (∑ k∈Finset.range 1248,lowCofactorSizeSlice k)=25885117650816944 :=
  join lowCofactorSizeSlice 1224 24 25450415439834036 434702210982908 lowCofactorSizePrefix50 lowCofactorSize51
private theorem lowCofactorSize52 : (∑ k∈Finset.range 24,lowCofactorSizeSlice (1248+k))=432216413386556 := by
  decide +kernel
private theorem lowCofactorSizePrefix52 : (∑ k∈Finset.range 1272,lowCofactorSizeSlice k)=26317334064203500 :=
  join lowCofactorSizeSlice 1248 24 25885117650816944 432216413386556 lowCofactorSizePrefix51 lowCofactorSize52
private theorem lowCofactorSize53 : (∑ k∈Finset.range 6,lowCofactorSizeSlice (1272+k))=98699972577075 := by
  decide +kernel
private theorem lowCofactorSizePrefix53 : (∑ k∈Finset.range 1278,lowCofactorSizeSlice k)=26416034036780575 :=
  join lowCofactorSizeSlice 1272 6 26317334064203500 98699972577075 lowCofactorSizePrefix52 lowCofactorSize53
private theorem lowCofactorSizeFast : fastShearCount 1048575 10022555246 1277 8116 96127=26416034036780575 := lowCofactorSizePrefix53
private theorem lowCofactorSize : shearCount 1048575 10022555246 1277 8116 96127=26416034036780575 :=
  (fastShearCount_eq 1048575 10022555246 1277 8116 96127 (by decide)).trans lowCofactorSizeFast

private def lowCofactorGradeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 10022555246 1277 8116 96127 k r 1 0
private theorem lowCofactorGrade0 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (0+k))=1720571802214583076 := by
  decide +kernel
private theorem lowCofactorGradePrefix0 : (∑ k∈Finset.range 24,lowCofactorGradeSlice k)=1720571802214583076 :=
  by simpa only [Nat.zero_add] using lowCofactorGrade0
private theorem lowCofactorGrade1 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (24+k))=1723986537663150756 := by
  decide +kernel
private theorem lowCofactorGradePrefix1 : (∑ k∈Finset.range 48,lowCofactorGradeSlice k)=3444558339877733832 :=
  join lowCofactorGradeSlice 24 24 1720571802214583076 1723986537663150756 lowCofactorGradePrefix0 lowCofactorGrade1
private theorem lowCofactorGrade2 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (48+k))=1727278172892535332 := by
  decide +kernel
private theorem lowCofactorGradePrefix2 : (∑ k∈Finset.range 72,lowCofactorGradeSlice k)=5171836512770269164 :=
  join lowCofactorGradeSlice 48 24 3444558339877733832 1727278172892535332 lowCofactorGradePrefix1 lowCofactorGrade2
private theorem lowCofactorGrade3 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (72+k))=1730446676010105252 := by
  decide +kernel
private theorem lowCofactorGradePrefix3 : (∑ k∈Finset.range 96,lowCofactorGradeSlice k)=6902283188780374416 :=
  join lowCofactorGradeSlice 72 24 5171836512770269164 1730446676010105252 lowCofactorGradePrefix2 lowCofactorGrade3
private theorem lowCofactorGrade4 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (96+k))=1733492015123228964 := by
  decide +kernel
private theorem lowCofactorGradePrefix4 : (∑ k∈Finset.range 120,lowCofactorGradeSlice k)=8635775203903603380 :=
  join lowCofactorGradeSlice 96 24 6902283188780374416 1733492015123228964 lowCofactorGradePrefix3 lowCofactorGrade4
private theorem lowCofactorGrade5 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (120+k))=1736414158339274916 := by
  decide +kernel
private theorem lowCofactorGradePrefix5 : (∑ k∈Finset.range 144,lowCofactorGradeSlice k)=10372189362242878296 :=
  join lowCofactorGradeSlice 120 24 8635775203903603380 1736414158339274916 lowCofactorGradePrefix4 lowCofactorGrade5
private theorem lowCofactorGrade6 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (144+k))=1739213073765611556 := by
  decide +kernel
private theorem lowCofactorGradePrefix6 : (∑ k∈Finset.range 168,lowCofactorGradeSlice k)=12111402436008489852 :=
  join lowCofactorGradeSlice 144 24 10372189362242878296 1739213073765611556 lowCofactorGradePrefix5 lowCofactorGrade6
private theorem lowCofactorGrade7 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (168+k))=1741888729509607332 := by
  decide +kernel
private theorem lowCofactorGradePrefix7 : (∑ k∈Finset.range 192,lowCofactorGradeSlice k)=13853291165518097184 :=
  join lowCofactorGradeSlice 168 24 12111402436008489852 1741888729509607332 lowCofactorGradePrefix6 lowCofactorGrade7
private theorem lowCofactorGrade8 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (192+k))=1744441093678630692 := by
  decide +kernel
private theorem lowCofactorGradePrefix8 : (∑ k∈Finset.range 216,lowCofactorGradeSlice k)=15597732259196727876 :=
  join lowCofactorGradeSlice 192 24 13853291165518097184 1744441093678630692 lowCofactorGradePrefix7 lowCofactorGrade8
private theorem lowCofactorGrade9 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (216+k))=1746870134380050084 := by
  decide +kernel
private theorem lowCofactorGradePrefix9 : (∑ k∈Finset.range 240,lowCofactorGradeSlice k)=17344602393576777960 :=
  join lowCofactorGradeSlice 216 24 15597732259196727876 1746870134380050084 lowCofactorGradePrefix8 lowCofactorGrade9
private theorem lowCofactorGrade10 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (240+k))=1749175819721233956 := by
  decide +kernel
private theorem lowCofactorGradePrefix10 : (∑ k∈Finset.range 264,lowCofactorGradeSlice k)=19093778213298011916 :=
  join lowCofactorGradeSlice 240 24 17344602393576777960 1749175819721233956 lowCofactorGradePrefix9 lowCofactorGrade10
private theorem lowCofactorGrade11 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (264+k))=1751358117809550756 := by
  decide +kernel
private theorem lowCofactorGradePrefix11 : (∑ k∈Finset.range 288,lowCofactorGradeSlice k)=20845136331107562672 :=
  join lowCofactorGradeSlice 264 24 19093778213298011916 1751358117809550756 lowCofactorGradePrefix10 lowCofactorGrade11
private theorem lowCofactorGrade12 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (288+k))=1753416996752368932 := by
  decide +kernel
private theorem lowCofactorGradePrefix12 : (∑ k∈Finset.range 312,lowCofactorGradeSlice k)=22598553327859931604 :=
  join lowCofactorGradeSlice 288 24 20845136331107562672 1753416996752368932 lowCofactorGradePrefix11 lowCofactorGrade12
private theorem lowCofactorGrade13 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (312+k))=1755352424657056932 := by
  decide +kernel
private theorem lowCofactorGradePrefix13 : (∑ k∈Finset.range 336,lowCofactorGradeSlice k)=24353905752516988536 :=
  join lowCofactorGradeSlice 312 24 22598553327859931604 1755352424657056932 lowCofactorGradePrefix12 lowCofactorGrade13
private theorem lowCofactorGrade14 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (336+k))=1757164369630983204 := by
  decide +kernel
private theorem lowCofactorGradePrefix14 : (∑ k∈Finset.range 360,lowCofactorGradeSlice k)=26111070122147971740 :=
  join lowCofactorGradeSlice 336 24 24353905752516988536 1757164369630983204 lowCofactorGradePrefix13 lowCofactorGrade14
private theorem lowCofactorGrade15 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (360+k))=1758852799781516196 := by
  decide +kernel
private theorem lowCofactorGradePrefix15 : (∑ k∈Finset.range 384,lowCofactorGradeSlice k)=27869922921929487936 :=
  join lowCofactorGradeSlice 360 24 26111070122147971740 1758852799781516196 lowCofactorGradePrefix14 lowCofactorGrade15
private theorem lowCofactorGrade16 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (384+k))=1760417683216024356 := by
  decide +kernel
private theorem lowCofactorGradePrefix16 : (∑ k∈Finset.range 408,lowCofactorGradeSlice k)=29630340605145512292 :=
  join lowCofactorGradeSlice 384 24 27869922921929487936 1760417683216024356 lowCofactorGradePrefix15 lowCofactorGrade16
private theorem lowCofactorGrade17 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (408+k))=1761858988041876132 := by
  decide +kernel
private theorem lowCofactorGradePrefix17 : (∑ k∈Finset.range 432,lowCofactorGradeSlice k)=31392199593187388424 :=
  join lowCofactorGradeSlice 408 24 29630340605145512292 1761858988041876132 lowCofactorGradePrefix16 lowCofactorGrade17
private theorem lowCofactorGrade18 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (432+k))=1763176682366439972 := by
  decide +kernel
private theorem lowCofactorGradePrefix18 : (∑ k∈Finset.range 456,lowCofactorGradeSlice k)=33155376275553828396 :=
  join lowCofactorGradeSlice 432 24 31392199593187388424 1763176682366439972 lowCofactorGradePrefix17 lowCofactorGrade18
private theorem lowCofactorGrade19 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (456+k))=1764370734297084324 := by
  decide +kernel
private theorem lowCofactorGradePrefix19 : (∑ k∈Finset.range 480,lowCofactorGradeSlice k)=34919747009850912720 :=
  join lowCofactorGradeSlice 456 24 33155376275553828396 1764370734297084324 lowCofactorGradePrefix18 lowCofactorGrade19
private theorem lowCofactorGrade20 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (480+k))=1765441111941177636 := by
  decide +kernel
private theorem lowCofactorGradePrefix20 : (∑ k∈Finset.range 504,lowCofactorGradeSlice k)=36685188121792090356 :=
  join lowCofactorGradeSlice 480 24 34919747009850912720 1765441111941177636 lowCofactorGradePrefix19 lowCofactorGrade20
private theorem lowCofactorGrade21 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (504+k))=1766387783406088356 := by
  decide +kernel
private theorem lowCofactorGradePrefix21 : (∑ k∈Finset.range 528,lowCofactorGradeSlice k)=38451575905198178712 :=
  join lowCofactorGradeSlice 504 24 36685188121792090356 1766387783406088356 lowCofactorGradePrefix20 lowCofactorGrade21
private theorem lowCofactorGrade22 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (528+k))=1767210716799184932 := by
  decide +kernel
private theorem lowCofactorGradePrefix22 : (∑ k∈Finset.range 552,lowCofactorGradeSlice k)=40218786621997363644 :=
  join lowCofactorGradeSlice 528 24 38451575905198178712 1767210716799184932 lowCofactorGradePrefix21 lowCofactorGrade22
private theorem lowCofactorGrade23 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (552+k))=1767909880227835812 := by
  decide +kernel
private theorem lowCofactorGradePrefix23 : (∑ k∈Finset.range 576,lowCofactorGradeSlice k)=41986696502225199456 :=
  join lowCofactorGradeSlice 552 24 40218786621997363644 1767909880227835812 lowCofactorGradePrefix22 lowCofactorGrade23
private theorem lowCofactorGrade24 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (576+k))=1768485241799409444 := by
  decide +kernel
private theorem lowCofactorGradePrefix24 : (∑ k∈Finset.range 600,lowCofactorGradeSlice k)=43755181744024608900 :=
  join lowCofactorGradeSlice 576 24 41986696502225199456 1768485241799409444 lowCofactorGradePrefix23 lowCofactorGrade24
private theorem lowCofactorGrade25 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (600+k))=1768936769621274276 := by
  decide +kernel
private theorem lowCofactorGradePrefix25 : (∑ k∈Finset.range 624,lowCofactorGradeSlice k)=45524118513645883176 :=
  join lowCofactorGradeSlice 600 24 43755181744024608900 1768936769621274276 lowCofactorGradePrefix24 lowCofactorGrade25
private theorem lowCofactorGrade26 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (624+k))=1769264431800798756 := by
  decide +kernel
private theorem lowCofactorGradePrefix26 : (∑ k∈Finset.range 648,lowCofactorGradeSlice k)=47293382945446681932 :=
  join lowCofactorGradeSlice 624 24 45524118513645883176 1769264431800798756 lowCofactorGradePrefix25 lowCofactorGrade26
private theorem lowCofactorGrade27 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (648+k))=1769468196445351332 := by
  decide +kernel
private theorem lowCofactorGradePrefix27 : (∑ k∈Finset.range 672,lowCofactorGradeSlice k)=49062851141892033264 :=
  join lowCofactorGradeSlice 648 24 47293382945446681932 1769468196445351332 lowCofactorGradePrefix26 lowCofactorGrade27
private theorem lowCofactorGrade28 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (672+k))=1769548031662300452 := by
  decide +kernel
private theorem lowCofactorGradePrefix28 : (∑ k∈Finset.range 696,lowCofactorGradeSlice k)=50832399173554333716 :=
  join lowCofactorGradeSlice 672 24 49062851141892033264 1769548031662300452 lowCofactorGradePrefix27 lowCofactorGrade28
private theorem lowCofactorGrade29 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (696+k))=1769503905559014564 := by
  decide +kernel
private theorem lowCofactorGradePrefix29 : (∑ k∈Finset.range 720,lowCofactorGradeSlice k)=52601903079113348280 :=
  join lowCofactorGradeSlice 696 24 50832399173554333716 1769503905559014564 lowCofactorGradePrefix28 lowCofactorGrade29
private theorem lowCofactorGrade30 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (720+k))=1769335786242862116 := by
  decide +kernel
private theorem lowCofactorGradePrefix30 : (∑ k∈Finset.range 744,lowCofactorGradeSlice k)=54371238865356210396 :=
  join lowCofactorGradeSlice 720 24 52601903079113348280 1769335786242862116 lowCofactorGradePrefix29 lowCofactorGrade30
private theorem lowCofactorGrade31 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (744+k))=1769043641821211556 := by
  decide +kernel
private theorem lowCofactorGradePrefix31 : (∑ k∈Finset.range 768,lowCofactorGradeSlice k)=56140282507177421952 :=
  join lowCofactorGradeSlice 744 24 54371238865356210396 1769043641821211556 lowCofactorGradePrefix30 lowCofactorGrade31
private theorem lowCofactorGrade32 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (768+k))=1768627440401431332 := by
  decide +kernel
private theorem lowCofactorGradePrefix32 : (∑ k∈Finset.range 792,lowCofactorGradeSlice k)=57908909947578853284 :=
  join lowCofactorGradeSlice 768 24 56140282507177421952 1768627440401431332 lowCofactorGradePrefix31 lowCofactorGrade32
private theorem lowCofactorGrade33 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (792+k))=1768087150090889892 := by
  decide +kernel
private theorem lowCofactorGradePrefix33 : (∑ k∈Finset.range 816,lowCofactorGradeSlice k)=59676997097669743176 :=
  join lowCofactorGradeSlice 792 24 57908909947578853284 1768087150090889892 lowCofactorGradePrefix32 lowCofactorGrade33
private theorem lowCofactorGrade34 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (816+k))=1767422738996955684 := by
  decide +kernel
private theorem lowCofactorGradePrefix34 : (∑ k∈Finset.range 840,lowCofactorGradeSlice k)=61444419836666698860 :=
  join lowCofactorGradeSlice 816 24 59676997097669743176 1767422738996955684 lowCofactorGradePrefix33 lowCofactorGrade34
private theorem lowCofactorGrade35 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (840+k))=1766634175226997156 := by
  decide +kernel
private theorem lowCofactorGradePrefix35 : (∑ k∈Finset.range 864,lowCofactorGradeSlice k)=63211054011893696016 :=
  join lowCofactorGradeSlice 840 24 61444419836666698860 1766634175226997156 lowCofactorGradePrefix34 lowCofactorGrade35
private theorem lowCofactorGrade36 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (864+k))=1765721426888382756 := by
  decide +kernel
private theorem lowCofactorGradePrefix36 : (∑ k∈Finset.range 888,lowCofactorGradeSlice k)=64976775438782078772 :=
  join lowCofactorGradeSlice 864 24 63211054011893696016 1765721426888382756 lowCofactorGradePrefix35 lowCofactorGrade36
private theorem lowCofactorGrade37 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (888+k))=1764684462088480932 := by
  decide +kernel
private theorem lowCofactorGradePrefix37 : (∑ k∈Finset.range 912,lowCofactorGradeSlice k)=66741459900870559704 :=
  join lowCofactorGradeSlice 888 24 64976775438782078772 1764684462088480932 lowCofactorGradePrefix36 lowCofactorGrade37
private theorem lowCofactorGrade38 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (912+k))=1763523248934660132 := by
  decide +kernel
private theorem lowCofactorGradePrefix38 : (∑ k∈Finset.range 936,lowCofactorGradeSlice k)=68504983149805219836 :=
  join lowCofactorGradeSlice 912 24 66741459900870559704 1763523248934660132 lowCofactorGradePrefix37 lowCofactorGrade38
private theorem lowCofactorGrade39 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (936+k))=1762237755534288804 := by
  decide +kernel
private theorem lowCofactorGradePrefix39 : (∑ k∈Finset.range 960,lowCofactorGradeSlice k)=70267220905339508640 :=
  join lowCofactorGradeSlice 936 24 68504983149805219836 1762237755534288804 lowCofactorGradePrefix38 lowCofactorGrade39
private theorem lowCofactorGrade40 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (960+k))=1760827949994735396 := by
  decide +kernel
private theorem lowCofactorGradePrefix40 : (∑ k∈Finset.range 984,lowCofactorGradeSlice k)=72028048855334244036 :=
  join lowCofactorGradeSlice 960 24 70267220905339508640 1760827949994735396 lowCofactorGradePrefix39 lowCofactorGrade40
private theorem lowCofactorGrade41 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (984+k))=1759293800423368356 := by
  decide +kernel
private theorem lowCofactorGradePrefix41 : (∑ k∈Finset.range 1008,lowCofactorGradeSlice k)=73787342655757612392 :=
  join lowCofactorGradeSlice 984 24 72028048855334244036 1759293800423368356 lowCofactorGradePrefix40 lowCofactorGrade41
private theorem lowCofactorGrade42 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (1008+k))=1757635274927556132 := by
  decide +kernel
private theorem lowCofactorGradePrefix42 : (∑ k∈Finset.range 1032,lowCofactorGradeSlice k)=75544977930685168524 :=
  join lowCofactorGradeSlice 1008 24 73787342655757612392 1757635274927556132 lowCofactorGradePrefix41 lowCofactorGrade42
private theorem lowCofactorGrade43 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (1032+k))=1755852341614667172 := by
  decide +kernel
private theorem lowCofactorGradePrefix43 : (∑ k∈Finset.range 1056,lowCofactorGradeSlice k)=77300830272299835696 :=
  join lowCofactorGradeSlice 1032 24 75544977930685168524 1755852341614667172 lowCofactorGradePrefix42 lowCofactorGrade43
private theorem lowCofactorGrade44 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (1056+k))=1753944968592069924 := by
  decide +kernel
private theorem lowCofactorGradePrefix44 : (∑ k∈Finset.range 1080,lowCofactorGradeSlice k)=79054775240891905620 :=
  join lowCofactorGradeSlice 1056 24 77300830272299835696 1753944968592069924 lowCofactorGradePrefix43 lowCofactorGrade44
private theorem lowCofactorGrade45 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (1080+k))=1751913123967132836 := by
  decide +kernel
private theorem lowCofactorGradePrefix45 : (∑ k∈Finset.range 1104,lowCofactorGradeSlice k)=80806688364859038456 :=
  join lowCofactorGradeSlice 1080 24 79054775240891905620 1751913123967132836 lowCofactorGradePrefix44 lowCofactorGrade45
private theorem lowCofactorGrade46 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (1104+k))=1749756775847224356 := by
  decide +kernel
private theorem lowCofactorGradePrefix46 : (∑ k∈Finset.range 1128,lowCofactorGradeSlice k)=82556445140706262812 :=
  join lowCofactorGradeSlice 1104 24 80806688364859038456 1749756775847224356 lowCofactorGradePrefix45 lowCofactorGrade46
private theorem lowCofactorGrade47 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (1128+k))=1747475892339712932 := by
  decide +kernel
private theorem lowCofactorGradePrefix47 : (∑ k∈Finset.range 1152,lowCofactorGradeSlice k)=84303921033045975744 :=
  join lowCofactorGradeSlice 1128 24 82556445140706262812 1747475892339712932 lowCofactorGradePrefix46 lowCofactorGrade47
private theorem lowCofactorGrade48 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (1152+k))=1745070441551967012 := by
  decide +kernel
private theorem lowCofactorGradePrefix48 : (∑ k∈Finset.range 1176,lowCofactorGradeSlice k)=86048991474597942756 :=
  join lowCofactorGradeSlice 1152 24 84303921033045975744 1745070441551967012 lowCofactorGradePrefix47 lowCofactorGrade48
private theorem lowCofactorGrade49 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (1176+k))=1742540391591355044 := by
  decide +kernel
private theorem lowCofactorGradePrefix49 : (∑ k∈Finset.range 1200,lowCofactorGradeSlice k)=87791531866189297800 :=
  join lowCofactorGradeSlice 1176 24 86048991474597942756 1742540391591355044 lowCofactorGradePrefix48 lowCofactorGrade49
private theorem lowCofactorGrade50 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (1200+k))=1739885710565245476 := by
  decide +kernel
private theorem lowCofactorGradePrefix50 : (∑ k∈Finset.range 1224,lowCofactorGradeSlice k)=89531417576754543276 :=
  join lowCofactorGradeSlice 1200 24 87791531866189297800 1739885710565245476 lowCofactorGradePrefix49 lowCofactorGrade50
private theorem lowCofactorGrade51 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (1224+k))=1737106366581006756 := by
  decide +kernel
private theorem lowCofactorGradePrefix51 : (∑ k∈Finset.range 1248,lowCofactorGradeSlice k)=91268523943335550032 :=
  join lowCofactorGradeSlice 1224 24 89531417576754543276 1737106366581006756 lowCofactorGradePrefix50 lowCofactorGrade51
private theorem lowCofactorGrade52 : (∑ k∈Finset.range 24,lowCofactorGradeSlice (1248+k))=1734202327746007332 := by
  decide +kernel
private theorem lowCofactorGradePrefix52 : (∑ k∈Finset.range 1272,lowCofactorGradeSlice k)=93002726271081557364 :=
  join lowCofactorGradeSlice 1248 24 91268523943335550032 1734202327746007332 lowCofactorGradePrefix51 lowCofactorGrade52
private theorem lowCofactorGrade53 : (∑ k∈Finset.range 6,lowCofactorGradeSlice (1272+k))=397000084443812251 := by
  decide +kernel
private theorem lowCofactorGradePrefix53 : (∑ k∈Finset.range 1278,lowCofactorGradeSlice k)=93399726355525369615 :=
  join lowCofactorGradeSlice 1272 6 93002726271081557364 397000084443812251 lowCofactorGradePrefix52 lowCofactorGrade53
private theorem lowCofactorGradeFast : fastGradedMoment 1048575 10022555246 1277 8116 96127 1 0=93399726355525369615 := lowCofactorGradePrefix53
private theorem lowCofactorGrade : gradedMoment 1048575 10022555246 1277 8116 96127 1 0=93399726355525369615 :=
  (fastGradedMoment_eq 1048575 10022555246 1277 8116 96127 1 0 (by decide)).trans lowCofactorGradeFast

private def lowCofactorPowerSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 10022555246 1277 8116 96127 k r 0 1
private theorem lowCofactorPower0 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (0+k))=1723371762114 := by
  decide +kernel
private theorem lowCofactorPowerPrefix0 : (∑ k∈Finset.range 24,lowCofactorPowerSlice k)=1723371762114 :=
  by simpa only [Nat.zero_add] using lowCofactorPower0
private theorem lowCofactorPower1 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (24+k))=11955045572562 := by
  decide +kernel
private theorem lowCofactorPowerPrefix1 : (∑ k∈Finset.range 48,lowCofactorPowerSlice k)=13678417334676 :=
  join lowCofactorPowerSlice 24 24 1723371762114 11955045572562 lowCofactorPowerPrefix0 lowCofactorPower1
private theorem lowCofactorPower2 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (48+k))=32070202774242 := by
  decide +kernel
private theorem lowCofactorPowerPrefix2 : (∑ k∈Finset.range 72,lowCofactorPowerSlice k)=45748620108918 :=
  join lowCofactorPowerSlice 48 24 13678417334676 32070202774242 lowCofactorPowerPrefix1 lowCofactorPower2
private theorem lowCofactorPower3 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (72+k))=61689059214066 := by
  decide +kernel
private theorem lowCofactorPowerPrefix3 : (∑ k∈Finset.range 96,lowCofactorPowerSlice k)=107437679322984 :=
  join lowCofactorPowerSlice 72 24 45748620108918 61689059214066 lowCofactorPowerPrefix2 lowCofactorPower3
private theorem lowCofactorPower4 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (96+k))=100431830738946 := by
  decide +kernel
private theorem lowCofactorPowerPrefix4 : (∑ k∈Finset.range 120,lowCofactorPowerSlice k)=207869510061930 :=
  join lowCofactorPowerSlice 96 24 107437679322984 100431830738946 lowCofactorPowerPrefix3 lowCofactorPower4
private theorem lowCofactorPower5 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (120+k))=147918733195794 := by
  decide +kernel
private theorem lowCofactorPowerPrefix5 : (∑ k∈Finset.range 144,lowCofactorPowerSlice k)=355788243257724 :=
  join lowCofactorPowerSlice 120 24 207869510061930 147918733195794 lowCofactorPowerPrefix4 lowCofactorPower5
private theorem lowCofactorPower6 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (144+k))=203769982431522 := by
  decide +kernel
private theorem lowCofactorPowerPrefix6 : (∑ k∈Finset.range 168,lowCofactorPowerSlice k)=559558225689246 :=
  join lowCofactorPowerSlice 144 24 355788243257724 203769982431522 lowCofactorPowerPrefix5 lowCofactorPower6
private theorem lowCofactorPower7 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (168+k))=267605794293042 := by
  decide +kernel
private theorem lowCofactorPowerPrefix7 : (∑ k∈Finset.range 192,lowCofactorPowerSlice k)=827164019982288 :=
  join lowCofactorPowerSlice 168 24 559558225689246 267605794293042 lowCofactorPowerPrefix6 lowCofactorPower7
private theorem lowCofactorPower8 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (192+k))=339046384627266 := by
  decide +kernel
private theorem lowCofactorPowerPrefix8 : (∑ k∈Finset.range 216,lowCofactorPowerSlice k)=1166210404609554 :=
  join lowCofactorPowerSlice 192 24 827164019982288 339046384627266 lowCofactorPowerPrefix7 lowCofactorPower8
private theorem lowCofactorPower9 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (216+k))=417711969281106 := by
  decide +kernel
private theorem lowCofactorPowerPrefix9 : (∑ k∈Finset.range 240,lowCofactorPowerSlice k)=1583922373890660 :=
  join lowCofactorPowerSlice 216 24 1166210404609554 417711969281106 lowCofactorPowerPrefix8 lowCofactorPower9
private theorem lowCofactorPower10 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (240+k))=503222764101474 := by
  decide +kernel
private theorem lowCofactorPowerPrefix10 : (∑ k∈Finset.range 264,lowCofactorPowerSlice k)=2087145137992134 :=
  join lowCofactorPowerSlice 240 24 1583922373890660 503222764101474 lowCofactorPowerPrefix9 lowCofactorPower10
private theorem lowCofactorPower11 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (264+k))=595198984935282 := by
  decide +kernel
private theorem lowCofactorPowerPrefix11 : (∑ k∈Finset.range 288,lowCofactorPowerSlice k)=2682344122927416 :=
  join lowCofactorPowerSlice 264 24 2087145137992134 595198984935282 lowCofactorPowerPrefix10 lowCofactorPower11
private theorem lowCofactorPower12 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (288+k))=693260847629442 := by
  decide +kernel
private theorem lowCofactorPowerPrefix12 : (∑ k∈Finset.range 312,lowCofactorPowerSlice k)=3375604970556858 :=
  join lowCofactorPowerSlice 288 24 2682344122927416 693260847629442 lowCofactorPowerPrefix11 lowCofactorPower12
private theorem lowCofactorPower13 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (312+k))=797028568030866 := by
  decide +kernel
private theorem lowCofactorPowerPrefix13 : (∑ k∈Finset.range 336,lowCofactorPowerSlice k)=4172633538587724 :=
  join lowCofactorPowerSlice 312 24 3375604970556858 797028568030866 lowCofactorPowerPrefix12 lowCofactorPower13
private theorem lowCofactorPower14 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (336+k))=906122361986466 := by
  decide +kernel
private theorem lowCofactorPowerPrefix14 : (∑ k∈Finset.range 360,lowCofactorPowerSlice k)=5078755900574190 :=
  join lowCofactorPowerSlice 336 24 4172633538587724 906122361986466 lowCofactorPowerPrefix13 lowCofactorPower14
private theorem lowCofactorPower15 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (360+k))=1020162445343154 := by
  decide +kernel
private theorem lowCofactorPowerPrefix15 : (∑ k∈Finset.range 384,lowCofactorPowerSlice k)=6098918345917344 :=
  join lowCofactorPowerSlice 360 24 5078755900574190 1020162445343154 lowCofactorPowerPrefix14 lowCofactorPower15
private theorem lowCofactorPower16 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (384+k))=1138769033947842 := by
  decide +kernel
private theorem lowCofactorPowerPrefix16 : (∑ k∈Finset.range 408,lowCofactorPowerSlice k)=7237687379865186 :=
  join lowCofactorPowerSlice 384 24 6098918345917344 1138769033947842 lowCofactorPowerPrefix15 lowCofactorPower16
private theorem lowCofactorPower17 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (408+k))=1261562343647442 := by
  decide +kernel
private theorem lowCofactorPowerPrefix17 : (∑ k∈Finset.range 432,lowCofactorPowerSlice k)=8499249723512628 :=
  join lowCofactorPowerSlice 408 24 7237687379865186 1261562343647442 lowCofactorPowerPrefix16 lowCofactorPower17
private theorem lowCofactorPower18 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (432+k))=1388162590288866 := by
  decide +kernel
private theorem lowCofactorPowerPrefix18 : (∑ k∈Finset.range 456,lowCofactorPowerSlice k)=9887412313801494 :=
  join lowCofactorPowerSlice 432 24 8499249723512628 1388162590288866 lowCofactorPowerPrefix17 lowCofactorPower18
private theorem lowCofactorPower19 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (456+k))=1518189989719026 := by
  decide +kernel
private theorem lowCofactorPowerPrefix19 : (∑ k∈Finset.range 480,lowCofactorPowerSlice k)=11405602303520520 :=
  join lowCofactorPowerSlice 456 24 9887412313801494 1518189989719026 lowCofactorPowerPrefix18 lowCofactorPower19
private theorem lowCofactorPower20 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (480+k))=1651264757784834 := by
  decide +kernel
private theorem lowCofactorPowerPrefix20 : (∑ k∈Finset.range 504,lowCofactorPowerSlice k)=13056867061305354 :=
  join lowCofactorPowerSlice 480 24 11405602303520520 1651264757784834 lowCofactorPowerPrefix19 lowCofactorPower20
private theorem lowCofactorPower21 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (504+k))=1787007110333202 := by
  decide +kernel
private theorem lowCofactorPowerPrefix21 : (∑ k∈Finset.range 528,lowCofactorPowerSlice k)=14843874171638556 :=
  join lowCofactorPowerSlice 504 24 13056867061305354 1787007110333202 lowCofactorPowerPrefix20 lowCofactorPower21
private theorem lowCofactorPower22 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (528+k))=1925037263211042 := by
  decide +kernel
private theorem lowCofactorPowerPrefix22 : (∑ k∈Finset.range 552,lowCofactorPowerSlice k)=16768911434849598 :=
  join lowCofactorPowerSlice 528 24 14843874171638556 1925037263211042 lowCofactorPowerPrefix21 lowCofactorPower22
private theorem lowCofactorPower23 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (552+k))=2064975432265266 := by
  decide +kernel
private theorem lowCofactorPowerPrefix23 : (∑ k∈Finset.range 576,lowCofactorPowerSlice k)=18833886867114864 :=
  join lowCofactorPowerSlice 552 24 16768911434849598 2064975432265266 lowCofactorPowerPrefix22 lowCofactorPower23
private theorem lowCofactorPower24 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (576+k))=2206441833342786 := by
  decide +kernel
private theorem lowCofactorPowerPrefix24 : (∑ k∈Finset.range 600,lowCofactorPowerSlice k)=21040328700457650 :=
  join lowCofactorPowerSlice 576 24 18833886867114864 2206441833342786 lowCofactorPowerPrefix23 lowCofactorPower24
private theorem lowCofactorPower25 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (600+k))=2349056682290514 := by
  decide +kernel
private theorem lowCofactorPowerPrefix25 : (∑ k∈Finset.range 624,lowCofactorPowerSlice k)=23389385382748164 :=
  join lowCofactorPowerSlice 600 24 21040328700457650 2349056682290514 lowCofactorPowerPrefix24 lowCofactorPower25
private theorem lowCofactorPower26 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (624+k))=2492440194955362 := by
  decide +kernel
private theorem lowCofactorPowerPrefix26 : (∑ k∈Finset.range 648,lowCofactorPowerSlice k)=25881825577703526 :=
  join lowCofactorPowerSlice 624 24 23389385382748164 2492440194955362 lowCofactorPowerPrefix25 lowCofactorPower26
private theorem lowCofactorPower27 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (648+k))=2636212587184242 := by
  decide +kernel
private theorem lowCofactorPowerPrefix27 : (∑ k∈Finset.range 672,lowCofactorPowerSlice k)=28518038164887768 :=
  join lowCofactorPowerSlice 648 24 25881825577703526 2636212587184242 lowCofactorPowerPrefix26 lowCofactorPower27
private theorem lowCofactorPower28 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (672+k))=2779994074824066 := by
  decide +kernel
private theorem lowCofactorPowerPrefix28 : (∑ k∈Finset.range 696,lowCofactorPowerSlice k)=31298032239711834 :=
  join lowCofactorPowerSlice 672 24 28518038164887768 2779994074824066 lowCofactorPowerPrefix27 lowCofactorPower28
private theorem lowCofactorPower29 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (696+k))=2923404873721746 := by
  decide +kernel
private theorem lowCofactorPowerPrefix29 : (∑ k∈Finset.range 720,lowCofactorPowerSlice k)=34221437113433580 :=
  join lowCofactorPowerSlice 696 24 31298032239711834 2923404873721746 lowCofactorPowerPrefix28 lowCofactorPower29
private theorem lowCofactorPower30 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (720+k))=3066065199724194 := by
  decide +kernel
private theorem lowCofactorPowerPrefix30 : (∑ k∈Finset.range 744,lowCofactorPowerSlice k)=37287502313157774 :=
  join lowCofactorPowerSlice 720 24 34221437113433580 3066065199724194 lowCofactorPowerPrefix29 lowCofactorPower30
private theorem lowCofactorPower31 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (744+k))=3207595268678322 := by
  decide +kernel
private theorem lowCofactorPowerPrefix31 : (∑ k∈Finset.range 768,lowCofactorPowerSlice k)=40495097581836096 :=
  join lowCofactorPowerSlice 744 24 37287502313157774 3207595268678322 lowCofactorPowerPrefix30 lowCofactorPower31
private theorem lowCofactorPower32 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (768+k))=3347615296431042 := by
  decide +kernel
private theorem lowCofactorPowerPrefix32 : (∑ k∈Finset.range 792,lowCofactorPowerSlice k)=43842712878267138 :=
  join lowCofactorPowerSlice 768 24 40495097581836096 3347615296431042 lowCofactorPowerPrefix31 lowCofactorPower32
private theorem lowCofactorPower33 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (792+k))=3485745498829266 := by
  decide +kernel
private theorem lowCofactorPowerPrefix33 : (∑ k∈Finset.range 816,lowCofactorPowerSlice k)=47328458377096404 :=
  join lowCofactorPowerSlice 792 24 43842712878267138 3485745498829266 lowCofactorPowerPrefix32 lowCofactorPower33
private theorem lowCofactorPower34 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (816+k))=3621606091719906 := by
  decide +kernel
private theorem lowCofactorPowerPrefix34 : (∑ k∈Finset.range 840,lowCofactorPowerSlice k)=50950064468816310 :=
  join lowCofactorPowerSlice 816 24 47328458377096404 3621606091719906 lowCofactorPowerPrefix33 lowCofactorPower34
private theorem lowCofactorPower35 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (840+k))=3754817290949874 := by
  decide +kernel
private theorem lowCofactorPowerPrefix35 : (∑ k∈Finset.range 864,lowCofactorPowerSlice k)=54704881759766184 :=
  join lowCofactorPowerSlice 840 24 50950064468816310 3754817290949874 lowCofactorPowerPrefix34 lowCofactorPower35
private theorem lowCofactorPower36 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (864+k))=3884999312366082 := by
  decide +kernel
private theorem lowCofactorPowerPrefix36 : (∑ k∈Finset.range 888,lowCofactorPowerSlice k)=58589881072132266 :=
  join lowCofactorPowerSlice 864 24 54704881759766184 3884999312366082 lowCofactorPowerPrefix35 lowCofactorPower36
private theorem lowCofactorPower37 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (888+k))=4011772371815442 := by
  decide +kernel
private theorem lowCofactorPowerPrefix37 : (∑ k∈Finset.range 912,lowCofactorPowerSlice k)=62601653443947708 :=
  join lowCofactorPowerSlice 888 24 58589881072132266 4011772371815442 lowCofactorPowerPrefix36 lowCofactorPower37
private theorem lowCofactorPower38 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (912+k))=4134756685144866 := by
  decide +kernel
private theorem lowCofactorPowerPrefix38 : (∑ k∈Finset.range 936,lowCofactorPowerSlice k)=66736410129092574 :=
  join lowCofactorPowerSlice 912 24 62601653443947708 4134756685144866 lowCofactorPowerPrefix37 lowCofactorPower38
private theorem lowCofactorPower39 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (936+k))=4253572468201266 := by
  decide +kernel
private theorem lowCofactorPowerPrefix39 : (∑ k∈Finset.range 960,lowCofactorPowerSlice k)=70989982597293840 :=
  join lowCofactorPowerSlice 936 24 66736410129092574 4253572468201266 lowCofactorPowerPrefix38 lowCofactorPower39
private theorem lowCofactorPower40 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (960+k))=4367839936831554 := by
  decide +kernel
private theorem lowCofactorPowerPrefix40 : (∑ k∈Finset.range 984,lowCofactorPowerSlice k)=75357822534125394 :=
  join lowCofactorPowerSlice 960 24 70989982597293840 4367839936831554 lowCofactorPowerPrefix39 lowCofactorPower40
private theorem lowCofactorPower41 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (984+k))=4477179306882642 := by
  decide +kernel
private theorem lowCofactorPowerPrefix41 : (∑ k∈Finset.range 1008,lowCofactorPowerSlice k)=79835001841008036 :=
  join lowCofactorPowerSlice 984 24 75357822534125394 4477179306882642 lowCofactorPowerPrefix40 lowCofactorPower41
private theorem lowCofactorPower42 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (1008+k))=4581210794201442 := by
  decide +kernel
private theorem lowCofactorPowerPrefix42 : (∑ k∈Finset.range 1032,lowCofactorPowerSlice k)=84416212635209478 :=
  join lowCofactorPowerSlice 1008 24 79835001841008036 4581210794201442 lowCofactorPowerPrefix41 lowCofactorPower42
private theorem lowCofactorPower43 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (1032+k))=4679554614634866 := by
  decide +kernel
private theorem lowCofactorPowerPrefix43 : (∑ k∈Finset.range 1056,lowCofactorPowerSlice k)=89095767249844344 :=
  join lowCofactorPowerSlice 1032 24 84416212635209478 4679554614634866 lowCofactorPowerPrefix42 lowCofactorPower43
private theorem lowCofactorPower44 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (1056+k))=4771830984029826 := by
  decide +kernel
private theorem lowCofactorPowerPrefix44 : (∑ k∈Finset.range 1080,lowCofactorPowerSlice k)=93867598233874170 :=
  join lowCofactorPowerSlice 1056 24 89095767249844344 4771830984029826 lowCofactorPowerPrefix43 lowCofactorPower44
private theorem lowCofactorPower45 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (1080+k))=4857660118233234 := by
  decide +kernel
private theorem lowCofactorPowerPrefix45 : (∑ k∈Finset.range 1104,lowCofactorPowerSlice k)=98725258352107404 :=
  join lowCofactorPowerSlice 1080 24 93867598233874170 4857660118233234 lowCofactorPowerPrefix44 lowCofactorPower45
private theorem lowCofactorPower46 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (1104+k))=4936662233092002 := by
  decide +kernel
private theorem lowCofactorPowerPrefix46 : (∑ k∈Finset.range 1128,lowCofactorPowerSlice k)=103661920585199406 :=
  join lowCofactorPowerSlice 1104 24 98725258352107404 4936662233092002 lowCofactorPowerPrefix45 lowCofactorPower46
private theorem lowCofactorPower47 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (1128+k))=5008457544453042 := by
  decide +kernel
private theorem lowCofactorPowerPrefix47 : (∑ k∈Finset.range 1152,lowCofactorPowerSlice k)=108670378129652448 :=
  join lowCofactorPowerSlice 1128 24 103661920585199406 5008457544453042 lowCofactorPowerPrefix46 lowCofactorPower47
private theorem lowCofactorPower48 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (1152+k))=5072666268163266 := by
  decide +kernel
private theorem lowCofactorPowerPrefix48 : (∑ k∈Finset.range 1176,lowCofactorPowerSlice k)=113743044397815714 :=
  join lowCofactorPowerSlice 1152 24 108670378129652448 5072666268163266 lowCofactorPowerPrefix47 lowCofactorPower48
private theorem lowCofactorPower49 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (1176+k))=5128908620069586 := by
  decide +kernel
private theorem lowCofactorPowerPrefix49 : (∑ k∈Finset.range 1200,lowCofactorPowerSlice k)=118871953017885300 :=
  join lowCofactorPowerSlice 1176 24 113743044397815714 5128908620069586 lowCofactorPowerPrefix48 lowCofactorPower49
private theorem lowCofactorPower50 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (1200+k))=5176804816018914 := by
  decide +kernel
private theorem lowCofactorPowerPrefix50 : (∑ k∈Finset.range 1224,lowCofactorPowerSlice k)=124048757833904214 :=
  join lowCofactorPowerSlice 1200 24 118871953017885300 5176804816018914 lowCofactorPowerPrefix49 lowCofactorPower50
private theorem lowCofactorPower51 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (1224+k))=5215975071858162 := by
  decide +kernel
private theorem lowCofactorPowerPrefix51 : (∑ k∈Finset.range 1248,lowCofactorPowerSlice k)=129264732905762376 :=
  join lowCofactorPowerSlice 1224 24 124048757833904214 5215975071858162 lowCofactorPowerPrefix50 lowCofactorPower51
private theorem lowCofactorPower52 : (∑ k∈Finset.range 24,lowCofactorPowerSlice (1248+k))=5246039603434242 := by
  decide +kernel
private theorem lowCofactorPowerPrefix52 : (∑ k∈Finset.range 1272,lowCofactorPowerSlice k)=134510772509196618 :=
  join lowCofactorPowerSlice 1248 24 129264732905762376 5246039603434242 lowCofactorPowerPrefix51 lowCofactorPower52
private theorem lowCofactorPower53 : (∑ k∈Finset.range 6,lowCofactorPowerSlice (1272+k))=1205478789432330 := by
  decide +kernel
private theorem lowCofactorPowerPrefix53 : (∑ k∈Finset.range 1278,lowCofactorPowerSlice k)=135716251298628948 :=
  join lowCofactorPowerSlice 1272 6 134510772509196618 1205478789432330 lowCofactorPowerPrefix52 lowCofactorPower53
private theorem lowCofactorPowerFast : fastGradedMoment 1048575 10022555246 1277 8116 96127 0 1=135716251298628948 := lowCofactorPowerPrefix53
private theorem lowCofactorPower : gradedMoment 1048575 10022555246 1277 8116 96127 0 1=135716251298628948 :=
  (fastGradedMoment_eq 1048575 10022555246 1277 8116 96127 0 1 (by decide)).trans lowCofactorPowerFast

private def lowPrimaryMomentSlice (q : ℕ) : ℕ :=
  let n := 3200-q
  basic q n+(if q+1≤1278 then basic (q+1) n else 0)+
    (if q+2≤1278 then high q n (1278-q+1-2) else 0)
private theorem lowPrimaryMoment0 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (0+k))=892807850670 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix0 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice k)=892807850670 :=
  by simpa only [Nat.zero_add] using lowPrimaryMoment0
private theorem lowPrimaryMoment1 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (24+k))=875997228510 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix1 : (∑ k∈Finset.range 48,lowPrimaryMomentSlice k)=1768805079180 :=
  join lowPrimaryMomentSlice 24 24 892807850670 875997228510 lowPrimaryMomentPrefix0 lowPrimaryMoment1
private theorem lowPrimaryMoment2 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (48+k))=859354132494 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix2 : (∑ k∈Finset.range 72,lowPrimaryMomentSlice k)=2628159211674 :=
  join lowPrimaryMomentSlice 48 24 1768805079180 859354132494 lowPrimaryMomentPrefix1 lowPrimaryMoment2
private theorem lowPrimaryMoment3 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (72+k))=842878230846 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix3 : (∑ k∈Finset.range 96,lowPrimaryMomentSlice k)=3471037442520 :=
  join lowPrimaryMomentSlice 72 24 2628159211674 842878230846 lowPrimaryMomentPrefix2 lowPrimaryMoment3
private theorem lowPrimaryMoment4 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (96+k))=826569191790 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix4 : (∑ k∈Finset.range 120,lowPrimaryMomentSlice k)=4297606634310 :=
  join lowPrimaryMomentSlice 96 24 3471037442520 826569191790 lowPrimaryMomentPrefix3 lowPrimaryMoment4
private theorem lowPrimaryMoment5 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (120+k))=810426683550 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix5 : (∑ k∈Finset.range 144,lowPrimaryMomentSlice k)=5108033317860 :=
  join lowPrimaryMomentSlice 120 24 4297606634310 810426683550 lowPrimaryMomentPrefix4 lowPrimaryMoment5
private theorem lowPrimaryMoment6 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (144+k))=794450374350 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix6 : (∑ k∈Finset.range 168,lowPrimaryMomentSlice k)=5902483692210 :=
  join lowPrimaryMomentSlice 144 24 5108033317860 794450374350 lowPrimaryMomentPrefix5 lowPrimaryMoment6
private theorem lowPrimaryMoment7 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (168+k))=778639932414 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix7 : (∑ k∈Finset.range 192,lowPrimaryMomentSlice k)=6681123624624 :=
  join lowPrimaryMomentSlice 168 24 5902483692210 778639932414 lowPrimaryMomentPrefix6 lowPrimaryMoment7
private theorem lowPrimaryMoment8 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (192+k))=762995025966 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix8 : (∑ k∈Finset.range 216,lowPrimaryMomentSlice k)=7444118650590 :=
  join lowPrimaryMomentSlice 192 24 6681123624624 762995025966 lowPrimaryMomentPrefix7 lowPrimaryMoment8
private theorem lowPrimaryMoment9 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (216+k))=747515323230 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix9 : (∑ k∈Finset.range 240,lowPrimaryMomentSlice k)=8191633973820 :=
  join lowPrimaryMomentSlice 216 24 7444118650590 747515323230 lowPrimaryMomentPrefix8 lowPrimaryMoment9
private theorem lowPrimaryMoment10 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (240+k))=732200492430 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix10 : (∑ k∈Finset.range 264,lowPrimaryMomentSlice k)=8923834466250 :=
  join lowPrimaryMomentSlice 240 24 8191633973820 732200492430 lowPrimaryMomentPrefix9 lowPrimaryMoment10
private theorem lowPrimaryMoment11 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (264+k))=717050201790 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix11 : (∑ k∈Finset.range 288,lowPrimaryMomentSlice k)=9640884668040 :=
  join lowPrimaryMomentSlice 264 24 8923834466250 717050201790 lowPrimaryMomentPrefix10 lowPrimaryMoment11
private theorem lowPrimaryMoment12 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (288+k))=702064119534 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix12 : (∑ k∈Finset.range 312,lowPrimaryMomentSlice k)=10342948787574 :=
  join lowPrimaryMomentSlice 288 24 9640884668040 702064119534 lowPrimaryMomentPrefix11 lowPrimaryMoment12
private theorem lowPrimaryMoment13 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (312+k))=687241913886 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix13 : (∑ k∈Finset.range 336,lowPrimaryMomentSlice k)=11030190701460 :=
  join lowPrimaryMomentSlice 312 24 10342948787574 687241913886 lowPrimaryMomentPrefix12 lowPrimaryMoment13
private theorem lowPrimaryMoment14 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (336+k))=672583253070 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix14 : (∑ k∈Finset.range 360,lowPrimaryMomentSlice k)=11702773954530 :=
  join lowPrimaryMomentSlice 336 24 11030190701460 672583253070 lowPrimaryMomentPrefix13 lowPrimaryMoment14
private theorem lowPrimaryMoment15 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (360+k))=658087805310 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix15 : (∑ k∈Finset.range 384,lowPrimaryMomentSlice k)=12360861759840 :=
  join lowPrimaryMomentSlice 360 24 11702773954530 658087805310 lowPrimaryMomentPrefix14 lowPrimaryMoment15
private theorem lowPrimaryMoment16 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (384+k))=643755238830 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix16 : (∑ k∈Finset.range 408,lowPrimaryMomentSlice k)=13004616998670 :=
  join lowPrimaryMomentSlice 384 24 12360861759840 643755238830 lowPrimaryMomentPrefix15 lowPrimaryMoment16
private theorem lowPrimaryMoment17 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (408+k))=629585221854 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix17 : (∑ k∈Finset.range 432,lowPrimaryMomentSlice k)=13634202220524 :=
  join lowPrimaryMomentSlice 408 24 13004616998670 629585221854 lowPrimaryMomentPrefix16 lowPrimaryMoment17
private theorem lowPrimaryMoment18 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (432+k))=615577422606 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix18 : (∑ k∈Finset.range 456,lowPrimaryMomentSlice k)=14249779643130 :=
  join lowPrimaryMomentSlice 432 24 13634202220524 615577422606 lowPrimaryMomentPrefix17 lowPrimaryMoment18
private theorem lowPrimaryMoment19 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (456+k))=601731509310 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix19 : (∑ k∈Finset.range 480,lowPrimaryMomentSlice k)=14851511152440 :=
  join lowPrimaryMomentSlice 456 24 14249779643130 601731509310 lowPrimaryMomentPrefix18 lowPrimaryMoment19
private theorem lowPrimaryMoment20 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (480+k))=588047150190 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix20 : (∑ k∈Finset.range 504,lowPrimaryMomentSlice k)=15439558302630 :=
  join lowPrimaryMomentSlice 480 24 14851511152440 588047150190 lowPrimaryMomentPrefix19 lowPrimaryMoment20
private theorem lowPrimaryMoment21 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (504+k))=574524013470 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix21 : (∑ k∈Finset.range 528,lowPrimaryMomentSlice k)=16014082316100 :=
  join lowPrimaryMomentSlice 504 24 15439558302630 574524013470 lowPrimaryMomentPrefix20 lowPrimaryMoment21
private theorem lowPrimaryMoment22 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (528+k))=561161767374 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix22 : (∑ k∈Finset.range 552,lowPrimaryMomentSlice k)=16575244083474 :=
  join lowPrimaryMomentSlice 528 24 16014082316100 561161767374 lowPrimaryMomentPrefix21 lowPrimaryMoment22
private theorem lowPrimaryMoment23 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (552+k))=547960080126 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix23 : (∑ k∈Finset.range 576,lowPrimaryMomentSlice k)=17123204163600 :=
  join lowPrimaryMomentSlice 552 24 16575244083474 547960080126 lowPrimaryMomentPrefix22 lowPrimaryMoment23
private theorem lowPrimaryMoment24 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (576+k))=534918619950 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix24 : (∑ k∈Finset.range 600,lowPrimaryMomentSlice k)=17658122783550 :=
  join lowPrimaryMomentSlice 576 24 17123204163600 534918619950 lowPrimaryMomentPrefix23 lowPrimaryMoment24
private theorem lowPrimaryMoment25 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (600+k))=522037055070 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix25 : (∑ k∈Finset.range 624,lowPrimaryMomentSlice k)=18180159838620 :=
  join lowPrimaryMomentSlice 600 24 17658122783550 522037055070 lowPrimaryMomentPrefix24 lowPrimaryMoment25
private theorem lowPrimaryMoment26 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (624+k))=509315053710 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix26 : (∑ k∈Finset.range 648,lowPrimaryMomentSlice k)=18689474892330 :=
  join lowPrimaryMomentSlice 624 24 18180159838620 509315053710 lowPrimaryMomentPrefix25 lowPrimaryMoment26
private theorem lowPrimaryMoment27 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (648+k))=496752284094 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix27 : (∑ k∈Finset.range 672,lowPrimaryMomentSlice k)=19186227176424 :=
  join lowPrimaryMomentSlice 648 24 18689474892330 496752284094 lowPrimaryMomentPrefix26 lowPrimaryMoment27
private theorem lowPrimaryMoment28 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (672+k))=484348414446 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix28 : (∑ k∈Finset.range 696,lowPrimaryMomentSlice k)=19670575590870 :=
  join lowPrimaryMomentSlice 672 24 19186227176424 484348414446 lowPrimaryMomentPrefix27 lowPrimaryMoment28
private theorem lowPrimaryMoment29 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (696+k))=472103112990 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix29 : (∑ k∈Finset.range 720,lowPrimaryMomentSlice k)=20142678703860 :=
  join lowPrimaryMomentSlice 696 24 19670575590870 472103112990 lowPrimaryMomentPrefix28 lowPrimaryMoment29
private theorem lowPrimaryMoment30 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (720+k))=460016047950 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix30 : (∑ k∈Finset.range 744,lowPrimaryMomentSlice k)=20602694751810 :=
  join lowPrimaryMomentSlice 720 24 20142678703860 460016047950 lowPrimaryMomentPrefix29 lowPrimaryMoment30
private theorem lowPrimaryMoment31 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (744+k))=448086887550 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix31 : (∑ k∈Finset.range 768,lowPrimaryMomentSlice k)=21050781639360 :=
  join lowPrimaryMomentSlice 744 24 20602694751810 448086887550 lowPrimaryMomentPrefix30 lowPrimaryMoment31
private theorem lowPrimaryMoment32 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (768+k))=436315300014 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix32 : (∑ k∈Finset.range 792,lowPrimaryMomentSlice k)=21487096939374 :=
  join lowPrimaryMomentSlice 768 24 21050781639360 436315300014 lowPrimaryMomentPrefix31 lowPrimaryMoment32
private theorem lowPrimaryMoment33 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (792+k))=424700953566 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix33 : (∑ k∈Finset.range 816,lowPrimaryMomentSlice k)=21911797892940 :=
  join lowPrimaryMomentSlice 792 24 21487096939374 424700953566 lowPrimaryMomentPrefix32 lowPrimaryMoment33
private theorem lowPrimaryMoment34 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (816+k))=413243516430 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix34 : (∑ k∈Finset.range 840,lowPrimaryMomentSlice k)=22325041409370 :=
  join lowPrimaryMomentSlice 816 24 21911797892940 413243516430 lowPrimaryMomentPrefix33 lowPrimaryMoment34
private theorem lowPrimaryMoment35 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (840+k))=401942656830 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix35 : (∑ k∈Finset.range 864,lowPrimaryMomentSlice k)=22726984066200 :=
  join lowPrimaryMomentSlice 840 24 22325041409370 401942656830 lowPrimaryMomentPrefix34 lowPrimaryMoment35
private theorem lowPrimaryMoment36 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (864+k))=390798042990 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix36 : (∑ k∈Finset.range 888,lowPrimaryMomentSlice k)=23117782109190 :=
  join lowPrimaryMomentSlice 864 24 22726984066200 390798042990 lowPrimaryMomentPrefix35 lowPrimaryMoment36
private theorem lowPrimaryMoment37 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (888+k))=379809343134 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix37 : (∑ k∈Finset.range 912,lowPrimaryMomentSlice k)=23497591452324 :=
  join lowPrimaryMomentSlice 888 24 23117782109190 379809343134 lowPrimaryMomentPrefix36 lowPrimaryMoment37
private theorem lowPrimaryMoment38 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (912+k))=368976225486 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix38 : (∑ k∈Finset.range 936,lowPrimaryMomentSlice k)=23866567677810 :=
  join lowPrimaryMomentSlice 912 24 23497591452324 368976225486 lowPrimaryMomentPrefix37 lowPrimaryMoment38
private theorem lowPrimaryMoment39 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (936+k))=358298358270 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix39 : (∑ k∈Finset.range 960,lowPrimaryMomentSlice k)=24224866036080 :=
  join lowPrimaryMomentSlice 936 24 23866567677810 358298358270 lowPrimaryMomentPrefix38 lowPrimaryMoment39
private theorem lowPrimaryMoment40 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (960+k))=347775409710 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix40 : (∑ k∈Finset.range 984,lowPrimaryMomentSlice k)=24572641445790 :=
  join lowPrimaryMomentSlice 960 24 24224866036080 347775409710 lowPrimaryMomentPrefix39 lowPrimaryMoment40
private theorem lowPrimaryMoment41 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (984+k))=337407048030 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix41 : (∑ k∈Finset.range 1008,lowPrimaryMomentSlice k)=24910048493820 :=
  join lowPrimaryMomentSlice 984 24 24572641445790 337407048030 lowPrimaryMomentPrefix40 lowPrimaryMoment41
private theorem lowPrimaryMoment42 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (1008+k))=327192941454 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix42 : (∑ k∈Finset.range 1032,lowPrimaryMomentSlice k)=25237241435274 :=
  join lowPrimaryMomentSlice 1008 24 24910048493820 327192941454 lowPrimaryMomentPrefix41 lowPrimaryMoment42
private theorem lowPrimaryMoment43 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (1032+k))=317132758206 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix43 : (∑ k∈Finset.range 1056,lowPrimaryMomentSlice k)=25554374193480 :=
  join lowPrimaryMomentSlice 1032 24 25237241435274 317132758206 lowPrimaryMomentPrefix42 lowPrimaryMoment43
private theorem lowPrimaryMoment44 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (1056+k))=307226166510 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix44 : (∑ k∈Finset.range 1080,lowPrimaryMomentSlice k)=25861600359990 :=
  join lowPrimaryMomentSlice 1056 24 25554374193480 307226166510 lowPrimaryMomentPrefix43 lowPrimaryMoment44
private theorem lowPrimaryMoment45 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (1080+k))=297472834590 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix45 : (∑ k∈Finset.range 1104,lowPrimaryMomentSlice k)=26159073194580 :=
  join lowPrimaryMomentSlice 1080 24 25861600359990 297472834590 lowPrimaryMomentPrefix44 lowPrimaryMoment45
private theorem lowPrimaryMoment46 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (1104+k))=287872430670 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix46 : (∑ k∈Finset.range 1128,lowPrimaryMomentSlice k)=26446945625250 :=
  join lowPrimaryMomentSlice 1104 24 26159073194580 287872430670 lowPrimaryMomentPrefix45 lowPrimaryMoment46
private theorem lowPrimaryMoment47 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (1128+k))=278424622974 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix47 : (∑ k∈Finset.range 1152,lowPrimaryMomentSlice k)=26725370248224 :=
  join lowPrimaryMomentSlice 1128 24 26446945625250 278424622974 lowPrimaryMomentPrefix46 lowPrimaryMoment47
private theorem lowPrimaryMoment48 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (1152+k))=269129079726 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix48 : (∑ k∈Finset.range 1176,lowPrimaryMomentSlice k)=26994499327950 :=
  join lowPrimaryMomentSlice 1152 24 26725370248224 269129079726 lowPrimaryMomentPrefix47 lowPrimaryMoment48
private theorem lowPrimaryMoment49 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (1176+k))=259985469150 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix49 : (∑ k∈Finset.range 1200,lowPrimaryMomentSlice k)=27254484797100 :=
  join lowPrimaryMomentSlice 1176 24 26994499327950 259985469150 lowPrimaryMomentPrefix48 lowPrimaryMoment49
private theorem lowPrimaryMoment50 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (1200+k))=250993459470 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix50 : (∑ k∈Finset.range 1224,lowPrimaryMomentSlice k)=27505478256570 :=
  join lowPrimaryMomentSlice 1200 24 27254484797100 250993459470 lowPrimaryMomentPrefix49 lowPrimaryMoment50
private theorem lowPrimaryMoment51 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (1224+k))=242152718910 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix51 : (∑ k∈Finset.range 1248,lowPrimaryMomentSlice k)=27747630975480 :=
  join lowPrimaryMomentSlice 1224 24 27505478256570 242152718910 lowPrimaryMomentPrefix50 lowPrimaryMoment51
private theorem lowPrimaryMoment52 : (∑ k∈Finset.range 24,lowPrimaryMomentSlice (1248+k))=233462915694 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix52 : (∑ k∈Finset.range 1272,lowPrimaryMomentSlice k)=27981093891174 :=
  join lowPrimaryMomentSlice 1248 24 27747630975480 233462915694 lowPrimaryMomentPrefix51 lowPrimaryMoment52
private theorem lowPrimaryMoment53 : (∑ k∈Finset.range 7,lowPrimaryMomentSlice (1272+k))=61754027227 := by
  decide +kernel
private theorem lowPrimaryMomentPrefix53 : (∑ k∈Finset.range 1279,lowPrimaryMomentSlice k)=28042847918401 :=
  join lowPrimaryMomentSlice 1272 7 27981093891174 61754027227 lowPrimaryMomentPrefix52 lowPrimaryMoment53
private theorem lowPrimaryMoment : localMoment 3200 1278=28042847918401 := lowPrimaryMomentPrefix53
private theorem lowPrimaryRank : rankKerD 3200 1278=10828521279 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def lowAuxiliaryMomentSlice (q : ℕ) : ℕ :=
  let n := 3198-q
  basic q n+(if q+1≤1277 then basic (q+1) n else 0)+
    (if q+2≤1277 then high q n (1277-q+1-2) else 0)
private theorem lowAuxiliaryMoment0 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (0+k))=891061040174 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix0 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice k)=891061040174 :=
  by simpa only [Nat.zero_add] using lowAuxiliaryMoment0
private theorem lowAuxiliaryMoment1 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (24+k))=874272413150 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix1 : (∑ k∈Finset.range 48,lowAuxiliaryMomentSlice k)=1765333453324 :=
  join lowAuxiliaryMomentSlice 24 24 891061040174 874272413150 lowAuxiliaryMomentPrefix0 lowAuxiliaryMoment1
private theorem lowAuxiliaryMoment2 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (48+k))=857651201678 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix2 : (∑ k∈Finset.range 72,lowAuxiliaryMomentSlice k)=2622984655002 :=
  join lowAuxiliaryMomentSlice 48 24 1765333453324 857651201678 lowAuxiliaryMomentPrefix1 lowAuxiliaryMoment2
private theorem lowAuxiliaryMoment3 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (72+k))=841197073982 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix3 : (∑ k∈Finset.range 96,lowAuxiliaryMomentSlice k)=3464181728984 :=
  join lowAuxiliaryMomentSlice 72 24 2622984655002 841197073982 lowAuxiliaryMomentPrefix2 lowAuxiliaryMoment3
private theorem lowAuxiliaryMoment4 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (96+k))=824909698286 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix4 : (∑ k∈Finset.range 120,lowAuxiliaryMomentSlice k)=4289091427270 :=
  join lowAuxiliaryMomentSlice 96 24 3464181728984 824909698286 lowAuxiliaryMomentPrefix3 lowAuxiliaryMoment4
private theorem lowAuxiliaryMoment5 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (120+k))=808788742814 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix5 : (∑ k∈Finset.range 144,lowAuxiliaryMomentSlice k)=5097880170084 :=
  join lowAuxiliaryMomentSlice 120 24 4289091427270 808788742814 lowAuxiliaryMomentPrefix4 lowAuxiliaryMoment5
private theorem lowAuxiliaryMoment6 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (144+k))=792833875790 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix6 : (∑ k∈Finset.range 168,lowAuxiliaryMomentSlice k)=5890714045874 :=
  join lowAuxiliaryMomentSlice 144 24 5097880170084 792833875790 lowAuxiliaryMomentPrefix5 lowAuxiliaryMoment6
private theorem lowAuxiliaryMoment7 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (168+k))=777044765438 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix7 : (∑ k∈Finset.range 192,lowAuxiliaryMomentSlice k)=6667758811312 :=
  join lowAuxiliaryMomentSlice 168 24 5890714045874 777044765438 lowAuxiliaryMomentPrefix6 lowAuxiliaryMoment7
private theorem lowAuxiliaryMoment8 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (192+k))=761421079982 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix8 : (∑ k∈Finset.range 216,lowAuxiliaryMomentSlice k)=7429179891294 :=
  join lowAuxiliaryMomentSlice 192 24 6667758811312 761421079982 lowAuxiliaryMomentPrefix7 lowAuxiliaryMoment8
private theorem lowAuxiliaryMoment9 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (216+k))=745962487646 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix9 : (∑ k∈Finset.range 240,lowAuxiliaryMomentSlice k)=8175142378940 :=
  join lowAuxiliaryMomentSlice 216 24 7429179891294 745962487646 lowAuxiliaryMomentPrefix8 lowAuxiliaryMoment9
private theorem lowAuxiliaryMoment10 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (240+k))=730668656654 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix10 : (∑ k∈Finset.range 264,lowAuxiliaryMomentSlice k)=8905811035594 :=
  join lowAuxiliaryMomentSlice 240 24 8175142378940 730668656654 lowAuxiliaryMomentPrefix9 lowAuxiliaryMoment10
private theorem lowAuxiliaryMoment11 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (264+k))=715539255230 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix11 : (∑ k∈Finset.range 288,lowAuxiliaryMomentSlice k)=9621350290824 :=
  join lowAuxiliaryMomentSlice 264 24 8905811035594 715539255230 lowAuxiliaryMomentPrefix10 lowAuxiliaryMoment11
private theorem lowAuxiliaryMoment12 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (288+k))=700573951598 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix12 : (∑ k∈Finset.range 312,lowAuxiliaryMomentSlice k)=10321924242422 :=
  join lowAuxiliaryMomentSlice 288 24 9621350290824 700573951598 lowAuxiliaryMomentPrefix11 lowAuxiliaryMoment12
private theorem lowAuxiliaryMoment13 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (312+k))=685772413982 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix13 : (∑ k∈Finset.range 336,lowAuxiliaryMomentSlice k)=11007696656404 :=
  join lowAuxiliaryMomentSlice 312 24 10321924242422 685772413982 lowAuxiliaryMomentPrefix12 lowAuxiliaryMoment13
private theorem lowAuxiliaryMoment14 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (336+k))=671134310606 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix14 : (∑ k∈Finset.range 360,lowAuxiliaryMomentSlice k)=11678830967010 :=
  join lowAuxiliaryMomentSlice 336 24 11007696656404 671134310606 lowAuxiliaryMomentPrefix13 lowAuxiliaryMoment14
private theorem lowAuxiliaryMoment15 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (360+k))=656659309694 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix15 : (∑ k∈Finset.range 384,lowAuxiliaryMomentSlice k)=12335490276704 :=
  join lowAuxiliaryMomentSlice 360 24 11678830967010 656659309694 lowAuxiliaryMomentPrefix14 lowAuxiliaryMoment15
private theorem lowAuxiliaryMoment16 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (384+k))=642347079470 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix16 : (∑ k∈Finset.range 408,lowAuxiliaryMomentSlice k)=12977837356174 :=
  join lowAuxiliaryMomentSlice 384 24 12335490276704 642347079470 lowAuxiliaryMomentPrefix15 lowAuxiliaryMoment16
private theorem lowAuxiliaryMoment17 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (408+k))=628197288158 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix17 : (∑ k∈Finset.range 432,lowAuxiliaryMomentSlice k)=13606034644332 :=
  join lowAuxiliaryMomentSlice 408 24 12977837356174 628197288158 lowAuxiliaryMomentPrefix16 lowAuxiliaryMoment17
private theorem lowAuxiliaryMoment18 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (432+k))=614209603982 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix18 : (∑ k∈Finset.range 456,lowAuxiliaryMomentSlice k)=14220244248314 :=
  join lowAuxiliaryMomentSlice 432 24 13606034644332 614209603982 lowAuxiliaryMomentPrefix17 lowAuxiliaryMoment18
private theorem lowAuxiliaryMoment19 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (456+k))=600383695166 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix19 : (∑ k∈Finset.range 480,lowAuxiliaryMomentSlice k)=14820627943480 :=
  join lowAuxiliaryMomentSlice 456 24 14220244248314 600383695166 lowAuxiliaryMomentPrefix18 lowAuxiliaryMoment19
private theorem lowAuxiliaryMoment20 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (480+k))=586719229934 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix20 : (∑ k∈Finset.range 504,lowAuxiliaryMomentSlice k)=15407347173414 :=
  join lowAuxiliaryMomentSlice 480 24 14820627943480 586719229934 lowAuxiliaryMomentPrefix19 lowAuxiliaryMoment20
private theorem lowAuxiliaryMoment21 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (504+k))=573215876510 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix21 : (∑ k∈Finset.range 528,lowAuxiliaryMomentSlice k)=15980563049924 :=
  join lowAuxiliaryMomentSlice 504 24 15407347173414 573215876510 lowAuxiliaryMomentPrefix20 lowAuxiliaryMoment21
private theorem lowAuxiliaryMoment22 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (528+k))=559873303118 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix22 : (∑ k∈Finset.range 552,lowAuxiliaryMomentSlice k)=16540436353042 :=
  join lowAuxiliaryMomentSlice 528 24 15980563049924 559873303118 lowAuxiliaryMomentPrefix21 lowAuxiliaryMoment22
private theorem lowAuxiliaryMoment23 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (552+k))=546691177982 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix23 : (∑ k∈Finset.range 576,lowAuxiliaryMomentSlice k)=17087127531024 :=
  join lowAuxiliaryMomentSlice 552 24 16540436353042 546691177982 lowAuxiliaryMomentPrefix22 lowAuxiliaryMoment23
private theorem lowAuxiliaryMoment24 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (576+k))=533669169326 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix24 : (∑ k∈Finset.range 600,lowAuxiliaryMomentSlice k)=17620796700350 :=
  join lowAuxiliaryMomentSlice 576 24 17087127531024 533669169326 lowAuxiliaryMomentPrefix23 lowAuxiliaryMoment24
private theorem lowAuxiliaryMoment25 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (600+k))=520806945374 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix25 : (∑ k∈Finset.range 624,lowAuxiliaryMomentSlice k)=18141603645724 :=
  join lowAuxiliaryMomentSlice 600 24 17620796700350 520806945374 lowAuxiliaryMomentPrefix24 lowAuxiliaryMoment25
private theorem lowAuxiliaryMoment26 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (624+k))=508104174350 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix26 : (∑ k∈Finset.range 648,lowAuxiliaryMomentSlice k)=18649707820074 :=
  join lowAuxiliaryMomentSlice 624 24 18141603645724 508104174350 lowAuxiliaryMomentPrefix25 lowAuxiliaryMoment26
private theorem lowAuxiliaryMoment27 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (648+k))=495560524478 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix27 : (∑ k∈Finset.range 672,lowAuxiliaryMomentSlice k)=19145268344552 :=
  join lowAuxiliaryMomentSlice 648 24 18649707820074 495560524478 lowAuxiliaryMomentPrefix26 lowAuxiliaryMoment27
private theorem lowAuxiliaryMoment28 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (672+k))=483175663982 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix28 : (∑ k∈Finset.range 696,lowAuxiliaryMomentSlice k)=19628444008534 :=
  join lowAuxiliaryMomentSlice 672 24 19145268344552 483175663982 lowAuxiliaryMomentPrefix27 lowAuxiliaryMoment28
private theorem lowAuxiliaryMoment29 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (696+k))=470949261086 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix29 : (∑ k∈Finset.range 720,lowAuxiliaryMomentSlice k)=20099393269620 :=
  join lowAuxiliaryMomentSlice 696 24 19628444008534 470949261086 lowAuxiliaryMomentPrefix28 lowAuxiliaryMoment29
private theorem lowAuxiliaryMoment30 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (720+k))=458880984014 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix30 : (∑ k∈Finset.range 744,lowAuxiliaryMomentSlice k)=20558274253634 :=
  join lowAuxiliaryMomentSlice 720 24 20099393269620 458880984014 lowAuxiliaryMomentPrefix29 lowAuxiliaryMoment30
private theorem lowAuxiliaryMoment31 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (744+k))=446970500990 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix31 : (∑ k∈Finset.range 768,lowAuxiliaryMomentSlice k)=21005244754624 :=
  join lowAuxiliaryMomentSlice 744 24 20558274253634 446970500990 lowAuxiliaryMomentPrefix30 lowAuxiliaryMoment31
private theorem lowAuxiliaryMoment32 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (768+k))=435217480238 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix32 : (∑ k∈Finset.range 792,lowAuxiliaryMomentSlice k)=21440462234862 :=
  join lowAuxiliaryMomentSlice 768 24 21005244754624 435217480238 lowAuxiliaryMomentPrefix31 lowAuxiliaryMoment32
private theorem lowAuxiliaryMoment33 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (792+k))=423621589982 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix33 : (∑ k∈Finset.range 816,lowAuxiliaryMomentSlice k)=21864083824844 :=
  join lowAuxiliaryMomentSlice 792 24 21440462234862 423621589982 lowAuxiliaryMomentPrefix32 lowAuxiliaryMoment33
private theorem lowAuxiliaryMoment34 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (816+k))=412182498446 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix34 : (∑ k∈Finset.range 840,lowAuxiliaryMomentSlice k)=22276266323290 :=
  join lowAuxiliaryMomentSlice 816 24 21864083824844 412182498446 lowAuxiliaryMomentPrefix33 lowAuxiliaryMoment34
private theorem lowAuxiliaryMoment35 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (840+k))=400899873854 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix35 : (∑ k∈Finset.range 864,lowAuxiliaryMomentSlice k)=22677166197144 :=
  join lowAuxiliaryMomentSlice 840 24 22276266323290 400899873854 lowAuxiliaryMomentPrefix34 lowAuxiliaryMoment35
private theorem lowAuxiliaryMoment36 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (864+k))=389773384430 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix36 : (∑ k∈Finset.range 888,lowAuxiliaryMomentSlice k)=23066939581574 :=
  join lowAuxiliaryMomentSlice 864 24 22677166197144 389773384430 lowAuxiliaryMomentPrefix35 lowAuxiliaryMoment36
private theorem lowAuxiliaryMoment37 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (888+k))=378802698398 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix37 : (∑ k∈Finset.range 912,lowAuxiliaryMomentSlice k)=23445742279972 :=
  join lowAuxiliaryMomentSlice 888 24 23066939581574 378802698398 lowAuxiliaryMomentPrefix36 lowAuxiliaryMoment37
private theorem lowAuxiliaryMoment38 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (912+k))=367987483982 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix38 : (∑ k∈Finset.range 936,lowAuxiliaryMomentSlice k)=23813729763954 :=
  join lowAuxiliaryMomentSlice 912 24 23445742279972 367987483982 lowAuxiliaryMomentPrefix37 lowAuxiliaryMoment38
private theorem lowAuxiliaryMoment39 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (936+k))=357327409406 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix39 : (∑ k∈Finset.range 960,lowAuxiliaryMomentSlice k)=24171057173360 :=
  join lowAuxiliaryMomentSlice 936 24 23813729763954 357327409406 lowAuxiliaryMomentPrefix38 lowAuxiliaryMoment39
private theorem lowAuxiliaryMoment40 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (960+k))=346822142894 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix40 : (∑ k∈Finset.range 984,lowAuxiliaryMomentSlice k)=24517879316254 :=
  join lowAuxiliaryMomentSlice 960 24 24171057173360 346822142894 lowAuxiliaryMomentPrefix39 lowAuxiliaryMoment40
private theorem lowAuxiliaryMoment41 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (984+k))=336471352670 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix41 : (∑ k∈Finset.range 1008,lowAuxiliaryMomentSlice k)=24854350668924 :=
  join lowAuxiliaryMomentSlice 984 24 24517879316254 336471352670 lowAuxiliaryMomentPrefix40 lowAuxiliaryMoment41
private theorem lowAuxiliaryMoment42 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (1008+k))=326274706958 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix42 : (∑ k∈Finset.range 1032,lowAuxiliaryMomentSlice k)=25180625375882 :=
  join lowAuxiliaryMomentSlice 1008 24 24854350668924 326274706958 lowAuxiliaryMomentPrefix41 lowAuxiliaryMoment42
private theorem lowAuxiliaryMoment43 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (1032+k))=316231873982 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix43 : (∑ k∈Finset.range 1056,lowAuxiliaryMomentSlice k)=25496857249864 :=
  join lowAuxiliaryMomentSlice 1032 24 25180625375882 316231873982 lowAuxiliaryMomentPrefix42 lowAuxiliaryMoment43
private theorem lowAuxiliaryMoment44 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (1056+k))=306342521966 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix44 : (∑ k∈Finset.range 1080,lowAuxiliaryMomentSlice k)=25803199771830 :=
  join lowAuxiliaryMomentSlice 1056 24 25496857249864 306342521966 lowAuxiliaryMomentPrefix43 lowAuxiliaryMoment44
private theorem lowAuxiliaryMoment45 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (1080+k))=296606319134 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix45 : (∑ k∈Finset.range 1104,lowAuxiliaryMomentSlice k)=26099806090964 :=
  join lowAuxiliaryMomentSlice 1080 24 25803199771830 296606319134 lowAuxiliaryMomentPrefix44 lowAuxiliaryMoment45
private theorem lowAuxiliaryMoment46 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (1104+k))=287022933710 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix46 : (∑ k∈Finset.range 1128,lowAuxiliaryMomentSlice k)=26386829024674 :=
  join lowAuxiliaryMomentSlice 1104 24 26099806090964 287022933710 lowAuxiliaryMomentPrefix45 lowAuxiliaryMoment46
private theorem lowAuxiliaryMoment47 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (1128+k))=277592033918 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix47 : (∑ k∈Finset.range 1152,lowAuxiliaryMomentSlice k)=26664421058592 :=
  join lowAuxiliaryMomentSlice 1128 24 26386829024674 277592033918 lowAuxiliaryMomentPrefix46 lowAuxiliaryMoment47
private theorem lowAuxiliaryMoment48 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (1152+k))=268313287982 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix48 : (∑ k∈Finset.range 1176,lowAuxiliaryMomentSlice k)=26932734346574 :=
  join lowAuxiliaryMomentSlice 1152 24 26664421058592 268313287982 lowAuxiliaryMomentPrefix47 lowAuxiliaryMoment48
private theorem lowAuxiliaryMoment49 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (1176+k))=259186364126 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix49 : (∑ k∈Finset.range 1200,lowAuxiliaryMomentSlice k)=27191920710700 :=
  join lowAuxiliaryMomentSlice 1176 24 26932734346574 259186364126 lowAuxiliaryMomentPrefix48 lowAuxiliaryMoment49
private theorem lowAuxiliaryMoment50 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (1200+k))=250210930574 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix50 : (∑ k∈Finset.range 1224,lowAuxiliaryMomentSlice k)=27442131641274 :=
  join lowAuxiliaryMomentSlice 1200 24 27191920710700 250210930574 lowAuxiliaryMomentPrefix49 lowAuxiliaryMoment50
private theorem lowAuxiliaryMoment51 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (1224+k))=241386655550 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix51 : (∑ k∈Finset.range 1248,lowAuxiliaryMomentSlice k)=27683518296824 :=
  join lowAuxiliaryMomentSlice 1224 24 27442131641274 241386655550 lowAuxiliaryMomentPrefix50 lowAuxiliaryMoment51
private theorem lowAuxiliaryMoment52 : (∑ k∈Finset.range 24,lowAuxiliaryMomentSlice (1248+k))=232713207278 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix52 : (∑ k∈Finset.range 1272,lowAuxiliaryMomentSlice k)=27916231504102 :=
  join lowAuxiliaryMomentSlice 1248 24 27683518296824 232713207278 lowAuxiliaryMomentPrefix51 lowAuxiliaryMoment52
private theorem lowAuxiliaryMoment53 : (∑ k∈Finset.range 6,lowAuxiliaryMomentSlice (1272+k))=52124587107 := by
  decide +kernel
private theorem lowAuxiliaryMomentPrefix53 : (∑ k∈Finset.range 1278,lowAuxiliaryMomentSlice k)=27968356091209 :=
  join lowAuxiliaryMomentSlice 1272 6 27916231504102 52124587107 lowAuxiliaryMomentPrefix52 lowAuxiliaryMoment53
private theorem lowAuxiliaryMoment : localMoment 3198 1277=27968356091209 := lowAuxiliaryMomentPrefix53
private theorem lowAuxiliaryRank : rankKerD 3198 1277=10806834237 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel


theorem low_endpoint (q H h : ℕ) (hq : q=1 ∨ q=2)
    (ht : H≤106*q) (hh : 5*q+h≤H) :
    EndpointFee 2097152 1048575 10028060239 5504993 1278 q (37300000*q) H 3200 440 8120 96127 h :=
  receipts 2097152 1048575 10028060239 5504993 1278 q (37300000*q) H 3200 440 8120 96127 h
    10022555246 1277 3198 8116 (by decide) (by decide) (by decide) (by decide)
    (sv:=26464691379164486) (cv:=26416034036780575) (sg:=93624548927876277884) (cg:=93399726355525369615) (sp:=136163789805505470) (cp:=135716251298628948) (rp:=10828521279) (ra:=10806834237) (pm:=28042847918401) (am:=27968356091209)
    lowSourceSize lowSourceGrade lowSourcePower lowCofactorSize
    lowCofactorGrade lowCofactorPower lowPrimaryMoment lowPrimaryRank
    lowAuxiliaryMoment lowAuxiliaryRank (low_literal q H h hq ht hh)

private def midSourceSizeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityShear 1048575 3124546779 450 2550 101047 k r
private theorem midSourceSize0 : (∑ k∈Finset.range 24,midSourceSizeSlice (0+k))=54353175124304 := by
  decide +kernel
private theorem midSourceSizePrefix0 : (∑ k∈Finset.range 24,midSourceSizeSlice k)=54353175124304 :=
  by simpa only [Nat.zero_add] using midSourceSize0
private theorem midSourceSize1 : (∑ k∈Finset.range 24,midSourceSizeSlice (24+k))=53582101952528 := by
  decide +kernel
private theorem midSourceSizePrefix1 : (∑ k∈Finset.range 48,midSourceSizeSlice k)=107935277076832 :=
  join midSourceSizeSlice 24 24 54353175124304 53582101952528 midSourceSizePrefix0 midSourceSize1
private theorem midSourceSize2 : (∑ k∈Finset.range 24,midSourceSizeSlice (48+k))=52810330343888 := by
  decide +kernel
private theorem midSourceSizePrefix2 : (∑ k∈Finset.range 72,midSourceSizeSlice k)=160745607420720 :=
  join midSourceSizeSlice 48 24 107935277076832 52810330343888 midSourceSizePrefix1 midSourceSize2
private theorem midSourceSize3 : (∑ k∈Finset.range 24,midSourceSizeSlice (72+k))=52037860298384 := by
  decide +kernel
private theorem midSourceSizePrefix3 : (∑ k∈Finset.range 96,midSourceSizeSlice k)=212783467719104 :=
  join midSourceSizeSlice 72 24 160745607420720 52037860298384 midSourceSizePrefix2 midSourceSize3
private theorem midSourceSize4 : (∑ k∈Finset.range 24,midSourceSizeSlice (96+k))=51264691816016 := by
  decide +kernel
private theorem midSourceSizePrefix4 : (∑ k∈Finset.range 120,midSourceSizeSlice k)=264048159535120 :=
  join midSourceSizeSlice 96 24 212783467719104 51264691816016 midSourceSizePrefix3 midSourceSize4
private theorem midSourceSize5 : (∑ k∈Finset.range 24,midSourceSizeSlice (120+k))=50490824896784 := by
  decide +kernel
private theorem midSourceSizePrefix5 : (∑ k∈Finset.range 144,midSourceSizeSlice k)=314538984431904 :=
  join midSourceSizeSlice 120 24 264048159535120 50490824896784 midSourceSizePrefix4 midSourceSize5
private theorem midSourceSize6 : (∑ k∈Finset.range 24,midSourceSizeSlice (144+k))=49716259540688 := by
  decide +kernel
private theorem midSourceSizePrefix6 : (∑ k∈Finset.range 168,midSourceSizeSlice k)=364255243972592 :=
  join midSourceSizeSlice 144 24 314538984431904 49716259540688 midSourceSizePrefix5 midSourceSize6
private theorem midSourceSize7 : (∑ k∈Finset.range 24,midSourceSizeSlice (168+k))=48940995747728 := by
  decide +kernel
private theorem midSourceSizePrefix7 : (∑ k∈Finset.range 192,midSourceSizeSlice k)=413196239720320 :=
  join midSourceSizeSlice 168 24 364255243972592 48940995747728 midSourceSizePrefix6 midSourceSize7
private theorem midSourceSize8 : (∑ k∈Finset.range 24,midSourceSizeSlice (192+k))=48165033517904 := by
  decide +kernel
private theorem midSourceSizePrefix8 : (∑ k∈Finset.range 216,midSourceSizeSlice k)=461361273238224 :=
  join midSourceSizeSlice 192 24 413196239720320 48165033517904 midSourceSizePrefix7 midSourceSize8
private theorem midSourceSize9 : (∑ k∈Finset.range 24,midSourceSizeSlice (216+k))=47388372851216 := by
  decide +kernel
private theorem midSourceSizePrefix9 : (∑ k∈Finset.range 240,midSourceSizeSlice k)=508749646089440 :=
  join midSourceSizeSlice 216 24 461361273238224 47388372851216 midSourceSizePrefix8 midSourceSize9
private theorem midSourceSize10 : (∑ k∈Finset.range 24,midSourceSizeSlice (240+k))=46611013747664 := by
  decide +kernel
private theorem midSourceSizePrefix10 : (∑ k∈Finset.range 264,midSourceSizeSlice k)=555360659837104 :=
  join midSourceSizeSlice 240 24 508749646089440 46611013747664 midSourceSizePrefix9 midSourceSize10
private theorem midSourceSize11 : (∑ k∈Finset.range 24,midSourceSizeSlice (264+k))=45832956207248 := by
  decide +kernel
private theorem midSourceSizePrefix11 : (∑ k∈Finset.range 288,midSourceSizeSlice k)=601193616044352 :=
  join midSourceSizeSlice 264 24 555360659837104 45832956207248 midSourceSizePrefix10 midSourceSize11
private theorem midSourceSize12 : (∑ k∈Finset.range 24,midSourceSizeSlice (288+k))=45054200229968 := by
  decide +kernel
private theorem midSourceSizePrefix12 : (∑ k∈Finset.range 312,midSourceSizeSlice k)=646247816274320 :=
  join midSourceSizeSlice 288 24 601193616044352 45054200229968 midSourceSizePrefix11 midSourceSize12
private theorem midSourceSize13 : (∑ k∈Finset.range 24,midSourceSizeSlice (312+k))=44274745815824 := by
  decide +kernel
private theorem midSourceSizePrefix13 : (∑ k∈Finset.range 336,midSourceSizeSlice k)=690522562090144 :=
  join midSourceSizeSlice 312 24 646247816274320 44274745815824 midSourceSizePrefix12 midSourceSize13
private theorem midSourceSize14 : (∑ k∈Finset.range 24,midSourceSizeSlice (336+k))=43494592964816 := by
  decide +kernel
private theorem midSourceSizePrefix14 : (∑ k∈Finset.range 360,midSourceSizeSlice k)=734017155054960 :=
  join midSourceSizeSlice 336 24 690522562090144 43494592964816 midSourceSizePrefix13 midSourceSize14
private theorem midSourceSize15 : (∑ k∈Finset.range 24,midSourceSizeSlice (360+k))=42713741676944 := by
  decide +kernel
private theorem midSourceSizePrefix15 : (∑ k∈Finset.range 384,midSourceSizeSlice k)=776730896731904 :=
  join midSourceSizeSlice 360 24 734017155054960 42713741676944 midSourceSizePrefix14 midSourceSize15
private theorem midSourceSize16 : (∑ k∈Finset.range 24,midSourceSizeSlice (384+k))=41932581077156 := by
  decide +kernel
private theorem midSourceSizePrefix16 : (∑ k∈Finset.range 408,midSourceSizeSlice k)=818663477809060 :=
  join midSourceSizeSlice 384 24 776730896731904 41932581077156 midSourceSizePrefix15 midSourceSize16
private theorem midSourceSize17 : (∑ k∈Finset.range 24,midSourceSizeSlice (408+k))=41155670792230 := by
  decide +kernel
private theorem midSourceSizePrefix17 : (∑ k∈Finset.range 432,midSourceSizeSlice k)=859819148601290 :=
  join midSourceSizeSlice 408 24 818663477809060 41155670792230 midSourceSizePrefix16 midSourceSize17
private theorem midSourceSize18 : (∑ k∈Finset.range 19,midSourceSizeSlice (432+k))=31198616115432 := by
  decide +kernel
private theorem midSourceSizePrefix18 : (∑ k∈Finset.range 451,midSourceSizeSlice k)=891017764716722 :=
  join midSourceSizeSlice 432 19 859819148601290 31198616115432 midSourceSizePrefix17 midSourceSize18
private theorem midSourceSizeFast : fastShearCount 1048575 3124546779 450 2550 101047=891017764716722 := midSourceSizePrefix18
private theorem midSourceSize : shearCount 1048575 3124546779 450 2550 101047=891017764716722 :=
  (fastShearCount_eq 1048575 3124546779 450 2550 101047 (by decide)).trans midSourceSizeFast

private def midSourceGradeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 3124546779 450 2550 101047 k r 1 0
private theorem midSourceGrade0 : (∑ k∈Finset.range 24,midSourceGradeSlice (0+k))=52516397789431424 := by
  decide +kernel
private theorem midSourceGradePrefix0 : (∑ k∈Finset.range 24,midSourceGradeSlice k)=52516397789431424 :=
  by simpa only [Nat.zero_add] using midSourceGrade0
private theorem midSourceGrade1 : (∑ k∈Finset.range 24,midSourceGradeSlice (24+k))=52809500125824608 := by
  decide +kernel
private theorem midSourceGradePrefix1 : (∑ k∈Finset.range 48,midSourceGradeSlice k)=105325897915256032 :=
  join midSourceGradeSlice 24 24 52516397789431424 52809500125824608 midSourceGradePrefix0 midSourceGrade1
private theorem midSourceGrade2 : (∑ k∈Finset.range 24,midSourceGradeSlice (48+k))=53063793173484608 := by
  decide +kernel
private theorem midSourceGradePrefix2 : (∑ k∈Finset.range 72,midSourceGradeSlice k)=158389691088740640 :=
  join midSourceGradeSlice 48 24 105325897915256032 53063793173484608 midSourceGradePrefix1 midSourceGrade2
private theorem midSourceGrade3 : (∑ k∈Finset.range 24,midSourceGradeSlice (72+k))=53279243407441952 := by
  decide +kernel
private theorem midSourceGradePrefix3 : (∑ k∈Finset.range 96,midSourceGradeSlice k)=211668934496182592 :=
  join midSourceGradeSlice 72 24 158389691088740640 53279243407441952 midSourceGradePrefix2 midSourceGrade3
private theorem midSourceGrade4 : (∑ k∈Finset.range 24,midSourceGradeSlice (96+k))=53455817302727168 := by
  decide +kernel
private theorem midSourceGradePrefix4 : (∑ k∈Finset.range 120,midSourceGradeSlice k)=265124751798909760 :=
  join midSourceGradeSlice 96 24 211668934496182592 53455817302727168 midSourceGradePrefix3 midSourceGrade4
private theorem midSourceGrade5 : (∑ k∈Finset.range 24,midSourceGradeSlice (120+k))=53593481334370784 := by
  decide +kernel
private theorem midSourceGradePrefix5 : (∑ k∈Finset.range 144,midSourceGradeSlice k)=318718233133280544 :=
  join midSourceGradeSlice 120 24 265124751798909760 53593481334370784 midSourceGradePrefix4 midSourceGrade5
private theorem midSourceGrade6 : (∑ k∈Finset.range 24,midSourceGradeSlice (144+k))=53692201977403328 := by
  decide +kernel
private theorem midSourceGradePrefix6 : (∑ k∈Finset.range 168,midSourceGradeSlice k)=372410435110683872 :=
  join midSourceGradeSlice 144 24 318718233133280544 53692201977403328 midSourceGradePrefix5 midSourceGrade6
private theorem midSourceGrade7 : (∑ k∈Finset.range 24,midSourceGradeSlice (168+k))=53751945706855328 := by
  decide +kernel
private theorem midSourceGradePrefix7 : (∑ k∈Finset.range 192,midSourceGradeSlice k)=426162380817539200 :=
  join midSourceGradeSlice 168 24 372410435110683872 53751945706855328 midSourceGradePrefix6 midSourceGrade7
private theorem midSourceGrade8 : (∑ k∈Finset.range 24,midSourceGradeSlice (192+k))=53772678997757312 := by
  decide +kernel
private theorem midSourceGradePrefix8 : (∑ k∈Finset.range 216,midSourceGradeSlice k)=479935059815296512 :=
  join midSourceGradeSlice 192 24 426162380817539200 53772678997757312 midSourceGradePrefix7 midSourceGrade8
private theorem midSourceGrade9 : (∑ k∈Finset.range 24,midSourceGradeSlice (216+k))=53754368325139808 := by
  decide +kernel
private theorem midSourceGradePrefix9 : (∑ k∈Finset.range 240,midSourceGradeSlice k)=533689428140436320 :=
  join midSourceGradeSlice 216 24 479935059815296512 53754368325139808 midSourceGradePrefix8 midSourceGrade9
private theorem midSourceGrade10 : (∑ k∈Finset.range 24,midSourceGradeSlice (240+k))=53696980164033344 := by
  decide +kernel
private theorem midSourceGradePrefix10 : (∑ k∈Finset.range 264,midSourceGradeSlice k)=587386408304469664 :=
  join midSourceGradeSlice 240 24 533689428140436320 53696980164033344 midSourceGradePrefix9 midSourceGrade10
private theorem midSourceGrade11 : (∑ k∈Finset.range 24,midSourceGradeSlice (264+k))=53600480989468448 := by
  decide +kernel
private theorem midSourceGradePrefix11 : (∑ k∈Finset.range 288,midSourceGradeSlice k)=640986889293938112 :=
  join midSourceGradeSlice 264 24 587386408304469664 53600480989468448 midSourceGradePrefix10 midSourceGrade11
private theorem midSourceGrade12 : (∑ k∈Finset.range 24,midSourceGradeSlice (288+k))=53464837276475648 := by
  decide +kernel
private theorem midSourceGradePrefix12 : (∑ k∈Finset.range 312,midSourceGradeSlice k)=694451726570413760 :=
  join midSourceGradeSlice 288 24 640986889293938112 53464837276475648 midSourceGradePrefix11 midSourceGrade12
private theorem midSourceGrade13 : (∑ k∈Finset.range 24,midSourceGradeSlice (312+k))=53290015500085472 := by
  decide +kernel
private theorem midSourceGradePrefix13 : (∑ k∈Finset.range 336,midSourceGradeSlice k)=747741742070499232 :=
  join midSourceGradeSlice 312 24 694451726570413760 53290015500085472 midSourceGradePrefix12 midSourceGrade13
private theorem midSourceGrade14 : (∑ k∈Finset.range 24,midSourceGradeSlice (336+k))=53075982135328448 := by
  decide +kernel
private theorem midSourceGradePrefix14 : (∑ k∈Finset.range 360,midSourceGradeSlice k)=800817724205827680 :=
  join midSourceGradeSlice 336 24 747741742070499232 53075982135328448 midSourceGradePrefix13 midSourceGrade14
private theorem midSourceGrade15 : (∑ k∈Finset.range 24,midSourceGradeSlice (360+k))=52822703657235104 := by
  decide +kernel
private theorem midSourceGradePrefix15 : (∑ k∈Finset.range 384,midSourceGradeSlice k)=853640427863062784 :=
  join midSourceGradeSlice 360 24 800817724205827680 52822703657235104 midSourceGradePrefix14 midSourceGrade15
private theorem midSourceGrade16 : (∑ k∈Finset.range 24,midSourceGradeSlice (384+k))=52531294463507408 := by
  decide +kernel
private theorem midSourceGradePrefix16 : (∑ k∈Finset.range 408,midSourceGradeSlice k)=906171722326570192 :=
  join midSourceGradeSlice 384 24 853640427863062784 52531294463507408 midSourceGradePrefix15 midSourceGrade16
private theorem midSourceGrade17 : (∑ k∈Finset.range 24,midSourceGradeSlice (408+k))=52215245377311928 := by
  decide +kernel
private theorem midSourceGradePrefix17 : (∑ k∈Finset.range 432,midSourceGradeSlice k)=958386967703882120 :=
  join midSourceGradeSlice 408 24 906171722326570192 52215245377311928 midSourceGradePrefix16 midSourceGrade17
private theorem midSourceGrade18 : (∑ k∈Finset.range 19,midSourceGradeSlice (432+k))=40023723880928808 := by
  decide +kernel
private theorem midSourceGradePrefix18 : (∑ k∈Finset.range 451,midSourceGradeSlice k)=998410691584810928 :=
  join midSourceGradeSlice 432 19 958386967703882120 40023723880928808 midSourceGradePrefix17 midSourceGrade18
private theorem midSourceGradeFast : fastGradedMoment 1048575 3124546779 450 2550 101047 1 0=998410691584810928 := midSourceGradePrefix18
private theorem midSourceGrade : gradedMoment 1048575 3124546779 450 2550 101047 1 0=998410691584810928 :=
  (fastGradedMoment_eq 1048575 3124546779 450 2550 101047 1 0 (by decide)).trans midSourceGradeFast

private def midSourcePowerSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 3124546779 450 2550 101047 k r 0 1
private theorem midSourcePower0 : (∑ k∈Finset.range 24,midSourcePowerSlice (0+k))=502417846636 := by
  decide +kernel
private theorem midSourcePowerPrefix0 : (∑ k∈Finset.range 24,midSourcePowerSlice k)=502417846636 :=
  by simpa only [Nat.zero_add] using midSourcePower0
private theorem midSourcePower1 : (∑ k∈Finset.range 24,midSourcePowerSlice (24+k))=3395083898764 := by
  decide +kernel
private theorem midSourcePowerPrefix1 : (∑ k∈Finset.range 48,midSourcePowerSlice k)=3897501745400 :=
  join midSourcePowerSlice 24 24 502417846636 3395083898764 midSourcePowerPrefix0 midSourcePower1
private theorem midSourcePower2 : (∑ k∈Finset.range 24,midSourcePowerSlice (48+k))=8830729037740 := by
  decide +kernel
private theorem midSourcePowerPrefix2 : (∑ k∈Finset.range 72,midSourcePowerSlice k)=12728230783140 :=
  join midSourcePowerSlice 48 24 3897501745400 8830729037740 midSourcePowerPrefix1 midSourcePower2
private theorem midSourcePower3 : (∑ k∈Finset.range 24,midSourcePowerSlice (72+k))=16427936772556 := by
  decide +kernel
private theorem midSourcePowerPrefix3 : (∑ k∈Finset.range 96,midSourcePowerSlice k)=29156167555696 :=
  join midSourcePowerSlice 72 24 12728230783140 16427936772556 midSourcePowerPrefix2 midSourcePower3
private theorem midSourcePower4 : (∑ k∈Finset.range 24,midSourcePowerSlice (96+k))=25805290612204 := by
  decide +kernel
private theorem midSourcePowerPrefix4 : (∑ k∈Finset.range 120,midSourcePowerSlice k)=54961458167900 :=
  join midSourcePowerSlice 96 24 29156167555696 25805290612204 midSourcePowerPrefix3 midSourcePower4
private theorem midSourcePower5 : (∑ k∈Finset.range 24,midSourcePowerSlice (120+k))=36581374065676 := by
  decide +kernel
private theorem midSourcePowerPrefix5 : (∑ k∈Finset.range 144,midSourcePowerSlice k)=91542832233576 :=
  join midSourcePowerSlice 120 24 54961458167900 36581374065676 midSourcePowerPrefix4 midSourcePower5
private theorem midSourcePower6 : (∑ k∈Finset.range 24,midSourcePowerSlice (144+k))=48374770641964 := by
  decide +kernel
private theorem midSourcePowerPrefix6 : (∑ k∈Finset.range 168,midSourcePowerSlice k)=139917602875540 :=
  join midSourcePowerSlice 144 24 91542832233576 48374770641964 midSourcePowerPrefix5 midSourcePower6
private theorem midSourcePower7 : (∑ k∈Finset.range 24,midSourcePowerSlice (168+k))=60804063850060 := by
  decide +kernel
private theorem midSourcePowerPrefix7 : (∑ k∈Finset.range 192,midSourcePowerSlice k)=200721666725600 :=
  join midSourcePowerSlice 168 24 139917602875540 60804063850060 midSourcePowerPrefix6 midSourcePower7
private theorem midSourcePower8 : (∑ k∈Finset.range 24,midSourcePowerSlice (192+k))=73487837198956 := by
  decide +kernel
private theorem midSourcePowerPrefix8 : (∑ k∈Finset.range 216,midSourcePowerSlice k)=274209503924556 :=
  join midSourcePowerSlice 192 24 200721666725600 73487837198956 midSourcePowerPrefix7 midSourcePower8
private theorem midSourcePower9 : (∑ k∈Finset.range 24,midSourcePowerSlice (216+k))=86044674197644 := by
  decide +kernel
private theorem midSourcePowerPrefix9 : (∑ k∈Finset.range 240,midSourcePowerSlice k)=360254178122200 :=
  join midSourcePowerSlice 216 24 274209503924556 86044674197644 midSourcePowerPrefix8 midSourcePower9
private theorem midSourcePower10 : (∑ k∈Finset.range 24,midSourcePowerSlice (240+k))=98093158355116 := by
  decide +kernel
private theorem midSourcePowerPrefix10 : (∑ k∈Finset.range 264,midSourcePowerSlice k)=458347336477316 :=
  join midSourcePowerSlice 240 24 360254178122200 98093158355116 midSourcePowerPrefix9 midSourcePower10
private theorem midSourcePower11 : (∑ k∈Finset.range 24,midSourcePowerSlice (264+k))=109251873180364 := by
  decide +kernel
private theorem midSourcePowerPrefix11 : (∑ k∈Finset.range 288,midSourcePowerSlice k)=567599209657680 :=
  join midSourcePowerSlice 264 24 458347336477316 109251873180364 midSourcePowerPrefix10 midSourcePower11
private theorem midSourcePower12 : (∑ k∈Finset.range 24,midSourcePowerSlice (288+k))=119139402182380 := by
  decide +kernel
private theorem midSourcePowerPrefix12 : (∑ k∈Finset.range 312,midSourcePowerSlice k)=686738611840060 :=
  join midSourcePowerSlice 288 24 567599209657680 119139402182380 midSourcePowerPrefix11 midSourcePower12
private theorem midSourcePower13 : (∑ k∈Finset.range 24,midSourcePowerSlice (312+k))=127374328870156 := by
  decide +kernel
private theorem midSourcePowerPrefix13 : (∑ k∈Finset.range 336,midSourcePowerSlice k)=814112940710216 :=
  join midSourcePowerSlice 312 24 686738611840060 127374328870156 midSourcePowerPrefix12 midSourcePower13
private theorem midSourcePower14 : (∑ k∈Finset.range 24,midSourcePowerSlice (336+k))=133575236752684 := by
  decide +kernel
private theorem midSourcePowerPrefix14 : (∑ k∈Finset.range 360,midSourcePowerSlice k)=947688177462900 :=
  join midSourcePowerSlice 336 24 814112940710216 133575236752684 midSourcePowerPrefix13 midSourcePower14
private theorem midSourcePower15 : (∑ k∈Finset.range 24,midSourcePowerSlice (360+k))=137360709338956 := by
  decide +kernel
private theorem midSourcePowerPrefix15 : (∑ k∈Finset.range 384,midSourcePowerSlice k)=1085048886801856 :=
  join midSourcePowerSlice 360 24 947688177462900 137360709338956 midSourcePowerPrefix14 midSourcePower15
private theorem midSourcePower16 : (∑ k∈Finset.range 24,midSourcePowerSlice (384+k))=138504984192004 := by
  decide +kernel
private theorem midSourcePowerPrefix16 : (∑ k∈Finset.range 408,midSourcePowerSlice k)=1223553870993860 :=
  join midSourcePowerSlice 384 24 1085048886801856 138504984192004 midSourcePowerPrefix15 midSourcePower16
private theorem midSourcePower17 : (∑ k∈Finset.range 24,midSourcePowerSlice (408+k))=138523944672960 := by
  decide +kernel
private theorem midSourcePowerPrefix17 : (∑ k∈Finset.range 432,midSourcePowerSlice k)=1362077815666820 :=
  join midSourcePowerSlice 408 24 1223553870993860 138523944672960 midSourcePowerPrefix16 midSourcePower17
private theorem midSourcePower18 : (∑ k∈Finset.range 19,midSourcePowerSlice (432+k))=106778834251908 := by
  decide +kernel
private theorem midSourcePowerPrefix18 : (∑ k∈Finset.range 451,midSourcePowerSlice k)=1468856649918728 :=
  join midSourcePowerSlice 432 19 1362077815666820 106778834251908 midSourcePowerPrefix17 midSourcePower18
private theorem midSourcePowerFast : fastGradedMoment 1048575 3124546779 450 2550 101047 0 1=1468856649918728 := midSourcePowerPrefix18
private theorem midSourcePower : gradedMoment 1048575 3124546779 450 2550 101047 0 1=1468856649918728 :=
  (fastGradedMoment_eq 1048575 3124546779 450 2550 101047 0 1 (by decide)).trans midSourcePowerFast

private def midCofactorSizeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityShear 1048575 3119039279 449 2546 101047 k r
private theorem midCofactorSize0 : (∑ k∈Finset.range 24,midCofactorSizeSlice (0+k))=54163714544288 := by
  decide +kernel
private theorem midCofactorSizePrefix0 : (∑ k∈Finset.range 24,midCofactorSizeSlice k)=54163714544288 :=
  by simpa only [Nat.zero_add] using midCofactorSize0
private theorem midCofactorSize1 : (∑ k∈Finset.range 24,midCofactorSizeSlice (24+k))=53393849329760 := by
  decide +kernel
private theorem midCofactorSizePrefix1 : (∑ k∈Finset.range 48,midCofactorSizeSlice k)=107557563874048 :=
  join midCofactorSizeSlice 24 24 54163714544288 53393849329760 midCofactorSizePrefix0 midCofactorSize1
private theorem midCofactorSize2 : (∑ k∈Finset.range 24,midCofactorSizeSlice (48+k))=52623285678368 := by
  decide +kernel
private theorem midCofactorSizePrefix2 : (∑ k∈Finset.range 72,midCofactorSizeSlice k)=160180849552416 :=
  join midCofactorSizeSlice 48 24 107557563874048 52623285678368 midCofactorSizePrefix1 midCofactorSize2
private theorem midCofactorSize3 : (∑ k∈Finset.range 24,midCofactorSizeSlice (72+k))=51852023590112 := by
  decide +kernel
private theorem midCofactorSizePrefix3 : (∑ k∈Finset.range 96,midCofactorSizeSlice k)=212032873142528 :=
  join midCofactorSizeSlice 72 24 160180849552416 51852023590112 midCofactorSizePrefix2 midCofactorSize3
private theorem midCofactorSize4 : (∑ k∈Finset.range 24,midCofactorSizeSlice (96+k))=51080063064992 := by
  decide +kernel
private theorem midCofactorSizePrefix4 : (∑ k∈Finset.range 120,midCofactorSizeSlice k)=263112936207520 :=
  join midCofactorSizeSlice 96 24 212032873142528 51080063064992 midCofactorSizePrefix3 midCofactorSize4
private theorem midCofactorSize5 : (∑ k∈Finset.range 24,midCofactorSizeSlice (120+k))=50307404103008 := by
  decide +kernel
private theorem midCofactorSizePrefix5 : (∑ k∈Finset.range 144,midCofactorSizeSlice k)=313420340310528 :=
  join midCofactorSizeSlice 120 24 263112936207520 50307404103008 midCofactorSizePrefix4 midCofactorSize5
private theorem midCofactorSize6 : (∑ k∈Finset.range 24,midCofactorSizeSlice (144+k))=49534046704160 := by
  decide +kernel
private theorem midCofactorSizePrefix6 : (∑ k∈Finset.range 168,midCofactorSizeSlice k)=362954387014688 :=
  join midCofactorSizeSlice 144 24 313420340310528 49534046704160 midCofactorSizePrefix5 midCofactorSize6
private theorem midCofactorSize7 : (∑ k∈Finset.range 24,midCofactorSizeSlice (168+k))=48759990868448 := by
  decide +kernel
private theorem midCofactorSizePrefix7 : (∑ k∈Finset.range 192,midCofactorSizeSlice k)=411714377883136 :=
  join midCofactorSizeSlice 168 24 362954387014688 48759990868448 midCofactorSizePrefix6 midCofactorSize7
private theorem midCofactorSize8 : (∑ k∈Finset.range 24,midCofactorSizeSlice (192+k))=47985236595872 := by
  decide +kernel
private theorem midCofactorSizePrefix8 : (∑ k∈Finset.range 216,midCofactorSizeSlice k)=459699614479008 :=
  join midCofactorSizeSlice 192 24 411714377883136 47985236595872 midCofactorSizePrefix7 midCofactorSize8
private theorem midCofactorSize9 : (∑ k∈Finset.range 24,midCofactorSizeSlice (216+k))=47209783886432 := by
  decide +kernel
private theorem midCofactorSizePrefix9 : (∑ k∈Finset.range 240,midCofactorSizeSlice k)=506909398365440 :=
  join midCofactorSizeSlice 216 24 459699614479008 47209783886432 midCofactorSizePrefix8 midCofactorSize9
private theorem midCofactorSize10 : (∑ k∈Finset.range 24,midCofactorSizeSlice (240+k))=46433632740128 := by
  decide +kernel
private theorem midCofactorSizePrefix10 : (∑ k∈Finset.range 264,midCofactorSizeSlice k)=553343031105568 :=
  join midCofactorSizeSlice 240 24 506909398365440 46433632740128 midCofactorSizePrefix9 midCofactorSize10
private theorem midCofactorSize11 : (∑ k∈Finset.range 24,midCofactorSizeSlice (264+k))=45656783156960 := by
  decide +kernel
private theorem midCofactorSizePrefix11 : (∑ k∈Finset.range 288,midCofactorSizeSlice k)=598999814262528 :=
  join midCofactorSizeSlice 264 24 553343031105568 45656783156960 midCofactorSizePrefix10 midCofactorSize11
private theorem midCofactorSize12 : (∑ k∈Finset.range 24,midCofactorSizeSlice (288+k))=44879235136928 := by
  decide +kernel
private theorem midCofactorSizePrefix12 : (∑ k∈Finset.range 312,midCofactorSizeSlice k)=643879049399456 :=
  join midCofactorSizeSlice 288 24 598999814262528 44879235136928 midCofactorSizePrefix11 midCofactorSize12
private theorem midCofactorSize13 : (∑ k∈Finset.range 24,midCofactorSizeSlice (312+k))=44100988680032 := by
  decide +kernel
private theorem midCofactorSizePrefix13 : (∑ k∈Finset.range 336,midCofactorSizeSlice k)=687980038079488 :=
  join midCofactorSizeSlice 312 24 643879049399456 44100988680032 midCofactorSizePrefix12 midCofactorSize13
private theorem midCofactorSize14 : (∑ k∈Finset.range 24,midCofactorSizeSlice (336+k))=43322043786272 := by
  decide +kernel
private theorem midCofactorSizePrefix14 : (∑ k∈Finset.range 360,midCofactorSizeSlice k)=731302081865760 :=
  join midCofactorSizeSlice 336 24 687980038079488 43322043786272 midCofactorSizePrefix13 midCofactorSize14
private theorem midCofactorSize15 : (∑ k∈Finset.range 24,midCofactorSizeSlice (360+k))=42542400455648 := by
  decide +kernel
private theorem midCofactorSizePrefix15 : (∑ k∈Finset.range 384,midCofactorSizeSlice k)=773844482321408 :=
  join midCofactorSizeSlice 360 24 731302081865760 42542400455648 midCofactorSizePrefix14 midCofactorSize15
private theorem midCofactorSize16 : (∑ k∈Finset.range 24,midCofactorSizeSlice (384+k))=41762538020876 := by
  decide +kernel
private theorem midCofactorSizePrefix16 : (∑ k∈Finset.range 408,midCofactorSizeSlice k)=815607020342284 :=
  join midCofactorSizeSlice 384 24 773844482321408 41762538020876 midCofactorSizePrefix15 midCofactorSize16
private theorem midCofactorSize17 : (∑ k∈Finset.range 24,midCofactorSizeSlice (408+k))=40987195863742 := by
  decide +kernel
private theorem midCofactorSizePrefix17 : (∑ k∈Finset.range 432,midCofactorSizeSlice k)=856594216206026 :=
  join midCofactorSizeSlice 408 24 815607020342284 40987195863742 midCofactorSizePrefix16 midCofactorSize17
private theorem midCofactorSize18 : (∑ k∈Finset.range 18,midCofactorSizeSlice (432+k))=29402004381669 := by
  decide +kernel
private theorem midCofactorSizePrefix18 : (∑ k∈Finset.range 450,midCofactorSizeSlice k)=885996220587695 :=
  join midCofactorSizeSlice 432 18 856594216206026 29402004381669 midCofactorSizePrefix17 midCofactorSize18
private theorem midCofactorSizeFast : fastShearCount 1048575 3119039279 449 2546 101047=885996220587695 := midCofactorSizePrefix18
private theorem midCofactorSize : shearCount 1048575 3119039279 449 2546 101047=885996220587695 :=
  (fastShearCount_eq 1048575 3119039279 449 2546 101047 (by decide)).trans midCofactorSizeFast

private def midCofactorGradeSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 3119039279 449 2546 101047 k r 1 0
private theorem midCofactorGrade0 : (∑ k∈Finset.range 24,midCofactorGradeSlice (0+k))=52246088127906352 := by
  decide +kernel
private theorem midCofactorGradePrefix0 : (∑ k∈Finset.range 24,midCofactorGradeSlice k)=52246088127906352 :=
  by simpa only [Nat.zero_add] using midCofactorGrade0
private theorem midCofactorGrade1 : (∑ k∈Finset.range 24,midCofactorGradeSlice (24+k))=52537767565655440 := by
  decide +kernel
private theorem midCofactorGradePrefix1 : (∑ k∈Finset.range 48,midCofactorGradeSlice k)=104783855693561792 :=
  join midCofactorGradeSlice 24 24 52246088127906352 52537767565655440 midCofactorGradePrefix0 midCofactorGrade1
private theorem midCofactorGrade2 : (∑ k∈Finset.range 24,midCofactorGradeSlice (48+k))=52790698490366704 := by
  decide +kernel
private theorem midCofactorGradePrefix2 : (∑ k∈Finset.range 72,midCofactorGradeSlice k)=157574554183928496 :=
  join midCofactorGradeSlice 48 24 104783855693561792 52790698490366704 midCofactorGradePrefix1 midCofactorGrade2
private theorem midCofactorGrade3 : (∑ k∈Finset.range 24,midCofactorGradeSlice (72+k))=53004847377070672 := by
  decide +kernel
private theorem midCofactorGradePrefix3 : (∑ k∈Finset.range 96,midCofactorGradeSlice k)=210579401560999168 :=
  join midCofactorGradeSlice 72 24 157574554183928496 53004847377070672 midCofactorGradePrefix2 midCofactorGrade3
private theorem midCofactorGrade4 : (∑ k∈Finset.range 24,midCofactorGradeSlice (96+k))=53180180700797872 := by
  decide +kernel
private theorem midCofactorGradePrefix4 : (∑ k∈Finset.range 120,midCofactorGradeSlice k)=263759582261797040 :=
  join midCofactorGradeSlice 96 24 210579401560999168 53180180700797872 midCofactorGradePrefix3 midCofactorGrade4
private theorem midCofactorGrade5 : (∑ k∈Finset.range 24,midCofactorGradeSlice (120+k))=53316664936578832 := by
  decide +kernel
private theorem midCofactorGradePrefix5 : (∑ k∈Finset.range 144,midCofactorGradeSlice k)=317076247198375872 :=
  join midCofactorGradeSlice 120 24 263759582261797040 53316664936578832 midCofactorGradePrefix4 midCofactorGrade5
private theorem midCofactorGrade6 : (∑ k∈Finset.range 24,midCofactorGradeSlice (144+k))=53414266559444080 := by
  decide +kernel
private theorem midCofactorGradePrefix6 : (∑ k∈Finset.range 168,midCofactorGradeSlice k)=370490513757819952 :=
  join midCofactorGradeSlice 144 24 317076247198375872 53414266559444080 midCofactorGradePrefix5 midCofactorGrade6
private theorem midCofactorGrade7 : (∑ k∈Finset.range 24,midCofactorGradeSlice (168+k))=53472952044424144 := by
  decide +kernel
private theorem midCofactorGradePrefix7 : (∑ k∈Finset.range 192,midCofactorGradeSlice k)=423963465802244096 :=
  join midCofactorGradeSlice 168 24 370490513757819952 53472952044424144 midCofactorGradePrefix6 midCofactorGrade7
private theorem midCofactorGrade8 : (∑ k∈Finset.range 24,midCofactorGradeSlice (192+k))=53492687866549552 := by
  decide +kernel
private theorem midCofactorGradePrefix8 : (∑ k∈Finset.range 216,midCofactorGradeSlice k)=477456153668793648 :=
  join midCofactorGradeSlice 192 24 423963465802244096 53492687866549552 midCofactorGradePrefix7 midCofactorGrade8
private theorem midCofactorGrade9 : (∑ k∈Finset.range 24,midCofactorGradeSlice (216+k))=53473440500850832 := by
  decide +kernel
private theorem midCofactorGradePrefix9 : (∑ k∈Finset.range 240,midCofactorGradeSlice k)=530929594169644480 :=
  join midCofactorGradeSlice 216 24 477456153668793648 53473440500850832 midCofactorGradePrefix8 midCofactorGrade9
private theorem midCofactorGrade10 : (∑ k∈Finset.range 24,midCofactorGradeSlice (240+k))=53415176422358512 := by
  decide +kernel
private theorem midCofactorGradePrefix10 : (∑ k∈Finset.range 264,midCofactorGradeSlice k)=584344770592002992 :=
  join midCofactorGradeSlice 240 24 530929594169644480 53415176422358512 midCofactorGradePrefix9 midCofactorGrade10
private theorem midCofactorGrade11 : (∑ k∈Finset.range 24,midCofactorGradeSlice (264+k))=53317862106103120 := by
  decide +kernel
private theorem midCofactorGradePrefix11 : (∑ k∈Finset.range 288,midCofactorGradeSlice k)=637662632698106112 :=
  join midCofactorGradeSlice 264 24 584344770592002992 53317862106103120 midCofactorGradePrefix10 midCofactorGrade11
private theorem midCofactorGrade12 : (∑ k∈Finset.range 24,midCofactorGradeSlice (288+k))=53181464027115184 := by
  decide +kernel
private theorem midCofactorGradePrefix12 : (∑ k∈Finset.range 312,midCofactorGradeSlice k)=690844096725221296 :=
  join midCofactorGradeSlice 288 24 637662632698106112 53181464027115184 midCofactorGradePrefix11 midCofactorGrade12
private theorem midCofactorGrade13 : (∑ k∈Finset.range 24,midCofactorGradeSlice (312+k))=53005948660425232 := by
  decide +kernel
private theorem midCofactorGradePrefix13 : (∑ k∈Finset.range 336,midCofactorGradeSlice k)=743850045385646528 :=
  join midCofactorGradeSlice 312 24 690844096725221296 53005948660425232 midCofactorGradePrefix12 midCofactorGrade13
private theorem midCofactorGrade14 : (∑ k∈Finset.range 24,midCofactorGradeSlice (336+k))=52791282481063792 := by
  decide +kernel
private theorem midCofactorGradePrefix14 : (∑ k∈Finset.range 360,midCofactorGradeSlice k)=796641327866710320 :=
  join midCofactorGradeSlice 336 24 743850045385646528 52791282481063792 midCofactorGradePrefix13 midCofactorGrade14
private theorem midCofactorGrade15 : (∑ k∈Finset.range 24,midCofactorGradeSlice (360+k))=52537431964061392 := by
  decide +kernel
private theorem midCofactorGradePrefix15 : (∑ k∈Finset.range 384,midCofactorGradeSlice k)=849178759830771712 :=
  join midCofactorGradeSlice 360 24 796641327866710320 52537431964061392 midCofactorGradePrefix14 midCofactorGrade15
private theorem midCofactorGrade16 : (∑ k∈Finset.range 24,midCofactorGradeSlice (384+k))=52245775426387576 := by
  decide +kernel
private theorem midCofactorGradePrefix16 : (∑ k∈Finset.range 408,midCofactorGradeSlice k)=901424535257159288 :=
  join midCofactorGradeSlice 384 24 849178759830771712 52245775426387576 midCofactorGradePrefix15 midCofactorGrade16
private theorem midCofactorGrade17 : (∑ k∈Finset.range 24,midCofactorGradeSlice (408+k))=51930318788134928 := by
  decide +kernel
private theorem midCofactorGradePrefix17 : (∑ k∈Finset.range 432,midCofactorGradeSlice k)=953354854045294216 :=
  join midCofactorGradeSlice 408 24 901424535257159288 51930318788134928 midCofactorGradePrefix16 midCofactorGrade17
private theorem midCofactorGrade18 : (∑ k∈Finset.range 18,midCofactorGradeSlice (432+k))=37658108288915189 := by
  decide +kernel
private theorem midCofactorGradePrefix18 : (∑ k∈Finset.range 450,midCofactorGradeSlice k)=991012962334209405 :=
  join midCofactorGradeSlice 432 18 953354854045294216 37658108288915189 midCofactorGradePrefix17 midCofactorGrade18
private theorem midCofactorGradeFast : fastGradedMoment 1048575 3119039279 449 2546 101047 1 0=991012962334209405 := midCofactorGradePrefix18
private theorem midCofactorGrade : gradedMoment 1048575 3119039279 449 2546 101047 1 0=991012962334209405 :=
  (fastGradedMoment_eq 1048575 3119039279 449 2546 101047 1 0 (by decide)).trans midCofactorGradeFast

private def midCofactorPowerSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastParityMoment 1048575 3119039279 449 2546 101047 k r 0 1
private theorem midCofactorPower0 : (∑ k∈Finset.range 24,midCofactorPowerSlice (0+k))=500907666636 := by
  decide +kernel
private theorem midCofactorPowerPrefix0 : (∑ k∈Finset.range 24,midCofactorPowerSlice k)=500907666636 :=
  by simpa only [Nat.zero_add] using midCofactorPower0
private theorem midCofactorPower1 : (∑ k∈Finset.range 24,midCofactorPowerSlice (24+k))=3384496880364 := by
  decide +kernel
private theorem midCofactorPowerPrefix1 : (∑ k∈Finset.range 48,midCofactorPowerSlice k)=3885404547000 :=
  join midCofactorPowerSlice 24 24 500907666636 3384496880364 midCofactorPowerPrefix0 midCofactorPower1
private theorem midCofactorPower2 : (∑ k∈Finset.range 24,midCofactorPowerSlice (48+k))=8801988342540 := by
  decide +kernel
private theorem midCofactorPowerPrefix2 : (∑ k∈Finset.range 72,midCofactorPowerSlice k)=12687392889540 :=
  join midCofactorPowerSlice 48 24 3885404547000 8801988342540 midCofactorPowerPrefix1 midCofactorPower2
private theorem midCofactorPower3 : (∑ k∈Finset.range 24,midCofactorPowerSlice (72+k))=16371965562156 := by
  decide +kernel
private theorem midCofactorPowerPrefix3 : (∑ k∈Finset.range 96,midCofactorPowerSlice k)=29059358451696 :=
  join midCofactorPowerSlice 72 24 12687392889540 16371965562156 midCofactorPowerPrefix2 midCofactorPower3
private theorem midCofactorPower4 : (∑ k∈Finset.range 24,midCofactorPowerSlice (96+k))=25713012048204 := by
  decide +kernel
private theorem midCofactorPowerPrefix4 : (∑ k∈Finset.range 120,midCofactorPowerSlice k)=54772370499900 :=
  join midCofactorPowerSlice 96 24 29059358451696 25713012048204 midCofactorPowerPrefix3 midCofactorPower4
private theorem midCofactorPower5 : (∑ k∈Finset.range 24,midCofactorPowerSlice (120+k))=36443711309676 := by
  decide +kernel
private theorem midCofactorPowerPrefix5 : (∑ k∈Finset.range 144,midCofactorPowerSlice k)=91216081809576 :=
  join midCofactorPowerSlice 120 24 54772370499900 36443711309676 midCofactorPowerPrefix4 midCofactorPower5
private theorem midCofactorPower6 : (∑ k∈Finset.range 24,midCofactorPowerSlice (144+k))=48182646855564 := by
  decide +kernel
private theorem midCofactorPowerPrefix6 : (∑ k∈Finset.range 168,midCofactorPowerSlice k)=139398728665140 :=
  join midCofactorPowerSlice 144 24 91216081809576 48182646855564 midCofactorPowerPrefix5 midCofactorPower6
private theorem midCofactorPower7 : (∑ k∈Finset.range 24,midCofactorPowerSlice (168+k))=60548402194860 := by
  decide +kernel
private theorem midCofactorPowerPrefix7 : (∑ k∈Finset.range 192,midCofactorPowerSlice k)=199947130860000 :=
  join midCofactorPowerSlice 168 24 139398728665140 60548402194860 midCofactorPowerPrefix6 midCofactorPower7
private theorem midCofactorPower8 : (∑ k∈Finset.range 24,midCofactorPowerSlice (192+k))=73159560836556 := by
  decide +kernel
private theorem midCofactorPowerPrefix8 : (∑ k∈Finset.range 216,midCofactorPowerSlice k)=273106691696556 :=
  join midCofactorPowerSlice 192 24 199947130860000 73159560836556 midCofactorPowerPrefix7 midCofactorPower8
private theorem midCofactorPower9 : (∑ k∈Finset.range 24,midCofactorPowerSlice (216+k))=85634706289644 := by
  decide +kernel
private theorem midCofactorPowerPrefix9 : (∑ k∈Finset.range 240,midCofactorPowerSlice k)=358741397986200 :=
  join midCofactorPowerSlice 216 24 273106691696556 85634706289644 midCofactorPowerPrefix8 midCofactorPower9
private theorem midCofactorPower10 : (∑ k∈Finset.range 24,midCofactorPowerSlice (240+k))=97592422063116 := by
  decide +kernel
private theorem midCofactorPowerPrefix10 : (∑ k∈Finset.range 264,midCofactorPowerSlice k)=456333820049316 :=
  join midCofactorPowerSlice 240 24 358741397986200 97592422063116 midCofactorPowerPrefix9 midCofactorPower10
private theorem midCofactorPower11 : (∑ k∈Finset.range 24,midCofactorPowerSlice (264+k))=108651291665964 := by
  decide +kernel
private theorem midCofactorPowerPrefix11 : (∑ k∈Finset.range 288,midCofactorPowerSlice k)=564985111715280 :=
  join midCofactorPowerSlice 264 24 456333820049316 108651291665964 midCofactorPowerPrefix10 midCofactorPower11
private theorem midCofactorPower12 : (∑ k∈Finset.range 24,midCofactorPowerSlice (288+k))=118429898607180 := by
  decide +kernel
private theorem midCofactorPowerPrefix12 : (∑ k∈Finset.range 312,midCofactorPowerSlice k)=683415010322460 :=
  join midCofactorPowerSlice 288 24 564985111715280 118429898607180 midCofactorPowerPrefix11 midCofactorPower12
private theorem midCofactorPower13 : (∑ k∈Finset.range 24,midCofactorPowerSlice (312+k))=126546826395756 := by
  decide +kernel
private theorem midCofactorPowerPrefix13 : (∑ k∈Finset.range 336,midCofactorPowerSlice k)=809961836718216 :=
  join midCofactorPowerSlice 312 24 683415010322460 126546826395756 midCofactorPowerPrefix12 midCofactorPower13
private theorem midCofactorPower14 : (∑ k∈Finset.range 24,midCofactorPowerSlice (336+k))=132620658540684 := by
  decide +kernel
private theorem midCofactorPowerPrefix14 : (∑ k∈Finset.range 360,midCofactorPowerSlice k)=942582495258900 :=
  join midCofactorPowerSlice 336 24 809961836718216 132620658540684 midCofactorPowerPrefix13 midCofactorPower14
private theorem midCofactorPower15 : (∑ k∈Finset.range 24,midCofactorPowerSlice (360+k))=136269978550956 := by
  decide +kernel
private theorem midCofactorPowerPrefix15 : (∑ k∈Finset.range 384,midCofactorPowerSlice k)=1078852473809856 :=
  join midCofactorPowerSlice 360 24 942582495258900 136269978550956 midCofactorPowerPrefix14 midCofactorPower15
private theorem midCofactorPower16 : (∑ k∈Finset.range 24,midCofactorPowerSlice (384+k))=137304830779644 := by
  decide +kernel
private theorem midCofactorPowerPrefix16 : (∑ k∈Finset.range 408,midCofactorPowerSlice k)=1216157304589500 :=
  join midCofactorPowerSlice 384 24 1078852473809856 137304830779644 midCofactorPowerPrefix15 midCofactorPower16
private theorem midCofactorPower17 : (∑ k∈Finset.range 24,midCofactorPowerSlice (408+k))=137316777770640 := by
  decide +kernel
private theorem midCofactorPowerPrefix17 : (∑ k∈Finset.range 432,midCofactorPowerSlice k)=1353474082360140 :=
  join midCofactorPowerSlice 408 24 1216157304589500 137316777770640 midCofactorPowerPrefix16 midCofactorPower17
private theorem midCofactorPower18 : (∑ k∈Finset.range 18,midCofactorPowerSlice (432+k))=100126837515965 := by
  decide +kernel
private theorem midCofactorPowerPrefix18 : (∑ k∈Finset.range 450,midCofactorPowerSlice k)=1453600919876105 :=
  join midCofactorPowerSlice 432 18 1353474082360140 100126837515965 midCofactorPowerPrefix17 midCofactorPower18
private theorem midCofactorPowerFast : fastGradedMoment 1048575 3119039279 449 2546 101047 0 1=1453600919876105 := midCofactorPowerPrefix18
private theorem midCofactorPower : gradedMoment 1048575 3119039279 449 2546 101047 0 1=1453600919876105 :=
  (fastGradedMoment_eq 1048575 3119039279 449 2546 101047 0 1 (by decide)).trans midCofactorPowerFast

private def midPrimaryMomentSlice (q : ℕ) : ℕ :=
  let n := 1000-q
  basic q n+(if q+1≤450 then basic (q+1) n else 0)+
    (if q+2≤450 then high q n (450-q+1-2) else 0)
private theorem midPrimaryMoment0 : (∑ k∈Finset.range 24,midPrimaryMomentSlice (0+k))=28393141926 := by
  decide +kernel
private theorem midPrimaryMomentPrefix0 : (∑ k∈Finset.range 24,midPrimaryMomentSlice k)=28393141926 :=
  by simpa only [Nat.zero_add] using midPrimaryMoment0
private theorem midPrimaryMoment1 : (∑ k∈Finset.range 24,midPrimaryMomentSlice (24+k))=26717992278 := by
  decide +kernel
private theorem midPrimaryMomentPrefix1 : (∑ k∈Finset.range 48,midPrimaryMomentSlice k)=55111134204 :=
  join midPrimaryMomentSlice 24 24 28393141926 26717992278 midPrimaryMomentPrefix0 midPrimaryMoment1
private theorem midPrimaryMoment2 : (∑ k∈Finset.range 24,midPrimaryMomentSlice (48+k))=25096237830 := by
  decide +kernel
private theorem midPrimaryMomentPrefix2 : (∑ k∈Finset.range 72,midPrimaryMomentSlice k)=80207372034 :=
  join midPrimaryMomentSlice 48 24 55111134204 25096237830 midPrimaryMomentPrefix1 midPrimaryMoment2
private theorem midPrimaryMoment3 : (∑ k∈Finset.range 24,midPrimaryMomentSlice (72+k))=23527546806 := by
  decide +kernel
private theorem midPrimaryMomentPrefix3 : (∑ k∈Finset.range 96,midPrimaryMomentSlice k)=103734918840 :=
  join midPrimaryMomentSlice 72 24 80207372034 23527546806 midPrimaryMomentPrefix2 midPrimaryMoment3
private theorem midPrimaryMoment4 : (∑ k∈Finset.range 24,midPrimaryMomentSlice (96+k))=22011587430 := by
  decide +kernel
private theorem midPrimaryMomentPrefix4 : (∑ k∈Finset.range 120,midPrimaryMomentSlice k)=125746506270 :=
  join midPrimaryMomentSlice 96 24 103734918840 22011587430 midPrimaryMomentPrefix3 midPrimaryMoment4
private theorem midPrimaryMoment5 : (∑ k∈Finset.range 24,midPrimaryMomentSlice (120+k))=20548027926 := by
  decide +kernel
private theorem midPrimaryMomentPrefix5 : (∑ k∈Finset.range 144,midPrimaryMomentSlice k)=146294534196 :=
  join midPrimaryMomentSlice 120 24 125746506270 20548027926 midPrimaryMomentPrefix4 midPrimaryMoment5
private theorem midPrimaryMoment6 : (∑ k∈Finset.range 24,midPrimaryMomentSlice (144+k))=19136536518 := by
  decide +kernel
private theorem midPrimaryMomentPrefix6 : (∑ k∈Finset.range 168,midPrimaryMomentSlice k)=165431070714 :=
  join midPrimaryMomentSlice 144 24 146294534196 19136536518 midPrimaryMomentPrefix5 midPrimaryMoment6
private theorem midPrimaryMoment7 : (∑ k∈Finset.range 24,midPrimaryMomentSlice (168+k))=17776781430 := by
  decide +kernel
private theorem midPrimaryMomentPrefix7 : (∑ k∈Finset.range 192,midPrimaryMomentSlice k)=183207852144 :=
  join midPrimaryMomentSlice 168 24 165431070714 17776781430 midPrimaryMomentPrefix6 midPrimaryMoment7
private theorem midPrimaryMoment8 : (∑ k∈Finset.range 24,midPrimaryMomentSlice (192+k))=16468430886 := by
  decide +kernel
private theorem midPrimaryMomentPrefix8 : (∑ k∈Finset.range 216,midPrimaryMomentSlice k)=199676283030 :=
  join midPrimaryMomentSlice 192 24 183207852144 16468430886 midPrimaryMomentPrefix7 midPrimaryMoment8
private theorem midPrimaryMoment9 : (∑ k∈Finset.range 24,midPrimaryMomentSlice (216+k))=15211153110 := by
  decide +kernel
private theorem midPrimaryMomentPrefix9 : (∑ k∈Finset.range 240,midPrimaryMomentSlice k)=214887436140 :=
  join midPrimaryMomentSlice 216 24 199676283030 15211153110 midPrimaryMomentPrefix8 midPrimaryMoment9
private theorem midPrimaryMoment10 : (∑ k∈Finset.range 24,midPrimaryMomentSlice (240+k))=14004616326 := by
  decide +kernel
private theorem midPrimaryMomentPrefix10 : (∑ k∈Finset.range 264,midPrimaryMomentSlice k)=228892052466 :=
  join midPrimaryMomentSlice 240 24 214887436140 14004616326 midPrimaryMomentPrefix9 midPrimaryMoment10
private theorem midPrimaryMoment11 : (∑ k∈Finset.range 24,midPrimaryMomentSlice (264+k))=12848488758 := by
  decide +kernel
private theorem midPrimaryMomentPrefix11 : (∑ k∈Finset.range 288,midPrimaryMomentSlice k)=241740541224 :=
  join midPrimaryMomentSlice 264 24 228892052466 12848488758 midPrimaryMomentPrefix10 midPrimaryMoment11
private theorem midPrimaryMoment12 : (∑ k∈Finset.range 24,midPrimaryMomentSlice (288+k))=11742438630 := by
  decide +kernel
private theorem midPrimaryMomentPrefix12 : (∑ k∈Finset.range 312,midPrimaryMomentSlice k)=253482979854 :=
  join midPrimaryMomentSlice 288 24 241740541224 11742438630 midPrimaryMomentPrefix11 midPrimaryMoment12
private theorem midPrimaryMoment13 : (∑ k∈Finset.range 24,midPrimaryMomentSlice (312+k))=10686134166 := by
  decide +kernel
private theorem midPrimaryMomentPrefix13 : (∑ k∈Finset.range 336,midPrimaryMomentSlice k)=264169114020 :=
  join midPrimaryMomentSlice 312 24 253482979854 10686134166 midPrimaryMomentPrefix12 midPrimaryMoment13
private theorem midPrimaryMoment14 : (∑ k∈Finset.range 24,midPrimaryMomentSlice (336+k))=9679243590 := by
  decide +kernel
private theorem midPrimaryMomentPrefix14 : (∑ k∈Finset.range 360,midPrimaryMomentSlice k)=273848357610 :=
  join midPrimaryMomentSlice 336 24 264169114020 9679243590 midPrimaryMomentPrefix13 midPrimaryMoment14
private theorem midPrimaryMoment15 : (∑ k∈Finset.range 24,midPrimaryMomentSlice (360+k))=8721435126 := by
  decide +kernel
private theorem midPrimaryMomentPrefix15 : (∑ k∈Finset.range 384,midPrimaryMomentSlice k)=282569792736 :=
  join midPrimaryMomentSlice 360 24 273848357610 8721435126 midPrimaryMomentPrefix14 midPrimaryMoment15
private theorem midPrimaryMoment16 : (∑ k∈Finset.range 24,midPrimaryMomentSlice (384+k))=7812376998 := by
  decide +kernel
private theorem midPrimaryMomentPrefix16 : (∑ k∈Finset.range 408,midPrimaryMomentSlice k)=290382169734 :=
  join midPrimaryMomentSlice 384 24 282569792736 7812376998 midPrimaryMomentPrefix15 midPrimaryMoment16
private theorem midPrimaryMoment17 : (∑ k∈Finset.range 24,midPrimaryMomentSlice (408+k))=6951737430 := by
  decide +kernel
private theorem midPrimaryMomentPrefix17 : (∑ k∈Finset.range 432,midPrimaryMomentSlice k)=297333907164 :=
  join midPrimaryMomentSlice 408 24 290382169734 6951737430 midPrimaryMomentPrefix16 midPrimaryMoment17
private theorem midPrimaryMoment18 : (∑ k∈Finset.range 19,midPrimaryMomentSlice (432+k))=4801592436 := by
  decide +kernel
private theorem midPrimaryMomentPrefix18 : (∑ k∈Finset.range 451,midPrimaryMomentSlice k)=302135499600 :=
  join midPrimaryMomentSlice 432 19 297333907164 4801592436 midPrimaryMomentPrefix17 midPrimaryMoment18
private theorem midPrimaryMoment : localMoment 1000 450=302135499600 := midPrimaryMomentPrefix18
private theorem midPrimaryRank : rankKerD 1000 450=364662925 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def midAuxiliaryMomentSlice (q : ℕ) : ℕ :=
  let n := 998-q
  basic q n+(if q+1≤449 then basic (q+1) n else 0)+
    (if q+2≤449 then high q n (449-q+1-2) else 0)
private theorem midAuxiliaryMoment0 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice (0+k))=28218076502 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix0 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice k)=28218076502 :=
  by simpa only [Nat.zero_add] using midAuxiliaryMoment0
private theorem midAuxiliaryMoment1 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice (24+k))=26549865350 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix1 : (∑ k∈Finset.range 48,midAuxiliaryMomentSlice k)=54767941852 :=
  join midAuxiliaryMomentSlice 24 24 28218076502 26549865350 midAuxiliaryMomentPrefix0 midAuxiliaryMoment1
private theorem midAuxiliaryMoment2 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice (48+k))=24934938806 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix2 : (∑ k∈Finset.range 72,midAuxiliaryMomentSlice k)=79702880658 :=
  join midAuxiliaryMomentSlice 48 24 54767941852 24934938806 midAuxiliaryMomentPrefix1 midAuxiliaryMoment2
private theorem midAuxiliaryMoment3 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice (72+k))=23372965094 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix3 : (∑ k∈Finset.range 96,midAuxiliaryMomentSlice k)=103075845752 :=
  join midAuxiliaryMomentSlice 72 24 79702880658 23372965094 midAuxiliaryMomentPrefix2 midAuxiliaryMoment3
private theorem midAuxiliaryMoment4 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice (96+k))=21863612438 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix4 : (∑ k∈Finset.range 120,midAuxiliaryMomentSlice k)=124939458190 :=
  join midAuxiliaryMomentSlice 96 24 103075845752 21863612438 midAuxiliaryMomentPrefix3 midAuxiliaryMoment4
private theorem midAuxiliaryMoment5 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice (120+k))=20406549062 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix5 : (∑ k∈Finset.range 144,midAuxiliaryMomentSlice k)=145346007252 :=
  join midAuxiliaryMomentSlice 120 24 124939458190 20406549062 midAuxiliaryMomentPrefix4 midAuxiliaryMoment5
private theorem midAuxiliaryMoment6 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice (144+k))=19001443190 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix6 : (∑ k∈Finset.range 168,midAuxiliaryMomentSlice k)=164347450442 :=
  join midAuxiliaryMomentSlice 144 24 145346007252 19001443190 midAuxiliaryMomentPrefix5 midAuxiliaryMoment6
private theorem midAuxiliaryMoment7 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice (168+k))=17647963046 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix7 : (∑ k∈Finset.range 192,midAuxiliaryMomentSlice k)=181995413488 :=
  join midAuxiliaryMomentSlice 168 24 164347450442 17647963046 midAuxiliaryMomentPrefix6 midAuxiliaryMoment7
private theorem midAuxiliaryMoment8 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice (192+k))=16345776854 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix8 : (∑ k∈Finset.range 216,midAuxiliaryMomentSlice k)=198341190342 :=
  join midAuxiliaryMomentSlice 192 24 181995413488 16345776854 midAuxiliaryMomentPrefix7 midAuxiliaryMoment8
private theorem midAuxiliaryMoment9 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice (216+k))=15094552838 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix9 : (∑ k∈Finset.range 240,midAuxiliaryMomentSlice k)=213435743180 :=
  join midAuxiliaryMomentSlice 216 24 198341190342 15094552838 midAuxiliaryMomentPrefix8 midAuxiliaryMoment9
private theorem midAuxiliaryMoment10 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice (240+k))=13893959222 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix10 : (∑ k∈Finset.range 264,midAuxiliaryMomentSlice k)=227329702402 :=
  join midAuxiliaryMomentSlice 240 24 213435743180 13893959222 midAuxiliaryMomentPrefix9 midAuxiliaryMoment10
private theorem midAuxiliaryMoment11 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice (264+k))=12743664230 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix11 : (∑ k∈Finset.range 288,midAuxiliaryMomentSlice k)=240073366632 :=
  join midAuxiliaryMomentSlice 264 24 227329702402 12743664230 midAuxiliaryMomentPrefix10 midAuxiliaryMoment11
private theorem midAuxiliaryMoment12 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice (288+k))=11643336086 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix12 : (∑ k∈Finset.range 312,midAuxiliaryMomentSlice k)=251716702718 :=
  join midAuxiliaryMomentSlice 288 24 240073366632 11643336086 midAuxiliaryMomentPrefix11 midAuxiliaryMoment12
private theorem midAuxiliaryMoment13 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice (312+k))=10592643014 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix13 : (∑ k∈Finset.range 336,midAuxiliaryMomentSlice k)=262309345732 :=
  join midAuxiliaryMomentSlice 312 24 251716702718 10592643014 midAuxiliaryMomentPrefix12 midAuxiliaryMoment13
private theorem midAuxiliaryMoment14 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice (336+k))=9591253238 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix14 : (∑ k∈Finset.range 360,midAuxiliaryMomentSlice k)=271900598970 :=
  join midAuxiliaryMomentSlice 336 24 262309345732 9591253238 midAuxiliaryMomentPrefix13 midAuxiliaryMoment14
private theorem midAuxiliaryMoment15 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice (360+k))=8638834982 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix15 : (∑ k∈Finset.range 384,midAuxiliaryMomentSlice k)=280539433952 :=
  join midAuxiliaryMomentSlice 360 24 271900598970 8638834982 midAuxiliaryMomentPrefix14 midAuxiliaryMoment15
private theorem midAuxiliaryMoment16 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice (384+k))=7735056470 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix16 : (∑ k∈Finset.range 408,midAuxiliaryMomentSlice k)=288274490422 :=
  join midAuxiliaryMomentSlice 384 24 280539433952 7735056470 midAuxiliaryMomentPrefix15 midAuxiliaryMoment16
private theorem midAuxiliaryMoment17 : (∑ k∈Finset.range 24,midAuxiliaryMomentSlice (408+k))=6879585926 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix17 : (∑ k∈Finset.range 432,midAuxiliaryMomentSlice k)=295154076348 :=
  join midAuxiliaryMomentSlice 408 24 288274490422 6879585926 midAuxiliaryMomentPrefix16 midAuxiliaryMoment17
private theorem midAuxiliaryMoment18 : (∑ k∈Finset.range 18,midAuxiliaryMomentSlice (432+k))=4504613004 := by
  decide +kernel
private theorem midAuxiliaryMomentPrefix18 : (∑ k∈Finset.range 450,midAuxiliaryMomentSlice k)=299658689352 :=
  join midAuxiliaryMomentSlice 432 18 295154076348 4504613004 midAuxiliaryMomentPrefix17 midAuxiliaryMoment18
private theorem midAuxiliaryMoment : localMoment 998 449=299658689352 := midAuxiliaryMomentPrefix18
private theorem midAuxiliaryRank : rankKerD 998 449=362415849 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel


theorem mid_endpoint (q H h : ℕ) (hq : q=1 ∨ q=2)
    (ht : H≤106*q) (hh : 5*q+h≤H) :
    EndpointFee 2097152 1048575 3124546779 5507500 450 q (5100000*q) H 1000 130 2550 101047 h :=
  receipts 2097152 1048575 3124546779 5507500 450 q (5100000*q) H 1000 130 2550 101047 h
    3119039279 449 998 2546 (by decide) (by decide) (by decide) (by decide)
    (sv:=891017764716722) (cv:=885996220587695) (sg:=998410691584810928) (cg:=991012962334209405) (sp:=1468856649918728) (cp:=1453600919876105) (rp:=364662925) (ra:=362415849) (pm:=302135499600) (am:=299658689352)
    midSourceSize midSourceGrade midSourcePower midCofactorSize
    midCofactorGrade midCofactorPower midPrimaryMoment midPrimaryRank
    midAuxiliaryMoment midAuxiliaryRank (mid_literal q H h hq ht hh)
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle

end Merged_ZeroMiddleNumbers6407
