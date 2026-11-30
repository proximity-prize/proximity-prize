import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked.J20000

open B6407GradedShear
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6000

private theorem moments_add (w s J a b : ℕ) :
    affineMoments w s J (a+b)=affineMoments w s J a+
      ∑ d∈Finset.range b,affineMomentAt w s J (a+d) := by
  unfold affineMoments
  rw [Finset.sum_range_add]

private theorem chunk_4953_0 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (0+d)) = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by decide +kernel

private theorem prefix_4953_256 : affineMoments 1048575 4953 20000 256 = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by
  simpa only [affineMoments,zero_add] using chunk_4953_0

private theorem chunk_4953_256 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (256+d)) = ![98432,39146752,0,41048285905024,16867898760961984,0,0,0] := by decide +kernel

private theorem prefix_4953_512 : affineMoments 1048575 4953 20000 512 = ![131328,44739072,0,46912250052864,17990847895273344,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 256 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (256+d) :=
      moments_add _ _ _ 256 256
    _ = _ := by rw [prefix_4953_256,chunk_4953_256]; decide +kernel

private theorem chunk_4953_512 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (512+d)) = ![163968,106255616,0,111416929419392,73127594891009984,0,0,0] := by decide +kernel

private theorem prefix_4953_768 : affineMoments 1048575 4953 20000 768 = ![295296,150994688,0,158329179472256,91118442786283328,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 512 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (512+d) :=
      moments_add _ _ _ 512 256
    _ = _ := by rw [prefix_4953_512,chunk_4953_512]; decide +kernel

private theorem chunk_4953_768 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (768+d)) = ![229504,206918912,0,216969894690944,196923596633972672,0,0,0] := by decide +kernel

private theorem prefix_4953_1024 : affineMoments 1048575 4953 20000 1024 = ![524800,357913600,0,375299074163200,288042039420256000,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 768 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (768+d) :=
      moments_add _ _ _ 768 256
    _ = _ := by rw [prefix_4953_768,chunk_4953_768]; decide +kernel

private theorem chunk_4953_1024 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (1024+d)) = ![295040,341136640,0,357707181719680,415277463099367360,0,0,0] := by decide +kernel

private theorem prefix_4953_1280 : affineMoments 1048575 4953 20000 1280 = ![819840,699050240,0,733006255882880,703319502519623360,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 1024 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (1024+d) :=
      moments_add _ _ _ 1024 256
    _ = _ := by rw [prefix_4953_1024,chunk_4953_1024]; decide +kernel

private theorem chunk_4953_1280 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (1280+d)) = ![360576,508908800,0,533628790505600,755210753396711360,0,0,0] := by decide +kernel

private theorem prefix_4953_1536 : affineMoments 1048575 4953 20000 1536 = ![1180416,1207959040,0,1266635046388480,1458530255916334720,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 1280 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (1280+d) :=
      moments_add _ _ _ 1280 256
    _ = _ := by rw [prefix_4953_1280,chunk_4953_1280]; decide +kernel

private theorem chunk_4953_1536 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (1536+d)) = ![426112,710235392,0,744734721048704,1243745026635521984,0,0,0] := by decide +kernel

private theorem prefix_4953_1792 : affineMoments 1048575 4953 20000 1792 = ![1606528,1918194432,0,2011369767437184,2702275282551856704,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 1536 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (1536+d) :=
      moments_add _ _ _ 1536 256
    _ = _ := by rw [prefix_4953_1536,chunk_4953_1536]; decide +kernel

private theorem chunk_4953_1792 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (1792+d)) = ![491648,945116416,0,991024973348992,1907901841925316544,0,0,0] := by decide +kernel

private theorem prefix_4953_2048 : affineMoments 1048575 4953 20000 2048 = ![2098176,2863310848,0,3002394740786176,4610177124477173248,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 1792 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (1792+d) :=
      moments_add _ _ _ 1792 256
    _ = _ := by rw [prefix_4953_1792,chunk_4953_1792]; decide +kernel

private theorem chunk_4953_2048 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (2048+d)) = ![557184,1213551872,0,1272499547406464,2774702758375612352,0,0,0] := by decide +kernel

private theorem prefix_4953_2304 : affineMoments 1048575 4953 20000 2304 = ![2655360,4076862720,0,4274894288192640,7384879882852785600,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 2048 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (2048+d) :=
      moments_add _ _ _ 2048 256
    _ = _ := by rw [prefix_4953_2048,chunk_4953_2048]; decide +kernel

private theorem chunk_4953_2304 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (2304+d)) = ![622720,1515541760,0,1589158443221120,3871169335095926720,0,0,0] := by decide +kernel

private theorem prefix_4953_2560 : affineMoments 1048575 4953 20000 2560 = ![3278080,5592404480,0,5864052731413760,11256049217948712320,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 2304 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (2304+d) :=
      moments_add _ _ _ 2304 256
    _ = _ := by rw [prefix_4953_2304,chunk_4953_2304]; decide +kernel

private theorem chunk_4953_2560 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (2560+d)) = ![688256,1851086080,0,1941001660792960,5224323131195776960,0,0,0] := by decide +kernel

private theorem prefix_4953_2816 : affineMoments 1048575 4953 20000 2816 = ![3966336,7443490560,0,7805054392206720,16480372349144489280,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 2560 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (2560+d) :=
      moments_add _ _ _ 2560 256
    _ = _ := by rw [prefix_4953_2560,chunk_4953_2560]; decide +kernel

private theorem chunk_4953_2816 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (2816+d)) = ![753792,2220184832,0,2328029200121984,6861185705784680384,0,0,0] := by decide +kernel

private theorem prefix_4953_3072 : affineMoments 1048575 4953 20000 3072 = ![4720128,9663675392,0,10133083592328704,23341558054929169664,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 2816 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (2816+d) :=
      moments_add _ _ _ 2816 256
    _ = _ := by rw [prefix_4953_2816,chunk_4953_2816]; decide +kernel

private theorem chunk_4953_3072 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (3072+d)) = ![819328,2622838016,0,2750241061208192,8808778617972154304,0,0,0] := by decide +kernel

private theorem prefix_4953_3328 : affineMoments 1048575 4953 20000 3328 = ![5539456,12286513408,0,12883324653536896,32150336672901323968,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 3072 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (3072+d) :=
      moments_add _ _ _ 3072 256
    _ = _ := by rw [prefix_4953_3072,chunk_4953_3072]; decide +kernel

private theorem chunk_4953_3328 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (3328+d)) = ![884864,3059045632,0,3207637244051584,11094123426867716032,0,0,0] := by decide +kernel

private theorem prefix_4953_3584 : affineMoments 1048575 4953 20000 3584 = ![6424320,15345559040,0,16090961897588480,43244460099769040000,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 3328 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (3328+d) :=
      moments_add _ _ _ 3328 256
    _ = _ := by rw [prefix_4953_3328,chunk_4953_3328]; decide +kernel

private theorem chunk_4953_3584 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (3584+d)) = ![950400,3528807680,0,3700217748652160,13744241691580882880,0,0,0] := by decide +kernel

private theorem prefix_4953_3840 : affineMoments 1048575 4953 20000 3840 = ![7374720,18874366720,0,19791179646240640,56988701791349922880,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 3584 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (3584+d) :=
      moments_add _ _ _ 3584 256
    _ = _ := by rw [prefix_4953_3584,chunk_4953_3584]; decide +kernel

private theorem chunk_4953_3840 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (3840+d)) = ![1015936,4032124160,0,4227982575009920,16786154971221172160,0,0,0] := by decide +kernel

private theorem prefix_4953_4096 : affineMoments 1048575 4953 20000 4096 = ![8390656,22906490880,0,24019162221250560,73774856762571095040,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 3840 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (3840+d) :=
      moments_add _ _ _ 3840 256
    _ = _ := by rw [prefix_4953_3840,chunk_4953_3840]; decide +kernel

private theorem chunk_4953_4096 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (4096+d)) = ![1081472,4568995072,0,4790931723124864,20246884824898101184,0,0,0] := by decide +kernel

private theorem prefix_4953_4352 : affineMoments 1048575 4953 20000 4352 = ![9472128,27475485952,0,28810093944375424,94021741587469196224,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 4096 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (4096+d) :=
      moments_add _ _ _ 4096 256
    _ = _ := by rw [prefix_4953_4096,chunk_4953_4096]; decide +kernel

private theorem chunk_4953_4352 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (4352+d)) = ![1147008,5139420416,0,5389065192996992,24153452811721187264,0,0,0] := by decide +kernel

private theorem prefix_4953_4608 : affineMoments 1048575 4953 20000 4608 = ![10619136,32614906368,0,34199159137372416,118175194399190383488,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 4352 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (4352+d) :=
      moments_add _ _ _ 4352 256
    _ = _ := by rw [prefix_4953_4352,chunk_4953_4352]; decide +kernel

private theorem chunk_4953_4608 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (4608+d)) = ![1212544,5743400192,0,6022382984626304,28532880490799947712,0,0,0] := by decide +kernel

private theorem prefix_4953_4864 : affineMoments 1048575 4953 20000 4864 = ![11831680,38358306560,0,40221542121998720,146708074889990331200,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 4608 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (4608+d) :=
      moments_add _ _ _ 4608 256
    _ = _ := by rw [prefix_4953_4608,chunk_4953_4608]; decide +kernel

private theorem chunk_4953_4864 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (4864+d)) = ![1264136,6310324308,0,6616845190634748,33037241019806209410,0,0,0] := by decide +kernel

private theorem prefix_4953_5120 : affineMoments 1048575 4953 20000 5120 = ![13095816,44668630868,0,46838387312633468,179745315909796540610,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 4864 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (4864+d) :=
      moments_add _ _ _ 4864 256
    _ = _ := by rw [prefix_4953_4864,chunk_4953_4864]; decide +kernel

private theorem chunk_4953_5120 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (5120+d)) = ![1268096,6654333824,0,6977564949378048,36622034214078693888,0,0,0] := by decide +kernel

private theorem prefix_4953_5376 : affineMoments 1048575 4953 20000 5376 = ![14363912,51322964692,0,53815952262011516,216367350123875234498,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 5120 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (5120+d) :=
      moments_add _ _ _ 5120 256
    _ = _ := by rw [prefix_4953_5120,chunk_4953_5120]; decide +kernel

private theorem chunk_4953_5376 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (5376+d)) = ![1268096,6978966400,0,7317966552757248,40281691082496754176,0,0,0] := by decide +kernel

private theorem prefix_4953_5632 : affineMoments 1048575 4953 20000 5632 = ![15632008,58301931092,0,61133918814768764,256649041206371988674,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 5376 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (5376+d) :=
      moments_add _ _ _ 5376 256
    _ = _ := by rw [prefix_4953_5376,chunk_4953_5376]; decide +kernel

private theorem chunk_4953_5632 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (5632+d)) = ![1268096,7303598976,0,7658368156136448,44115633571844964864,0,0,0] := by decide +kernel

private theorem prefix_4953_5888 : affineMoments 1048575 4953 20000 5888 = ![16900104,65605530068,0,68792286970905212,300764674778216953538,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 5632 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (5632+d) :=
      moments_add _ _ _ 5632 256
    _ = _ := by rw [prefix_4953_5632,chunk_4953_5632]; decide +kernel

private theorem chunk_4953_5888 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (5888+d)) = ![1268096,7628231552,0,7998769759515648,48123861682123325952,0,0,0] := by decide +kernel

private theorem prefix_4953_6144 : affineMoments 1048575 4953 20000 6144 = ![18168200,73233761620,0,76791056730420860,348888536460340279490,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 5888 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (5888+d) :=
      moments_add _ _ _ 5888 256
    _ = _ := by rw [prefix_4953_5888,chunk_4953_5888]; decide +kernel

private theorem chunk_4953_6144 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (6144+d)) = ![1268096,7952864128,0,8339171362894848,52306375413331837440,0,0,0] := by decide +kernel

private theorem prefix_4953_6400 : affineMoments 1048575 4953 20000 6400 = ![19436296,81186625748,0,85130228093315708,401194911873672116930,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 6144 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (6144+d) :=
      moments_add _ _ _ 6144 256
    _ = _ := by rw [prefix_4953_6144,chunk_4953_6144]; decide +kernel

private theorem chunk_4953_6400 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (6400+d)) = ![1268096,8277496704,0,8679572966274048,56663174765470499328,0,0,0] := by decide +kernel

private theorem prefix_4953_6656 : affineMoments 1048575 4953 20000 6656 = ![20704392,89464122452,0,93809801059589756,457858086639142616258,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 6400 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (6400+d) :=
      moments_add _ _ _ 6400 256
    _ = _ := by rw [prefix_4953_6400,chunk_4953_6400]; decide +kernel

private theorem chunk_4953_6656 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (6656+d)) = ![1268096,8602129280,0,9019974569653248,61194259738539311616,0,0,0] := by decide +kernel

private theorem prefix_4953_6912 : affineMoments 1048575 4953 20000 6912 = ![21972488,98066251732,0,102829775629243004,519052346377681927874,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 6656 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (6656+d) :=
      moments_add _ _ _ 6656 256
    _ = _ := by rw [prefix_4953_6656,chunk_4953_6656]; decide +kernel

private theorem chunk_4953_6912 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (6912+d)) = ![1268096,8926761856,0,9360376173032448,65899630332538274304,0,0,0] := by decide +kernel

private theorem prefix_4953_7168 : affineMoments 1048575 4953 20000 7168 = ![23240584,106993013588,0,112190151802275452,584951976710220202178,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 6912 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (6912+d) :=
      moments_add _ _ _ 6912 256
    _ = _ := by rw [prefix_4953_6912,chunk_4953_6912]; decide +kernel

private theorem chunk_4953_7168 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (7168+d)) = ![1268096,9251394432,0,9700777776411648,70779286547467387392,0,0,0] := by decide +kernel

private theorem prefix_4953_7424 : affineMoments 1048575 4953 20000 7424 = ![24508680,116244408020,0,121890929578687100,655731263257687589570,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 7168 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (7168+d) :=
      moments_add _ _ _ 7168 256
    _ = _ := by rw [prefix_4953_7168,chunk_4953_7168]; decide +kernel

private theorem chunk_4953_7424 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (7424+d)) = ![1268096,9576027008,0,10041179379790848,75833228383326650880,0,0,0] := by decide +kernel

private theorem prefix_4953_7680 : affineMoments 1048575 4953 20000 7680 = ![25776776,125820435028,0,131932108958477948,731564491641014240450,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 7424 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (7424+d) :=
      moments_add _ _ _ 7424 256
    _ = _ := by rw [prefix_4953_7424,chunk_4953_7424]; decide +kernel

private theorem chunk_4953_7680 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (7680+d)) = ![1268096,9900659584,0,10381580983170048,81061455840116064768,0,0,0] := by decide +kernel

private theorem prefix_4953_7936 : affineMoments 1048575 4953 20000 7936 = ![27044872,135721094612,0,142313689941647996,812625947481130305218,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 7680 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (7680+d) :=
      moments_add _ _ _ 7680 256
    _ = _ := by rw [prefix_4953_7680,chunk_4953_7680]; decide +kernel

private theorem chunk_4953_7936 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (7936+d)) = ![1268096,10225292160,0,10721982586549248,86463968917835629056,0,0,0] := by decide +kernel

private theorem prefix_4953_8192 : affineMoments 1048575 4953 20000 8192 = ![28312968,145946386772,0,153035672528197244,899089916398965934274,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 7936 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (7936+d) :=
      moments_add _ _ _ 7936 256
    _ = _ := by rw [prefix_4953_7936,chunk_4953_7936]; decide +kernel

private theorem chunk_4953_8192 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (8192+d)) = ![1268096,10549924736,0,11062384189928448,92040767616485343744,0,0,0] := by decide +kernel

private theorem prefix_4953_8448 : affineMoments 1048575 4953 20000 8448 = ![29581064,156496311508,0,164098056718125692,991130684015451278018,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 8192 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (8192+d) :=
      moments_add _ _ _ 8192 256
    _ = _ := by rw [prefix_4953_8192,chunk_4953_8192]; decide +kernel

private theorem chunk_4953_8448 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (8448+d)) = ![1268096,10874557312,0,11402785793307648,97791851936065208832,0,0,0] := by decide +kernel

private theorem prefix_4953_8704 : affineMoments 1048575 4953 20000 8704 = ![30849160,167370868820,0,175500842511433340,1088922535951516486850,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 8448 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (8448+d) :=
      moments_add _ _ _ 8448 256
    _ = _ := by rw [prefix_4953_8448,chunk_4953_8448]; decide +kernel

private theorem chunk_4953_8704 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (8704+d)) = ![1268096,11199189888,0,11743187396686848,103717221876575224320,0,0,0] := by decide +kernel

private theorem prefix_4953_8960 : affineMoments 1048575 4953 20000 8960 = ![32117256,178570058708,0,187244029908120188,1192639757828091711170,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 8704 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (8704+d) :=
      moments_add _ _ _ 8704 256
    _ = _ := by rw [prefix_4953_8704,chunk_4953_8704]; decide +kernel

private theorem chunk_4953_8960 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (8960+d)) = ![1268096,11523822464,0,12083589000066048,109816877438015390208,0,0,0] := by decide +kernel

private theorem prefix_4953_9216 : affineMoments 1048575 4953 20000 9216 = ![33385352,190093881172,0,199327618908186236,1302456635266107101378,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 8960 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (8960+d) :=
      moments_add _ _ _ 8960 256
    _ = _ := by rw [prefix_4953_8960,chunk_4953_8960]; decide +kernel

private theorem chunk_4953_9216 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (9216+d)) = ![1268096,11848455040,0,12423990603445248,116090818620385706496,0,0,0] := by decide +kernel

private theorem prefix_4953_9472 : affineMoments 1048575 4953 20000 9472 = ![34653448,201942336212,0,211751609511631484,1418547453886492807874,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 9216 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (9216+d) :=
      moments_add _ _ _ 9216 256
    _ = _ := by rw [prefix_4953_9216,chunk_4953_9216]; decide +kernel

private theorem chunk_4953_9472 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (9472+d)) = ![1268096,12173087616,0,12764392206824448,122539045423686173184,0,0,0] := by decide +kernel

private theorem prefix_4953_9728 : affineMoments 1048575 4953 20000 9728 = ![35921544,214115423828,0,224516001718455932,1541086499310178981058,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 9472 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (9472+d) :=
      moments_add _ _ _ 9472 256
    _ = _ := by rw [prefix_4953_9472,chunk_4953_9472]; decide +kernel

private theorem chunk_4953_9728 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (9728+d)) = ![1268096,12497720192,0,13104793810203648,129161557847916790272,0,0,0] := by decide +kernel

private theorem prefix_4953_9984 : affineMoments 1048575 4953 20000 9984 = ![37189640,226613144020,0,237620795528659580,1670248057158095771330,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 9728 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (9728+d) :=
      moments_add _ _ _ 9728 256
    _ = _ := by rw [prefix_4953_9728,chunk_4953_9728]; decide +kernel

private theorem chunk_4953_9984 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (9984+d)) = ![1268096,12822352768,0,13445195413582848,135958355893077557760,0,0,0] := by decide +kernel

private theorem prefix_4953_10240 : affineMoments 1048575 4953 20000 10240 = ![38457736,239435496788,0,251065990942242428,1806206413051173329090,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 9984 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (9984+d) :=
      moments_add _ _ _ 9984 256
    _ = _ := by rw [prefix_4953_9984,chunk_4953_9984]; decide +kernel

private theorem chunk_4953_10240 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (10240+d)) = ![1268096,13146985344,0,13785597016962048,142929439559168475648,0,0,0] := by decide +kernel

private theorem prefix_4953_10496 : affineMoments 1048575 4953 20000 10496 = ![39725832,252582482132,0,264851587959204476,1949135852610341804738,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 10240 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (10240+d) :=
      moments_add _ _ _ 10240 256
    _ = _ := by rw [prefix_4953_10240,chunk_4953_10240]; decide +kernel

private theorem chunk_4953_10496 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (10496+d)) = ![1268096,13471617920,0,14125998620341248,150074808846189543936,0,0,0] := by decide +kernel

private theorem prefix_4953_10752 : affineMoments 1048575 4953 20000 10752 = ![40993928,266054100052,0,278977586579545724,2099210661456531348674,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 10496 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (10496+d) :=
      moments_add _ _ _ 10496 256
    _ = _ := by rw [prefix_4953_10496,chunk_4953_10496]; decide +kernel

private theorem chunk_4953_10752 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (10752+d)) = ![1268096,13796250496,0,14466400223720448,157394463754140762624,0,0,0] := by decide +kernel

private theorem prefix_4953_11008 : affineMoments 1048575 4953 20000 11008 = ![42262024,279850350548,0,293443986803266172,2256605125210672111298,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 10752 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (10752+d) :=
      moments_add _ _ _ 10752 256
    _ = _ := by rw [prefix_4953_10752,chunk_4953_10752]; decide +kernel

private theorem chunk_4953_11008 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (11008+d)) = ![1268096,14120883072,0,14806801827099648,164888404283022131712,0,0,0] := by decide +kernel

private theorem prefix_4953_11264 : affineMoments 1048575 4953 20000 11264 = ![43530120,293971233620,0,308250788630365820,2421493529493694243010,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 11008 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (11008+d) :=
      moments_add _ _ _ 11008 256
    _ = _ := by rw [prefix_4953_11008,chunk_4953_11008]; decide +kernel

private theorem chunk_4953_11264 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (11264+d)) = ![1268096,14445515648,0,15147203430478848,172556630432833651200,0,0,0] := by decide +kernel

private theorem prefix_4953_11520 : affineMoments 1048575 4953 20000 11520 = ![44798216,308416749268,0,323397992060844668,2594050159926527894210,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 11264 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (11264+d) :=
      moments_add _ _ _ 11264 256
    _ = _ := by rw [prefix_4953_11264,chunk_4953_11264]; decide +kernel

private theorem chunk_4953_11520 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (11520+d)) = ![1268096,14770148224,0,15487605033858048,180399142203575321088,0,0,0] := by decide +kernel

private theorem prefix_4953_11776 : affineMoments 1048575 4953 20000 11776 = ![46066312,323186897492,0,338885597094702716,2774449302130103215298,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 11520 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (11520+d) :=
      moments_add _ _ _ 11520 256
    _ = _ := by rw [prefix_4953_11520,chunk_4953_11520]; decide +kernel

private theorem chunk_4953_11776 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (11776+d)) = ![1268096,15094780800,0,15828006637237248,188415939595247141376,0,0,0] := by decide +kernel

private theorem prefix_4953_12032 : affineMoments 1048575 4953 20000 12032 = ![47334408,338281678292,0,354713603731939964,2962865241725350356674,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 11776 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (11776+d) :=
      moments_add _ _ _ 11776 256
    _ = _ := by rw [prefix_4953_11776,chunk_4953_11776]; decide +kernel

private theorem chunk_4953_12032 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (12032+d)) = ![1268096,15419413376,0,16168408240616448,196607022607849112064,0,0,0] := by decide +kernel

private theorem prefix_4953_12288 : affineMoments 1048575 4953 20000 12288 = ![48602504,353701091668,0,370882011972556412,3159472264333199468738,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 12032 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (12032+d) :=
      moments_add _ _ _ 12032 256
    _ = _ := by rw [prefix_4953_12032,chunk_4953_12032]; decide +kernel

private theorem chunk_4953_12288 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (12288+d)) = ![1268096,15744045952,0,16508809843995648,204972391241381233152,0,0,0] := by decide +kernel

private theorem prefix_4953_12544 : affineMoments 1048575 4953 20000 12544 = ![49870600,369445137620,0,387390821816552060,3364444655574580701890,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 12288 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (12288+d) :=
      moments_add _ _ _ 12288 256
    _ = _ := by rw [prefix_4953_12288,chunk_4953_12288]; decide +kernel

private theorem chunk_4953_12544 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (12544+d)) = ![1268096,16068678528,0,16849211447374848,213512045495843504640,0,0,0] := by decide +kernel

private theorem prefix_4953_12800 : affineMoments 1048575 4953 20000 12800 = ![51138696,385513816148,0,404240033263926908,3577956701070424206530,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 12544 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (12544+d) :=
      moments_add _ _ _ 12544 256
    _ = _ := by rw [prefix_4953_12544,chunk_4953_12544]; decide +kernel

private theorem chunk_4953_12800 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (12800+d)) = ![1268096,16393311104,0,17189613050754048,222225985371235926528,0,0,0] := by decide +kernel

private theorem prefix_4953_13056 : affineMoments 1048575 4953 20000 13056 = ![52406792,401907127252,0,421429646314680956,3800182686441660133058,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 12800 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (12800+d) :=
      moments_add _ _ _ 12800 256
    _ = _ := by rw [prefix_4953_12800,chunk_4953_12800]; decide +kernel

private theorem chunk_4953_13056 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (13056+d)) = ![1268096,16717943680,0,17530014654133248,231114210867558498816,0,0,0] := by decide +kernel

private theorem prefix_4953_13312 : affineMoments 1048575 4953 20000 13312 = ![53674888,418625070932,0,438959660968814204,4031296897309218631874,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 13056 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (13056+d) :=
      moments_add _ _ _ 13056 256
    _ = _ := by rw [prefix_4953_13056,chunk_4953_13056]; decide +kernel

private theorem chunk_4953_13312 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (13312+d)) = ![1268096,17042576256,0,17870416257512448,240176721984811221504,0,0,0] := by decide +kernel

private theorem prefix_4953_13568 : affineMoments 1048575 4953 20000 13568 = ![54942984,435667647188,0,456830077226326652,4271473619294029853378,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 13312 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (13312+d) :=
      moments_add _ _ _ 13312 256
    _ = _ := by rw [prefix_4953_13312,chunk_4953_13312]; decide +kernel

private theorem chunk_4953_13568 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (13568+d)) = ![1268096,17367208832,0,18210817860891648,249413518722994094592,0,0,0] := by decide +kernel

private theorem prefix_4953_13824 : affineMoments 1048575 4953 20000 13824 = ![56211080,453034856020,0,475040895087218300,4520887138017023947970,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 13568 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (13568+d) :=
      moments_add _ _ _ 13568 256
    _ = _ := by rw [prefix_4953_13568,chunk_4953_13568]; decide +kernel

private theorem chunk_4953_13824 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (13824+d)) = ![1268096,17691841408,0,18551219464270848,258824601082107118080,0,0,0] := by decide +kernel

private theorem prefix_4953_14080 : affineMoments 1048575 4953 20000 14080 = ![57479176,470726697428,0,493592114551489148,4779711739099131066050,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 13824 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (13824+d) :=
      moments_add _ _ _ 13824 256
    _ = _ := by rw [prefix_4953_13824,chunk_4953_13824]; decide +kernel

private theorem chunk_4953_14080 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (14080+d)) = ![1268096,18016473984,0,18891621067650048,268409969062150291968,0,0,0] := by decide +kernel

private theorem prefix_4953_14336 : affineMoments 1048575 4953 20000 14336 = ![58747272,488743171412,0,512483735619139196,5048121708161281358018,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 14080 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (14080+d) :=
      moments_add _ _ _ 14080 256
    _ = _ := by rw [prefix_4953_14080,chunk_4953_14080]; decide +kernel

private theorem chunk_4953_14336 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (14336+d)) = ![1268096,18341106560,0,19232022671029248,278169622663123616256,0,0,0] := by decide +kernel

private theorem prefix_4953_14592 : affineMoments 1048575 4953 20000 14592 = ![60015368,507084277972,0,531715758290168444,5326291330824404974274,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 14336 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (14336+d) :=
      moments_add _ _ _ 14336 256
    _ = _ := by rw [prefix_4953_14336,chunk_4953_14336]; decide +kernel

private theorem chunk_4953_14592 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (14592+d)) = ![1268096,18665739136,0,19572424274408448,288103561885027090944,0,0,0] := by decide +kernel

private theorem prefix_4953_14848 : affineMoments 1048575 4953 20000 14848 = ![61283464,525750017108,0,551288182564576892,5614394892709432065218,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 14592 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (14592+d) :=
      moments_add _ _ _ 14592 256
    _ = _ := by rw [prefix_4953_14592,chunk_4953_14592]; decide +kernel

private theorem chunk_4953_14848 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (14848+d)) = ![1268096,18990371712,0,19912825877787648,298211786727860716032,0,0,0] := by decide +kernel

private theorem prefix_4953_15104 : affineMoments 1048575 4953 20000 15104 = ![62551560,544740388820,0,571201008442364540,5912606679437292781250,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 14848 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (14848+d) :=
      moments_add _ _ _ 14848 256
    _ = _ := by rw [prefix_4953_14848,chunk_4953_14848]; decide +kernel

private theorem chunk_4953_15104 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (15104+d)) = ![1268096,19315004288,0,20253227481166848,308494297191624491520,0,0,0] := by decide +kernel

private theorem prefix_4953_15360 : affineMoments 1048575 4953 20000 15360 = ![63819656,564055393108,0,591454235923531388,6221100976628917272770,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 15104 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (15104+d) :=
      moments_add _ _ _ 15104 256
    _ = _ := by rw [prefix_4953_15104,chunk_4953_15104]; decide +kernel

private theorem chunk_4953_15360 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (15360+d)) = ![1268096,19639636864,0,20593629084546048,318951093276318417408,0,0,0] := by decide +kernel

private theorem prefix_4953_15616 : affineMoments 1048575 4953 20000 15616 = ![65087752,583695029972,0,612047865008077436,6540052069905235690178,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 15360 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (15360+d) :=
      moments_add _ _ _ 15360 256
    _ = _ := by rw [prefix_4953_15360,chunk_4953_15360]; decide +kernel

private theorem chunk_4953_15616 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (15616+d)) = ![1268096,19964269440,0,20934030687925248,329582174981942493696,0,0,0] := by decide +kernel

private theorem prefix_4953_15872 : affineMoments 1048575 4953 20000 15872 = ![66355848,603659299412,0,632981895696002684,6869634244887178183874,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 15616 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (15616+d) :=
      moments_add _ _ _ 15616 256
    _ = _ := by rw [prefix_4953_15616,chunk_4953_15616]; decide +kernel

private theorem chunk_4953_15872 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (15872+d)) = ![1268096,20288902016,0,21274432291304448,340387542308496720384,0,0,0] := by decide +kernel

private theorem prefix_4953_16128 : affineMoments 1048575 4953 20000 16128 = ![67623944,623948201428,0,654256327987307132,7210021787195674904258,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 15872 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (15872+d) :=
      moments_add _ _ _ 15872 256
    _ = _ := by rw [prefix_4953_15872,chunk_4953_15872]; decide +kernel

private theorem chunk_4953_16128 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (16128+d)) = ![1268096,20613534592,0,21614833894683648,351367195255981097472,0,0,0] := by decide +kernel

private theorem prefix_4953_16384 : affineMoments 1048575 4953 20000 16384 = ![68892040,644561736020,0,675871161881990780,7561388982451656001730,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 16128 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (16128+d) :=
      moments_add _ _ _ 16128 256
    _ = _ := by rw [prefix_4953_16128,chunk_4953_16128]; decide +kernel

private theorem chunk_4953_16384 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (16384+d)) = ![1268096,20938167168,0,21955235498062848,362521133824395624960,0,0,0] := by decide +kernel

private theorem prefix_4953_16640 : affineMoments 1048575 4953 20000 16640 = ![70160136,665499903188,0,697826397380053628,7923910116276051626690,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 16384 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (16384+d) :=
      moments_add _ _ _ 16384 256
    _ = _ := by rw [prefix_4953_16384,chunk_4953_16384]; decide +kernel

private theorem chunk_4953_16640 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (16640+d)) = ![1268096,21262799744,0,22295637101442048,373849358013740302848,0,0,0] := by decide +kernel

private theorem prefix_4953_16896 : affineMoments 1048575 4953 20000 16896 = ![71428232,686762702932,0,720122034481495676,8297759474289791929538,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 16640 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (16640+d) :=
      moments_add _ _ _ 16640 256
    _ = _ := by rw [prefix_4953_16640,chunk_4953_16640]; decide +kernel

private theorem chunk_4953_16896 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (16896+d)) = ![1268096,21587432320,0,22636038704821248,385351867824015131136,0,0,0] := by decide +kernel

private theorem prefix_4953_17152 : affineMoments 1048575 4953 20000 17152 = ![72696328,708350135252,0,742758073186316924,8683111342113807060674,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 16896 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (16896+d) :=
      moments_add _ _ _ 16896 256
    _ = _ := by rw [prefix_4953_16896,chunk_4953_16896]; decide +kernel

private theorem chunk_4953_17152 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (17152+d)) = ![1268096,21912064896,0,22976440308200448,397028663255220109824,0,0,0] := by decide +kernel

private theorem prefix_4953_17408 : affineMoments 1048575 4953 20000 17408 = ![73964424,730262200148,0,765734513494517372,9080140005369027170498,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 17152 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (17152+d) :=
      moments_add _ _ _ 17152 256
    _ = _ := by rw [prefix_4953_17152,chunk_4953_17152]; decide +kernel

private theorem chunk_4953_17408 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (17408+d)) = ![1268096,22236697472,0,23316841911579648,408879744307355238912,0,0,0] := by decide +kernel

private theorem prefix_4953_17664 : affineMoments 1048575 4953 20000 17664 = ![75232520,752498897620,0,789051355406097020,9489019749676382409410,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 17408 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (17408+d) :=
      moments_add _ _ _ 17408 256
    _ = _ := by rw [prefix_4953_17408,chunk_4953_17408]; decide +kernel

private theorem chunk_4953_17664 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (17664+d)) = ![1268096,22561330048,0,23657243514958848,420905110980420518400,0,0,0] := by decide +kernel

private theorem prefix_4953_17920 : affineMoments 1048575 4953 20000 17920 = ![76500616,775060227668,0,812708598921055868,9909924860656802927810,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 17664 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (17664+d) :=
      moments_add _ _ _ 17664 256
    _ = _ := by rw [prefix_4953_17664,chunk_4953_17664]; decide +kernel

private theorem chunk_4953_17920 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (17920+d)) = ![1268096,22885962624,0,23997645118338048,433104763274415948288,0,0,0] := by decide +kernel

private theorem prefix_4953_18176 : affineMoments 1048575 4953 20000 18176 = ![77768712,797946190292,0,836706244039393916,10343029623931218876098,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 17920 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (17920+d) :=
      moments_add _ _ _ 17920 256
    _ = _ := by rw [prefix_4953_17920,chunk_4953_17920]; decide +kernel

private theorem chunk_4953_18176 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (18176+d)) = ![1268096,23210595200,0,24338046721717248,445478701189341528576,0,0,0] := by decide +kernel

private theorem prefix_4953_18432 : affineMoments 1048575 4953 20000 18432 = ![79036808,821156785492,0,861044290761111164,10788508325120560404674,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 18176 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (18176+d) :=
      moments_add _ _ _ 18176 256
    _ = _ := by rw [prefix_4953_18176,chunk_4953_18176]; decide +kernel

private theorem chunk_4953_18432 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (18432+d)) = ![1268096,23535227776,0,24678448325096448,458026924725197259264,0,0,0] := by decide +kernel

private theorem prefix_4953_18688 : affineMoments 1048575 4953 20000 18688 = ![80304904,844692013268,0,885722739086207612,11246535249845757663938,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 18432 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (18432+d) :=
      moments_add _ _ _ 18432 256
    _ = _ := by rw [prefix_4953_18432,chunk_4953_18432]; decide +kernel

private theorem chunk_4953_18688 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (18688+d)) = ![1268096,23859860352,0,25018849928475648,470749433881983140352,0,0,0] := by decide +kernel

private theorem prefix_4953_18944 : affineMoments 1048575 4953 20000 18944 = ![81573000,868551873620,0,910741589014683260,11717284683727740804290,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 18688 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (18688+d) :=
      moments_add _ _ _ 18688 256
    _ = _ := by rw [prefix_4953_18688,chunk_4953_18688]; decide +kernel

private theorem chunk_4953_18944 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (18944+d)) = ![1268096,24184492928,0,25359251531854848,483646228659699171840,0,0,0] := by decide +kernel

private theorem prefix_4953_19200 : affineMoments 1048575 4953 20000 19200 = ![82841096,892736366548,0,936100840546538108,12200930912387439976130,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 18944 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (18944+d) :=
      moments_add _ _ _ 18944 256
    _ = _ := by rw [prefix_4953_18944,chunk_4953_18944]; decide +kernel

private theorem chunk_4953_19200 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (19200+d)) = ![1268096,24509125504,0,25699653135234048,496717309058345353728,0,0,0] := by decide +kernel

private theorem prefix_4953_19456 : affineMoments 1048575 4953 20000 19456 = ![84109192,917245492052,0,961800493681772156,12697648221445785329858,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 19200 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (19200+d) :=
      moments_add _ _ _ 19200 256
    _ = _ := by rw [prefix_4953_19200,chunk_4953_19200]; decide +kernel

private theorem chunk_4953_19456 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (19456+d)) = ![1268096,24833758080,0,26040054738613248,509962675077921686016,0,0,0] := by decide +kernel

private theorem prefix_4953_19712 : affineMoments 1048575 4953 20000 19712 = ![85377288,942079250132,0,987840548420385404,13207610896523707015874,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 19456 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (19456+d) :=
      moments_add _ _ _ 19456 256
    _ = _ := by rw [prefix_4953_19456,chunk_4953_19456]; decide +kernel

private theorem chunk_4953_19712 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (19712+d)) = ![1268096,25158390656,0,26380456341992448,523382326718428168704,0,0,0] := by decide +kernel

private theorem prefix_4953_19968 : affineMoments 1048575 4953 20000 19968 = ![86645384,967237640788,0,1014221004762377852,13730993223242135184578,0,0,0] := by
  calc
    _ = affineMoments 1048575 4953 20000 19712 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (19712+d) :=
      moments_add _ _ _ 19712 256
    _ = _ := by rw [prefix_4953_19712,chunk_4953_19712]; decide +kernel

private theorem chunk_4953_19968 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (19968+d)) = ![1243120,24979781808,119997248,26193171571049072,526343838548618342168,2535197400707219416,2417755245696,17810285696] := by decide +kernel

private theorem prefix_4953_20224 : affineMoments 1048575 4953 20000 20224 = ![87888504,992217422596,119997248,1040414176333426924,14257337061790753526746,2535197400707219416,2417755245696,17810285696] := by
  calc
    _ = affineMoments 1048575 4953 20000 19968 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (19968+d) :=
      moments_add _ _ _ 19968 256
    _ = _ := by rw [prefix_4953_19968,chunk_4953_19968]; decide +kernel

private theorem chunk_4953_20224 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (20224+d)) = ![1178112,23974948352,412708352,25139528344544384,511604023833404051264,8813456942516371264,8405176587264,151009547264] := by decide +kernel

private theorem prefix_4953_20480 : affineMoments 1048575 4953 20000 20480 = ![89066616,1016192370948,532705600,1065553704677971308,14768941085624157578010,11348654343223590680,10822931832960,168819832960] := by
  calc
    _ = affineMoments 1048575 4953 20000 20224 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (20224+d) :=
      moments_add _ _ _ 20224 256
    _ = _ := by rw [prefix_4953_20224,chunk_4953_20224]; decide +kernel

private theorem chunk_4953_20480 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (20480+d)) = ![1112576,22926011904,674491904,24039639839974528,495373040161453035328,14580243361962475328,13904818672640,414980592640] := by decide +kernel

private theorem prefix_4953_20736 : affineMoments 1048575 4953 20000 20736 = ![90179192,1039118382852,1207197504,1089593344517945836,15264314125785610613338,25928897705186066008,24727750505600,583800425600] := by
  calc
    _ = affineMoments 1048575 4953 20000 20480 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (20480+d) :=
      moments_add _ _ _ 20480 256
    _ = _ := by rw [prefix_4953_20480,chunk_4953_20480]; decide +kernel

private theorem chunk_4953_20736 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (20736+d)) = ![1047040,21843521024,902721024,22904567013647488,477844845478181244736,19753505205231484736,18838431044608,784010564608] := by decide +kernel

private theorem prefix_4953_20992 : affineMoments 1048575 4953 20000 20992 = ![91226232,1060961903876,2109918528,1112497911531593324,15742158971263791858074,45682402910417550744,43566181550208,1367810990208] := by
  calc
    _ = affineMoments 1048575 4953 20000 20736 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (20736+d) :=
      moments_add _ _ _ 20736 256
    _ = _ := by rw [prefix_4953_20736,chunk_4953_20736]; decide +kernel

private theorem chunk_4953_20992 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (20992+d)) = ![981504,20727475712,1097395712,21734309865563264,458992418224479162176,24306220913213882176,23180243899392,1232329659392] := by decide +kernel

private theorem prefix_4953_21248 : affineMoments 1048575 4953 20000 21248 = ![92207736,1081689379588,3207314240,1134232221397156588,16201151389488271020250,69988623823631432920,66746425449600,2600140649600] := by
  calc
    _ = affineMoments 1048575 4953 20000 20992 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (20992+d) :=
      moments_add _ _ _ 20992 256
    _ = _ := by rw [prefix_4953_20992,chunk_4953_20992]; decide +kernel

private theorem chunk_4953_21248 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (21248+d)) = ![915968,19577875968,1258515968,20528868395721856,438788736841237270336,28211368926800150336,26904487433216,1734168073216] := by decide +kernel

private theorem prefix_4953_21504 : affineMoments 1048575 4953 20000 21504 = ![93123704,1101267255556,4465830208,1154761089792878444,16639940126329508290586,98199992750431583256,93650912882816,4334308722816] := by
  calc
    _ = affineMoments 1048575 4953 20000 21248 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (21248+d) :=
      moments_add _ _ _ 21248 256
    _ = _ := by rw [prefix_4953_21248,chunk_4953_21248]; decide +kernel

private theorem chunk_4953_21504 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (21504+d)) = ![850432,18394721792,1386081792,19288242604123264,417206779769346051904,31441927686880771904,29985391842304,2263756002304] := by decide +kernel

private theorem prefix_4953_21760 : affineMoments 1048575 4953 20000 21760 = ![93974136,1119661977348,5851912000,1174049332397001708,17057146906098854342490,129641920437312355160,123636304725120,6598064725120] := by
  calc
    _ = affineMoments 1048575 4953 20000 21504 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (21504+d) :=
      moments_add _ _ _ 21504 256
    _ = _ := by rw [prefix_4953_21504,chunk_4953_21504]; decide +kernel

private theorem chunk_4953_21760 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (21760+d)) = ![784896,17178013184,1480093184,18012432490767488,394219525449695989568,33970875634346229568,32397187322880,2795323642880] := by decide +kernel

private theorem prefix_4953_22016 : affineMoments 1048575 4953 20000 22016 = ![94759032,1136839990532,7332005184,1192061764887769196,17451366431548550332058,163612796071658584728,156033492048000,9393388368000] := by
  calc
    _ = affineMoments 1048575 4953 20000 21760 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (21760+d) :=
      moments_add _ _ _ 21760 256
    _ = _ := by rw [prefix_4953_21760,chunk_4953_21760]; decide +kernel

private theorem chunk_4953_22016 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (22016+d)) = ![719360,15927750144,1540550144,16701438055654528,369799952323177566016,35771191210087006016,34114104071168,3303101191168] := by decide +kernel

private theorem prefix_4953_22272 : affineMoments 1048575 4953 20000 22272 = ![95478392,1152767740676,8872555328,1208763202943423724,17821166383871727898074,199383987281745590744,190147596119168,12696489559168] := by
  calc
    _ = affineMoments 1048575 4953 20000 22016 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (22016+d) :=
      moments_add _ _ _ 22016 256
    _ = _ := by rw [prefix_4953_22016,chunk_4953_22016]; decide +kernel

private theorem chunk_4953_22272 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (22272+d)) = ![653824,14643932672,1567452672,15355259298784384,343921038830681263936,36815852854993583936,35110372283392,3761318843392] := by decide +kernel

private theorem prefix_4953_22528 : affineMoments 1048575 4953 20000 22528 = ![96132216,1167411673348,10440008000,1224118462242208108,18165087422702409162010,236199840136739174680,225257968402560,16457808402560] := by
  calc
    _ = affineMoments 1048575 4953 20000 22272 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (22272+d) :=
      moments_add _ _ _ 22272 256
    _ = _ := by rw [prefix_4953_22272,chunk_4953_22272]; decide +kernel

private theorem chunk_4953_22528 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (22528+d)) = ![588288,13326560768,1560800768,13973896220157056,316555763413097566016,37077839009956446016,35360222155776,4144206795776] := by decide +kernel

private theorem prefix_4953_22784 : affineMoments 1048575 4953 20000 22784 = ![96720504,1180738234116,12000808768,1238092358462365164,18481643186115506728026,273277679146695620696,260618190558336,20602015198336] := by
  calc
    _ = affineMoments 1048575 4953 20000 22528 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (22528+d) :=
      moments_add _ _ _ 22528 256
    _ = _ := by rw [prefix_4953_22528,chunk_4953_22528]; decide +kernel

private theorem chunk_4953_22784 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (22784+d)) = ![522752,11975634432,1520594432,12557348819772544,287677104511316954944,36530128115866074944,34837883884544,4425995244544] := by decide +kernel

private theorem prefix_4953_23040 : affineMoments 1048575 4953 20000 23040 = ![97243256,1192713868548,13521403200,1250649707282137708,18769320290626823682970,309807807262561695640,295456074442880,25028010442880] := by
  calc
    _ = affineMoments 1048575 4953 20000 22784 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (22784+d) :=
      moments_add _ _ _ 22784 256
    _ = _ := by rw [prefix_4953_22784,chunk_4953_22784]; decide +kernel

private theorem chunk_4953_23040 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (23040+d)) = ![457216,10591153664,1446833664,11105617097630848,257258040566229913408,35145698613612953408,33517587665920,4580914385920] := by decide +kernel

private theorem prefix_4953_23296 : affineMoments 1048575 4953 20000 23296 = ![97700472,1203305022212,14968236864,1261755324379768556,19026578331193053596378,344953505876174649048,328973662108800,29608924828800] := by
  calc
    _ = affineMoments 1048575 4953 20000 23040 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (23040+d) :=
      moments_add _ _ _ 23040 256
    _ = _ := by rw [prefix_4953_23040,chunk_4953_23040]; decide +kernel

private theorem chunk_4953_23296 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (23296+d)) = ![391680,9173118464,1339518464,9618701053731968,225271550018726924096,32897528944087564096,31373563696128,4583194416128] := by decide +kernel

private theorem prefix_4953_23552 : affineMoments 1048575 4953 20000 23552 = ![98092152,1212478140676,16307755328,1271374025433500524,19251849881211780520474,377851034820262213144,360347225804928,34192119244928] := by
  calc
    _ = affineMoments 1048575 4953 20000 23296 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (23296+d) :=
      moments_add _ _ _ 23296 256
    _ = _ := by rw [prefix_4953_23296,chunk_4953_23296]; decide +kernel

private theorem chunk_4953_23552 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (23552+d)) = ![326144,7721528832,1198648832,8096600688075904,191690611309698469696,29758597548180389696,28380042171392,4407065531392] := by decide +kernel

private theorem prefix_4953_23808 : affineMoments 1048575 4953 20000 23808 = ![98418296,1220199669508,17506404160,1279470626121576428,19443540492521478990170,407609632368442602840,388727267976320,38599184776320] := by
  calc
    _ = affineMoments 1048575 4953 20000 23552 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (23552+d) :=
      moments_add _ _ _ 23552 256
    _ = _ := by rw [prefix_4953_23552,chunk_4953_23552]; decide +kernel

private theorem chunk_4953_23808 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (23808+d)) = ![260608,6236384768,1024224768,6539316000662656,156488202880035032896,25701882866781912896,24511253287936,4026757927936] := by decide +kernel

private theorem prefix_4953_24064 : affineMoments 1048575 4953 20000 24064 = ![98678904,1226436054276,18530628928,1286009942122239084,19600028695401514023066,433311515235224515736,413238521264256,42625942704256] := by
  calc
    _ = affineMoments 1048575 4953 20000 23808 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (23808+d) :=
      moments_add _ _ _ 23808 256
    _ = _ := by rw [prefix_4953_23808,chunk_4953_23808]; decide +kernel

private theorem chunk_4953_24064 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (24064+d)) = ![195072,4717686272,816246272,4946846991492224,119637303170627096384,20700363340782616384,19741427241984,3416501801984] := by decide +kernel

private theorem prefix_4953_24320 : affineMoments 1048575 4953 20000 24320 = ![98873976,1231153740548,19346875200,1290956789113731308,19719665998572141119450,454011878576007132120,432979948506240,46042444506240] := by
  calc
    _ = affineMoments 1048575 4953 20000 24064 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (24064+d) :=
      moments_add _ _ _ 24064 256
    _ = _ := by rw [prefix_4953_24064,chunk_4953_24064]; decide +kernel

private theorem chunk_4953_24320 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (24320+d)) = ![129536,3165433344,574713344,3319193660564608,81110890622365142848,14727017411072982848,14044794229760,2550527349760] := by decide +kernel

private theorem prefix_4953_24576 : affineMoments 1048575 4953 20000 24576 = ![99003512,1234319173892,19921588544,1294275982774295916,19800776889194506262298,468738895987080114968,447024742736000,48592971856000] := by
  calc
    _ = affineMoments 1048575 4953 20000 24320 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (24320+d) :=
      moments_add _ _ _ 24320 256
    _ = _ := by rw [prefix_4953_24320,chunk_4953_24320]; decide +kernel

private theorem chunk_4953_24576 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (24576+d)) = ![64000,1579625984,299625984,1656356007879808,40881943676139654976,7754823518543494976,7395584447488,1403064767488] := by decide +kernel

private theorem prefix_4953_24832 : affineMoments 1048575 4953 20000 24832 = ![99067512,1235898799876,20221214528,1295932338782175724,19841658832870645917274,476493719505623609944,454420327183488,49996036623488] := by
  calc
    _ = affineMoments 1048575 4953 20000 24576 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 20000 (24576+d) :=
      moments_add _ _ _ 24576 256
    _ = _ := by rw [prefix_4953_24576,chunk_4953_24576]; decide +kernel

private theorem chunk_4953_24832 :
    (∑ d∈Finset.range 122,affineMomentAt 1048575 4953 20000 (24832+d)) = ![7442,185098705,36258705,194089838037770,4827442314285904412,945645553530504412,901838906753,176664806753] := by decide +kernel

theorem source_moments : affineMoments 1048575 4953 20000 24954 = ![99074954,1236083898581,20257473233,1296126428620213494,19846486275184931821686,477439365059154114356,455322166090241,50172701430241] := by
  calc
    _ = affineMoments 1048575 4953 20000 24832 + ∑ d∈Finset.range 122,affineMomentAt 1048575 4953 20000 (24832+d) :=
      moments_add _ _ _ 24832 122
    _ = _ := by rw [prefix_4953_24832,chunk_4953_24832]; decide +kernel

private theorem chunk_4952_0 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (0+d)) = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by decide +kernel

private theorem prefix_4952_256 : affineMoments 1048575 4952 19996 256 = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by
  simpa only [affineMoments,zero_add] using chunk_4952_0

private theorem chunk_4952_256 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (256+d)) = ![98432,39146752,0,41048285905024,16867898760961984,0,0,0] := by decide +kernel

private theorem prefix_4952_512 : affineMoments 1048575 4952 19996 512 = ![131328,44739072,0,46912250052864,17990847895273344,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 256 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (256+d) :=
      moments_add _ _ _ 256 256
    _ = _ := by rw [prefix_4952_256,chunk_4952_256]; decide +kernel

private theorem chunk_4952_512 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (512+d)) = ![163968,106255616,0,111416929419392,73127594891009984,0,0,0] := by decide +kernel

private theorem prefix_4952_768 : affineMoments 1048575 4952 19996 768 = ![295296,150994688,0,158329179472256,91118442786283328,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 512 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (512+d) :=
      moments_add _ _ _ 512 256
    _ = _ := by rw [prefix_4952_512,chunk_4952_512]; decide +kernel

private theorem chunk_4952_768 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (768+d)) = ![229504,206918912,0,216969894690944,196923596633972672,0,0,0] := by decide +kernel

private theorem prefix_4952_1024 : affineMoments 1048575 4952 19996 1024 = ![524800,357913600,0,375299074163200,288042039420256000,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 768 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (768+d) :=
      moments_add _ _ _ 768 256
    _ = _ := by rw [prefix_4952_768,chunk_4952_768]; decide +kernel

private theorem chunk_4952_1024 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (1024+d)) = ![295040,341136640,0,357707181719680,415277463099367360,0,0,0] := by decide +kernel

private theorem prefix_4952_1280 : affineMoments 1048575 4952 19996 1280 = ![819840,699050240,0,733006255882880,703319502519623360,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 1024 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (1024+d) :=
      moments_add _ _ _ 1024 256
    _ = _ := by rw [prefix_4952_1024,chunk_4952_1024]; decide +kernel

private theorem chunk_4952_1280 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (1280+d)) = ![360576,508908800,0,533628790505600,755210753396711360,0,0,0] := by decide +kernel

private theorem prefix_4952_1536 : affineMoments 1048575 4952 19996 1536 = ![1180416,1207959040,0,1266635046388480,1458530255916334720,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 1280 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (1280+d) :=
      moments_add _ _ _ 1280 256
    _ = _ := by rw [prefix_4952_1280,chunk_4952_1280]; decide +kernel

private theorem chunk_4952_1536 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (1536+d)) = ![426112,710235392,0,744734721048704,1243745026635521984,0,0,0] := by decide +kernel

private theorem prefix_4952_1792 : affineMoments 1048575 4952 19996 1792 = ![1606528,1918194432,0,2011369767437184,2702275282551856704,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 1536 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (1536+d) :=
      moments_add _ _ _ 1536 256
    _ = _ := by rw [prefix_4952_1536,chunk_4952_1536]; decide +kernel

private theorem chunk_4952_1792 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (1792+d)) = ![491648,945116416,0,991024973348992,1907901841925316544,0,0,0] := by decide +kernel

private theorem prefix_4952_2048 : affineMoments 1048575 4952 19996 2048 = ![2098176,2863310848,0,3002394740786176,4610177124477173248,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 1792 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (1792+d) :=
      moments_add _ _ _ 1792 256
    _ = _ := by rw [prefix_4952_1792,chunk_4952_1792]; decide +kernel

private theorem chunk_4952_2048 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (2048+d)) = ![557184,1213551872,0,1272499547406464,2774702758375612352,0,0,0] := by decide +kernel

private theorem prefix_4952_2304 : affineMoments 1048575 4952 19996 2304 = ![2655360,4076862720,0,4274894288192640,7384879882852785600,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 2048 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (2048+d) :=
      moments_add _ _ _ 2048 256
    _ = _ := by rw [prefix_4952_2048,chunk_4952_2048]; decide +kernel

private theorem chunk_4952_2304 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (2304+d)) = ![622720,1515541760,0,1589158443221120,3871169335095926720,0,0,0] := by decide +kernel

private theorem prefix_4952_2560 : affineMoments 1048575 4952 19996 2560 = ![3278080,5592404480,0,5864052731413760,11256049217948712320,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 2304 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (2304+d) :=
      moments_add _ _ _ 2304 256
    _ = _ := by rw [prefix_4952_2304,chunk_4952_2304]; decide +kernel

private theorem chunk_4952_2560 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (2560+d)) = ![688256,1851086080,0,1941001660792960,5224323131195776960,0,0,0] := by decide +kernel

private theorem prefix_4952_2816 : affineMoments 1048575 4952 19996 2816 = ![3966336,7443490560,0,7805054392206720,16480372349144489280,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 2560 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (2560+d) :=
      moments_add _ _ _ 2560 256
    _ = _ := by rw [prefix_4952_2560,chunk_4952_2560]; decide +kernel

private theorem chunk_4952_2816 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (2816+d)) = ![753792,2220184832,0,2328029200121984,6861185705784680384,0,0,0] := by decide +kernel

private theorem prefix_4952_3072 : affineMoments 1048575 4952 19996 3072 = ![4720128,9663675392,0,10133083592328704,23341558054929169664,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 2816 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (2816+d) :=
      moments_add _ _ _ 2816 256
    _ = _ := by rw [prefix_4952_2816,chunk_4952_2816]; decide +kernel

private theorem chunk_4952_3072 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (3072+d)) = ![819328,2622838016,0,2750241061208192,8808778617972154304,0,0,0] := by decide +kernel

private theorem prefix_4952_3328 : affineMoments 1048575 4952 19996 3328 = ![5539456,12286513408,0,12883324653536896,32150336672901323968,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 3072 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (3072+d) :=
      moments_add _ _ _ 3072 256
    _ = _ := by rw [prefix_4952_3072,chunk_4952_3072]; decide +kernel

private theorem chunk_4952_3328 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (3328+d)) = ![884864,3059045632,0,3207637244051584,11094123426867716032,0,0,0] := by decide +kernel

private theorem prefix_4952_3584 : affineMoments 1048575 4952 19996 3584 = ![6424320,15345559040,0,16090961897588480,43244460099769040000,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 3328 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (3328+d) :=
      moments_add _ _ _ 3328 256
    _ = _ := by rw [prefix_4952_3328,chunk_4952_3328]; decide +kernel

private theorem chunk_4952_3584 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (3584+d)) = ![950400,3528807680,0,3700217748652160,13744241691580882880,0,0,0] := by decide +kernel

private theorem prefix_4952_3840 : affineMoments 1048575 4952 19996 3840 = ![7374720,18874366720,0,19791179646240640,56988701791349922880,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 3584 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (3584+d) :=
      moments_add _ _ _ 3584 256
    _ = _ := by rw [prefix_4952_3584,chunk_4952_3584]; decide +kernel

private theorem chunk_4952_3840 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (3840+d)) = ![1015936,4032124160,0,4227982575009920,16786154971221172160,0,0,0] := by decide +kernel

private theorem prefix_4952_4096 : affineMoments 1048575 4952 19996 4096 = ![8390656,22906490880,0,24019162221250560,73774856762571095040,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 3840 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (3840+d) :=
      moments_add _ _ _ 3840 256
    _ = _ := by rw [prefix_4952_3840,chunk_4952_3840]; decide +kernel

private theorem chunk_4952_4096 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (4096+d)) = ![1081472,4568995072,0,4790931723124864,20246884824898101184,0,0,0] := by decide +kernel

private theorem prefix_4952_4352 : affineMoments 1048575 4952 19996 4352 = ![9472128,27475485952,0,28810093944375424,94021741587469196224,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 4096 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (4096+d) :=
      moments_add _ _ _ 4096 256
    _ = _ := by rw [prefix_4952_4096,chunk_4952_4096]; decide +kernel

private theorem chunk_4952_4352 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (4352+d)) = ![1147008,5139420416,0,5389065192996992,24153452811721187264,0,0,0] := by decide +kernel

private theorem prefix_4952_4608 : affineMoments 1048575 4952 19996 4608 = ![10619136,32614906368,0,34199159137372416,118175194399190383488,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 4352 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (4352+d) :=
      moments_add _ _ _ 4352 256
    _ = _ := by rw [prefix_4952_4352,chunk_4952_4352]; decide +kernel

private theorem chunk_4952_4608 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (4608+d)) = ![1212544,5743400192,0,6022382984626304,28532880490799947712,0,0,0] := by decide +kernel

private theorem prefix_4952_4864 : affineMoments 1048575 4952 19996 4864 = ![11831680,38358306560,0,40221542121998720,146708074889990331200,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 4608 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (4608+d) :=
      moments_add _ _ _ 4608 256
    _ = _ := by rw [prefix_4952_4608,chunk_4952_4608]; decide +kernel

private theorem chunk_4952_4864 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (4864+d)) = ![1263968,6309478260,0,6615958046685168,33032772948605113530,0,0,0] := by decide +kernel

private theorem prefix_4952_5120 : affineMoments 1048575 4952 19996 5120 = ![13095648,44667784820,0,46837500168683888,179740847838595444730,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 4864 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (4864+d) :=
      moments_add _ _ _ 4864 256
    _ = _ := by rw [prefix_4952_4864,chunk_4952_4864]; decide +kernel

private theorem chunk_4952_5120 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (5120+d)) = ![1267840,6652990336,0,6976156202716288,36614639645673150208,0,0,0] := by decide +kernel

private theorem prefix_4952_5376 : affineMoments 1048575 4952 19996 5376 = ![14363488,51320775156,0,53813656371400176,216355487484268594938,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 5120 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (5120+d) :=
      moments_add _ _ _ 5120 256
    _ = _ := by rw [prefix_4952_5120,chunk_4952_5120]; decide +kernel

private theorem chunk_4952_5376 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (5376+d)) = ![1267840,6977557376,0,7316489086684288,40273557643306555136,0,0,0] := by decide +kernel

private theorem prefix_4952_5632 : affineMoments 1048575 4952 19996 5632 = ![15631328,58298332532,0,61130145458084464,256629045127575150074,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 5376 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (5376+d) :=
      moments_add _ _ _ 5376 256
    _ = _ := by rw [prefix_4952_5376,chunk_4952_5376]; decide +kernel

private theorem chunk_4952_5632 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (5632+d)) = ![1267840,7302124416,0,7656821970652288,44106726077531576064,0,0,0] := by decide +kernel

private theorem prefix_4952_5888 : affineMoments 1048575 4952 19996 5888 = ![16899168,65600456948,0,68786967428736752,300735771205106726138,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 5632 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (5632+d) :=
      moments_add _ _ _ 5632 256
    _ = _ := by rw [prefix_4952_5632,chunk_4952_5632]; decide +kernel

private theorem chunk_4952_5888 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (5888+d)) = ![1267840,7626691456,0,7997154854620288,48114144948348212992,0,0,0] := by decide +kernel

private theorem prefix_4952_6144 : affineMoments 1048575 4952 19996 6144 = ![18167008,73227148404,0,76784122283357040,348849916153454939130,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 5888 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (5888+d) :=
      moments_add _ _ _ 5888 256
    _ = _ := by rw [prefix_4952_5888,chunk_4952_5888]; decide +kernel

private theorem chunk_4952_6144 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (6144+d)) = ![1267840,7951258496,0,8337487738588288,52295814255756465920,0,0,0] := by decide +kernel

private theorem prefix_4952_6400 : affineMoments 1048575 4952 19996 6400 = ![19434848,81178406900,0,85121610021945328,401145730409211405050,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 6144 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (6144+d) :=
      moments_add _ _ _ 6144 256
    _ = _ := by rw [prefix_4952_6144,chunk_4952_6144]; decide +kernel

private theorem chunk_4952_6400 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (6400+d)) = ![1267840,8275825536,0,8677820622556288,56651733999756334848,0,0,0] := by decide +kernel

private theorem prefix_4952_6656 : affineMoments 1048575 4952 19996 6656 = ![20702688,89454232436,0,93799430644501616,457797464408967739898,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 6400 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (6400+d) :=
      moments_add _ _ _ 6400 256
    _ = _ := by rw [prefix_4952_6400,chunk_4952_6400]; decide +kernel

private theorem chunk_4952_6656 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (6656+d)) = ![1267840,8600392576,0,9018153506524288,61181904180347819776,0,0,0] := by decide +kernel

private theorem prefix_4952_6912 : affineMoments 1048575 4952 19996 6912 = ![21970528,98054625012,0,102817584151025904,518979368589315559674,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 6656 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (6656+d) :=
      moments_add _ _ _ 6656 256
    _ = _ := by rw [prefix_4952_6656,chunk_4952_6656]; decide +kernel

private theorem chunk_4952_6912 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (6912+d)) = ![1267840,8924959616,0,9358486390492288,65886324797530920704,0,0,0] := by decide +kernel

private theorem prefix_4952_7168 : affineMoments 1048575 4952 19996 7168 = ![23238368,106979584628,0,112176070541518192,584865693386846480378,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 6912 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (6912+d) :=
      moments_add _ _ _ 6912 256
    _ = _ := by rw [prefix_4952_6912,chunk_4952_6912]; decide +kernel

private theorem chunk_4952_7168 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (7168+d)) = ![1267840,9249526656,0,9698819274460288,70764995851305637632,0,0,0] := by decide +kernel

private theorem prefix_4952_7424 : affineMoments 1048575 4952 19996 7424 = ![24506208,116229111284,0,121874889815978480,655630689238152118010,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 7168 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (7168+d) :=
      moments_add _ _ _ 7168 256
    _ = _ := by rw [prefix_4952_7168,chunk_4952_7168]; decide +kernel

private theorem chunk_4952_7424 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (7424+d)) = ![1267840,9574093696,0,10039152158428288,75817917341671970560,0,0,0] := by decide +kernel

private theorem prefix_4952_7680 : affineMoments 1048575 4952 19996 7680 = ![25774048,125803204980,0,131914041974406768,731448606579824088570,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 7424 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (7424+d) :=
      moments_add _ _ _ 7424 256
    _ = _ := by rw [prefix_4952_7424,chunk_4952_7424]; decide +kernel

private theorem chunk_4952_7680 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (7680+d)) = ![1267840,9898660736,0,10379485042396288,81045089268629919488,0,0,0] := by decide +kernel

private theorem prefix_4952_7936 : affineMoments 1048575 4952 19996 7936 = ![27041888,135701865716,0,142293527016803056,812493695848454008058,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 7680 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (7680+d) :=
      moments_add _ _ _ 7680 256
    _ = _ := by rw [prefix_4952_7680,chunk_4952_7680]; decide +kernel

private theorem chunk_4952_7936 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (7936+d)) = ![1267840,10223227776,0,10719817926364288,86446511632179484416,0,0,0] := by decide +kernel

private theorem prefix_4952_8192 : affineMoments 1048575 4952 19996 8192 = ![28309728,145925093492,0,153013344943167344,898940207480633492474,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 7936 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (7936+d) :=
      moments_add _ _ _ 7936 256
    _ = _ := by rw [prefix_4952_7936,chunk_4952_7936]; decide +kernel

private theorem chunk_4952_8192 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (8192+d)) = ![1267840,10547794816,0,11060150810332288,92022184432320665344,0,0,0] := by decide +kernel

private theorem prefix_4952_8448 : affineMoments 1048575 4952 19996 8448 = ![29577568,156472888308,0,164073495753499632,990962391912954157818,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 8192 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (8192+d) :=
      moments_add _ _ _ 8192 256
    _ = _ := by rw [prefix_4952_8192,chunk_4952_8192]; decide +kernel

private theorem chunk_4952_8448 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (8448+d)) = ![1267840,10872361856,0,11400483694300288,97772107669053462272,0,0,0] := by decide +kernel

private theorem prefix_4952_8704 : affineMoments 1048575 4952 19996 8704 = ![30845408,167345250164,0,175473979447799920,1088734499582007620090,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 8448 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (8448+d) :=
      moments_add _ _ _ 8448 256
    _ = _ := by rw [prefix_4952_8448,chunk_4952_8448]; decide +kernel

private theorem chunk_4952_8704 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (8704+d)) = ![1267840,11196928896,0,11740816578268288,103696281342377875200,0,0,0] := by decide +kernel

private theorem prefix_4952_8960 : affineMoments 1048575 4952 19996 8960 = ![32113248,178542179060,0,187214796026068208,1192430780924385495290,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 8704 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (8704+d) :=
      moments_add _ _ _ 8704 256
    _ = _ := by rw [prefix_4952_8704,chunk_4952_8704]; decide +kernel

private theorem chunk_4952_8960 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (8960+d)) = ![1267840,11521495936,0,12081149462236288,109794705452293904128,0,0,0] := by decide +kernel

private theorem prefix_4952_9216 : affineMoments 1048575 4952 19996 9216 = ![33381088,190063674996,0,199295945488304496,1302225486376679399418,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 8960 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (8960+d) :=
      moments_add _ _ _ 8960 256
    _ = _ := by rw [prefix_4952_8960,chunk_4952_8960]; decide +kernel

private theorem chunk_4952_9216 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (9216+d)) = ![1267840,11846062976,0,12421482346204288,116067379998801549056,0,0,0] := by decide +kernel

private theorem prefix_4952_9472 : affineMoments 1048575 4952 19996 9472 = ![34648928,201909737972,0,211717427834508784,1418292866375480948474,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 9216 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (9216+d) :=
      moments_add _ _ _ 9216 256
    _ = _ := by rw [prefix_4952_9216,chunk_4952_9216]; decide +kernel

private theorem chunk_4952_9472 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (9472+d)) = ![1267840,12170630016,0,12761815230172288,122514304981900809984,0,0,0] := by decide +kernel

private theorem prefix_4952_9728 : affineMoments 1048575 4952 19996 9728 = ![35916768,214080367988,0,224479243064681072,1540807171357381758458,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 9472 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (9472+d) :=
      moments_add _ _ _ 9472 256
    _ = _ := by rw [prefix_4952_9472,chunk_4952_9472]; decide +kernel

private theorem chunk_4952_9728 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (9728+d)) = ![1267840,12495197056,0,13102148114140288,129135480401591686912,0,0,0] := by decide +kernel

private theorem prefix_4952_9984 : affineMoments 1048575 4952 19996 9984 = ![37184608,226575565044,0,237581391178821360,1669942651758973445370,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 9728 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (9728+d) :=
      moments_add _ _ _ 9728 256
    _ = _ := by rw [prefix_4952_9728,chunk_4952_9728]; decide +kernel

private theorem chunk_4952_9984 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (9984+d)) = ![1267840,12819764096,0,13442480998108288,135930906257874179840,0,0,0] := by decide +kernel

private theorem prefix_4952_10240 : affineMoments 1048575 4952 19996 10240 = ![38452448,239395329140,0,251023872176929648,1805873558016847625210,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 9984 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (9984+d) :=
      moments_add _ _ _ 9984 256
    _ = _ := by rw [prefix_4952_9984,chunk_4952_9984]; decide +kernel

private theorem chunk_4952_10240 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (10240+d)) = ![1267840,13144331136,0,13782813882076288,142900582550748288768,0,0,0] := by decide +kernel

private theorem prefix_4952_10496 : affineMoments 1048575 4952 19996 10496 = ![39720288,252539660276,0,264806686059005936,1948774140567595913978,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 10240 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (10240+d) :=
      moments_add _ _ _ 10240 256
    _ = _ := by rw [prefix_4952_10240,chunk_4952_10240]; decide +kernel

private theorem chunk_4952_10496 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (10496+d)) = ![1267840,13468898176,0,14123146766044288,150044509280214013696,0,0,0] := by decide +kernel

private theorem prefix_4952_10752 : affineMoments 1048575 4952 19996 10752 = ![40988128,266008558452,0,278929832825050224,2098818649847809927674,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 10496 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (10496+d) :=
      moments_add _ _ _ 10496 256
    _ = _ := by rw [prefix_4952_10496,chunk_4952_10496]; decide +kernel

private theorem chunk_4952_10752 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (10752+d)) = ![1267840,13793465216,0,14463479650012288,157362686446271354624,0,0,0] := by decide +kernel

private theorem prefix_4952_11008 : affineMoments 1048575 4952 19996 11008 = ![42255968,279802023668,0,293393312475062512,2256181336294081282298,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 10752 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (10752+d) :=
      moments_add _ _ _ 10752 256
    _ = _ := by rw [prefix_4952_10752,chunk_4952_10752]; decide +kernel

private theorem chunk_4952_11008 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (11008+d)) = ![1267840,14118032256,0,14803812533980288,164855114048920311552,0,0,0] := by decide +kernel

private theorem prefix_4952_11264 : affineMoments 1048575 4952 19996 11264 = ![43523808,293920055924,0,308197125009042800,2421036450343001593850,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 11008 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (11008+d) :=
      moments_add _ _ _ 11008 256
    _ = _ := by rw [prefix_4952_11008,chunk_4952_11008]; decide +kernel

private theorem chunk_4952_11264 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (11264+d)) = ![1267840,14442599296,0,15144145417948288,172521792088160884480,0,0,0] := by decide +kernel

private theorem prefix_4952_11520 : affineMoments 1048575 4952 19996 11520 = ![44791648,308362655220,0,323341270426991088,2593558242431162478330,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 11264 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (11264+d) :=
      moments_add _ _ _ 11264 256
    _ = _ := by rw [prefix_4952_11264,chunk_4952_11264]; decide +kernel

private theorem chunk_4952_11520 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (11520+d)) = ![1267840,14767166336,0,15484478301916288,180362720563993073408,0,0,0] := by decide +kernel

private theorem prefix_4952_11776 : affineMoments 1048575 4952 19996 11776 = ![46059488,323129821556,0,338825748728907376,2773920962995155551738,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 11520 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (11520+d) :=
      moments_add _ _ _ 11520 256
    _ = _ := by rw [prefix_4952_11520,chunk_4952_11520]; decide +kernel

private theorem chunk_4952_11776 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (11776+d)) = ![1267840,15091733376,0,15824811185884288,188377899476416878336,0,0,0] := by decide +kernel

private theorem prefix_4952_12032 : affineMoments 1048575 4952 19996 12032 = ![47327328,338221554932,0,354650559914791664,2962298862471572430074,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 11776 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (11776+d) :=
      moments_add _ _ _ 11776 256
    _ = _ := by rw [prefix_4952_11776,chunk_4952_11776]; decide +kernel

private theorem chunk_4952_12032 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (12032+d)) = ![1267840,15416300416,0,16165144069852288,196567328825432299264,0,0,0] := by decide +kernel

private theorem prefix_4952_12288 : affineMoments 1048575 4952 19996 12288 = ![48595168,353637855348,0,370815703984643952,3158866191297004729338,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 12032 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (12032+d) :=
      moments_add _ _ _ 12032 256
    _ = _ := by rw [prefix_4952_12032,chunk_4952_12032]; decide +kernel

private theorem chunk_4952_12288 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (12288+d)) = ![1267840,15740867456,0,16505476953820288,204931008611039336192,0,0,0] := by decide +kernel

private theorem prefix_4952_12544 : affineMoments 1048575 4952 19996 12544 = ![49863008,369378722804,0,387321180938464240,3363797199908044065530,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 12288 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (12288+d) :=
      moments_add _ _ _ 12288 256
    _ = _ := by rw [prefix_4952_12288,chunk_4952_12288]; decide +kernel

private theorem chunk_4952_12544 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (12544+d)) = ![1267840,16065434496,0,16845809837788288,213468938833237989120,0,0,0] := by decide +kernel

private theorem prefix_4952_12800 : affineMoments 1048575 4952 19996 12800 = ![51130848,385444157300,0,404166990776252528,3577266138741282054650,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 12544 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (12544+d) :=
      moments_add _ _ _ 12544 256
    _ = _ := by rw [prefix_4952_12544,chunk_4952_12544]; decide +kernel

private theorem chunk_4952_12800 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (12800+d)) = ![1267840,16390001536,0,17186142721756288,222181119492028258048,0,0,0] := by decide +kernel

private theorem prefix_4952_13056 : affineMoments 1048575 4952 19996 13056 = ![52398688,401834158836,0,421353133498008816,3799447258233310312698,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 12800 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (12800+d) :=
      moments_add _ _ _ 12800 256
    _ = _ := by rw [prefix_4952_12800,chunk_4952_12800]; decide +kernel

private theorem chunk_4952_13056 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (13056+d)) = ![1267840,16714568576,0,17526475605724288,231067550587410142976,0,0,0] := by decide +kernel

private theorem prefix_4952_13312 : affineMoments 1048575 4952 19996 13312 = ![53666528,418548727412,0,438879609103733104,4030514808820720455674,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 13056 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (13056+d) :=
      moments_add _ _ _ 13056 256
    _ = _ := by rw [prefix_4952_13056,chunk_4952_13056]; decide +kernel

private theorem chunk_4952_13312 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (13312+d)) = ![1267840,17039135616,0,17866808489692288,240128232119383643904,0,0,0] := by decide +kernel

private theorem prefix_4952_13568 : affineMoments 1048575 4952 19996 13568 = ![54934368,435587863028,0,456746417593425392,4270643040940104099578,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 13312 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (13312+d) :=
      moments_add _ _ _ 13312 256
    _ = _ := by rw [prefix_4952_13312,chunk_4952_13312]; decide +kernel

private theorem chunk_4952_13568 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (13568+d)) = ![1267840,17363702656,0,18207141373660288,249363164087948760832,0,0,0] := by decide +kernel

private theorem prefix_4952_13824 : affineMoments 1048575 4952 19996 13824 = ![56202208,452951565684,0,474953558967085680,4520006205028052860410,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 13568 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (13568+d) :=
      moments_add _ _ _ 13568 256
    _ = _ := by rw [prefix_4952_13568,chunk_4952_13568]; decide +kernel

private theorem chunk_4952_13824 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (13824+d)) = ![1267840,17688269696,0,18547474257628288,258772346493105493760,0,0,0] := by decide +kernel

private theorem prefix_4952_14080 : affineMoments 1048575 4952 19996 14080 = ![57470048,470639835380,0,493501033224713968,4778778551521158354170,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 13824 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (13824+d) :=
      moments_add _ _ _ 13824 256
    _ = _ := by rw [prefix_4952_13824,chunk_4952_13824]; decide +kernel

private theorem chunk_4952_14080 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (14080+d)) = ![1267840,18012836736,0,18887807141596288,268355779334853842688,0,0,0] := by decide +kernel

private theorem prefix_4952_14336 : affineMoments 1048575 4952 19996 14336 = ![58737888,488652672116,0,512388840366310256,5047134330856012196858,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 14080 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (14080+d) :=
      moments_add _ _ _ 14080 256
    _ = _ := by rw [prefix_4952_14080,chunk_4952_14080]; decide +kernel

private theorem chunk_4952_14336 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (14336+d)) = ![1267840,18337403776,0,19228140025564288,278113462613193807616,0,0,0] := by decide +kernel

private theorem prefix_4952_14592 : affineMoments 1048575 4952 19996 14592 = ![60005728,506990075892,0,531616980391874544,5325247793469206004474,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 14336 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (14336+d) :=
      moments_add _ _ _ 14336 256
    _ = _ := by rw [prefix_4952_14336,chunk_4952_14336]; decide +kernel

private theorem chunk_4952_14592 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (14592+d)) = ![1267840,18661970816,0,19568472909532288,288045396328125388544,0,0,0] := by decide +kernel

private theorem prefix_4952_14848 : affineMoments 1048575 4952 19996 14848 = ![61273568,525652046708,0,551185453301406832,5613293189797331393018,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 14592 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (14592+d) :=
      moments_add _ _ _ 14592 256
    _ = _ := by rw [prefix_4952_14592,chunk_4952_14592]; decide +kernel

private theorem chunk_4952_14848 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (14848+d)) = ![1267840,18986537856,0,19908805793500288,298151580479648585472,0,0,0] := by decide +kernel

private theorem prefix_4952_15104 : affineMoments 1048575 4952 19996 15104 = ![62541408,544638584564,0,571094259094907120,5911444770276979978490,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 14848 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (14848+d) :=
      moments_add _ _ _ 14848 256
    _ = _ := by rw [prefix_4952_14848,chunk_4952_14848]; decide +kernel

private theorem chunk_4952_15104 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (15104+d)) = ![1267840,19311104896,0,20249138677468288,308432015067763398400,0,0,0] := by decide +kernel

private theorem prefix_4952_15360 : affineMoments 1048575 4952 19996 15360 = ![63809248,563949689460,0,591343397772375408,6219876785344743376890,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 15104 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (15104+d) :=
      moments_add _ _ _ 15104 256
    _ = _ := by rw [prefix_4952_15104,chunk_4952_15104]; decide +kernel

private theorem chunk_4952_15360 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (15360+d)) = ![1267840,19635671936,0,20589471561436288,318886700092469827328,0,0,0] := by decide +kernel

private theorem prefix_4952_15616 : affineMoments 1048575 4952 19996 15616 = ![65077088,583585361396,0,611932869333811696,6538763485437213204218,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 15360 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (15360+d) :=
      moments_add _ _ _ 15360 256
    _ = _ := by rw [prefix_4952_15360,chunk_4952_15360]; decide +kernel

private theorem chunk_4952_15616 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (15616+d)) = ![1267840,19960238976,0,20929804445404288,329515635553767872256,0,0,0] := by decide +kernel

private theorem prefix_4952_15872 : affineMoments 1048575 4952 19996 15872 = ![66344928,603545600372,0,632862673779215984,6868279120990981076474,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 15616 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (15616+d) :=
      moments_add _ _ _ 15616 256
    _ = _ := by rw [prefix_4952_15616,chunk_4952_15616]; decide +kernel

private theorem chunk_4952_15872 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (15872+d)) = ![1267840,20284806016,0,21270137329372288,340318821451657533184,0,0,0] := by decide +kernel

private theorem prefix_4952_16128 : affineMoments 1048575 4952 19996 16128 = ![67612768,623830406388,0,654132811108588272,7208597942442638609658,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 15872 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (15872+d) :=
      moments_add _ _ _ 15872 256
    _ = _ := by rw [prefix_4952_15872,chunk_4952_15872]; decide +kernel

private theorem chunk_4952_16128 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (16128+d)) = ![1267840,20609373056,0,21610470213340288,351296257786138810112,0,0,0] := by decide +kernel

private theorem prefix_4952_16384 : affineMoments 1048575 4952 19996 16384 = ![68880608,644439779444,0,675743281321928560,7559894200228777419770,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 16128 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (16128+d) :=
      moments_add _ _ _ 16128 256
    _ = _ := by rw [prefix_4952_16128,chunk_4952_16128]; decide +kernel

private theorem chunk_4952_16384 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (16384+d)) = ![1267840,20933940096,0,21950803097308288,362447944557211703040,0,0,0] := by decide +kernel

private theorem prefix_4952_16640 : affineMoments 1048575 4952 19996 16640 = ![70148448,665373719540,0,697694084419236848,7922342144785989122810,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 16384 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (16384+d) :=
      moments_add _ _ _ 16384 256
    _ = _ := by rw [prefix_4952_16384,chunk_4952_16384]; decide +kernel

private theorem chunk_4952_16640 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (16640+d)) = ![1267840,21258507136,0,22291135981276288,373773881764876211968,0,0,0] := by decide +kernel

private theorem prefix_4952_16896 : affineMoments 1048575 4952 19996 16896 = ![71416288,686632226676,0,719985220400513136,8296116026550865334778,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 16640 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (16640+d) :=
      moments_add _ _ _ 16640 256
    _ = _ := by rw [prefix_4952_16640,chunk_4952_16640]; decide +kernel

private theorem chunk_4952_16896 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (16896+d)) = ![1267840,21583074176,0,22631468865244288,385274069409132336896,0,0,0] := by decide +kernel

private theorem prefix_4952_17152 : affineMoments 1048575 4952 19996 17152 = ![72684128,708215300852,0,742616689265757424,8681390095959997671674,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 16896 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (16896+d) :=
      moments_add _ _ _ 16896 256
    _ = _ := by rw [prefix_4952_16896,chunk_4952_16896]; decide +kernel

private theorem chunk_4952_17152 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (17152+d)) = ![1267840,21907641216,0,22971801749212288,396948507489980077824,0,0,0] := by decide +kernel

private theorem prefix_4952_17408 : affineMoments 1048575 4952 19996 17408 = ![73951968,730122942068,0,765588491014969712,9078338603449977749498,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 17152 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (17152+d) :=
      moments_add _ _ _ 17152 256
    _ = _ := by rw [prefix_4952_17152,chunk_4952_17152]; decide +kernel

private theorem chunk_4952_17408 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (17408+d)) = ![1267840,22232208256,0,23312134633180288,408797196007419434752,0,0,0] := by decide +kernel

private theorem prefix_4952_17664 : affineMoments 1048575 4952 19996 17664 = ![75219808,752355150324,0,788900625648150000,9487135799457397184250,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 17408 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (17408+d) :=
      moments_add _ _ _ 17408 256
    _ = _ := by rw [prefix_4952_17408,chunk_4952_17408]; decide +kernel

private theorem chunk_4952_17664 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (17664+d)) = ![1267840,22556775296,0,23652467517148288,420820134961450407680,0,0,0] := by decide +kernel

private theorem prefix_4952_17920 : affineMoments 1048575 4952 19996 17920 = ![76487648,774911925620,0,812553093165298288,9907955934418847591930,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 17664 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (17664+d) :=
      moments_add _ _ _ 17664 256
    _ = _ := by rw [prefix_4952_17664,chunk_4952_17664]; decide +kernel

private theorem chunk_4952_17920 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (17920+d)) = ![1267840,22881342336,0,23992800401116288,433017324352072996608,0,0,0] := by decide +kernel

private theorem prefix_4952_18176 : affineMoments 1048575 4952 19996 18176 = ![77755488,797793267956,0,836545893566414576,10340973258770920588538,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 17920 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (17920+d) :=
      moments_add _ _ _ 17920 256
    _ = _ := by rw [prefix_4952_17920,chunk_4952_17920]; decide +kernel

private theorem chunk_4952_18176 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (18176+d)) = ![1267840,23205909376,0,24333133285084288,445388764179287201536,0,0,0] := by decide +kernel

private theorem prefix_4952_18432 : affineMoments 1048575 4952 19996 18432 = ![79023328,820999177332,0,860879026851498864,10786362022950207790074,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 18176 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (18176+d) :=
      moments_add _ _ _ 18176 256
    _ = _ := by rw [prefix_4952_18176,chunk_4952_18176]; decide +kernel

private theorem chunk_4952_18432 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (18432+d)) = ![1267840,23530476416,0,24673466169052288,457934454443093022464,0,0,0] := by decide +kernel

private theorem prefix_4952_18688 : affineMoments 1048575 4952 19996 18688 = ![80291168,844529653748,0,885552493020551152,11244296477393300812538,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 18432 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (18432+d) :=
      moments_add _ _ _ 18432 256
    _ = _ := by rw [prefix_4952_18432,chunk_4952_18432]; decide +kernel

private theorem chunk_4952_18688 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (18688+d)) = ![1267840,23855043456,0,25013799053020288,470654395143490459392,0,0,0] := by decide +kernel

private theorem prefix_4952_18944 : affineMoments 1048575 4952 19996 18944 = ![81559008,868384697204,0,910566292073571440,11714950872536791271930,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 18688 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (18688+d) :=
      moments_add _ _ _ 18688 256
    _ = _ := by rw [prefix_4952_18688,chunk_4952_18688]; decide +kernel

private theorem chunk_4952_18944 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (18944+d)) = ![1267840,24179610496,0,25354131936988288,483548586280479512320,0,0,0] := by decide +kernel

private theorem prefix_4952_19200 : affineMoments 1048575 4952 19996 19200 = ![82826848,892564307700,0,935920424010559728,12198499458817270784250,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 18944 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (18944+d) :=
      moments_add _ _ _ 18944 256
    _ = _ := by rw [prefix_4952_18944,chunk_4952_18944]; decide +kernel

private theorem chunk_4952_19200 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (19200+d)) = ![1267840,24504177536,0,25694464820956288,496617027854060181248,0,0,0] := by decide +kernel

private theorem prefix_4952_19456 : affineMoments 1048575 4952 19996 19456 = ![84094688,917068485236,0,961614888831516016,12695116486671330965498,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 19200 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (19200+d) :=
      moments_add _ _ _ 19200 256
    _ = _ := by rw [prefix_4952_19200,chunk_4952_19200]; decide +kernel

private theorem chunk_4952_19456 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (19456+d)) = ![1267840,24828744576,0,26034797704924288,509859719864232466176,0,0,0] := by decide +kernel

private theorem prefix_4952_19712 : affineMoments 1048575 4952 19996 19712 = ![85362528,941897229812,0,987649686536440304,13204976206535563431674,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 19456 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (19456+d) :=
      moments_add _ _ _ 19456 256
    _ = _ := by rw [prefix_4952_19456,chunk_4952_19456]; decide +kernel

private theorem chunk_4952_19712 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (19712+d)) = ![1267840,25153311616,0,26375130588892288,523276662310996367104,0,0,0] := by decide +kernel

private theorem prefix_4952_19968 : affineMoments 1048575 4952 19996 19968 = ![86630368,967050541428,0,1014024817125332592,13728252868846559798778,0,0,0] := by
  calc
    _ = affineMoments 1048575 4952 19996 19712 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (19712+d) :=
      moments_add _ _ _ 19712 256
    _ = _ := by rw [prefix_4952_19712,chunk_4952_19712]; decide +kernel

private theorem chunk_4952_19968 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (19968+d)) = ![1241962,24956497338,124235908,26168756059287914,525852898442313845255,2624571639129367835,2502989253120,18768036752] := by decide +kernel

private theorem prefix_4952_20224 : affineMoments 1048575 4952 19996 20224 = ![87872330,992007038766,124235908,1040193573184620506,14254105767288873644033,2624571639129367835,2502989253120,18768036752] := by
  calc
    _ = affineMoments 1048575 4952 19996 19968 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (19968+d) :=
      moments_add _ _ _ 19968 256
    _ = _ := by rw [prefix_4952_19968,chunk_4952_19968]; decide +kernel

private theorem chunk_4952_20224 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (20224+d)) = ![1176832,23948898304,416965632,25112212917092096,511048103850126871872,8904294359953320256,8491805993216,154161215744] := by decide +kernel

private theorem prefix_4952_20480 : affineMoments 1048575 4952 19996 20480 = ![89049162,1015955937070,541201540,1065305786101712602,14765153871139000515905,11528865999082688091,10994795246336,172929252496] := by
  calc
    _ = affineMoments 1048575 4952 19996 20224 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (20224+d) :=
      moments_add _ _ _ 20224 256
    _ = _ := by rw [prefix_4952_20224,chunk_4952_20224]; decide +kernel

private theorem chunk_4952_20480 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (20480+d)) = ![1111296,22899634176,678159360,24011980815728384,494803046723458977088,14659478332154210624,13980383111424,419908548864] := by decide +kernel

private theorem prefix_4952_20736 : affineMoments 1048575 4952 19996 20736 = ![90160458,1038855571246,1219360900,1089317766917440986,15259956917862459492993,26188344331236898715,24975178357760,592837801360] := by
  calc
    _ = affineMoments 1048575 4952 19996 20480 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (20480+d) :=
      moments_add _ _ _ 20480 256
    _ = _ := by rw [prefix_4952_20480,chunk_4952_20480]; decide +kernel

private theorem chunk_4952_20736 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (20736+d)) = ![1045760,21816815616,905798656,22876564392607488,477260602663911853376,19820821069332523328,18902628526336,790278600960] := by decide +kernel

private theorem prefix_4952_20992 : affineMoments 1048575 4952 19996 20992 = ![91206218,1060672386862,2125159556,1112194331310048474,15737217520526371346369,46009165400569422043,43877806884096,1383116402320] := by
  calc
    _ = affineMoments 1048575 4952 19996 20736 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (20736+d) :=
      moments_add _ _ _ 20736 256
    _ = _ := by rw [prefix_4952_20736,chunk_4952_20736]; decide +kernel

private theorem chunk_4952_20992 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (20992+d)) = ![980224,20700442624,1099883520,21705963647729408,458393750112375983424,24361301012378741056,23232772434176,1239501568256] := by decide +kernel

private theorem prefix_4952_21248 : affineMoments 1048575 4952 19996 21248 = ![92186442,1081372829486,3225043076,1133900294957777882,16195611270638747329793,70370466412948163099,67110579318272,2622617970576] := by
  calc
    _ = affineMoments 1048575 4952 19996 20992 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (20992+d) :=
      moments_add _ _ _ 20992 256
    _ = _ := by rw [prefix_4952_20992,chunk_4952_20992]; decide +kernel

private theorem chunk_4952_21248 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (21248+d)) = ![914688,19550515200,1260413952,20500178581094144,438175467509741849920,28253896602183346496,26945045031168,1741807646976] := by decide +kernel

private theorem prefix_4952_21504 : affineMoments 1048575 4952 19996 21504 = ![93101130,1100923344686,4485457028,1154400473538872026,16633786738148489179713,98624363015131509595,94055624349440,4364425617552] := by
  calc
    _ = affineMoments 1048575 4952 19996 21248 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (21248+d) :=
      moments_add _ _ _ 21248 256
    _ = _ := by rw [prefix_4952_21248,chunk_4952_21248]; decide +kernel

private theorem chunk_4952_21504 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (21504+d)) = ![849152,18367033344,1387389952,19259209192701696,416578733296899935552,31471586279636822336,30013676513536,2271427033344] := by decide +kernel

private theorem prefix_4952_21760 : affineMoments 1048575 4952 19996 21760 = ![93950282,1119290378030,5872846980,1173659682731573722,17050365471445389115265,130095949294768331931,124069300862976,6635852650896] := by
  calc
    _ = affineMoments 1048575 4952 19996 21504 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (21504+d) :=
      moments_add _ _ _ 21504 256
    _ = _ := by rw [prefix_4952_21504,chunk_4952_21504]; decide +kernel

private theorem chunk_4952_21760 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (21760+d)) = ![783616,17149997056,1480811520,17983055482552064,393576525914740723008,33987348485629651264,32412897077504,2802589923584] := by decide +kernel

private theorem prefix_4952_22016 : affineMoments 1048575 4952 19996 22016 = ![94733898,1136440375086,7353658500,1191642738214125786,17443941997360129838273,164083297780397983195,156482197940480,9438442574480] := by
  calc
    _ = affineMoments 1048575 4952 19996 21760 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (21760+d) :=
      moments_add _ _ _ 21760 256
    _ = _ := by rw [prefix_4952_21760,chunk_4952_21760]; decide +kernel

private theorem chunk_4952_22016 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (22016+d)) = ![718080,15899406336,1540678656,16671717450645248,369141823804154694976,35774161661052315968,34116936919296,3309526513920] := by decide +kernel

private theorem prefix_4952_22272 : affineMoments 1048575 4952 19996 22272 = ![95451978,1152339781422,8894337156,1208314455664771034,17813083821164284533249,199857459441450299163,190599134859776,12747969088400] := by
  calc
    _ = affineMoments 1048575 4952 19996 22016 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (22016+d) :=
      moments_add _ _ _ 22016 256
    _ = _ := by rw [prefix_4952_22016,chunk_4952_22016]; decide +kernel

private theorem chunk_4952_22272 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (22272+d)) = ![652544,14615261184,1566991360,15325195096981248,343247605406032334144,36805004246795299136,35100026235136,3766467000576] := by decide +kernel

private theorem prefix_4952_22528 : affineMoments 1048575 4952 19996 22528 = ![96104522,1166955042606,10461328516,1223639650761752282,18156331426570316867393,236662463688245598299,225699161094912,16514436088976] := by
  calc
    _ = affineMoments 1048575 4952 19996 22272 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (22272+d) :=
      moments_add _ _ _ 22272 256
    _ = _ := by rw [prefix_4952_22272,chunk_4952_22272]; decide +kernel

private theorem chunk_4952_22528 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (22528+d)) = ![587008,13297561600,1559749632,13943488421560064,315866849161264123200,37052854683749083456,35336395221248,4147641579776] := by decide +kernel

private theorem prefix_4952_22784 : affineMoments 1048575 4952 19996 22784 = ![96691530,1180252604206,12021078148,1237583139183312346,18472198275731580990593,273715318371994681755,261035556316160,20662077668752] := by
  calc
    _ = affineMoments 1048575 4952 19996 22528 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (22528+d) :=
      moments_add _ _ _ 22528 256
    _ = _ := by rw [prefix_4952_22528,chunk_4952_22528]; decide +kernel

private theorem chunk_4952_22784 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (22784+d)) = ![521472,11946307584,1518953472,12526597424381696,286972533510740544832,36490691412804151616,34800274073856,4427280447744] := by decide +kernel

private theorem prefix_4952_23040 : affineMoments 1048575 4952 19996 23040 = ![97213002,1192198911790,13540031620,1250109736607694042,18759170809242321535425,310206009784798833371,295835830390016,25089358116496] := by
  calc
    _ = affineMoments 1048575 4952 19996 22784 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (22784+d) :=
      moments_add _ _ _ 22784 256
    _ = _ := by rw [prefix_4952_22784,chunk_4952_22784]; decide +kernel

private theorem chunk_4952_23040 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (23040+d)) = ![455936,10561499136,1444602880,11074522105446144,256537636895352081728,35091492874850986304,33465892989184,4579613800704] := by decide +kernel

private theorem prefix_4952_23296 : affineMoments 1048575 4952 19996 23296 = ![97668938,1202760410926,14984634500,1261184258713140186,19015708446137673617153,345297502659649819675,329301723379200,29668971917200] := by
  calc
    _ = affineMoments 1048575 4952 19996 23040 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (23040+d) :=
      moments_add _ _ _ 23040 256
    _ = _ := by rw [prefix_4952_23040,chunk_4952_23040]; decide +kernel

private theorem chunk_4952_23296 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (23296+d)) = ![390400,9143136256,1336697856,9587262464753408,224535137755989216576,32828237510780070208,31307482163456,4578871834880] := by decide +kernel

private theorem prefix_4952_23552 : affineMoments 1048575 4952 19996 23552 = ![98059338,1211903547182,16321332356,1270771521177893594,19240243583893662833729,378125740170429889883,360609205542656,34247843752080] := by
  calc
    _ = affineMoments 1048575 4952 19996 23296 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (23296+d) :=
      moments_add _ _ _ 23296 256
    _ = _ := by rw [prefix_4952_23296,chunk_4952_23296]; decide +kernel

private theorem chunk_4952_23552 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (23552+d)) = ![324864,7691218944,1195238400,8064818502303488,190938014533542432064,29673903761481886016,28299271792896,4399284746496] := by decide +kernel

private theorem prefix_4952_23808 : affineMoments 1048575 4952 19996 23808 = ![98384202,1219594766126,17516570756,1278836339680197082,19431181598427205265793,407799643931911775899,388908477335552,38647128498576] := by
  calc
    _ = affineMoments 1048575 4952 19996 23552 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (23552+d) :=
      moments_add _ _ _ 23552 256
    _ = _ := by rw [prefix_4952_23552,chunk_4952_23552]; decide +kernel

private theorem chunk_4952_23808 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (23808+d)) = ![259328,6205747200,1020224512,6507190218096384,155719245668902210880,25601470067846916416,24415492073728,4015082731776] := by decide +kernel

private theorem prefix_4952_24064 : affineMoments 1048575 4952 19996 24064 = ![98643530,1225800513326,18536795268,1285343529898293466,19586900844096107476673,433401113999758692315,413323969409280,42662211230352] := by
  calc
    _ = affineMoments 1048575 4952 19996 23808 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (23808+d) :=
      moments_add _ _ _ 23808 256
    _ = _ := by rw [prefix_4952_23808,chunk_4952_23808]; decide +kernel

private theorem chunk_4952_24064 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (24064+d)) = ![193792,4686721024,811656192,4914377612132096,118851809602959035712,20583914870765644096,19630373202176,3400495986944] := by decide +kernel

private theorem prefix_4952_24320 : affineMoments 1048575 4952 19996 24320 = ![98837322,1230487234350,19348451460,1290257907510425562,19705752653699066512385,453985028870524336411,432954342611456,46062707217296] := by
  calc
    _ = affineMoments 1048575 4952 19996 24064 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (24064+d) :=
      moments_add _ _ _ 24064 256
    _ = _ := by rw [prefix_4952_24064,chunk_4952_24064]; decide +kernel

private theorem chunk_4952_24320 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (24320+d)) = ![128256,3134140416,569533440,3286380684410624,80308684776603389248,14594216611128551744,13918145374464,2529754708224] := by decide +kernel

private theorem prefix_4952_24576 : affineMoments 1048575 4952 19996 24576 = ![98965578,1233621374766,19917984900,1293544288194836186,19786061338475669901633,468579245481652888155,446872487985920,48592461925520] := by
  calc
    _ = affineMoments 1048575 4952 19996 24320 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (24320+d) :=
      moments_add _ _ _ 24320 256
    _ = _ := by rw [prefix_4952_24320,chunk_4952_24320]; decide +kernel

private theorem chunk_4952_24576 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (24576+d)) = ![62720,1548005376,293856256,1623199434931968,40062849630725754176,7605353729826122048,7253038786816,1377089091840] := by decide +kernel

private theorem prefix_4952_24832 : affineMoments 1048575 4952 19996 24832 = ![99028298,1235169380142,20211841156,1295167487629768154,19826124188106395655809,476184599211479010203,454125526772736,49969551017360] := by
  calc
    _ = affineMoments 1048575 4952 19996 24576 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19996 (24576+d) :=
      moments_add _ _ _ 24576 256
    _ = _ := by rw [prefix_4952_24576,chunk_4952_24576]; decide +kernel

private theorem chunk_4952_24832 :
    (∑ d∈Finset.range 117,affineMomentAt 1048575 4952 19996 (24832+d)) = ![6845,170238592,33365972,178507897976876,4439586645044598163,870142717098985667,829833708632,162647732520] := by decide +kernel

theorem cofactor_moments : affineMoments 1048575 4952 19996 24949 = ![99035143,1235339618734,20245207128,1295345995527745030,19830563774751440253972,477054741928577995870,454955360481368,50132198749880] := by
  calc
    _ = affineMoments 1048575 4952 19996 24832 + ∑ d∈Finset.range 117,affineMomentAt 1048575 4952 19996 (24832+d) :=
      moments_add _ _ _ 24832 117
    _ = _ := by rw [prefix_4952_24832,chunk_4952_24832]; decide +kernel

end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked.J20000
