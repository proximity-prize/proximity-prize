import ProximityPrize.SubmissionBinaryLower.TotalDegreeFastMoments6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open B6401ContactKerD B6401QuotInterp B6402LocalMoments
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option Elab.async false

abbrev W0 : ℕ := 12002605125
abbrev factorMin : ℕ := 5514000
def seed (q : ℕ) : ℕ := if q=1 then 41956139 else 83912379

private theorem join (f : ℕ→ℕ) (a b u v : ℕ)
    (left : (∑ i∈Finset.range a,f i)=u)
    (right : (∑ i∈Finset.range b,f (a+i))=v) :
    (∑ i∈Finset.range (a+b),f i)=u+v := by
  rw [Finset.sum_range_add,left,right]

private def sourceVSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastVolumeRow 1048575 12002605125 715 11217 k r

private theorem sourceV0 : (∑ i∈Finset.range 32,sourceVSlice (0+i))=1095792664005112 := by
  decide +kernel
private theorem sourceV1 : (∑ i∈Finset.range 32,sourceVSlice (32+i))=1089663978874104 := by
  decide +kernel
private theorem sourceV2 : (∑ i∈Finset.range 32,sourceVSlice (64+i))=1083552473563128 := by
  decide +kernel
private theorem sourceV3 : (∑ i∈Finset.range 32,sourceVSlice (96+i))=1077458148072184 := by
  decide +kernel
private theorem sourceV4 : (∑ i∈Finset.range 32,sourceVSlice (128+i))=1071381002401272 := by
  decide +kernel
private theorem sourceV5 : (∑ i∈Finset.range 32,sourceVSlice (160+i))=1065321036550392 := by
  decide +kernel
private theorem sourceV6 : (∑ i∈Finset.range 32,sourceVSlice (192+i))=1059278250519544 := by
  decide +kernel
private theorem sourceV7 : (∑ i∈Finset.range 32,sourceVSlice (224+i))=1053252644308728 := by
  decide +kernel
private theorem sourceV8 : (∑ i∈Finset.range 32,sourceVSlice (256+i))=1047244217917944 := by
  decide +kernel
private theorem sourceV9 : (∑ i∈Finset.range 32,sourceVSlice (288+i))=1041252971347192 := by
  decide +kernel
private theorem sourceV10 : (∑ i∈Finset.range 32,sourceVSlice (320+i))=1035278904596472 := by
  decide +kernel
private theorem sourceV11 : (∑ i∈Finset.range 32,sourceVSlice (352+i))=1029322017665784 := by
  decide +kernel
private theorem sourceV12 : (∑ i∈Finset.range 32,sourceVSlice (384+i))=1023382310555128 := by
  decide +kernel
private theorem sourceV13 : (∑ i∈Finset.range 32,sourceVSlice (416+i))=1017459783264504 := by
  decide +kernel
private theorem sourceV14 : (∑ i∈Finset.range 32,sourceVSlice (448+i))=1011554435793912 := by
  decide +kernel
private theorem sourceV15 : (∑ i∈Finset.range 32,sourceVSlice (480+i))=1005666268143352 := by
  decide +kernel
private theorem sourceV16 : (∑ i∈Finset.range 32,sourceVSlice (512+i))=999795280312824 := by
  decide +kernel
private theorem sourceV17 : (∑ i∈Finset.range 32,sourceVSlice (544+i))=993941472302328 := by
  decide +kernel
private theorem sourceV18 : (∑ i∈Finset.range 32,sourceVSlice (576+i))=988104844111864 := by
  decide +kernel
private theorem sourceV19 : (∑ i∈Finset.range 32,sourceVSlice (608+i))=982285395741432 := by
  decide +kernel
private theorem sourceV20 : (∑ i∈Finset.range 32,sourceVSlice (640+i))=976483127191032 := by
  decide +kernel
private theorem sourceV21 : (∑ i∈Finset.range 32,sourceVSlice (672+i))=970698038460664 := by
  decide +kernel
private theorem sourceV22 : (∑ i∈Finset.range 12,sourceVSlice (704+i))=347435559854867 := by
  decide +kernel

private theorem sourceV_total : fastVolume 1048575 12002605125 715 11217=23065604825553763 := by
  have p0 : (∑ i∈Finset.range 32,sourceVSlice i)=1095792664005112 := by simpa only [Nat.zero_add] using sourceV0
  have p1 : (∑ i∈Finset.range 64,sourceVSlice i)=2185456642879216 := join sourceVSlice 32 32 1095792664005112 1089663978874104 p0 sourceV1
  have p2 : (∑ i∈Finset.range 96,sourceVSlice i)=3269009116442344 := join sourceVSlice 64 32 2185456642879216 1083552473563128 p1 sourceV2
  have p3 : (∑ i∈Finset.range 128,sourceVSlice i)=4346467264514528 := join sourceVSlice 96 32 3269009116442344 1077458148072184 p2 sourceV3
  have p4 : (∑ i∈Finset.range 160,sourceVSlice i)=5417848266915800 := join sourceVSlice 128 32 4346467264514528 1071381002401272 p3 sourceV4
  have p5 : (∑ i∈Finset.range 192,sourceVSlice i)=6483169303466192 := join sourceVSlice 160 32 5417848266915800 1065321036550392 p4 sourceV5
  have p6 : (∑ i∈Finset.range 224,sourceVSlice i)=7542447553985736 := join sourceVSlice 192 32 6483169303466192 1059278250519544 p5 sourceV6
  have p7 : (∑ i∈Finset.range 256,sourceVSlice i)=8595700198294464 := join sourceVSlice 224 32 7542447553985736 1053252644308728 p6 sourceV7
  have p8 : (∑ i∈Finset.range 288,sourceVSlice i)=9642944416212408 := join sourceVSlice 256 32 8595700198294464 1047244217917944 p7 sourceV8
  have p9 : (∑ i∈Finset.range 320,sourceVSlice i)=10684197387559600 := join sourceVSlice 288 32 9642944416212408 1041252971347192 p8 sourceV9
  have p10 : (∑ i∈Finset.range 352,sourceVSlice i)=11719476292156072 := join sourceVSlice 320 32 10684197387559600 1035278904596472 p9 sourceV10
  have p11 : (∑ i∈Finset.range 384,sourceVSlice i)=12748798309821856 := join sourceVSlice 352 32 11719476292156072 1029322017665784 p10 sourceV11
  have p12 : (∑ i∈Finset.range 416,sourceVSlice i)=13772180620376984 := join sourceVSlice 384 32 12748798309821856 1023382310555128 p11 sourceV12
  have p13 : (∑ i∈Finset.range 448,sourceVSlice i)=14789640403641488 := join sourceVSlice 416 32 13772180620376984 1017459783264504 p12 sourceV13
  have p14 : (∑ i∈Finset.range 480,sourceVSlice i)=15801194839435400 := join sourceVSlice 448 32 14789640403641488 1011554435793912 p13 sourceV14
  have p15 : (∑ i∈Finset.range 512,sourceVSlice i)=16806861107578752 := join sourceVSlice 480 32 15801194839435400 1005666268143352 p14 sourceV15
  have p16 : (∑ i∈Finset.range 544,sourceVSlice i)=17806656387891576 := join sourceVSlice 512 32 16806861107578752 999795280312824 p15 sourceV16
  have p17 : (∑ i∈Finset.range 576,sourceVSlice i)=18800597860193904 := join sourceVSlice 544 32 17806656387891576 993941472302328 p16 sourceV17
  have p18 : (∑ i∈Finset.range 608,sourceVSlice i)=19788702704305768 := join sourceVSlice 576 32 18800597860193904 988104844111864 p17 sourceV18
  have p19 : (∑ i∈Finset.range 640,sourceVSlice i)=20770988100047200 := join sourceVSlice 608 32 19788702704305768 982285395741432 p18 sourceV19
  have p20 : (∑ i∈Finset.range 672,sourceVSlice i)=21747471227238232 := join sourceVSlice 640 32 20770988100047200 976483127191032 p19 sourceV20
  have p21 : (∑ i∈Finset.range 704,sourceVSlice i)=22718169265698896 := join sourceVSlice 672 32 21747471227238232 970698038460664 p20 sourceV21
  have p22 : (∑ i∈Finset.range 716,sourceVSlice i)=23065604825553763 := join sourceVSlice 704 12 22718169265698896 347435559854867 p21 sourceV22
  exact p22

private def sourceMSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastMomentRow 1048575 12002605125 715 11217 k r

private theorem sourceM0 : (∑ i∈Finset.range 32,sourceMSlice (0+i))=4188687921324407936 := by
  decide +kernel
private theorem sourceM1 : (∑ i∈Finset.range 32,sourceMSlice (32+i))=4188498055656891008 := by
  decide +kernel
private theorem sourceM2 : (∑ i∈Finset.range 32,sourceMSlice (64+i))=4188113154210826368 := by
  decide +kernel
private theorem sourceM3 : (∑ i∈Finset.range 32,sourceMSlice (96+i))=4187534316495220352 := by
  decide +kernel
private theorem sourceM4 : (∑ i∈Finset.range 32,sourceMSlice (128+i))=4186762642019079296 := by
  decide +kernel
private theorem sourceM5 : (∑ i∈Finset.range 32,sourceMSlice (160+i))=4185799230291409536 := by
  decide +kernel
private theorem sourceM6 : (∑ i∈Finset.range 32,sourceMSlice (192+i))=4184645180821217408 := by
  decide +kernel
private theorem sourceM7 : (∑ i∈Finset.range 32,sourceMSlice (224+i))=4183301593117509248 := by
  decide +kernel
private theorem sourceM8 : (∑ i∈Finset.range 32,sourceMSlice (256+i))=4181769566689291392 := by
  decide +kernel
private theorem sourceM9 : (∑ i∈Finset.range 32,sourceMSlice (288+i))=4180050201045570176 := by
  decide +kernel
private theorem sourceM10 : (∑ i∈Finset.range 32,sourceMSlice (320+i))=4178144595695351936 := by
  decide +kernel
private theorem sourceM11 : (∑ i∈Finset.range 32,sourceMSlice (352+i))=4176053850147643008 := by
  decide +kernel
private theorem sourceM12 : (∑ i∈Finset.range 32,sourceMSlice (384+i))=4173779063911449728 := by
  decide +kernel
private theorem sourceM13 : (∑ i∈Finset.range 32,sourceMSlice (416+i))=4171321336495778432 := by
  decide +kernel
private theorem sourceM14 : (∑ i∈Finset.range 32,sourceMSlice (448+i))=4168681767409635456 := by
  decide +kernel
private theorem sourceM15 : (∑ i∈Finset.range 32,sourceMSlice (480+i))=4165861456162027136 := by
  decide +kernel
private theorem sourceM16 : (∑ i∈Finset.range 32,sourceMSlice (512+i))=4162861502261959808 := by
  decide +kernel
private theorem sourceM17 : (∑ i∈Finset.range 32,sourceMSlice (544+i))=4159683005218439808 := by
  decide +kernel
private theorem sourceM18 : (∑ i∈Finset.range 32,sourceMSlice (576+i))=4156327064540473472 := by
  decide +kernel
private theorem sourceM19 : (∑ i∈Finset.range 32,sourceMSlice (608+i))=4152794779737067136 := by
  decide +kernel
private theorem sourceM20 : (∑ i∈Finset.range 32,sourceMSlice (640+i))=4149087250317227136 := by
  decide +kernel
private theorem sourceM21 : (∑ i∈Finset.range 32,sourceMSlice (672+i))=4145205575789959808 := by
  decide +kernel
private theorem sourceM22 : (∑ i∈Finset.range 12,sourceMSlice (704+i))=1488702668567177672 := by
  decide +kernel

private theorem sourceM_total : fastMoment 1048575 12002605125 715 11217=93303665777925613256 := by
  have p0 : (∑ i∈Finset.range 32,sourceMSlice i)=4188687921324407936 := by simpa only [Nat.zero_add] using sourceM0
  have p1 : (∑ i∈Finset.range 64,sourceMSlice i)=8377185976981298944 := join sourceMSlice 32 32 4188687921324407936 4188498055656891008 p0 sourceM1
  have p2 : (∑ i∈Finset.range 96,sourceMSlice i)=12565299131192125312 := join sourceMSlice 64 32 8377185976981298944 4188113154210826368 p1 sourceM2
  have p3 : (∑ i∈Finset.range 128,sourceMSlice i)=16752833447687345664 := join sourceMSlice 96 32 12565299131192125312 4187534316495220352 p2 sourceM3
  have p4 : (∑ i∈Finset.range 160,sourceMSlice i)=20939596089706424960 := join sourceMSlice 128 32 16752833447687345664 4186762642019079296 p3 sourceM4
  have p5 : (∑ i∈Finset.range 192,sourceMSlice i)=25125395319997834496 := join sourceMSlice 160 32 20939596089706424960 4185799230291409536 p4 sourceM5
  have p6 : (∑ i∈Finset.range 224,sourceMSlice i)=29310040500819051904 := join sourceMSlice 192 32 25125395319997834496 4184645180821217408 p5 sourceM6
  have p7 : (∑ i∈Finset.range 256,sourceMSlice i)=33493342093936561152 := join sourceMSlice 224 32 29310040500819051904 4183301593117509248 p6 sourceM7
  have p8 : (∑ i∈Finset.range 288,sourceMSlice i)=37675111660625852544 := join sourceMSlice 256 32 33493342093936561152 4181769566689291392 p7 sourceM8
  have p9 : (∑ i∈Finset.range 320,sourceMSlice i)=41855161861671422720 := join sourceMSlice 288 32 37675111660625852544 4180050201045570176 p8 sourceM9
  have p10 : (∑ i∈Finset.range 352,sourceMSlice i)=46033306457366774656 := join sourceMSlice 320 32 41855161861671422720 4178144595695351936 p9 sourceM10
  have p11 : (∑ i∈Finset.range 384,sourceMSlice i)=50209360307514417664 := join sourceMSlice 352 32 46033306457366774656 4176053850147643008 p10 sourceM11
  have p12 : (∑ i∈Finset.range 416,sourceMSlice i)=54383139371425867392 := join sourceMSlice 384 32 50209360307514417664 4173779063911449728 p11 sourceM12
  have p13 : (∑ i∈Finset.range 448,sourceMSlice i)=58554460707921645824 := join sourceMSlice 416 32 54383139371425867392 4171321336495778432 p12 sourceM13
  have p14 : (∑ i∈Finset.range 480,sourceMSlice i)=62723142475331281280 := join sourceMSlice 448 32 58554460707921645824 4168681767409635456 p13 sourceM14
  have p15 : (∑ i∈Finset.range 512,sourceMSlice i)=66889003931493308416 := join sourceMSlice 480 32 62723142475331281280 4165861456162027136 p14 sourceM15
  have p16 : (∑ i∈Finset.range 544,sourceMSlice i)=71051865433755268224 := join sourceMSlice 512 32 66889003931493308416 4162861502261959808 p15 sourceM16
  have p17 : (∑ i∈Finset.range 576,sourceMSlice i)=75211548438973708032 := join sourceMSlice 544 32 71051865433755268224 4159683005218439808 p16 sourceM17
  have p18 : (∑ i∈Finset.range 608,sourceMSlice i)=79367875503514181504 := join sourceMSlice 576 32 75211548438973708032 4156327064540473472 p17 sourceM18
  have p19 : (∑ i∈Finset.range 640,sourceMSlice i)=83520670283251248640 := join sourceMSlice 608 32 79367875503514181504 4152794779737067136 p18 sourceM19
  have p20 : (∑ i∈Finset.range 672,sourceMSlice i)=87669757533568475776 := join sourceMSlice 640 32 83520670283251248640 4149087250317227136 p19 sourceM20
  have p21 : (∑ i∈Finset.range 704,sourceMSlice i)=91814963109358435584 := join sourceMSlice 672 32 87669757533568475776 4145205575789959808 p20 sourceM21
  have p22 : (∑ i∈Finset.range 716,sourceMSlice i)=93303665777925613256 := join sourceMSlice 704 12 91814963109358435584 1488702668567177672 p21 sourceM22
  exact p22

private def cofactorVSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastVolumeRow 1048575 11997091125 714 11212 k r

private theorem cofactorV0 : (∑ i∈Finset.range 32,cofactorVSlice (0+i))=1094785348843752 := by
  decide +kernel
private theorem cofactorV1 : (∑ i∈Finset.range 32,cofactorVSlice (32+i))=1088659486878184 := by
  decide +kernel
private theorem cofactorV2 : (∑ i∈Finset.range 32,cofactorVSlice (64+i))=1082550804732648 := by
  decide +kernel
private theorem cofactorV3 : (∑ i∈Finset.range 32,cofactorVSlice (96+i))=1076459302407144 := by
  decide +kernel
private theorem cofactorV4 : (∑ i∈Finset.range 32,cofactorVSlice (128+i))=1070384979901672 := by
  decide +kernel
private theorem cofactorV5 : (∑ i∈Finset.range 32,cofactorVSlice (160+i))=1064327837216232 := by
  decide +kernel
private theorem cofactorV6 : (∑ i∈Finset.range 32,cofactorVSlice (192+i))=1058287874350824 := by
  decide +kernel
private theorem cofactorV7 : (∑ i∈Finset.range 32,cofactorVSlice (224+i))=1052265091305448 := by
  decide +kernel
private theorem cofactorV8 : (∑ i∈Finset.range 32,cofactorVSlice (256+i))=1046259488080104 := by
  decide +kernel
private theorem cofactorV9 : (∑ i∈Finset.range 32,cofactorVSlice (288+i))=1040271064674792 := by
  decide +kernel
private theorem cofactorV10 : (∑ i∈Finset.range 32,cofactorVSlice (320+i))=1034299821089512 := by
  decide +kernel
private theorem cofactorV11 : (∑ i∈Finset.range 32,cofactorVSlice (352+i))=1028345757324264 := by
  decide +kernel
private theorem cofactorV12 : (∑ i∈Finset.range 32,cofactorVSlice (384+i))=1022408873379048 := by
  decide +kernel
private theorem cofactorV13 : (∑ i∈Finset.range 32,cofactorVSlice (416+i))=1016489169253864 := by
  decide +kernel
private theorem cofactorV14 : (∑ i∈Finset.range 32,cofactorVSlice (448+i))=1010586644948712 := by
  decide +kernel
private theorem cofactorV15 : (∑ i∈Finset.range 32,cofactorVSlice (480+i))=1004701300463592 := by
  decide +kernel
private theorem cofactorV16 : (∑ i∈Finset.range 32,cofactorVSlice (512+i))=998833135798504 := by
  decide +kernel
private theorem cofactorV17 : (∑ i∈Finset.range 32,cofactorVSlice (544+i))=992982150953448 := by
  decide +kernel
private theorem cofactorV18 : (∑ i∈Finset.range 32,cofactorVSlice (576+i))=987148345928424 := by
  decide +kernel
private theorem cofactorV19 : (∑ i∈Finset.range 32,cofactorVSlice (608+i))=981331720723432 := by
  decide +kernel
private theorem cofactorV20 : (∑ i∈Finset.range 32,cofactorVSlice (640+i))=975532275338472 := by
  decide +kernel
private theorem cofactorV21 : (∑ i∈Finset.range 32,cofactorVSlice (672+i))=969750009773544 := by
  decide +kernel
private theorem cofactorV22 : (∑ i∈Finset.range 11,cofactorVSlice (704+i))=316942930354870 := by
  decide +kernel

private theorem cofactorV_total : fastVolume 1048575 11997091125 714 11212=23013603413720486 := by
  have p0 : (∑ i∈Finset.range 32,cofactorVSlice i)=1094785348843752 := by simpa only [Nat.zero_add] using cofactorV0
  have p1 : (∑ i∈Finset.range 64,cofactorVSlice i)=2183444835721936 := join cofactorVSlice 32 32 1094785348843752 1088659486878184 p0 cofactorV1
  have p2 : (∑ i∈Finset.range 96,cofactorVSlice i)=3265995640454584 := join cofactorVSlice 64 32 2183444835721936 1082550804732648 p1 cofactorV2
  have p3 : (∑ i∈Finset.range 128,cofactorVSlice i)=4342454942861728 := join cofactorVSlice 96 32 3265995640454584 1076459302407144 p2 cofactorV3
  have p4 : (∑ i∈Finset.range 160,cofactorVSlice i)=5412839922763400 := join cofactorVSlice 128 32 4342454942861728 1070384979901672 p3 cofactorV4
  have p5 : (∑ i∈Finset.range 192,cofactorVSlice i)=6477167759979632 := join cofactorVSlice 160 32 5412839922763400 1064327837216232 p4 cofactorV5
  have p6 : (∑ i∈Finset.range 224,cofactorVSlice i)=7535455634330456 := join cofactorVSlice 192 32 6477167759979632 1058287874350824 p5 cofactorV6
  have p7 : (∑ i∈Finset.range 256,cofactorVSlice i)=8587720725635904 := join cofactorVSlice 224 32 7535455634330456 1052265091305448 p6 cofactorV7
  have p8 : (∑ i∈Finset.range 288,cofactorVSlice i)=9633980213716008 := join cofactorVSlice 256 32 8587720725635904 1046259488080104 p7 cofactorV8
  have p9 : (∑ i∈Finset.range 320,cofactorVSlice i)=10674251278390800 := join cofactorVSlice 288 32 9633980213716008 1040271064674792 p8 cofactorV9
  have p10 : (∑ i∈Finset.range 352,cofactorVSlice i)=11708551099480312 := join cofactorVSlice 320 32 10674251278390800 1034299821089512 p9 cofactorV10
  have p11 : (∑ i∈Finset.range 384,cofactorVSlice i)=12736896856804576 := join cofactorVSlice 352 32 11708551099480312 1028345757324264 p10 cofactorV11
  have p12 : (∑ i∈Finset.range 416,cofactorVSlice i)=13759305730183624 := join cofactorVSlice 384 32 12736896856804576 1022408873379048 p11 cofactorV12
  have p13 : (∑ i∈Finset.range 448,cofactorVSlice i)=14775794899437488 := join cofactorVSlice 416 32 13759305730183624 1016489169253864 p12 cofactorV13
  have p14 : (∑ i∈Finset.range 480,cofactorVSlice i)=15786381544386200 := join cofactorVSlice 448 32 14775794899437488 1010586644948712 p13 cofactorV14
  have p15 : (∑ i∈Finset.range 512,cofactorVSlice i)=16791082844849792 := join cofactorVSlice 480 32 15786381544386200 1004701300463592 p14 cofactorV15
  have p16 : (∑ i∈Finset.range 544,cofactorVSlice i)=17789915980648296 := join cofactorVSlice 512 32 16791082844849792 998833135798504 p15 cofactorV16
  have p17 : (∑ i∈Finset.range 576,cofactorVSlice i)=18782898131601744 := join cofactorVSlice 544 32 17789915980648296 992982150953448 p16 cofactorV17
  have p18 : (∑ i∈Finset.range 608,cofactorVSlice i)=19770046477530168 := join cofactorVSlice 576 32 18782898131601744 987148345928424 p17 cofactorV18
  have p19 : (∑ i∈Finset.range 640,cofactorVSlice i)=20751378198253600 := join cofactorVSlice 608 32 19770046477530168 981331720723432 p18 cofactorV19
  have p20 : (∑ i∈Finset.range 672,cofactorVSlice i)=21726910473592072 := join cofactorVSlice 640 32 20751378198253600 975532275338472 p19 cofactorV20
  have p21 : (∑ i∈Finset.range 704,cofactorVSlice i)=22696660483365616 := join cofactorVSlice 672 32 21726910473592072 969750009773544 p20 cofactorV21
  have p22 : (∑ i∈Finset.range 715,cofactorVSlice i)=23013603413720486 := join cofactorVSlice 704 11 22696660483365616 316942930354870 p21 cofactorV22
  exact p22

private def cofactorMSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastMomentRow 1048575 11997091125 714 11212 k r

private theorem cofactorM0 : (∑ i∈Finset.range 32,cofactorMSlice (0+i))=4182924294722375536 := by
  decide +kernel
private theorem cofactorM1 : (∑ i∈Finset.range 32,cofactorMSlice (32+i))=4182734516544356208 := by
  decide +kernel
private theorem cofactorM2 : (∑ i∈Finset.range 32,cofactorMSlice (64+i))=4182349792929165168 := by
  decide +kernel
private theorem cofactorM3 : (∑ i∈Finset.range 32,cofactorMSlice (96+i))=4181771223385808752 := by
  decide +kernel
private theorem cofactorM4 : (∑ i∈Finset.range 32,cofactorMSlice (128+i))=4180999907423293296 := by
  decide +kernel
private theorem cofactorM5 : (∑ i∈Finset.range 32,cofactorMSlice (160+i))=4180036944550625136 := by
  decide +kernel
private theorem cofactorM6 : (∑ i∈Finset.range 32,cofactorMSlice (192+i))=4178883434276810608 := by
  decide +kernel
private theorem cofactorM7 : (∑ i∈Finset.range 32,cofactorMSlice (224+i))=4177540476110856048 := by
  decide +kernel
private theorem cofactorM8 : (∑ i∈Finset.range 32,cofactorMSlice (256+i))=4176009169561767792 := by
  decide +kernel
private theorem cofactorM9 : (∑ i∈Finset.range 32,cofactorMSlice (288+i))=4174290614138552176 := by
  decide +kernel
private theorem cofactorM10 : (∑ i∈Finset.range 32,cofactorMSlice (320+i))=4172385909350215536 := by
  decide +kernel
private theorem cofactorM11 : (∑ i∈Finset.range 32,cofactorMSlice (352+i))=4170296154705764208 := by
  decide +kernel
private theorem cofactorM12 : (∑ i∈Finset.range 32,cofactorMSlice (384+i))=4168022449714204528 := by
  decide +kernel
private theorem cofactorM13 : (∑ i∈Finset.range 32,cofactorMSlice (416+i))=4165565893884542832 := by
  decide +kernel
private theorem cofactorM14 : (∑ i∈Finset.range 32,cofactorMSlice (448+i))=4162927586725785456 := by
  decide +kernel
private theorem cofactorM15 : (∑ i∈Finset.range 32,cofactorMSlice (480+i))=4160108627746938736 := by
  decide +kernel
private theorem cofactorM16 : (∑ i∈Finset.range 32,cofactorMSlice (512+i))=4157110116457009008 := by
  decide +kernel
private theorem cofactorM17 : (∑ i∈Finset.range 32,cofactorMSlice (544+i))=4153933152365002608 := by
  decide +kernel
private theorem cofactorM18 : (∑ i∈Finset.range 32,cofactorMSlice (576+i))=4150578834979925872 := by
  decide +kernel
private theorem cofactorM19 : (∑ i∈Finset.range 32,cofactorMSlice (608+i))=4147048263810785136 := by
  decide +kernel
private theorem cofactorM20 : (∑ i∈Finset.range 32,cofactorMSlice (640+i))=4143342538366586736 := by
  decide +kernel
private theorem cofactorM21 : (∑ i∈Finset.range 32,cofactorMSlice (672+i))=4139462758156337008 := by
  decide +kernel
private theorem cofactorM22 : (∑ i∈Finset.range 11,cofactorMSlice (704+i))=1357387391496515010 := by
  decide +kernel

private theorem cofactorM_total : fastMoment 1048575 11997091125 714 11212=93045710051403223394 := by
  have p0 : (∑ i∈Finset.range 32,cofactorMSlice i)=4182924294722375536 := by simpa only [Nat.zero_add] using cofactorM0
  have p1 : (∑ i∈Finset.range 64,cofactorMSlice i)=8365658811266731744 := join cofactorMSlice 32 32 4182924294722375536 4182734516544356208 p0 cofactorM1
  have p2 : (∑ i∈Finset.range 96,cofactorMSlice i)=12548008604195896912 := join cofactorMSlice 64 32 8365658811266731744 4182349792929165168 p1 cofactorM2
  have p3 : (∑ i∈Finset.range 128,cofactorMSlice i)=16729779827581705664 := join cofactorMSlice 96 32 12548008604195896912 4181771223385808752 p2 cofactorM3
  have p4 : (∑ i∈Finset.range 160,cofactorMSlice i)=20910779735004998960 := join cofactorMSlice 128 32 16729779827581705664 4180999907423293296 p3 cofactorM4
  have p5 : (∑ i∈Finset.range 192,cofactorMSlice i)=25090816679555624096 := join cofactorMSlice 160 32 20910779735004998960 4180036944550625136 p4 cofactorM5
  have p6 : (∑ i∈Finset.range 224,cofactorMSlice i)=29269700113832434704 := join cofactorMSlice 192 32 25090816679555624096 4178883434276810608 p5 cofactorM6
  have p7 : (∑ i∈Finset.range 256,cofactorMSlice i)=33447240589943290752 := join cofactorMSlice 224 32 29269700113832434704 4177540476110856048 p6 cofactorM7
  have p8 : (∑ i∈Finset.range 288,cofactorMSlice i)=37623249759505058544 := join cofactorMSlice 256 32 33447240589943290752 4176009169561767792 p7 cofactorM8
  have p9 : (∑ i∈Finset.range 320,cofactorMSlice i)=41797540373643610720 := join cofactorMSlice 288 32 37623249759505058544 4174290614138552176 p8 cofactorM9
  have p10 : (∑ i∈Finset.range 352,cofactorMSlice i)=45969926282993826256 := join cofactorMSlice 320 32 41797540373643610720 4172385909350215536 p9 cofactorM10
  have p11 : (∑ i∈Finset.range 384,cofactorMSlice i)=50140222437699590464 := join cofactorMSlice 352 32 45969926282993826256 4170296154705764208 p10 cofactorM11
  have p12 : (∑ i∈Finset.range 416,cofactorMSlice i)=54308244887413794992 := join cofactorMSlice 384 32 50140222437699590464 4168022449714204528 p11 cofactorM12
  have p13 : (∑ i∈Finset.range 448,cofactorMSlice i)=58473810781298337824 := join cofactorMSlice 416 32 54308244887413794992 4165565893884542832 p12 cofactorM13
  have p14 : (∑ i∈Finset.range 480,cofactorMSlice i)=62636738368024123280 := join cofactorMSlice 448 32 58473810781298337824 4162927586725785456 p13 cofactorM14
  have p15 : (∑ i∈Finset.range 512,cofactorMSlice i)=66796846995771062016 := join cofactorMSlice 480 32 62636738368024123280 4160108627746938736 p14 cofactorM15
  have p16 : (∑ i∈Finset.range 544,cofactorMSlice i)=70953957112228071024 := join cofactorMSlice 512 32 66796846995771062016 4157110116457009008 p15 cofactorM16
  have p17 : (∑ i∈Finset.range 576,cofactorMSlice i)=75107890264593073632 := join cofactorMSlice 544 32 70953957112228071024 4153933152365002608 p16 cofactorM17
  have p18 : (∑ i∈Finset.range 608,cofactorMSlice i)=79258469099572999504 := join cofactorMSlice 576 32 75107890264593073632 4150578834979925872 p17 cofactorM18
  have p19 : (∑ i∈Finset.range 640,cofactorMSlice i)=83405517363383784640 := join cofactorMSlice 608 32 79258469099572999504 4147048263810785136 p18 cofactorM19
  have p20 : (∑ i∈Finset.range 672,cofactorMSlice i)=87548859901750371376 := join cofactorMSlice 640 32 83405517363383784640 4143342538366586736 p19 cofactorM20
  have p21 : (∑ i∈Finset.range 704,cofactorMSlice i)=91688322659906708384 := join cofactorMSlice 672 32 87548859901750371376 4139462758156337008 p20 cofactorM21
  have p22 : (∑ i∈Finset.range 715,cofactorMSlice i)=93045710051403223394 := join cofactorMSlice 704 11 91688322659906708384 1357387391496515010 p21 cofactorM22
  exact p22

private def primaryMSlice (k : ℕ) : ℕ := let n := 4006-k
  basic k n+(if k+1≤715 then basic (k+1) n else 0)+
    (if k+2≤715 then high k n (715-k+1-2) else 0)

private theorem primaryM0 : (∑ i∈Finset.range 32,primaryMSlice (0+i))=1752315809080 := by
  decide +kernel
private theorem primaryM1 : (∑ i∈Finset.range 32,primaryMSlice (32+i))=1713761256504 := by
  decide +kernel
private theorem primaryM2 : (∑ i∈Finset.range 32,primaryMSlice (64+i))=1675645745976 := by
  decide +kernel
private theorem primaryM3 : (∑ i∈Finset.range 32,primaryMSlice (96+i))=1637968228920 := by
  decide +kernel
private theorem primaryM4 : (∑ i∈Finset.range 32,primaryMSlice (128+i))=1600727656760 := by
  decide +kernel
private theorem primaryM5 : (∑ i∈Finset.range 32,primaryMSlice (160+i))=1563922980920 := by
  decide +kernel
private theorem primaryM6 : (∑ i∈Finset.range 32,primaryMSlice (192+i))=1527553152824 := by
  decide +kernel
private theorem primaryM7 : (∑ i∈Finset.range 32,primaryMSlice (224+i))=1491617123896 := by
  decide +kernel
private theorem primaryM8 : (∑ i∈Finset.range 32,primaryMSlice (256+i))=1456113845560 := by
  decide +kernel
private theorem primaryM9 : (∑ i∈Finset.range 32,primaryMSlice (288+i))=1421042269240 := by
  decide +kernel
private theorem primaryM10 : (∑ i∈Finset.range 32,primaryMSlice (320+i))=1386401346360 := by
  decide +kernel
private theorem primaryM11 : (∑ i∈Finset.range 32,primaryMSlice (352+i))=1352190028344 := by
  decide +kernel
private theorem primaryM12 : (∑ i∈Finset.range 32,primaryMSlice (384+i))=1318407266616 := by
  decide +kernel
private theorem primaryM13 : (∑ i∈Finset.range 32,primaryMSlice (416+i))=1285052012600 := by
  decide +kernel
private theorem primaryM14 : (∑ i∈Finset.range 32,primaryMSlice (448+i))=1252123217720 := by
  decide +kernel
private theorem primaryM15 : (∑ i∈Finset.range 32,primaryMSlice (480+i))=1219619833400 := by
  decide +kernel
private theorem primaryM16 : (∑ i∈Finset.range 32,primaryMSlice (512+i))=1187540811064 := by
  decide +kernel
private theorem primaryM17 : (∑ i∈Finset.range 32,primaryMSlice (544+i))=1155885102136 := by
  decide +kernel
private theorem primaryM18 : (∑ i∈Finset.range 32,primaryMSlice (576+i))=1124651658040 := by
  decide +kernel
private theorem primaryM19 : (∑ i∈Finset.range 32,primaryMSlice (608+i))=1093839430200 := by
  decide +kernel
private theorem primaryM20 : (∑ i∈Finset.range 32,primaryMSlice (640+i))=1063447370040 := by
  decide +kernel
private theorem primaryM21 : (∑ i∈Finset.range 32,primaryMSlice (672+i))=1033474428984 := by
  decide +kernel
private theorem primaryM22 : (∑ i∈Finset.range 12,primaryMSlice (704+i))=364164240101 := by
  decide +kernel

private theorem primaryM_total : localMoment 4006 715=30677464815285 := by
  have p0 : (∑ i∈Finset.range 32,primaryMSlice i)=1752315809080 := by simpa only [Nat.zero_add] using primaryM0
  have p1 : (∑ i∈Finset.range 64,primaryMSlice i)=3466077065584 := join primaryMSlice 32 32 1752315809080 1713761256504 p0 primaryM1
  have p2 : (∑ i∈Finset.range 96,primaryMSlice i)=5141722811560 := join primaryMSlice 64 32 3466077065584 1675645745976 p1 primaryM2
  have p3 : (∑ i∈Finset.range 128,primaryMSlice i)=6779691040480 := join primaryMSlice 96 32 5141722811560 1637968228920 p2 primaryM3
  have p4 : (∑ i∈Finset.range 160,primaryMSlice i)=8380418697240 := join primaryMSlice 128 32 6779691040480 1600727656760 p3 primaryM4
  have p5 : (∑ i∈Finset.range 192,primaryMSlice i)=9944341678160 := join primaryMSlice 160 32 8380418697240 1563922980920 p4 primaryM5
  have p6 : (∑ i∈Finset.range 224,primaryMSlice i)=11471894830984 := join primaryMSlice 192 32 9944341678160 1527553152824 p5 primaryM6
  have p7 : (∑ i∈Finset.range 256,primaryMSlice i)=12963511954880 := join primaryMSlice 224 32 11471894830984 1491617123896 p6 primaryM7
  have p8 : (∑ i∈Finset.range 288,primaryMSlice i)=14419625800440 := join primaryMSlice 256 32 12963511954880 1456113845560 p7 primaryM8
  have p9 : (∑ i∈Finset.range 320,primaryMSlice i)=15840668069680 := join primaryMSlice 288 32 14419625800440 1421042269240 p8 primaryM9
  have p10 : (∑ i∈Finset.range 352,primaryMSlice i)=17227069416040 := join primaryMSlice 320 32 15840668069680 1386401346360 p9 primaryM10
  have p11 : (∑ i∈Finset.range 384,primaryMSlice i)=18579259444384 := join primaryMSlice 352 32 17227069416040 1352190028344 p10 primaryM11
  have p12 : (∑ i∈Finset.range 416,primaryMSlice i)=19897666711000 := join primaryMSlice 384 32 18579259444384 1318407266616 p11 primaryM12
  have p13 : (∑ i∈Finset.range 448,primaryMSlice i)=21182718723600 := join primaryMSlice 416 32 19897666711000 1285052012600 p12 primaryM13
  have p14 : (∑ i∈Finset.range 480,primaryMSlice i)=22434841941320 := join primaryMSlice 448 32 21182718723600 1252123217720 p13 primaryM14
  have p15 : (∑ i∈Finset.range 512,primaryMSlice i)=23654461774720 := join primaryMSlice 480 32 22434841941320 1219619833400 p14 primaryM15
  have p16 : (∑ i∈Finset.range 544,primaryMSlice i)=24842002585784 := join primaryMSlice 512 32 23654461774720 1187540811064 p15 primaryM16
  have p17 : (∑ i∈Finset.range 576,primaryMSlice i)=25997887687920 := join primaryMSlice 544 32 24842002585784 1155885102136 p16 primaryM17
  have p18 : (∑ i∈Finset.range 608,primaryMSlice i)=27122539345960 := join primaryMSlice 576 32 25997887687920 1124651658040 p17 primaryM18
  have p19 : (∑ i∈Finset.range 640,primaryMSlice i)=28216378776160 := join primaryMSlice 608 32 27122539345960 1093839430200 p18 primaryM19
  have p20 : (∑ i∈Finset.range 672,primaryMSlice i)=29279826146200 := join primaryMSlice 640 32 28216378776160 1063447370040 p19 primaryM20
  have p21 : (∑ i∈Finset.range 704,primaryMSlice i)=30313300575184 := join primaryMSlice 672 32 29279826146200 1033474428984 p20 primaryM21
  have p22 : (∑ i∈Finset.range 716,primaryMSlice i)=30677464815285 := join primaryMSlice 704 12 30313300575184 364164240101 p21 primaryM22
  exact p22

private def auxMSlice (k : ℕ) : ℕ := let n := 4004-k
  basic k n+(if k+1≤714 then basic (k+1) n else 0)+
    (if k+2≤714 then high k n (714-k+1-2) else 0)

private theorem auxM0 : (∑ i∈Finset.range 32,auxMSlice (0+i))=1749297153704 := by
  decide +kernel
private theorem auxM1 : (∑ i∈Finset.range 32,auxMSlice (32+i))=1710787008936 := by
  decide +kernel
private theorem auxM2 : (∑ i∈Finset.range 32,auxMSlice (64+i))=1672715644072 := by
  decide +kernel
private theorem auxM3 : (∑ i∈Finset.range 32,auxMSlice (96+i))=1635082010536 := by
  decide +kernel
private theorem auxM4 : (∑ i∈Finset.range 32,auxMSlice (128+i))=1597885059752 := by
  decide +kernel
private theorem auxM5 : (∑ i∈Finset.range 32,auxMSlice (160+i))=1561123743144 := by
  decide +kernel
private theorem auxM6 : (∑ i∈Finset.range 32,auxMSlice (192+i))=1524797012136 := by
  decide +kernel
private theorem auxM7 : (∑ i∈Finset.range 32,auxMSlice (224+i))=1488903818152 := by
  decide +kernel
private theorem auxM8 : (∑ i∈Finset.range 32,auxMSlice (256+i))=1453443112616 := by
  decide +kernel
private theorem auxM9 : (∑ i∈Finset.range 32,auxMSlice (288+i))=1418413846952 := by
  decide +kernel
private theorem auxM10 : (∑ i∈Finset.range 32,auxMSlice (320+i))=1383814972584 := by
  decide +kernel
private theorem auxM11 : (∑ i∈Finset.range 32,auxMSlice (352+i))=1349645440936 := by
  decide +kernel
private theorem auxM12 : (∑ i∈Finset.range 32,auxMSlice (384+i))=1315904203432 := by
  decide +kernel
private theorem auxM13 : (∑ i∈Finset.range 32,auxMSlice (416+i))=1282590211496 := by
  decide +kernel
private theorem auxM14 : (∑ i∈Finset.range 32,auxMSlice (448+i))=1249702416552 := by
  decide +kernel
private theorem auxM15 : (∑ i∈Finset.range 32,auxMSlice (480+i))=1217239770024 := by
  decide +kernel
private theorem auxM16 : (∑ i∈Finset.range 32,auxMSlice (512+i))=1185201223336 := by
  decide +kernel
private theorem auxM17 : (∑ i∈Finset.range 32,auxMSlice (544+i))=1153585727912 := by
  decide +kernel
private theorem auxM18 : (∑ i∈Finset.range 32,auxMSlice (576+i))=1122392235176 := by
  decide +kernel
private theorem auxM19 : (∑ i∈Finset.range 32,auxMSlice (608+i))=1091619696552 := by
  decide +kernel
private theorem auxM20 : (∑ i∈Finset.range 32,auxMSlice (640+i))=1061267063464 := by
  decide +kernel
private theorem auxM21 : (∑ i∈Finset.range 32,auxMSlice (672+i))=1031333287336 := by
  decide +kernel
private theorem auxM22 : (∑ i∈Finset.range 11,auxMSlice (704+i))=331954772490 := by
  decide +kernel

private theorem auxM_total : localMoment 4004 714=30588699431290 := by
  have p0 : (∑ i∈Finset.range 32,auxMSlice i)=1749297153704 := by simpa only [Nat.zero_add] using auxM0
  have p1 : (∑ i∈Finset.range 64,auxMSlice i)=3460084162640 := join auxMSlice 32 32 1749297153704 1710787008936 p0 auxM1
  have p2 : (∑ i∈Finset.range 96,auxMSlice i)=5132799806712 := join auxMSlice 64 32 3460084162640 1672715644072 p1 auxM2
  have p3 : (∑ i∈Finset.range 128,auxMSlice i)=6767881817248 := join auxMSlice 96 32 5132799806712 1635082010536 p2 auxM3
  have p4 : (∑ i∈Finset.range 160,auxMSlice i)=8365766877000 := join auxMSlice 128 32 6767881817248 1597885059752 p3 auxM4
  have p5 : (∑ i∈Finset.range 192,auxMSlice i)=9926890620144 := join auxMSlice 160 32 8365766877000 1561123743144 p4 auxM5
  have p6 : (∑ i∈Finset.range 224,auxMSlice i)=11451687632280 := join auxMSlice 192 32 9926890620144 1524797012136 p5 auxM6
  have p7 : (∑ i∈Finset.range 256,auxMSlice i)=12940591450432 := join auxMSlice 224 32 11451687632280 1488903818152 p6 auxM7
  have p8 : (∑ i∈Finset.range 288,auxMSlice i)=14394034563048 := join auxMSlice 256 32 12940591450432 1453443112616 p7 auxM8
  have p9 : (∑ i∈Finset.range 320,auxMSlice i)=15812448410000 := join auxMSlice 288 32 14394034563048 1418413846952 p8 auxM9
  have p10 : (∑ i∈Finset.range 352,auxMSlice i)=17196263382584 := join auxMSlice 320 32 15812448410000 1383814972584 p9 auxM10
  have p11 : (∑ i∈Finset.range 384,auxMSlice i)=18545908823520 := join auxMSlice 352 32 17196263382584 1349645440936 p10 auxM11
  have p12 : (∑ i∈Finset.range 416,auxMSlice i)=19861813026952 := join auxMSlice 384 32 18545908823520 1315904203432 p11 auxM12
  have p13 : (∑ i∈Finset.range 448,auxMSlice i)=21144403238448 := join auxMSlice 416 32 19861813026952 1282590211496 p12 auxM13
  have p14 : (∑ i∈Finset.range 480,auxMSlice i)=22394105655000 := join auxMSlice 448 32 21144403238448 1249702416552 p13 auxM14
  have p15 : (∑ i∈Finset.range 512,auxMSlice i)=23611345425024 := join auxMSlice 480 32 22394105655000 1217239770024 p14 auxM15
  have p16 : (∑ i∈Finset.range 544,auxMSlice i)=24796546648360 := join auxMSlice 512 32 23611345425024 1185201223336 p15 auxM16
  have p17 : (∑ i∈Finset.range 576,auxMSlice i)=25950132376272 := join auxMSlice 544 32 24796546648360 1153585727912 p16 auxM17
  have p18 : (∑ i∈Finset.range 608,auxMSlice i)=27072524611448 := join auxMSlice 576 32 25950132376272 1122392235176 p17 auxM18
  have p19 : (∑ i∈Finset.range 640,auxMSlice i)=28164144308000 := join auxMSlice 608 32 27072524611448 1091619696552 p18 auxM19
  have p20 : (∑ i∈Finset.range 672,auxMSlice i)=29225411371464 := join auxMSlice 640 32 28164144308000 1061267063464 p19 auxM20
  have p21 : (∑ i∈Finset.range 704,auxMSlice i)=30256744658800 := join auxMSlice 672 32 29225411371464 1031333287336 p20 auxM21
  have p22 : (∑ i∈Finset.range 715,auxMSlice i)=30588699431290 := join auxMSlice 704 11 30256744658800 331954772490 p21 auxM22
  exact p22


attribute [local irreducible] volume moment rankKerD localMoment

private theorem ranks :
    rankKerD 4006 715=10520741091 ∧ rankKerD 4004 714=10496360875 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq,←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def literalTicket (q T H : ℕ) : Prop :=
  2097152*(10520741091*(T+1)+414369*(T+715*H+1))+
    (T-H+1)*23013603413720486+q*93303665777925613256+2097152*(q*30588699431290) <
  (T+1)*23065604825553763+2097152*(10496360875*(T-H+1))+
    q*93045710051403223394+2097152*(q*30677464815285)

private theorem literal_one (H : ℕ) (lo : 5≤H) (hi : H≤106) : literalTicket 1 41956139 H := by
  unfold literalTicket
  omega

private theorem literal_two (H : ℕ) (lo : 10≤H) (hi : H≤212) : literalTicket 2 83912379 H := by
  unfold literalTicket
  omega

theorem actual_arithmetic (q H : ℕ) (hq : q=1 ∨ q=2) (lo : 5*q≤H) (hi : H≤106*q) :
    Arithmetic 2097152 1048575 W0 factorMin 4006 715 103 11217 q (seed q) H := by
  unfold Arithmetic
  rw [show W0-factorMin=11997091125 by decide,show 715-1=714 by decide,
    show 11217-5=11212 by decide,show 4006-2=4004 by decide]
  rw [fastVolume_eq _ _ _ _ (by decide),fastVolume_eq _ _ _ _ (by decide),
    fastMoment_eq _ _ _ _ (by decide),fastMoment_eq _ _ _ _ (by decide),
    sourceV_total,sourceM_total,cofactorV_total,cofactorM_total,
    primaryM_total,auxM_total,ranks.1,ranks.2]
  rw [show feeRows 4006 715 103 11217= 414369 by decide]
  rcases hq with rfl|rfl
  · exact literal_one H lo hi
  · exact literal_two H lo hi

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
