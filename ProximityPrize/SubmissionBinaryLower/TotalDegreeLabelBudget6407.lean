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

abbrev W0 : ℕ := 12001972839
abbrev factorMin : ℕ := 5515000
def seed (q : ℕ) : ℕ := if q=1 then 26000000 else 52000000

private theorem join (f : ℕ→ℕ) (a b u v : ℕ)
    (left : (∑ i∈Finset.range a,f i)=u)
    (right : (∑ i∈Finset.range b,f (a+i))=v) :
    (∑ i∈Finset.range (a+b),f i)=u+v := by
  rw [Finset.sum_range_add,left,right]

private def sourceVSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastVolumeRow 1048575 12001972839 715 11217 k r
private theorem sourceV0 : (∑ i∈Finset.range 32,sourceVSlice (0+i))=1095679333062472 := by
  decide +kernel
private theorem sourceV1 : (∑ i∈Finset.range 32,sourceVSlice (32+i))=1089550971661896 := by
  decide +kernel
private theorem sourceV2 : (∑ i∈Finset.range 32,sourceVSlice (64+i))=1083439790081352 := by
  decide +kernel
private theorem sourceV3 : (∑ i∈Finset.range 32,sourceVSlice (96+i))=1077345788320840 := by
  decide +kernel
private theorem sourceV4 : (∑ i∈Finset.range 32,sourceVSlice (128+i))=1071268966380360 := by
  decide +kernel
private theorem sourceV5 : (∑ i∈Finset.range 32,sourceVSlice (160+i))=1065209324259912 := by
  decide +kernel
private theorem sourceV6 : (∑ i∈Finset.range 32,sourceVSlice (192+i))=1059166861959496 := by
  decide +kernel
private theorem sourceV7 : (∑ i∈Finset.range 32,sourceVSlice (224+i))=1053141579479112 := by
  decide +kernel
private theorem sourceV8 : (∑ i∈Finset.range 32,sourceVSlice (256+i))=1047133476818760 := by
  decide +kernel
private theorem sourceV9 : (∑ i∈Finset.range 32,sourceVSlice (288+i))=1041142553978440 := by
  decide +kernel
private theorem sourceV10 : (∑ i∈Finset.range 32,sourceVSlice (320+i))=1035168810958152 := by
  decide +kernel
private theorem sourceV11 : (∑ i∈Finset.range 32,sourceVSlice (352+i))=1029212247757896 := by
  decide +kernel
private theorem sourceV12 : (∑ i∈Finset.range 32,sourceVSlice (384+i))=1023272864377672 := by
  decide +kernel
private theorem sourceV13 : (∑ i∈Finset.range 32,sourceVSlice (416+i))=1017350660817480 := by
  decide +kernel
private theorem sourceV14 : (∑ i∈Finset.range 32,sourceVSlice (448+i))=1011445637077320 := by
  decide +kernel
private theorem sourceV15 : (∑ i∈Finset.range 32,sourceVSlice (480+i))=1005557793157192 := by
  decide +kernel
private theorem sourceV16 : (∑ i∈Finset.range 32,sourceVSlice (512+i))=999687129057096 := by
  decide +kernel
private theorem sourceV17 : (∑ i∈Finset.range 32,sourceVSlice (544+i))=993833644777032 := by
  decide +kernel
private theorem sourceV18 : (∑ i∈Finset.range 32,sourceVSlice (576+i))=987997340317000 := by
  decide +kernel
private theorem sourceV19 : (∑ i∈Finset.range 32,sourceVSlice (608+i))=982178215677000 := by
  decide +kernel
private theorem sourceV20 : (∑ i∈Finset.range 32,sourceVSlice (640+i))=976376270857032 := by
  decide +kernel
private theorem sourceV21 : (∑ i∈Finset.range 32,sourceVSlice (672+i))=970591505857096 := by
  decide +kernel
private theorem sourceV22 : (∑ i∈Finset.range 12,sourceVSlice (704+i))=347397353657174 := by
  decide +kernel

private theorem sourceV_total : fastVolume 1048575 12001972839 715 11217=23063148120347782 := by
  have p0 : (∑ i∈Finset.range 32,sourceVSlice i)=1095679333062472 := by simpa only [Nat.zero_add] using sourceV0
  have p1 : (∑ i∈Finset.range 64,sourceVSlice i)=2185230304724368 := join sourceVSlice 32 32 1095679333062472 1089550971661896 p0 sourceV1
  have p2 : (∑ i∈Finset.range 96,sourceVSlice i)=3268670094805720 := join sourceVSlice 64 32 2185230304724368 1083439790081352 p1 sourceV2
  have p3 : (∑ i∈Finset.range 128,sourceVSlice i)=4346015883126560 := join sourceVSlice 96 32 3268670094805720 1077345788320840 p2 sourceV3
  have p4 : (∑ i∈Finset.range 160,sourceVSlice i)=5417284849506920 := join sourceVSlice 128 32 4346015883126560 1071268966380360 p3 sourceV4
  have p5 : (∑ i∈Finset.range 192,sourceVSlice i)=6482494173766832 := join sourceVSlice 160 32 5417284849506920 1065209324259912 p4 sourceV5
  have p6 : (∑ i∈Finset.range 224,sourceVSlice i)=7541661035726328 := join sourceVSlice 192 32 6482494173766832 1059166861959496 p5 sourceV6
  have p7 : (∑ i∈Finset.range 256,sourceVSlice i)=8594802615205440 := join sourceVSlice 224 32 7541661035726328 1053141579479112 p6 sourceV7
  have p8 : (∑ i∈Finset.range 288,sourceVSlice i)=9641936092024200 := join sourceVSlice 256 32 8594802615205440 1047133476818760 p7 sourceV8
  have p9 : (∑ i∈Finset.range 320,sourceVSlice i)=10683078646002640 := join sourceVSlice 288 32 9641936092024200 1041142553978440 p8 sourceV9
  have p10 : (∑ i∈Finset.range 352,sourceVSlice i)=11718247456960792 := join sourceVSlice 320 32 10683078646002640 1035168810958152 p9 sourceV10
  have p11 : (∑ i∈Finset.range 384,sourceVSlice i)=12747459704718688 := join sourceVSlice 352 32 11718247456960792 1029212247757896 p10 sourceV11
  have p12 : (∑ i∈Finset.range 416,sourceVSlice i)=13770732569096360 := join sourceVSlice 384 32 12747459704718688 1023272864377672 p11 sourceV12
  have p13 : (∑ i∈Finset.range 448,sourceVSlice i)=14788083229913840 := join sourceVSlice 416 32 13770732569096360 1017350660817480 p12 sourceV13
  have p14 : (∑ i∈Finset.range 480,sourceVSlice i)=15799528866991160 := join sourceVSlice 448 32 14788083229913840 1011445637077320 p13 sourceV14
  have p15 : (∑ i∈Finset.range 512,sourceVSlice i)=16805086660148352 := join sourceVSlice 480 32 15799528866991160 1005557793157192 p14 sourceV15
  have p16 : (∑ i∈Finset.range 544,sourceVSlice i)=17804773789205448 := join sourceVSlice 512 32 16805086660148352 999687129057096 p15 sourceV16
  have p17 : (∑ i∈Finset.range 576,sourceVSlice i)=18798607433982480 := join sourceVSlice 544 32 17804773789205448 993833644777032 p16 sourceV17
  have p18 : (∑ i∈Finset.range 608,sourceVSlice i)=19786604774299480 := join sourceVSlice 576 32 18798607433982480 987997340317000 p17 sourceV18
  have p19 : (∑ i∈Finset.range 640,sourceVSlice i)=20768782989976480 := join sourceVSlice 608 32 19786604774299480 982178215677000 p18 sourceV19
  have p20 : (∑ i∈Finset.range 672,sourceVSlice i)=21745159260833512 := join sourceVSlice 640 32 20768782989976480 976376270857032 p19 sourceV20
  have p21 : (∑ i∈Finset.range 704,sourceVSlice i)=22715750766690608 := join sourceVSlice 672 32 21745159260833512 970591505857096 p20 sourceV21
  have p22 : (∑ i∈Finset.range 716,sourceVSlice i)=23063148120347782 := join sourceVSlice 704 12 22715750766690608 347397353657174 p21 sourceV22
  exact p22

private def sourceMSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastMomentRow 1048575 12001972839 715 11217 k r
private theorem sourceM0 : (∑ i∈Finset.range 32,sourceMSlice (0+i))=4188051426849025088 := by
  decide +kernel
private theorem sourceM1 : (∑ i∈Finset.range 32,sourceMSlice (32+i))=4187861571217151552 := by
  decide +kernel
private theorem sourceM2 : (∑ i∈Finset.range 32,sourceMSlice (64+i))=4187476690166104128 := by
  decide +kernel
private theorem sourceM3 : (∑ i∈Finset.range 32,sourceMSlice (96+i))=4186897883204889152 := by
  decide +kernel
private theorem sourceM4 : (∑ i∈Finset.range 32,sourceMSlice (128+i))=4186126249842512960 := by
  decide +kernel
private theorem sourceM5 : (∑ i∈Finset.range 32,sourceMSlice (160+i))=4185162889587981888 := by
  decide +kernel
private theorem sourceM6 : (∑ i∈Finset.range 32,sourceMSlice (192+i))=4184008901950302272 := by
  decide +kernel
private theorem sourceM7 : (∑ i∈Finset.range 32,sourceMSlice (224+i))=4182665386438480448 := by
  decide +kernel
private theorem sourceM8 : (∑ i∈Finset.range 32,sourceMSlice (256+i))=4181133442561522752 := by
  decide +kernel
private theorem sourceM9 : (∑ i∈Finset.range 32,sourceMSlice (288+i))=4179414169828435520 := by
  decide +kernel
private theorem sourceM10 : (∑ i∈Finset.range 32,sourceMSlice (320+i))=4177508667748225088 := by
  decide +kernel
private theorem sourceM11 : (∑ i∈Finset.range 32,sourceMSlice (352+i))=4175418035829897792 := by
  decide +kernel
private theorem sourceM12 : (∑ i∈Finset.range 32,sourceMSlice (384+i))=4173143373582459968 := by
  decide +kernel
private theorem sourceM13 : (∑ i∈Finset.range 32,sourceMSlice (416+i))=4170685780514917952 := by
  decide +kernel
private theorem sourceM14 : (∑ i∈Finset.range 32,sourceMSlice (448+i))=4168046356136278080 := by
  decide +kernel
private theorem sourceM15 : (∑ i∈Finset.range 32,sourceMSlice (480+i))=4165226199955546688 := by
  decide +kernel
private theorem sourceM16 : (∑ i∈Finset.range 32,sourceMSlice (512+i))=4162226411481730112 := by
  decide +kernel
private theorem sourceM17 : (∑ i∈Finset.range 32,sourceMSlice (544+i))=4159048090223834688 := by
  decide +kernel
private theorem sourceM18 : (∑ i∈Finset.range 32,sourceMSlice (576+i))=4155692335690866752 := by
  decide +kernel
private theorem sourceM19 : (∑ i∈Finset.range 32,sourceMSlice (608+i))=4152160247391832640 := by
  decide +kernel
private theorem sourceM20 : (∑ i∈Finset.range 32,sourceMSlice (640+i))=4148452924835738688 := by
  decide +kernel
private theorem sourceM21 : (∑ i∈Finset.range 32,sourceMSlice (672+i))=4144571467531591232 := by
  decide +kernel
private theorem sourceM22 : (∑ i∈Finset.range 12,sourceMSlice (704+i))=1488474840046573070 := by
  decide +kernel

private theorem sourceM_total : fastMoment 1048575 12001972839 715 11217=93289453342615898510 := by
  have p0 : (∑ i∈Finset.range 32,sourceMSlice i)=4188051426849025088 := by simpa only [Nat.zero_add] using sourceM0
  have p1 : (∑ i∈Finset.range 64,sourceMSlice i)=8375912998066176640 := join sourceMSlice 32 32 4188051426849025088 4187861571217151552 p0 sourceM1
  have p2 : (∑ i∈Finset.range 96,sourceMSlice i)=12563389688232280768 := join sourceMSlice 64 32 8375912998066176640 4187476690166104128 p1 sourceM2
  have p3 : (∑ i∈Finset.range 128,sourceMSlice i)=16750287571437169920 := join sourceMSlice 96 32 12563389688232280768 4186897883204889152 p2 sourceM3
  have p4 : (∑ i∈Finset.range 160,sourceMSlice i)=20936413821279682880 := join sourceMSlice 128 32 16750287571437169920 4186126249842512960 p3 sourceM4
  have p5 : (∑ i∈Finset.range 192,sourceMSlice i)=25121576710867664768 := join sourceMSlice 160 32 20936413821279682880 4185162889587981888 p4 sourceM5
  have p6 : (∑ i∈Finset.range 224,sourceMSlice i)=29305585612817967040 := join sourceMSlice 192 32 25121576710867664768 4184008901950302272 p5 sourceM6
  have p7 : (∑ i∈Finset.range 256,sourceMSlice i)=33488250999256447488 := join sourceMSlice 224 32 29305585612817967040 4182665386438480448 p6 sourceM7
  have p8 : (∑ i∈Finset.range 288,sourceMSlice i)=37669384441817970240 := join sourceMSlice 256 32 33488250999256447488 4181133442561522752 p7 sourceM8
  have p9 : (∑ i∈Finset.range 320,sourceMSlice i)=41848798611646405760 := join sourceMSlice 288 32 37669384441817970240 4179414169828435520 p8 sourceM9
  have p10 : (∑ i∈Finset.range 352,sourceMSlice i)=46026307279394630848 := join sourceMSlice 320 32 41848798611646405760 4177508667748225088 p9 sourceM10
  have p11 : (∑ i∈Finset.range 384,sourceMSlice i)=50201725315224528640 := join sourceMSlice 352 32 46026307279394630848 4175418035829897792 p10 sourceM11
  have p12 : (∑ i∈Finset.range 416,sourceMSlice i)=54374868688806988608 := join sourceMSlice 384 32 50201725315224528640 4173143373582459968 p11 sourceM12
  have p13 : (∑ i∈Finset.range 448,sourceMSlice i)=58545554469321906560 := join sourceMSlice 416 32 54374868688806988608 4170685780514917952 p12 sourceM13
  have p14 : (∑ i∈Finset.range 480,sourceMSlice i)=62713600825458184640 := join sourceMSlice 448 32 58545554469321906560 4168046356136278080 p13 sourceM14
  have p15 : (∑ i∈Finset.range 512,sourceMSlice i)=66878827025413731328 := join sourceMSlice 480 32 62713600825458184640 4165226199955546688 p14 sourceM15
  have p16 : (∑ i∈Finset.range 544,sourceMSlice i)=71041053436895461440 := join sourceMSlice 512 32 66878827025413731328 4162226411481730112 p15 sourceM16
  have p17 : (∑ i∈Finset.range 576,sourceMSlice i)=75200101527119296128 := join sourceMSlice 544 32 71041053436895461440 4159048090223834688 p16 sourceM17
  have p18 : (∑ i∈Finset.range 608,sourceMSlice i)=79355793862810162880 := join sourceMSlice 576 32 75200101527119296128 4155692335690866752 p17 sourceM18
  have p19 : (∑ i∈Finset.range 640,sourceMSlice i)=83507954110201995520 := join sourceMSlice 608 32 79355793862810162880 4152160247391832640 p18 sourceM19
  have p20 : (∑ i∈Finset.range 672,sourceMSlice i)=87656407035037734208 := join sourceMSlice 640 32 83507954110201995520 4148452924835738688 p19 sourceM20
  have p21 : (∑ i∈Finset.range 704,sourceMSlice i)=91800978502569325440 := join sourceMSlice 672 32 87656407035037734208 4144571467531591232 p20 sourceM21
  have p22 : (∑ i∈Finset.range 716,sourceMSlice i)=93289453342615898510 := join sourceMSlice 704 12 91800978502569325440 1488474840046573070 p21 sourceM22
  exact p22

private def cofactorVSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastVolumeRow 1048575 11996457839 714 11212 k r
private theorem cofactorV0 : (∑ i∈Finset.range 32,cofactorVSlice (0+i))=1094671889323992 := by
  decide +kernel
private theorem cofactorV1 : (∑ i∈Finset.range 32,cofactorVSlice (32+i))=1088546351600856 := by
  decide +kernel
private theorem cofactorV2 : (∑ i∈Finset.range 32,cofactorVSlice (64+i))=1082437993697752 := by
  decide +kernel
private theorem cofactorV3 : (∑ i∈Finset.range 32,cofactorVSlice (96+i))=1076346815614680 := by
  decide +kernel
private theorem cofactorV4 : (∑ i∈Finset.range 32,cofactorVSlice (128+i))=1070272817351640 := by
  decide +kernel
private theorem cofactorV5 : (∑ i∈Finset.range 32,cofactorVSlice (160+i))=1064215998908632 := by
  decide +kernel
private theorem cofactorV6 : (∑ i∈Finset.range 32,cofactorVSlice (192+i))=1058176360285656 := by
  decide +kernel
private theorem cofactorV7 : (∑ i∈Finset.range 32,cofactorVSlice (224+i))=1052153901482712 := by
  decide +kernel
private theorem cofactorV8 : (∑ i∈Finset.range 32,cofactorVSlice (256+i))=1046148622499800 := by
  decide +kernel
private theorem cofactorV9 : (∑ i∈Finset.range 32,cofactorVSlice (288+i))=1040160523336920 := by
  decide +kernel
private theorem cofactorV10 : (∑ i∈Finset.range 32,cofactorVSlice (320+i))=1034189603994072 := by
  decide +kernel
private theorem cofactorV11 : (∑ i∈Finset.range 32,cofactorVSlice (352+i))=1028235864471256 := by
  decide +kernel
private theorem cofactorV12 : (∑ i∈Finset.range 32,cofactorVSlice (384+i))=1022299304768472 := by
  decide +kernel
private theorem cofactorV13 : (∑ i∈Finset.range 32,cofactorVSlice (416+i))=1016379924885720 := by
  decide +kernel
private theorem cofactorV14 : (∑ i∈Finset.range 32,cofactorVSlice (448+i))=1010477724823000 := by
  decide +kernel
private theorem cofactorV15 : (∑ i∈Finset.range 32,cofactorVSlice (480+i))=1004592704580312 := by
  decide +kernel
private theorem cofactorV16 : (∑ i∈Finset.range 32,cofactorVSlice (512+i))=998724864157656 := by
  decide +kernel
private theorem cofactorV17 : (∑ i∈Finset.range 32,cofactorVSlice (544+i))=992874203555032 := by
  decide +kernel
private theorem cofactorV18 : (∑ i∈Finset.range 32,cofactorVSlice (576+i))=987040722772440 := by
  decide +kernel
private theorem cofactorV19 : (∑ i∈Finset.range 32,cofactorVSlice (608+i))=981224421809880 := by
  decide +kernel
private theorem cofactorV20 : (∑ i∈Finset.range 32,cofactorVSlice (640+i))=975425300667352 := by
  decide +kernel
private theorem cofactorV21 : (∑ i∈Finset.range 32,cofactorVSlice (672+i))=969643359344856 := by
  decide +kernel
private theorem cofactorV22 : (∑ i∈Finset.range 11,cofactorVSlice (704+i))=316908006215185 := by
  decide +kernel

private theorem cofactorV_total : fastVolume 1048575 11996457839 714 11212=23011147280147873 := by
  have p0 : (∑ i∈Finset.range 32,cofactorVSlice i)=1094671889323992 := by simpa only [Nat.zero_add] using cofactorV0
  have p1 : (∑ i∈Finset.range 64,cofactorVSlice i)=2183218240924848 := join cofactorVSlice 32 32 1094671889323992 1088546351600856 p0 cofactorV1
  have p2 : (∑ i∈Finset.range 96,cofactorVSlice i)=3265656234622600 := join cofactorVSlice 64 32 2183218240924848 1082437993697752 p1 cofactorV2
  have p3 : (∑ i∈Finset.range 128,cofactorVSlice i)=4342003050237280 := join cofactorVSlice 96 32 3265656234622600 1076346815614680 p2 cofactorV3
  have p4 : (∑ i∈Finset.range 160,cofactorVSlice i)=5412275867588920 := join cofactorVSlice 128 32 4342003050237280 1070272817351640 p3 cofactorV4
  have p5 : (∑ i∈Finset.range 192,cofactorVSlice i)=6476491866497552 := join cofactorVSlice 160 32 5412275867588920 1064215998908632 p4 cofactorV5
  have p6 : (∑ i∈Finset.range 224,cofactorVSlice i)=7534668226783208 := join cofactorVSlice 192 32 6476491866497552 1058176360285656 p5 cofactorV6
  have p7 : (∑ i∈Finset.range 256,cofactorVSlice i)=8586822128265920 := join cofactorVSlice 224 32 7534668226783208 1052153901482712 p6 cofactorV7
  have p8 : (∑ i∈Finset.range 288,cofactorVSlice i)=9632970750765720 := join cofactorVSlice 256 32 8586822128265920 1046148622499800 p7 cofactorV8
  have p9 : (∑ i∈Finset.range 320,cofactorVSlice i)=10673131274102640 := join cofactorVSlice 288 32 9632970750765720 1040160523336920 p8 cofactorV9
  have p10 : (∑ i∈Finset.range 352,cofactorVSlice i)=11707320878096712 := join cofactorVSlice 320 32 10673131274102640 1034189603994072 p9 cofactorV10
  have p11 : (∑ i∈Finset.range 384,cofactorVSlice i)=12735556742567968 := join cofactorVSlice 352 32 11707320878096712 1028235864471256 p10 cofactorV11
  have p12 : (∑ i∈Finset.range 416,cofactorVSlice i)=13757856047336440 := join cofactorVSlice 384 32 12735556742567968 1022299304768472 p11 cofactorV12
  have p13 : (∑ i∈Finset.range 448,cofactorVSlice i)=14774235972222160 := join cofactorVSlice 416 32 13757856047336440 1016379924885720 p12 cofactorV13
  have p14 : (∑ i∈Finset.range 480,cofactorVSlice i)=15784713697045160 := join cofactorVSlice 448 32 14774235972222160 1010477724823000 p13 cofactorV14
  have p15 : (∑ i∈Finset.range 512,cofactorVSlice i)=16789306401625472 := join cofactorVSlice 480 32 15784713697045160 1004592704580312 p14 cofactorV15
  have p16 : (∑ i∈Finset.range 544,cofactorVSlice i)=17788031265783128 := join cofactorVSlice 512 32 16789306401625472 998724864157656 p15 cofactorV16
  have p17 : (∑ i∈Finset.range 576,cofactorVSlice i)=18780905469338160 := join cofactorVSlice 544 32 17788031265783128 992874203555032 p16 cofactorV17
  have p18 : (∑ i∈Finset.range 608,cofactorVSlice i)=19767946192110600 := join cofactorVSlice 576 32 18780905469338160 987040722772440 p17 cofactorV18
  have p19 : (∑ i∈Finset.range 640,cofactorVSlice i)=20749170613920480 := join cofactorVSlice 608 32 19767946192110600 981224421809880 p18 cofactorV19
  have p20 : (∑ i∈Finset.range 672,cofactorVSlice i)=21724595914587832 := join cofactorVSlice 640 32 20749170613920480 975425300667352 p19 cofactorV20
  have p21 : (∑ i∈Finset.range 704,cofactorVSlice i)=22694239273932688 := join cofactorVSlice 672 32 21724595914587832 969643359344856 p20 cofactorV21
  have p22 : (∑ i∈Finset.range 715,cofactorVSlice i)=23011147280147873 := join cofactorVSlice 704 11 22694239273932688 316908006215185 p21 cofactorV22
  exact p22

private def cofactorMSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastMomentRow 1048575 11996457839 714 11212 k r
private theorem cofactorM0 : (∑ i∈Finset.range 32,cofactorMSlice (0+i))=4182287361775223888 := by
  decide +kernel
private theorem cofactorM1 : (∑ i∈Finset.range 32,cofactorMSlice (32+i))=4182097593648719952 := by
  decide +kernel
private theorem cofactorM2 : (∑ i∈Finset.range 32,cofactorMSlice (64+i))=4181712890460802128 := by
  decide +kernel
private theorem cofactorM3 : (∑ i∈Finset.range 32,cofactorMSlice (96+i))=4181134351720476752 := by
  decide +kernel
private theorem cofactorM4 : (∑ i∈Finset.range 32,cofactorMSlice (128+i))=4180363076936750160 := by
  decide +kernel
private theorem cofactorM5 : (∑ i∈Finset.range 32,cofactorMSlice (160+i))=4179400165618628688 := by
  decide +kernel
private theorem cofactorM6 : (∑ i∈Finset.range 32,cofactorMSlice (192+i))=4178246717275118672 := by
  decide +kernel
private theorem cofactorM7 : (∑ i∈Finset.range 32,cofactorMSlice (224+i))=4176903831415226448 := by
  decide +kernel
private theorem cofactorM8 : (∑ i∈Finset.range 32,cofactorMSlice (256+i))=4175372607547958352 := by
  decide +kernel
private theorem cofactorM9 : (∑ i∈Finset.range 32,cofactorMSlice (288+i))=4173654145182320720 := by
  decide +kernel
private theorem cofactorM10 : (∑ i∈Finset.range 32,cofactorMSlice (320+i))=4171749543827319888 := by
  decide +kernel
private theorem cofactorM11 : (∑ i∈Finset.range 32,cofactorMSlice (352+i))=4169659902991962192 := by
  decide +kernel
private theorem cofactorM12 : (∑ i∈Finset.range 32,cofactorMSlice (384+i))=4167386322185253968 := by
  decide +kernel
private theorem cofactorM13 : (∑ i∈Finset.range 32,cofactorMSlice (416+i))=4164929900916201552 := by
  decide +kernel
private theorem cofactorM14 : (∑ i∈Finset.range 32,cofactorMSlice (448+i))=4162291738693811280 := by
  decide +kernel
private theorem cofactorM15 : (∑ i∈Finset.range 32,cofactorMSlice (480+i))=4159472935027089488 := by
  decide +kernel
private theorem cofactorM16 : (∑ i∈Finset.range 32,cofactorMSlice (512+i))=4156474589425042512 := by
  decide +kernel
private theorem cofactorM17 : (∑ i∈Finset.range 32,cofactorMSlice (544+i))=4153297801396676688 := by
  decide +kernel
private theorem cofactorM18 : (∑ i∈Finset.range 32,cofactorMSlice (576+i))=4149943670450998352 := by
  decide +kernel
private theorem cofactorM19 : (∑ i∈Finset.range 32,cofactorMSlice (608+i))=4146413296097013840 := by
  decide +kernel
private theorem cofactorM20 : (∑ i∈Finset.range 32,cofactorMSlice (640+i))=4142707777843729488 := by
  decide +kernel
private theorem cofactorM21 : (∑ i∈Finset.range 32,cofactorMSlice (672+i))=4138828215200151632 := by
  decide +kernel
private theorem cofactorM22 : (∑ i∈Finset.range 11,cofactorMSlice (704+i))=1357179230334485700 := by
  decide +kernel

private theorem cofactorM_total : fastMoment 1048575 11996457839 714 11212=93031507665970962340 := by
  have p0 : (∑ i∈Finset.range 32,cofactorMSlice i)=4182287361775223888 := by simpa only [Nat.zero_add] using cofactorM0
  have p1 : (∑ i∈Finset.range 64,cofactorMSlice i)=8364384955423943840 := join cofactorMSlice 32 32 4182287361775223888 4182097593648719952 p0 cofactorM1
  have p2 : (∑ i∈Finset.range 96,cofactorMSlice i)=12546097845884745968 := join cofactorMSlice 64 32 8364384955423943840 4181712890460802128 p1 cofactorM2
  have p3 : (∑ i∈Finset.range 128,cofactorMSlice i)=16727232197605222720 := join cofactorMSlice 96 32 12546097845884745968 4181134351720476752 p2 cofactorM3
  have p4 : (∑ i∈Finset.range 160,cofactorMSlice i)=20907595274541972880 := join cofactorMSlice 128 32 16727232197605222720 4180363076936750160 p3 cofactorM4
  have p5 : (∑ i∈Finset.range 192,cofactorMSlice i)=25086995440160601568 := join cofactorMSlice 160 32 20907595274541972880 4179400165618628688 p4 cofactorM5
  have p6 : (∑ i∈Finset.range 224,cofactorMSlice i)=29265242157435720240 := join cofactorMSlice 192 32 25086995440160601568 4178246717275118672 p5 cofactorM6
  have p7 : (∑ i∈Finset.range 256,cofactorMSlice i)=33442145988850946688 := join cofactorMSlice 224 32 29265242157435720240 4176903831415226448 p6 cofactorM7
  have p8 : (∑ i∈Finset.range 288,cofactorMSlice i)=37617518596398905040 := join cofactorMSlice 256 32 33442145988850946688 4175372607547958352 p7 cofactorM8
  have p9 : (∑ i∈Finset.range 320,cofactorMSlice i)=41791172741581225760 := join cofactorMSlice 288 32 37617518596398905040 4173654145182320720 p8 cofactorM9
  have p10 : (∑ i∈Finset.range 352,cofactorMSlice i)=45962922285408545648 := join cofactorMSlice 320 32 41791172741581225760 4171749543827319888 p9 cofactorM10
  have p11 : (∑ i∈Finset.range 384,cofactorMSlice i)=50132582188400507840 := join cofactorMSlice 352 32 45962922285408545648 4169659902991962192 p10 cofactorM11
  have p12 : (∑ i∈Finset.range 416,cofactorMSlice i)=54299968510585761808 := join cofactorMSlice 384 32 50132582188400507840 4167386322185253968 p11 cofactorM12
  have p13 : (∑ i∈Finset.range 448,cofactorMSlice i)=58464898411501963360 := join cofactorMSlice 416 32 54299968510585761808 4164929900916201552 p12 cofactorM13
  have p14 : (∑ i∈Finset.range 480,cofactorMSlice i)=62627190150195774640 := join cofactorMSlice 448 32 58464898411501963360 4162291738693811280 p13 cofactorM14
  have p15 : (∑ i∈Finset.range 512,cofactorMSlice i)=66786663085222864128 := join cofactorMSlice 480 32 62627190150195774640 4159472935027089488 p14 cofactorM15
  have p16 : (∑ i∈Finset.range 544,cofactorMSlice i)=70943137674647906640 := join cofactorMSlice 512 32 66786663085222864128 4156474589425042512 p15 cofactorM16
  have p17 : (∑ i∈Finset.range 576,cofactorMSlice i)=75096435476044583328 := join cofactorMSlice 544 32 70943137674647906640 4153297801396676688 p16 cofactorM17
  have p18 : (∑ i∈Finset.range 608,cofactorMSlice i)=79246379146495581680 := join cofactorMSlice 576 32 75096435476044583328 4149943670450998352 p17 cofactorM18
  have p19 : (∑ i∈Finset.range 640,cofactorMSlice i)=83392792442592595520 := join cofactorMSlice 608 32 79246379146495581680 4146413296097013840 p18 cofactorM19
  have p20 : (∑ i∈Finset.range 672,cofactorMSlice i)=87535500220436325008 := join cofactorMSlice 640 32 83392792442592595520 4142707777843729488 p19 cofactorM20
  have p21 : (∑ i∈Finset.range 704,cofactorMSlice i)=91674328435636476640 := join cofactorMSlice 672 32 87535500220436325008 4138828215200151632 p20 cofactorM21
  have p22 : (∑ i∈Finset.range 715,cofactorMSlice i)=93031507665970962340 := join cofactorMSlice 704 11 91674328435636476640 1357179230334485700 p21 cofactorM22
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
    (T-H+1)*23011147280147873+q*93289453342615898510+2097152*(q*30588699431290) <
  (T+1)*23063148120347782+2097152*(10496360875*(T-H+1))+
    q*93031507665970962340+2097152*(q*30677464815285)

private theorem literal_one (H : ℕ) (lo : 5≤H) (hi : H≤106) : literalTicket 1 26000000 H := by
  unfold literalTicket
  omega

private theorem literal_two (H : ℕ) (lo : 10≤H) (hi : H≤212) : literalTicket 2 52000000 H := by
  unfold literalTicket
  omega

theorem actual_arithmetic (q H : ℕ) (hq : q=1 ∨ q=2) (lo : 5*q≤H) (hi : H≤106*q) :
    Arithmetic 2097152 1048575 W0 factorMin 4006 715 103 11217 q (seed q) H := by
  unfold Arithmetic
  rw [show W0-factorMin=11996457839 by decide,show 715-1=714 by decide,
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
