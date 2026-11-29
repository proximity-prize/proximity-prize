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

abbrev W0 : ℕ := 12003229605
abbrev factorMin : ℕ := 5512420
def seed (q : ℕ) : ℕ := if q=1 then 41960460 else 83920919

private theorem join (f : ℕ→ℕ) (a b u v : ℕ)
    (left : (∑ i∈Finset.range a,f i)=u)
    (right : (∑ i∈Finset.range b,f (a+i))=v) :
    (∑ i∈Finset.range (a+b),f i)=u+v := by
  rw [Finset.sum_range_add,left,right]

private def sourceVSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastVolumeRow 1048575 12003229605 715 11217 k r

private theorem sourceV0 : (∑ i∈Finset.range 32,sourceVSlice (0+i))=1095904595800312 := by
  decide +kernel
private theorem sourceV1 : (∑ i∈Finset.range 32,sourceVSlice (32+i))=1089775590935544 := by
  decide +kernel
private theorem sourceV2 : (∑ i∈Finset.range 32,sourceVSlice (64+i))=1083663765890808 := by
  decide +kernel
private theorem sourceV3 : (∑ i∈Finset.range 32,sourceVSlice (96+i))=1077569120666104 := by
  decide +kernel
private theorem sourceV4 : (∑ i∈Finset.range 32,sourceVSlice (128+i))=1071491655261432 := by
  decide +kernel
private theorem sourceV5 : (∑ i∈Finset.range 32,sourceVSlice (160+i))=1065431369676792 := by
  decide +kernel
private theorem sourceV6 : (∑ i∈Finset.range 32,sourceVSlice (192+i))=1059388263912184 := by
  decide +kernel
private theorem sourceV7 : (∑ i∈Finset.range 32,sourceVSlice (224+i))=1053362337967608 := by
  decide +kernel
private theorem sourceV8 : (∑ i∈Finset.range 32,sourceVSlice (256+i))=1047353591843064 := by
  decide +kernel
private theorem sourceV9 : (∑ i∈Finset.range 32,sourceVSlice (288+i))=1041362025538552 := by
  decide +kernel
private theorem sourceV10 : (∑ i∈Finset.range 32,sourceVSlice (320+i))=1035387639054072 := by
  decide +kernel
private theorem sourceV11 : (∑ i∈Finset.range 32,sourceVSlice (352+i))=1029430432389624 := by
  decide +kernel
private theorem sourceV12 : (∑ i∈Finset.range 32,sourceVSlice (384+i))=1023490405545208 := by
  decide +kernel
private theorem sourceV13 : (∑ i∈Finset.range 32,sourceVSlice (416+i))=1017567558520824 := by
  decide +kernel
private theorem sourceV14 : (∑ i∈Finset.range 32,sourceVSlice (448+i))=1011661891316472 := by
  decide +kernel
private theorem sourceV15 : (∑ i∈Finset.range 32,sourceVSlice (480+i))=1005773403932152 := by
  decide +kernel
private theorem sourceV16 : (∑ i∈Finset.range 32,sourceVSlice (512+i))=999902096367864 := by
  decide +kernel
private theorem sourceV17 : (∑ i∈Finset.range 32,sourceVSlice (544+i))=994047968623608 := by
  decide +kernel
private theorem sourceV18 : (∑ i∈Finset.range 32,sourceVSlice (576+i))=988211020699384 := by
  decide +kernel
private theorem sourceV19 : (∑ i∈Finset.range 32,sourceVSlice (608+i))=982391252595192 := by
  decide +kernel
private theorem sourceV20 : (∑ i∈Finset.range 32,sourceVSlice (640+i))=976588664311032 := by
  decide +kernel
private theorem sourceV21 : (∑ i∈Finset.range 32,sourceVSlice (672+i))=970803255846904 := by
  decide +kernel
private theorem sourceV22 : (∑ i∈Finset.range 12,sourceVSlice (704+i))=347473294371107 := by
  decide +kernel

private theorem sourceV_total : fastVolume 1048575 12003229605 715 11217=23068031201065843 := by
  have p0 : (∑ i∈Finset.range 32,sourceVSlice i)=1095904595800312 := by simpa only [Nat.zero_add] using sourceV0
  have p1 : (∑ i∈Finset.range 64,sourceVSlice i)=2185680186735856 := join sourceVSlice 32 32 1095904595800312 1089775590935544 p0 sourceV1
  have p2 : (∑ i∈Finset.range 96,sourceVSlice i)=3269343952626664 := join sourceVSlice 64 32 2185680186735856 1083663765890808 p1 sourceV2
  have p3 : (∑ i∈Finset.range 128,sourceVSlice i)=4346913073292768 := join sourceVSlice 96 32 3269343952626664 1077569120666104 p2 sourceV3
  have p4 : (∑ i∈Finset.range 160,sourceVSlice i)=5418404728554200 := join sourceVSlice 128 32 4346913073292768 1071491655261432 p3 sourceV4
  have p5 : (∑ i∈Finset.range 192,sourceVSlice i)=6483836098230992 := join sourceVSlice 160 32 5418404728554200 1065431369676792 p4 sourceV5
  have p6 : (∑ i∈Finset.range 224,sourceVSlice i)=7543224362143176 := join sourceVSlice 192 32 6483836098230992 1059388263912184 p5 sourceV6
  have p7 : (∑ i∈Finset.range 256,sourceVSlice i)=8596586700110784 := join sourceVSlice 224 32 7543224362143176 1053362337967608 p6 sourceV7
  have p8 : (∑ i∈Finset.range 288,sourceVSlice i)=9643940291953848 := join sourceVSlice 256 32 8596586700110784 1047353591843064 p7 sourceV8
  have p9 : (∑ i∈Finset.range 320,sourceVSlice i)=10685302317492400 := join sourceVSlice 288 32 9643940291953848 1041362025538552 p8 sourceV9
  have p10 : (∑ i∈Finset.range 352,sourceVSlice i)=11720689956546472 := join sourceVSlice 320 32 10685302317492400 1035387639054072 p9 sourceV10
  have p11 : (∑ i∈Finset.range 384,sourceVSlice i)=12750120388936096 := join sourceVSlice 352 32 11720689956546472 1029430432389624 p10 sourceV11
  have p12 : (∑ i∈Finset.range 416,sourceVSlice i)=13773610794481304 := join sourceVSlice 384 32 12750120388936096 1023490405545208 p11 sourceV12
  have p13 : (∑ i∈Finset.range 448,sourceVSlice i)=14791178353002128 := join sourceVSlice 416 32 13773610794481304 1017567558520824 p12 sourceV13
  have p14 : (∑ i∈Finset.range 480,sourceVSlice i)=15802840244318600 := join sourceVSlice 448 32 14791178353002128 1011661891316472 p13 sourceV14
  have p15 : (∑ i∈Finset.range 512,sourceVSlice i)=16808613648250752 := join sourceVSlice 480 32 15802840244318600 1005773403932152 p14 sourceV15
  have p16 : (∑ i∈Finset.range 544,sourceVSlice i)=17808515744618616 := join sourceVSlice 512 32 16808613648250752 999902096367864 p15 sourceV16
  have p17 : (∑ i∈Finset.range 576,sourceVSlice i)=18802563713242224 := join sourceVSlice 544 32 17808515744618616 994047968623608 p16 sourceV17
  have p18 : (∑ i∈Finset.range 608,sourceVSlice i)=19790774733941608 := join sourceVSlice 576 32 18802563713242224 988211020699384 p17 sourceV18
  have p19 : (∑ i∈Finset.range 640,sourceVSlice i)=20773165986536800 := join sourceVSlice 608 32 19790774733941608 982391252595192 p18 sourceV19
  have p20 : (∑ i∈Finset.range 672,sourceVSlice i)=21749754650847832 := join sourceVSlice 640 32 20773165986536800 976588664311032 p19 sourceV20
  have p21 : (∑ i∈Finset.range 704,sourceVSlice i)=22720557906694736 := join sourceVSlice 672 32 21749754650847832 970803255846904 p20 sourceV21
  have p22 : (∑ i∈Finset.range 716,sourceVSlice i)=23068031201065843 := join sourceVSlice 704 12 22720557906694736 347473294371107 p21 sourceV22
  exact p22

private def sourceMSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastMomentRow 1048575 12003229605 715 11217 k r

private theorem sourceM0 : (∑ i∈Finset.range 32,sourceMSlice (0+i))=4189316557843304576 := by
  decide +kernel
private theorem sourceM1 : (∑ i∈Finset.range 32,sourceMSlice (32+i))=4189126682264041088 := by
  decide +kernel
private theorem sourceM2 : (∑ i∈Finset.range 32,sourceMSlice (64+i))=4188741760674749568 := by
  decide +kernel
private theorem sourceM3 : (∑ i∈Finset.range 32,sourceMSlice (96+i))=4188162892584436352 := by
  decide +kernel
private theorem sourceM4 : (∑ i∈Finset.range 32,sourceMSlice (128+i))=4187391177502107776 := by
  decide +kernel
private theorem sourceM5 : (∑ i∈Finset.range 32,sourceMSlice (160+i))=4186427714936770176 := by
  decide +kernel
private theorem sourceM6 : (∑ i∈Finset.range 32,sourceMSlice (192+i))=4185273604397429888 := by
  decide +kernel
private theorem sourceM7 : (∑ i∈Finset.range 32,sourceMSlice (224+i))=4183929945393093248 := by
  decide +kernel
private theorem sourceM8 : (∑ i∈Finset.range 32,sourceMSlice (256+i))=4182397837432766592 := by
  decide +kernel
private theorem sourceM9 : (∑ i∈Finset.range 32,sourceMSlice (288+i))=4180678380025456256 := by
  decide +kernel
private theorem sourceM10 : (∑ i∈Finset.range 32,sourceMSlice (320+i))=4178772672680168576 := by
  decide +kernel
private theorem sourceM11 : (∑ i∈Finset.range 32,sourceMSlice (352+i))=4176681814905909888 := by
  decide +kernel
private theorem sourceM12 : (∑ i∈Finset.range 32,sourceMSlice (384+i))=4174406906211686528 := by
  decide +kernel
private theorem sourceM13 : (∑ i∈Finset.range 32,sourceMSlice (416+i))=4171949046106504832 := by
  decide +kernel
private theorem sourceM14 : (∑ i∈Finset.range 32,sourceMSlice (448+i))=4169309334099371136 := by
  decide +kernel
private theorem sourceM15 : (∑ i∈Finset.range 32,sourceMSlice (480+i))=4166488869699291776 := by
  decide +kernel
private theorem sourceM16 : (∑ i∈Finset.range 32,sourceMSlice (512+i))=4163488752415273088 := by
  decide +kernel
private theorem sourceM17 : (∑ i∈Finset.range 32,sourceMSlice (544+i))=4160310081756321408 := by
  decide +kernel
private theorem sourceM18 : (∑ i∈Finset.range 32,sourceMSlice (576+i))=4156953957231443072 := by
  decide +kernel
private theorem sourceM19 : (∑ i∈Finset.range 32,sourceMSlice (608+i))=4153421478349644416 := by
  decide +kernel
private theorem sourceM20 : (∑ i∈Finset.range 32,sourceMSlice (640+i))=4149713744619931776 := by
  decide +kernel
private theorem sourceM21 : (∑ i∈Finset.range 32,sourceMSlice (672+i))=4145831855551311488 := by
  decide +kernel
private theorem sourceM22 : (∑ i∈Finset.range 12,sourceMSlice (704+i))=1488927684389997032 := by
  decide +kernel

private theorem sourceM_total : fastMoment 1048575 12003229605 715 11217=93317702751071010536 := by
  have p0 : (∑ i∈Finset.range 32,sourceMSlice i)=4189316557843304576 := by simpa only [Nat.zero_add] using sourceM0
  have p1 : (∑ i∈Finset.range 64,sourceMSlice i)=8378443240107345664 := join sourceMSlice 32 32 4189316557843304576 4189126682264041088 p0 sourceM1
  have p2 : (∑ i∈Finset.range 96,sourceMSlice i)=12567185000782095232 := join sourceMSlice 64 32 8378443240107345664 4188741760674749568 p1 sourceM2
  have p3 : (∑ i∈Finset.range 128,sourceMSlice i)=16755347893366531584 := join sourceMSlice 96 32 12567185000782095232 4188162892584436352 p2 sourceM3
  have p4 : (∑ i∈Finset.range 160,sourceMSlice i)=20942739070868639360 := join sourceMSlice 128 32 16755347893366531584 4187391177502107776 p3 sourceM4
  have p5 : (∑ i∈Finset.range 192,sourceMSlice i)=25129166785805409536 := join sourceMSlice 160 32 20942739070868639360 4186427714936770176 p4 sourceM5
  have p6 : (∑ i∈Finset.range 224,sourceMSlice i)=29314440390202839424 := join sourceMSlice 192 32 25129166785805409536 4185273604397429888 p5 sourceM6
  have p7 : (∑ i∈Finset.range 256,sourceMSlice i)=33498370335595932672 := join sourceMSlice 224 32 29314440390202839424 4183929945393093248 p6 sourceM7
  have p8 : (∑ i∈Finset.range 288,sourceMSlice i)=37680768173028699264 := join sourceMSlice 256 32 33498370335595932672 4182397837432766592 p7 sourceM8
  have p9 : (∑ i∈Finset.range 320,sourceMSlice i)=41861446553054155520 := join sourceMSlice 288 32 37680768173028699264 4180678380025456256 p8 sourceM9
  have p10 : (∑ i∈Finset.range 352,sourceMSlice i)=46040219225734324096 := join sourceMSlice 320 32 41861446553054155520 4178772672680168576 p9 sourceM10
  have p11 : (∑ i∈Finset.range 384,sourceMSlice i)=50216901040640233984 := join sourceMSlice 352 32 46040219225734324096 4176681814905909888 p10 sourceM11
  have p12 : (∑ i∈Finset.range 416,sourceMSlice i)=54391307946851920512 := join sourceMSlice 384 32 50216901040640233984 4174406906211686528 p11 sourceM12
  have p13 : (∑ i∈Finset.range 448,sourceMSlice i)=58563256992958425344 := join sourceMSlice 416 32 54391307946851920512 4171949046106504832 p12 sourceM13
  have p14 : (∑ i∈Finset.range 480,sourceMSlice i)=62732566327057796480 := join sourceMSlice 448 32 58563256992958425344 4169309334099371136 p13 sourceM14
  have p15 : (∑ i∈Finset.range 512,sourceMSlice i)=66899055196757088256 := join sourceMSlice 480 32 62732566327057796480 4166488869699291776 p14 sourceM15
  have p16 : (∑ i∈Finset.range 544,sourceMSlice i)=71062543949172361344 := join sourceMSlice 512 32 66899055196757088256 4163488752415273088 p15 sourceM16
  have p17 : (∑ i∈Finset.range 576,sourceMSlice i)=75222854030928682752 := join sourceMSlice 544 32 71062543949172361344 4160310081756321408 p16 sourceM17
  have p18 : (∑ i∈Finset.range 608,sourceMSlice i)=79379807988160125824 := join sourceMSlice 576 32 75222854030928682752 4156953957231443072 p17 sourceM18
  have p19 : (∑ i∈Finset.range 640,sourceMSlice i)=83533229466509770240 := join sourceMSlice 608 32 79379807988160125824 4153421478349644416 p18 sourceM19
  have p20 : (∑ i∈Finset.range 672,sourceMSlice i)=87682943211129702016 := join sourceMSlice 640 32 83533229466509770240 4149713744619931776 p19 sourceM20
  have p21 : (∑ i∈Finset.range 704,sourceMSlice i)=91828775066681013504 := join sourceMSlice 672 32 87682943211129702016 4145831855551311488 p20 sourceM21
  have p22 : (∑ i∈Finset.range 716,sourceMSlice i)=93317702751071010536 := join sourceMSlice 704 12 91828775066681013504 1488927684389997032 p21 sourceM22
  exact p22

private def cofactorVSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastVolumeRow 1048575 11997717185 714 11212 k r

private theorem cofactorV0 : (∑ i∈Finset.range 32,cofactorVSlice (0+i))=1094897513753352 := by
  decide +kernel
private theorem cofactorV1 : (∑ i∈Finset.range 32,cofactorVSlice (32+i))=1088771331245064 := by
  decide +kernel
private theorem cofactorV2 : (∑ i∈Finset.range 32,cofactorVSlice (64+i))=1082662328556808 := by
  decide +kernel
private theorem cofactorV3 : (∑ i∈Finset.range 32,cofactorVSlice (96+i))=1076570505688584 := by
  decide +kernel
private theorem cofactorV4 : (∑ i∈Finset.range 32,cofactorVSlice (128+i))=1070495862640392 := by
  decide +kernel
private theorem cofactorV5 : (∑ i∈Finset.range 32,cofactorVSlice (160+i))=1064438399412232 := by
  decide +kernel
private theorem cofactorV6 : (∑ i∈Finset.range 32,cofactorVSlice (192+i))=1058398116004104 := by
  decide +kernel
private theorem cofactorV7 : (∑ i∈Finset.range 32,cofactorVSlice (224+i))=1052375012416008 := by
  decide +kernel
private theorem cofactorV8 : (∑ i∈Finset.range 32,cofactorVSlice (256+i))=1046369088647944 := by
  decide +kernel
private theorem cofactorV9 : (∑ i∈Finset.range 32,cofactorVSlice (288+i))=1040380344699912 := by
  decide +kernel
private theorem cofactorV10 : (∑ i∈Finset.range 32,cofactorVSlice (320+i))=1034408780571912 := by
  decide +kernel
private theorem cofactorV11 : (∑ i∈Finset.range 32,cofactorVSlice (352+i))=1028454396263944 := by
  decide +kernel
private theorem cofactorV12 : (∑ i∈Finset.range 32,cofactorVSlice (384+i))=1022517191776008 := by
  decide +kernel
private theorem cofactorV13 : (∑ i∈Finset.range 32,cofactorVSlice (416+i))=1016597167108104 := by
  decide +kernel
private theorem cofactorV14 : (∑ i∈Finset.range 32,cofactorVSlice (448+i))=1010694322260232 := by
  decide +kernel
private theorem cofactorV15 : (∑ i∈Finset.range 32,cofactorVSlice (480+i))=1004808657232392 := by
  decide +kernel
private theorem cofactorV16 : (∑ i∈Finset.range 32,cofactorVSlice (512+i))=998940172024584 := by
  decide +kernel
private theorem cofactorV17 : (∑ i∈Finset.range 32,cofactorVSlice (544+i))=993088866636808 := by
  decide +kernel
private theorem cofactorV18 : (∑ i∈Finset.range 32,cofactorVSlice (576+i))=987254741069064 := by
  decide +kernel
private theorem cofactorV19 : (∑ i∈Finset.range 32,cofactorVSlice (608+i))=981437795321352 := by
  decide +kernel
private theorem cofactorV20 : (∑ i∈Finset.range 32,cofactorVSlice (640+i))=975638029393672 := by
  decide +kernel
private theorem cofactorV21 : (∑ i∈Finset.range 32,cofactorVSlice (672+i))=969855443286024 := by
  decide +kernel
private theorem cofactorV22 : (∑ i∈Finset.range 11,cofactorVSlice (704+i))=316977455998720 := by
  decide +kernel

private theorem cofactorV_total : fastVolume 1048575 11997717185 714 11212=23016031522007216 := by
  have p0 : (∑ i∈Finset.range 32,cofactorVSlice i)=1094897513753352 := by simpa only [Nat.zero_add] using cofactorV0
  have p1 : (∑ i∈Finset.range 64,cofactorVSlice i)=2183668844998416 := join cofactorVSlice 32 32 1094897513753352 1088771331245064 p0 cofactorV1
  have p2 : (∑ i∈Finset.range 96,cofactorVSlice i)=3266331173555224 := join cofactorVSlice 64 32 2183668844998416 1082662328556808 p1 cofactorV2
  have p3 : (∑ i∈Finset.range 128,cofactorVSlice i)=4342901679243808 := join cofactorVSlice 96 32 3266331173555224 1076570505688584 p2 cofactorV3
  have p4 : (∑ i∈Finset.range 160,cofactorVSlice i)=5413397541884200 := join cofactorVSlice 128 32 4342901679243808 1070495862640392 p3 cofactorV4
  have p5 : (∑ i∈Finset.range 192,cofactorVSlice i)=6477835941296432 := join cofactorVSlice 160 32 5413397541884200 1064438399412232 p4 cofactorV5
  have p6 : (∑ i∈Finset.range 224,cofactorVSlice i)=7536234057300536 := join cofactorVSlice 192 32 6477835941296432 1058398116004104 p5 cofactorV6
  have p7 : (∑ i∈Finset.range 256,cofactorVSlice i)=8588609069716544 := join cofactorVSlice 224 32 7536234057300536 1052375012416008 p6 cofactorV7
  have p8 : (∑ i∈Finset.range 288,cofactorVSlice i)=9634978158364488 := join cofactorVSlice 256 32 8588609069716544 1046369088647944 p7 cofactorV8
  have p9 : (∑ i∈Finset.range 320,cofactorVSlice i)=10675358503064400 := join cofactorVSlice 288 32 9634978158364488 1040380344699912 p8 cofactorV9
  have p10 : (∑ i∈Finset.range 352,cofactorVSlice i)=11709767283636312 := join cofactorVSlice 320 32 10675358503064400 1034408780571912 p9 cofactorV10
  have p11 : (∑ i∈Finset.range 384,cofactorVSlice i)=12738221679900256 := join cofactorVSlice 352 32 11709767283636312 1028454396263944 p10 cofactorV11
  have p12 : (∑ i∈Finset.range 416,cofactorVSlice i)=13760738871676264 := join cofactorVSlice 384 32 12738221679900256 1022517191776008 p11 cofactorV12
  have p13 : (∑ i∈Finset.range 448,cofactorVSlice i)=14777336038784368 := join cofactorVSlice 416 32 13760738871676264 1016597167108104 p12 cofactorV13
  have p14 : (∑ i∈Finset.range 480,cofactorVSlice i)=15788030361044600 := join cofactorVSlice 448 32 14777336038784368 1010694322260232 p13 cofactorV14
  have p15 : (∑ i∈Finset.range 512,cofactorVSlice i)=16792839018276992 := join cofactorVSlice 480 32 15788030361044600 1004808657232392 p14 cofactorV15
  have p16 : (∑ i∈Finset.range 544,cofactorVSlice i)=17791779190301576 := join cofactorVSlice 512 32 16792839018276992 998940172024584 p15 cofactorV16
  have p17 : (∑ i∈Finset.range 576,cofactorVSlice i)=18784868056938384 := join cofactorVSlice 544 32 17791779190301576 993088866636808 p16 cofactorV17
  have p18 : (∑ i∈Finset.range 608,cofactorVSlice i)=19772122798007448 := join cofactorVSlice 576 32 18784868056938384 987254741069064 p17 cofactorV18
  have p19 : (∑ i∈Finset.range 640,cofactorVSlice i)=20753560593328800 := join cofactorVSlice 608 32 19772122798007448 981437795321352 p18 cofactorV19
  have p20 : (∑ i∈Finset.range 672,cofactorVSlice i)=21729198622722472 := join cofactorVSlice 640 32 20753560593328800 975638029393672 p19 cofactorV20
  have p21 : (∑ i∈Finset.range 704,cofactorVSlice i)=22699054066008496 := join cofactorVSlice 672 32 21729198622722472 969855443286024 p20 cofactorV21
  have p22 : (∑ i∈Finset.range 715,cofactorVSlice i)=23016031522007216 := join cofactorVSlice 704 11 22699054066008496 316977455998720 p21 cofactorV22
  exact p22

private def cofactorMSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastMomentRow 1048575 11997717185 714 11212 k r

private theorem cofactorM0 : (∑ i∈Finset.range 32,cofactorMSlice (0+i))=4183553960056669616 := by
  decide +kernel
private theorem cofactorM1 : (∑ i∈Finset.range 32,cofactorMSlice (32+i))=4183364171941825968 := by
  decide +kernel
private theorem cofactorM2 : (∑ i∈Finset.range 32,cofactorMSlice (64+i))=4182979428132443568 := by
  decide +kernel
private theorem cofactorM3 : (∑ i∈Finset.range 32,cofactorMSlice (96+i))=4182400828137528752 := by
  decide +kernel
private theorem cofactorM4 : (∑ i∈Finset.range 32,cofactorMSlice (128+i))=4181629471466087856 := by
  decide +kernel
private theorem cofactorM5 : (∑ i∈Finset.range 32,cofactorMSlice (160+i))=4180666457627127216 := by
  decide +kernel
private theorem cofactorM6 : (∑ i∈Finset.range 32,cofactorMSlice (192+i))=4179512886129653168 := by
  decide +kernel
private theorem cofactorM7 : (∑ i∈Finset.range 32,cofactorMSlice (224+i))=4178169856482672048 := by
  decide +kernel
private theorem cofactorM8 : (∑ i∈Finset.range 32,cofactorMSlice (256+i))=4176638468195190192 := by
  decide +kernel
private theorem cofactorM9 : (∑ i∈Finset.range 32,cofactorMSlice (288+i))=4174919820776213936 := by
  decide +kernel
private theorem cofactorM10 : (∑ i∈Finset.range 32,cofactorMSlice (320+i))=4173015013734749616 := by
  decide +kernel
private theorem cofactorM11 : (∑ i∈Finset.range 32,cofactorMSlice (352+i))=4170925146579803568 := by
  decide +kernel
private theorem cofactorM12 : (∑ i∈Finset.range 32,cofactorMSlice (384+i))=4168651318820382128 := by
  decide +kernel
private theorem cofactorM13 : (∑ i∈Finset.range 32,cofactorMSlice (416+i))=4166194629965491632 := by
  decide +kernel
private theorem cofactorM14 : (∑ i∈Finset.range 32,cofactorMSlice (448+i))=4163556179524138416 := by
  decide +kernel
private theorem cofactorM15 : (∑ i∈Finset.range 32,cofactorMSlice (480+i))=4160737067005328816 := by
  decide +kernel
private theorem cofactorM16 : (∑ i∈Finset.range 32,cofactorMSlice (512+i))=4157738391918069168 := by
  decide +kernel
private theorem cofactorM17 : (∑ i∈Finset.range 32,cofactorMSlice (544+i))=4154561253771365808 := by
  decide +kernel
private theorem cofactorM18 : (∑ i∈Finset.range 32,cofactorMSlice (576+i))=4151206752074225072 := by
  decide +kernel
private theorem cofactorM19 : (∑ i∈Finset.range 32,cofactorMSlice (608+i))=4147675986335653296 := by
  decide +kernel
private theorem cofactorM20 : (∑ i∈Finset.range 32,cofactorMSlice (640+i))=4143970056064656816 := by
  decide +kernel
private theorem cofactorM21 : (∑ i∈Finset.range 32,cofactorMSlice (672+i))=4140090060770241968 := by
  decide +kernel
private theorem cofactorM22 : (∑ i∈Finset.range 11,cofactorMSlice (704+i))=1357593177471730110 := by
  decide +kernel

private theorem cofactorM_total : fastMoment 1048575 11997717185 714 11212=93059750382981248734 := by
  have p0 : (∑ i∈Finset.range 32,cofactorMSlice i)=4183553960056669616 := by simpa only [Nat.zero_add] using cofactorM0
  have p1 : (∑ i∈Finset.range 64,cofactorMSlice i)=8366918131998495584 := join cofactorMSlice 32 32 4183553960056669616 4183364171941825968 p0 cofactorM1
  have p2 : (∑ i∈Finset.range 96,cofactorMSlice i)=12549897560130939152 := join cofactorMSlice 64 32 8366918131998495584 4182979428132443568 p1 cofactorM2
  have p3 : (∑ i∈Finset.range 128,cofactorMSlice i)=16732298388268467904 := join cofactorMSlice 96 32 12549897560130939152 4182400828137528752 p2 cofactorM3
  have p4 : (∑ i∈Finset.range 160,cofactorMSlice i)=20913927859734555760 := join cofactorMSlice 128 32 16732298388268467904 4181629471466087856 p3 cofactorM4
  have p5 : (∑ i∈Finset.range 192,cofactorMSlice i)=25094594317361682976 := join cofactorMSlice 160 32 20913927859734555760 4180666457627127216 p4 cofactorM5
  have p6 : (∑ i∈Finset.range 224,cofactorMSlice i)=29274107203491336144 := join cofactorMSlice 192 32 25094594317361682976 4179512886129653168 p5 cofactorM6
  have p7 : (∑ i∈Finset.range 256,cofactorMSlice i)=33452277059974008192 := join cofactorMSlice 224 32 29274107203491336144 4178169856482672048 p6 cofactorM7
  have p8 : (∑ i∈Finset.range 288,cofactorMSlice i)=37628915528169198384 := join cofactorMSlice 256 32 33452277059974008192 4176638468195190192 p7 cofactorM8
  have p9 : (∑ i∈Finset.range 320,cofactorMSlice i)=41803835348945412320 := join cofactorMSlice 288 32 37628915528169198384 4174919820776213936 p8 cofactorM9
  have p10 : (∑ i∈Finset.range 352,cofactorMSlice i)=45976850362680161936 := join cofactorMSlice 320 32 41803835348945412320 4173015013734749616 p9 cofactorM10
  have p11 : (∑ i∈Finset.range 384,cofactorMSlice i)=50147775509259965504 := join cofactorMSlice 352 32 45976850362680161936 4170925146579803568 p10 cofactorM11
  have p12 : (∑ i∈Finset.range 416,cofactorMSlice i)=54316426828080347632 := join cofactorMSlice 384 32 50147775509259965504 4168651318820382128 p11 cofactorM12
  have p13 : (∑ i∈Finset.range 448,cofactorMSlice i)=58482621458045839264 := join cofactorMSlice 416 32 54316426828080347632 4166194629965491632 p12 cofactorM13
  have p14 : (∑ i∈Finset.range 480,cofactorMSlice i)=62646177637569977680 := join cofactorMSlice 448 32 58482621458045839264 4163556179524138416 p13 cofactorM14
  have p15 : (∑ i∈Finset.range 512,cofactorMSlice i)=66806914704575306496 := join cofactorMSlice 480 32 62646177637569977680 4160737067005328816 p14 cofactorM15
  have p16 : (∑ i∈Finset.range 544,cofactorMSlice i)=70964653096493375664 := join cofactorMSlice 512 32 66806914704575306496 4157738391918069168 p15 cofactorM16
  have p17 : (∑ i∈Finset.range 576,cofactorMSlice i)=75119214350264741472 := join cofactorMSlice 544 32 70964653096493375664 4154561253771365808 p16 cofactorM17
  have p18 : (∑ i∈Finset.range 608,cofactorMSlice i)=79270421102338966544 := join cofactorMSlice 576 32 75119214350264741472 4151206752074225072 p17 cofactorM18
  have p19 : (∑ i∈Finset.range 640,cofactorMSlice i)=83418097088674619840 := join cofactorMSlice 608 32 79270421102338966544 4147675986335653296 p18 cofactorM19
  have p20 : (∑ i∈Finset.range 672,cofactorMSlice i)=87562067144739276656 := join cofactorMSlice 640 32 83418097088674619840 4143970056064656816 p19 cofactorM20
  have p21 : (∑ i∈Finset.range 704,cofactorMSlice i)=91702157205509518624 := join cofactorMSlice 672 32 87562067144739276656 4140090060770241968 p20 cofactorM21
  have p22 : (∑ i∈Finset.range 715,cofactorMSlice i)=93059750382981248734 := join cofactorMSlice 704 11 91702157205509518624 1357593177471730110 p21 cofactorM22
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
    (T-H+1)*23016031522007216+q*93317702751071010536+2097152*(q*30588699431290) <
  (T+1)*23068031201065843+2097152*(10496360875*(T-H+1))+
    q*93059750382981248734+2097152*(q*30677464815285)

private theorem literal_one (H : ℕ) (lo : 5≤H) (hi : H≤106) : literalTicket 1 41960460 H := by
  unfold literalTicket
  omega

private theorem literal_two (H : ℕ) (lo : 10≤H) (hi : H≤212) : literalTicket 2 83920919 H := by
  unfold literalTicket
  omega

theorem actual_arithmetic (q H : ℕ) (hq : q=1 ∨ q=2) (lo : 5*q≤H) (hi : H≤106*q) :
    Arithmetic 2097152 1048575 W0 factorMin 4006 715 103 11217 q (seed q) H := by
  unfold Arithmetic
  rw [show W0-factorMin=11997717185 by decide,show 715-1=714 by decide,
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
