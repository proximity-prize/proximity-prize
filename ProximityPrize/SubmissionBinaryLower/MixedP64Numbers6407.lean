import ProximityPrize.SubmissionBinaryLower.TotalDegreeFastMoments6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedP64

open B6407TotalDegree B6401ContactKerD B6401QuotInterp B6402LocalMoments
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option Elab.async false

abbrev W0 : ℕ := 24006459211
abbrev factorMin : ℕ := 5511800
abbrev auxSeed (q : ℕ) : ℕ := 2670000000*q
abbrev finalSeed (q : ℕ) : ℕ := 2670151580*q

private theorem join (f : ℕ→ℕ) (a b u v : ℕ)
    (left : (∑ i∈Finset.range a,f i)=u)
    (right : (∑ i∈Finset.range b,f (a+i))=v) :
    (∑ i∈Finset.range (a+b),f i)=u+v := by
  rw [Finset.sum_range_add,left,right]

private def sourceVSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastVolumeRow 1048575 24006459211 1430 22434 k r

private theorem sourceV0 : (∑ i∈Finset.range 32,sourceVSlice (0+i))=4389368264464968 := by
  decide +kernel
private theorem sourceV1 : (∑ i∈Finset.range 32,sourceVSlice (32+i))=4377093611785032 := by
  decide +kernel
private theorem sourceV2 : (∑ i∈Finset.range 32,sourceVSlice (64+i))=4364836138925128 := by
  decide +kernel
private theorem sourceV3 : (∑ i∈Finset.range 32,sourceVSlice (96+i))=4352595845885256 := by
  decide +kernel
private theorem sourceV4 : (∑ i∈Finset.range 32,sourceVSlice (128+i))=4340372732665416 := by
  decide +kernel
private theorem sourceV5 : (∑ i∈Finset.range 32,sourceVSlice (160+i))=4328166799265608 := by
  decide +kernel
private theorem sourceV6 : (∑ i∈Finset.range 32,sourceVSlice (192+i))=4315978045685832 := by
  decide +kernel
private theorem sourceV7 : (∑ i∈Finset.range 32,sourceVSlice (224+i))=4303806471926088 := by
  decide +kernel
private theorem sourceV8 : (∑ i∈Finset.range 32,sourceVSlice (256+i))=4291652077986376 := by
  decide +kernel
private theorem sourceV9 : (∑ i∈Finset.range 32,sourceVSlice (288+i))=4279514863866696 := by
  decide +kernel
private theorem sourceV10 : (∑ i∈Finset.range 32,sourceVSlice (320+i))=4267394829567048 := by
  decide +kernel
private theorem sourceV11 : (∑ i∈Finset.range 32,sourceVSlice (352+i))=4255291975087432 := by
  decide +kernel
private theorem sourceV12 : (∑ i∈Finset.range 32,sourceVSlice (384+i))=4243206300427848 := by
  decide +kernel
private theorem sourceV13 : (∑ i∈Finset.range 32,sourceVSlice (416+i))=4231137805588296 := by
  decide +kernel
private theorem sourceV14 : (∑ i∈Finset.range 32,sourceVSlice (448+i))=4219086490568776 := by
  decide +kernel
private theorem sourceV15 : (∑ i∈Finset.range 32,sourceVSlice (480+i))=4207052355369288 := by
  decide +kernel
private theorem sourceV16 : (∑ i∈Finset.range 32,sourceVSlice (512+i))=4195035399989832 := by
  decide +kernel
private theorem sourceV17 : (∑ i∈Finset.range 32,sourceVSlice (544+i))=4183035624430408 := by
  decide +kernel
private theorem sourceV18 : (∑ i∈Finset.range 32,sourceVSlice (576+i))=4171053028691016 := by
  decide +kernel
private theorem sourceV19 : (∑ i∈Finset.range 32,sourceVSlice (608+i))=4159087612771656 := by
  decide +kernel
private theorem sourceV20 : (∑ i∈Finset.range 32,sourceVSlice (640+i))=4147139376672328 := by
  decide +kernel
private theorem sourceV21 : (∑ i∈Finset.range 32,sourceVSlice (672+i))=4135208320393032 := by
  decide +kernel
private theorem sourceV22 : (∑ i∈Finset.range 32,sourceVSlice (704+i))=4123294443933768 := by
  decide +kernel
private theorem sourceV23 : (∑ i∈Finset.range 32,sourceVSlice (736+i))=4111397747294536 := by
  decide +kernel
private theorem sourceV24 : (∑ i∈Finset.range 32,sourceVSlice (768+i))=4099518230475336 := by
  decide +kernel
private theorem sourceV25 : (∑ i∈Finset.range 32,sourceVSlice (800+i))=4087655893476168 := by
  decide +kernel
private theorem sourceV26 : (∑ i∈Finset.range 32,sourceVSlice (832+i))=4075810736297032 := by
  decide +kernel
private theorem sourceV27 : (∑ i∈Finset.range 32,sourceVSlice (864+i))=4063982758937928 := by
  decide +kernel
private theorem sourceV28 : (∑ i∈Finset.range 32,sourceVSlice (896+i))=4052171961398856 := by
  decide +kernel
private theorem sourceV29 : (∑ i∈Finset.range 32,sourceVSlice (928+i))=4040378343679816 := by
  decide +kernel
private theorem sourceV30 : (∑ i∈Finset.range 32,sourceVSlice (960+i))=4028601905780808 := by
  decide +kernel
private theorem sourceV31 : (∑ i∈Finset.range 32,sourceVSlice (992+i))=4016842647701832 := by
  decide +kernel
private theorem sourceV32 : (∑ i∈Finset.range 32,sourceVSlice (1024+i))=4005100569442888 := by
  decide +kernel
private theorem sourceV33 : (∑ i∈Finset.range 32,sourceVSlice (1056+i))=3993375671003976 := by
  decide +kernel
private theorem sourceV34 : (∑ i∈Finset.range 32,sourceVSlice (1088+i))=3981667952385096 := by
  decide +kernel
private theorem sourceV35 : (∑ i∈Finset.range 32,sourceVSlice (1120+i))=3969977413586248 := by
  decide +kernel
private theorem sourceV36 : (∑ i∈Finset.range 32,sourceVSlice (1152+i))=3958304054607432 := by
  decide +kernel
private theorem sourceV37 : (∑ i∈Finset.range 32,sourceVSlice (1184+i))=3946647875448648 := by
  decide +kernel
private theorem sourceV38 : (∑ i∈Finset.range 32,sourceVSlice (1216+i))=3935008876109896 := by
  decide +kernel
private theorem sourceV39 : (∑ i∈Finset.range 32,sourceVSlice (1248+i))=3923387056591176 := by
  decide +kernel
private theorem sourceV40 : (∑ i∈Finset.range 32,sourceVSlice (1280+i))=3911782416892488 := by
  decide +kernel
private theorem sourceV41 : (∑ i∈Finset.range 32,sourceVSlice (1312+i))=3900194957013832 := by
  decide +kernel
private theorem sourceV42 : (∑ i∈Finset.range 32,sourceVSlice (1344+i))=3888624676955208 := by
  decide +kernel
private theorem sourceV43 : (∑ i∈Finset.range 32,sourceVSlice (1376+i))=3877071576716616 := by
  decide +kernel
private theorem sourceV44 : (∑ i∈Finset.range 23,sourceVSlice (1408+i))=2719159212759969 := by
  decide +kernel

private theorem sourceV_total : fastVolume 1048575 24006459211 1430 22434=184467070950502913 := by
  have p0 : (∑ i∈Finset.range 32,sourceVSlice i)=4389368264464968 := by simpa only [Nat.zero_add] using sourceV0
  have p1 : (∑ i∈Finset.range 64,sourceVSlice i)=8766461876250000 := join sourceVSlice 32 32 4389368264464968 4377093611785032 p0 sourceV1
  have p2 : (∑ i∈Finset.range 96,sourceVSlice i)=13131298015175128 := join sourceVSlice 64 32 8766461876250000 4364836138925128 p1 sourceV2
  have p3 : (∑ i∈Finset.range 128,sourceVSlice i)=17483893861060384 := join sourceVSlice 96 32 13131298015175128 4352595845885256 p2 sourceV3
  have p4 : (∑ i∈Finset.range 160,sourceVSlice i)=21824266593725800 := join sourceVSlice 128 32 17483893861060384 4340372732665416 p3 sourceV4
  have p5 : (∑ i∈Finset.range 192,sourceVSlice i)=26152433392991408 := join sourceVSlice 160 32 21824266593725800 4328166799265608 p4 sourceV5
  have p6 : (∑ i∈Finset.range 224,sourceVSlice i)=30468411438677240 := join sourceVSlice 192 32 26152433392991408 4315978045685832 p5 sourceV6
  have p7 : (∑ i∈Finset.range 256,sourceVSlice i)=34772217910603328 := join sourceVSlice 224 32 30468411438677240 4303806471926088 p6 sourceV7
  have p8 : (∑ i∈Finset.range 288,sourceVSlice i)=39063869988589704 := join sourceVSlice 256 32 34772217910603328 4291652077986376 p7 sourceV8
  have p9 : (∑ i∈Finset.range 320,sourceVSlice i)=43343384852456400 := join sourceVSlice 288 32 39063869988589704 4279514863866696 p8 sourceV9
  have p10 : (∑ i∈Finset.range 352,sourceVSlice i)=47610779682023448 := join sourceVSlice 320 32 43343384852456400 4267394829567048 p9 sourceV10
  have p11 : (∑ i∈Finset.range 384,sourceVSlice i)=51866071657110880 := join sourceVSlice 352 32 47610779682023448 4255291975087432 p10 sourceV11
  have p12 : (∑ i∈Finset.range 416,sourceVSlice i)=56109277957538728 := join sourceVSlice 384 32 51866071657110880 4243206300427848 p11 sourceV12
  have p13 : (∑ i∈Finset.range 448,sourceVSlice i)=60340415763127024 := join sourceVSlice 416 32 56109277957538728 4231137805588296 p12 sourceV13
  have p14 : (∑ i∈Finset.range 480,sourceVSlice i)=64559502253695800 := join sourceVSlice 448 32 60340415763127024 4219086490568776 p13 sourceV14
  have p15 : (∑ i∈Finset.range 512,sourceVSlice i)=68766554609065088 := join sourceVSlice 480 32 64559502253695800 4207052355369288 p14 sourceV15
  have p16 : (∑ i∈Finset.range 544,sourceVSlice i)=72961590009054920 := join sourceVSlice 512 32 68766554609065088 4195035399989832 p15 sourceV16
  have p17 : (∑ i∈Finset.range 576,sourceVSlice i)=77144625633485328 := join sourceVSlice 544 32 72961590009054920 4183035624430408 p16 sourceV17
  have p18 : (∑ i∈Finset.range 608,sourceVSlice i)=81315678662176344 := join sourceVSlice 576 32 77144625633485328 4171053028691016 p17 sourceV18
  have p19 : (∑ i∈Finset.range 640,sourceVSlice i)=85474766274948000 := join sourceVSlice 608 32 81315678662176344 4159087612771656 p18 sourceV19
  have p20 : (∑ i∈Finset.range 672,sourceVSlice i)=89621905651620328 := join sourceVSlice 640 32 85474766274948000 4147139376672328 p19 sourceV20
  have p21 : (∑ i∈Finset.range 704,sourceVSlice i)=93757113972013360 := join sourceVSlice 672 32 89621905651620328 4135208320393032 p20 sourceV21
  have p22 : (∑ i∈Finset.range 736,sourceVSlice i)=97880408415947128 := join sourceVSlice 704 32 93757113972013360 4123294443933768 p21 sourceV22
  have p23 : (∑ i∈Finset.range 768,sourceVSlice i)=101991806163241664 := join sourceVSlice 736 32 97880408415947128 4111397747294536 p22 sourceV23
  have p24 : (∑ i∈Finset.range 800,sourceVSlice i)=106091324393717000 := join sourceVSlice 768 32 101991806163241664 4099518230475336 p23 sourceV24
  have p25 : (∑ i∈Finset.range 832,sourceVSlice i)=110178980287193168 := join sourceVSlice 800 32 106091324393717000 4087655893476168 p24 sourceV25
  have p26 : (∑ i∈Finset.range 864,sourceVSlice i)=114254791023490200 := join sourceVSlice 832 32 110178980287193168 4075810736297032 p25 sourceV26
  have p27 : (∑ i∈Finset.range 896,sourceVSlice i)=118318773782428128 := join sourceVSlice 864 32 114254791023490200 4063982758937928 p26 sourceV27
  have p28 : (∑ i∈Finset.range 928,sourceVSlice i)=122370945743826984 := join sourceVSlice 896 32 118318773782428128 4052171961398856 p27 sourceV28
  have p29 : (∑ i∈Finset.range 960,sourceVSlice i)=126411324087506800 := join sourceVSlice 928 32 122370945743826984 4040378343679816 p28 sourceV29
  have p30 : (∑ i∈Finset.range 992,sourceVSlice i)=130439925993287608 := join sourceVSlice 960 32 126411324087506800 4028601905780808 p29 sourceV30
  have p31 : (∑ i∈Finset.range 1024,sourceVSlice i)=134456768640989440 := join sourceVSlice 992 32 130439925993287608 4016842647701832 p30 sourceV31
  have p32 : (∑ i∈Finset.range 1056,sourceVSlice i)=138461869210432328 := join sourceVSlice 1024 32 134456768640989440 4005100569442888 p31 sourceV32
  have p33 : (∑ i∈Finset.range 1088,sourceVSlice i)=142455244881436304 := join sourceVSlice 1056 32 138461869210432328 3993375671003976 p32 sourceV33
  have p34 : (∑ i∈Finset.range 1120,sourceVSlice i)=146436912833821400 := join sourceVSlice 1088 32 142455244881436304 3981667952385096 p33 sourceV34
  have p35 : (∑ i∈Finset.range 1152,sourceVSlice i)=150406890247407648 := join sourceVSlice 1120 32 146436912833821400 3969977413586248 p34 sourceV35
  have p36 : (∑ i∈Finset.range 1184,sourceVSlice i)=154365194302015080 := join sourceVSlice 1152 32 150406890247407648 3958304054607432 p35 sourceV36
  have p37 : (∑ i∈Finset.range 1216,sourceVSlice i)=158311842177463728 := join sourceVSlice 1184 32 154365194302015080 3946647875448648 p36 sourceV37
  have p38 : (∑ i∈Finset.range 1248,sourceVSlice i)=162246851053573624 := join sourceVSlice 1216 32 158311842177463728 3935008876109896 p37 sourceV38
  have p39 : (∑ i∈Finset.range 1280,sourceVSlice i)=166170238110164800 := join sourceVSlice 1248 32 162246851053573624 3923387056591176 p38 sourceV39
  have p40 : (∑ i∈Finset.range 1312,sourceVSlice i)=170082020527057288 := join sourceVSlice 1280 32 166170238110164800 3911782416892488 p39 sourceV40
  have p41 : (∑ i∈Finset.range 1344,sourceVSlice i)=173982215484071120 := join sourceVSlice 1312 32 170082020527057288 3900194957013832 p40 sourceV41
  have p42 : (∑ i∈Finset.range 1376,sourceVSlice i)=177870840161026328 := join sourceVSlice 1344 32 173982215484071120 3888624676955208 p41 sourceV42
  have p43 : (∑ i∈Finset.range 1408,sourceVSlice i)=181747911737742944 := join sourceVSlice 1376 32 177870840161026328 3877071576716616 p42 sourceV43
  have p44 : (∑ i∈Finset.range 1431,sourceVSlice i)=184467070950502913 := join sourceVSlice 1408 23 181747911737742944 2719159212759969 p43 sourceV44
  exact p44

private def sourceMSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastMomentRow 1048575 24006459211 1430 22434 k r

private theorem sourceM0 : (∑ i∈Finset.range 32,sourceMSlice (0+i))=33514624276314720000 := by
  decide +kernel
private theorem sourceM1 : (∑ i∈Finset.range 32,sourceMSlice (32+i))=33514243982108617984 := by
  decide +kernel
private theorem sourceM2 : (∑ i∈Finset.range 32,sourceMSlice (64+i))=33513471980978623232 := by
  decide +kernel
private theorem sourceM3 : (∑ i∈Finset.range 32,sourceMSlice (96+i))=33512309372433742080 := by
  decide +kernel
private theorem sourceM4 : (∑ i∈Finset.range 32,sourceMSlice (128+i))=33510757255982980864 := by
  decide +kernel
private theorem sourceM5 : (∑ i∈Finset.range 32,sourceMSlice (160+i))=33508816731135345920 := by
  decide +kernel
private theorem sourceM6 : (∑ i∈Finset.range 32,sourceMSlice (192+i))=33506488897399843584 := by
  decide +kernel
private theorem sourceM7 : (∑ i∈Finset.range 32,sourceMSlice (224+i))=33503774854285480192 := by
  decide +kernel
private theorem sourceM8 : (∑ i∈Finset.range 32,sourceMSlice (256+i))=33500675701301262080 := by
  decide +kernel
private theorem sourceM9 : (∑ i∈Finset.range 32,sourceMSlice (288+i))=33497192537956195584 := by
  decide +kernel
private theorem sourceM10 : (∑ i∈Finset.range 32,sourceMSlice (320+i))=33493326463759287040 := by
  decide +kernel
private theorem sourceM11 : (∑ i∈Finset.range 32,sourceMSlice (352+i))=33489078578219542784 := by
  decide +kernel
private theorem sourceM12 : (∑ i∈Finset.range 32,sourceMSlice (384+i))=33484449980845969152 := by
  decide +kernel
private theorem sourceM13 : (∑ i∈Finset.range 32,sourceMSlice (416+i))=33479441771147572480 := by
  decide +kernel
private theorem sourceM14 : (∑ i∈Finset.range 32,sourceMSlice (448+i))=33474055048633359104 := by
  decide +kernel
private theorem sourceM15 : (∑ i∈Finset.range 32,sourceMSlice (480+i))=33468290912812335360 := by
  decide +kernel
private theorem sourceM16 : (∑ i∈Finset.range 32,sourceMSlice (512+i))=33462150463193507584 := by
  decide +kernel
private theorem sourceM17 : (∑ i∈Finset.range 32,sourceMSlice (544+i))=33455634799285882112 := by
  decide +kernel
private theorem sourceM18 : (∑ i∈Finset.range 32,sourceMSlice (576+i))=33448745020598465280 := by
  decide +kernel
private theorem sourceM19 : (∑ i∈Finset.range 32,sourceMSlice (608+i))=33441482226640263424 := by
  decide +kernel
private theorem sourceM20 : (∑ i∈Finset.range 32,sourceMSlice (640+i))=33433847516920282880 := by
  decide +kernel
private theorem sourceM21 : (∑ i∈Finset.range 32,sourceMSlice (672+i))=33425841990947529984 := by
  decide +kernel
private theorem sourceM22 : (∑ i∈Finset.range 32,sourceMSlice (704+i))=33417466748231011072 := by
  decide +kernel
private theorem sourceM23 : (∑ i∈Finset.range 32,sourceMSlice (736+i))=33408722888279732480 := by
  decide +kernel
private theorem sourceM24 : (∑ i∈Finset.range 32,sourceMSlice (768+i))=33399611510602700544 := by
  decide +kernel
private theorem sourceM25 : (∑ i∈Finset.range 32,sourceMSlice (800+i))=33390133714708921600 := by
  decide +kernel
private theorem sourceM26 : (∑ i∈Finset.range 32,sourceMSlice (832+i))=33380290600107401984 := by
  decide +kernel
private theorem sourceM27 : (∑ i∈Finset.range 32,sourceMSlice (864+i))=33370083266307148032 := by
  decide +kernel
private theorem sourceM28 : (∑ i∈Finset.range 32,sourceMSlice (896+i))=33359512812817166080 := by
  decide +kernel
private theorem sourceM29 : (∑ i∈Finset.range 32,sourceMSlice (928+i))=33348580339146462464 := by
  decide +kernel
private theorem sourceM30 : (∑ i∈Finset.range 32,sourceMSlice (960+i))=33337286944804043520 := by
  decide +kernel
private theorem sourceM31 : (∑ i∈Finset.range 32,sourceMSlice (992+i))=33325633729298915584 := by
  decide +kernel
private theorem sourceM32 : (∑ i∈Finset.range 32,sourceMSlice (1024+i))=33313621792140084992 := by
  decide +kernel
private theorem sourceM33 : (∑ i∈Finset.range 32,sourceMSlice (1056+i))=33301252232836558080 := by
  decide +kernel
private theorem sourceM34 : (∑ i∈Finset.range 32,sourceMSlice (1088+i))=33288526150897341184 := by
  decide +kernel
private theorem sourceM35 : (∑ i∈Finset.range 32,sourceMSlice (1120+i))=33275444645831440640 := by
  decide +kernel
private theorem sourceM36 : (∑ i∈Finset.range 32,sourceMSlice (1152+i))=33262008817147862784 := by
  decide +kernel
private theorem sourceM37 : (∑ i∈Finset.range 32,sourceMSlice (1184+i))=33248219764355613952 := by
  decide +kernel
private theorem sourceM38 : (∑ i∈Finset.range 32,sourceMSlice (1216+i))=33234078586963700480 := by
  decide +kernel
private theorem sourceM39 : (∑ i∈Finset.range 32,sourceMSlice (1248+i))=33219586384481128704 := by
  decide +kernel
private theorem sourceM40 : (∑ i∈Finset.range 32,sourceMSlice (1280+i))=33204744256416904960 := by
  decide +kernel
private theorem sourceM41 : (∑ i∈Finset.range 32,sourceMSlice (1312+i))=33189553302280035584 := by
  decide +kernel
private theorem sourceM42 : (∑ i∈Finset.range 32,sourceMSlice (1344+i))=33174014621579526912 := by
  decide +kernel
private theorem sourceM43 : (∑ i∈Finset.range 32,sourceMSlice (1376+i))=33158129313824385280 := by
  decide +kernel
private theorem sourceM44 : (∑ i∈Finset.range 23,sourceMSlice (1408+i))=23304615174136374680 := by
  decide +kernel

private theorem sourceM_total : fastMoment 1048575 24006459211 1430 22434=1492549817960095270296 := by
  have p0 : (∑ i∈Finset.range 32,sourceMSlice i)=33514624276314720000 := by simpa only [Nat.zero_add] using sourceM0
  have p1 : (∑ i∈Finset.range 64,sourceMSlice i)=67028868258423337984 := join sourceMSlice 32 32 33514624276314720000 33514243982108617984 p0 sourceM1
  have p2 : (∑ i∈Finset.range 96,sourceMSlice i)=100542340239401961216 := join sourceMSlice 64 32 67028868258423337984 33513471980978623232 p1 sourceM2
  have p3 : (∑ i∈Finset.range 128,sourceMSlice i)=134054649611835703296 := join sourceMSlice 96 32 100542340239401961216 33512309372433742080 p2 sourceM3
  have p4 : (∑ i∈Finset.range 160,sourceMSlice i)=167565406867818684160 := join sourceMSlice 128 32 134054649611835703296 33510757255982980864 p3 sourceM4
  have p5 : (∑ i∈Finset.range 192,sourceMSlice i)=201074223598954030080 := join sourceMSlice 160 32 167565406867818684160 33508816731135345920 p4 sourceM5
  have p6 : (∑ i∈Finset.range 224,sourceMSlice i)=234580712496353873664 := join sourceMSlice 192 32 201074223598954030080 33506488897399843584 p5 sourceM6
  have p7 : (∑ i∈Finset.range 256,sourceMSlice i)=268084487350639353856 := join sourceMSlice 224 32 234580712496353873664 33503774854285480192 p6 sourceM7
  have p8 : (∑ i∈Finset.range 288,sourceMSlice i)=301585163051940615936 := join sourceMSlice 256 32 268084487350639353856 33500675701301262080 p7 sourceM8
  have p9 : (∑ i∈Finset.range 320,sourceMSlice i)=335082355589896811520 := join sourceMSlice 288 32 301585163051940615936 33497192537956195584 p8 sourceM9
  have p10 : (∑ i∈Finset.range 352,sourceMSlice i)=368575682053656098560 := join sourceMSlice 320 32 335082355589896811520 33493326463759287040 p9 sourceM10
  have p11 : (∑ i∈Finset.range 384,sourceMSlice i)=402064760631875641344 := join sourceMSlice 352 32 368575682053656098560 33489078578219542784 p10 sourceM11
  have p12 : (∑ i∈Finset.range 416,sourceMSlice i)=435549210612721610496 := join sourceMSlice 384 32 402064760631875641344 33484449980845969152 p11 sourceM12
  have p13 : (∑ i∈Finset.range 448,sourceMSlice i)=469028652383869182976 := join sourceMSlice 416 32 435549210612721610496 33479441771147572480 p12 sourceM13
  have p14 : (∑ i∈Finset.range 480,sourceMSlice i)=502502707432502542080 := join sourceMSlice 448 32 469028652383869182976 33474055048633359104 p13 sourceM14
  have p15 : (∑ i∈Finset.range 512,sourceMSlice i)=535970998345314877440 := join sourceMSlice 480 32 502502707432502542080 33468290912812335360 p14 sourceM15
  have p16 : (∑ i∈Finset.range 544,sourceMSlice i)=569433148808508385024 := join sourceMSlice 512 32 535970998345314877440 33462150463193507584 p15 sourceM16
  have p17 : (∑ i∈Finset.range 576,sourceMSlice i)=602888783607794267136 := join sourceMSlice 544 32 569433148808508385024 33455634799285882112 p16 sourceM17
  have p18 : (∑ i∈Finset.range 608,sourceMSlice i)=636337528628392732416 := join sourceMSlice 576 32 602888783607794267136 33448745020598465280 p17 sourceM18
  have p19 : (∑ i∈Finset.range 640,sourceMSlice i)=669779010855032995840 := join sourceMSlice 608 32 636337528628392732416 33441482226640263424 p18 sourceM19
  have p20 : (∑ i∈Finset.range 672,sourceMSlice i)=703212858371953278720 := join sourceMSlice 640 32 669779010855032995840 33433847516920282880 p19 sourceM20
  have p21 : (∑ i∈Finset.range 704,sourceMSlice i)=736638700362900808704 := join sourceMSlice 672 32 703212858371953278720 33425841990947529984 p20 sourceM21
  have p22 : (∑ i∈Finset.range 736,sourceMSlice i)=770056167111131819776 := join sourceMSlice 704 32 736638700362900808704 33417466748231011072 p21 sourceM22
  have p23 : (∑ i∈Finset.range 768,sourceMSlice i)=803464889999411552256 := join sourceMSlice 736 32 770056167111131819776 33408722888279732480 p22 sourceM23
  have p24 : (∑ i∈Finset.range 800,sourceMSlice i)=836864501510014252800 := join sourceMSlice 768 32 803464889999411552256 33399611510602700544 p23 sourceM24
  have p25 : (∑ i∈Finset.range 832,sourceMSlice i)=870254635224723174400 := join sourceMSlice 800 32 836864501510014252800 33390133714708921600 p24 sourceM25
  have p26 : (∑ i∈Finset.range 864,sourceMSlice i)=903634925824830576384 := join sourceMSlice 832 32 870254635224723174400 33380290600107401984 p25 sourceM26
  have p27 : (∑ i∈Finset.range 896,sourceMSlice i)=937005009091137724416 := join sourceMSlice 864 32 903634925824830576384 33370083266307148032 p26 sourceM27
  have p28 : (∑ i∈Finset.range 928,sourceMSlice i)=970364521903954890496 := join sourceMSlice 896 32 937005009091137724416 33359512812817166080 p27 sourceM28
  have p29 : (∑ i∈Finset.range 960,sourceMSlice i)=1003713102243101352960 := join sourceMSlice 928 32 970364521903954890496 33348580339146462464 p28 sourceM29
  have p30 : (∑ i∈Finset.range 992,sourceMSlice i)=1037050389187905396480 := join sourceMSlice 960 32 1003713102243101352960 33337286944804043520 p29 sourceM30
  have p31 : (∑ i∈Finset.range 1024,sourceMSlice i)=1070376022917204312064 := join sourceMSlice 992 32 1037050389187905396480 33325633729298915584 p30 sourceM31
  have p32 : (∑ i∈Finset.range 1056,sourceMSlice i)=1103689644709344397056 := join sourceMSlice 1024 32 1070376022917204312064 33313621792140084992 p31 sourceM32
  have p33 : (∑ i∈Finset.range 1088,sourceMSlice i)=1136990896942180955136 := join sourceMSlice 1056 32 1103689644709344397056 33301252232836558080 p32 sourceM33
  have p34 : (∑ i∈Finset.range 1120,sourceMSlice i)=1170279423093078296320 := join sourceMSlice 1088 32 1136990896942180955136 33288526150897341184 p33 sourceM34
  have p35 : (∑ i∈Finset.range 1152,sourceMSlice i)=1203554867738909736960 := join sourceMSlice 1120 32 1170279423093078296320 33275444645831440640 p34 sourceM35
  have p36 : (∑ i∈Finset.range 1184,sourceMSlice i)=1236816876556057599744 := join sourceMSlice 1152 32 1203554867738909736960 33262008817147862784 p35 sourceM36
  have p37 : (∑ i∈Finset.range 1216,sourceMSlice i)=1270065096320413213696 := join sourceMSlice 1184 32 1236816876556057599744 33248219764355613952 p36 sourceM37
  have p38 : (∑ i∈Finset.range 1248,sourceMSlice i)=1303299174907376914176 := join sourceMSlice 1216 32 1270065096320413213696 33234078586963700480 p37 sourceM38
  have p39 : (∑ i∈Finset.range 1280,sourceMSlice i)=1336518761291858042880 := join sourceMSlice 1248 32 1303299174907376914176 33219586384481128704 p38 sourceM39
  have p40 : (∑ i∈Finset.range 1312,sourceMSlice i)=1369723505548274947840 := join sourceMSlice 1280 32 1336518761291858042880 33204744256416904960 p39 sourceM40
  have p41 : (∑ i∈Finset.range 1344,sourceMSlice i)=1402913058850554983424 := join sourceMSlice 1312 32 1369723505548274947840 33189553302280035584 p40 sourceM41
  have p42 : (∑ i∈Finset.range 1376,sourceMSlice i)=1436087073472134510336 := join sourceMSlice 1344 32 1402913058850554983424 33174014621579526912 p41 sourceM42
  have p43 : (∑ i∈Finset.range 1408,sourceMSlice i)=1469245202785958895616 := join sourceMSlice 1376 32 1436087073472134510336 33158129313824385280 p42 sourceM43
  have p44 : (∑ i∈Finset.range 1431,sourceMSlice i)=1492549817960095270296 := join sourceMSlice 1408 23 1469245202785958895616 23304615174136374680 p43 sourceM44
  exact p44

private def cofactorVSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastVolumeRow 1048575 24000947411 1429 22429 k r

private theorem cofactorV0 : (∑ i∈Finset.range 32,cofactorVSlice (0+i))=4387352770621128 := by
  decide +kernel
private theorem cofactorV1 : (∑ i∈Finset.range 32,cofactorVSlice (32+i))=4375080939980232 := by
  decide +kernel
private theorem cofactorV2 : (∑ i∈Finset.range 32,cofactorVSlice (64+i))=4362826289159368 := by
  decide +kernel
private theorem cofactorV3 : (∑ i∈Finset.range 32,cofactorVSlice (96+i))=4350588818158536 := by
  decide +kernel
private theorem cofactorV4 : (∑ i∈Finset.range 32,cofactorVSlice (128+i))=4338368526977736 := by
  decide +kernel
private theorem cofactorV5 : (∑ i∈Finset.range 32,cofactorVSlice (160+i))=4326165415616968 := by
  decide +kernel
private theorem cofactorV6 : (∑ i∈Finset.range 32,cofactorVSlice (192+i))=4313979484076232 := by
  decide +kernel
private theorem cofactorV7 : (∑ i∈Finset.range 32,cofactorVSlice (224+i))=4301810732355528 := by
  decide +kernel
private theorem cofactorV8 : (∑ i∈Finset.range 32,cofactorVSlice (256+i))=4289659160454856 := by
  decide +kernel
private theorem cofactorV9 : (∑ i∈Finset.range 32,cofactorVSlice (288+i))=4277524768374216 := by
  decide +kernel
private theorem cofactorV10 : (∑ i∈Finset.range 32,cofactorVSlice (320+i))=4265407556113608 := by
  decide +kernel
private theorem cofactorV11 : (∑ i∈Finset.range 32,cofactorVSlice (352+i))=4253307523673032 := by
  decide +kernel
private theorem cofactorV12 : (∑ i∈Finset.range 32,cofactorVSlice (384+i))=4241224671052488 := by
  decide +kernel
private theorem cofactorV13 : (∑ i∈Finset.range 32,cofactorVSlice (416+i))=4229158998251976 := by
  decide +kernel
private theorem cofactorV14 : (∑ i∈Finset.range 32,cofactorVSlice (448+i))=4217110505271496 := by
  decide +kernel
private theorem cofactorV15 : (∑ i∈Finset.range 32,cofactorVSlice (480+i))=4205079192111048 := by
  decide +kernel
private theorem cofactorV16 : (∑ i∈Finset.range 32,cofactorVSlice (512+i))=4193065058770632 := by
  decide +kernel
private theorem cofactorV17 : (∑ i∈Finset.range 32,cofactorVSlice (544+i))=4181068105250248 := by
  decide +kernel
private theorem cofactorV18 : (∑ i∈Finset.range 32,cofactorVSlice (576+i))=4169088331549896 := by
  decide +kernel
private theorem cofactorV19 : (∑ i∈Finset.range 32,cofactorVSlice (608+i))=4157125737669576 := by
  decide +kernel
private theorem cofactorV20 : (∑ i∈Finset.range 32,cofactorVSlice (640+i))=4145180323609288 := by
  decide +kernel
private theorem cofactorV21 : (∑ i∈Finset.range 32,cofactorVSlice (672+i))=4133252089369032 := by
  decide +kernel
private theorem cofactorV22 : (∑ i∈Finset.range 32,cofactorVSlice (704+i))=4121341034948808 := by
  decide +kernel
private theorem cofactorV23 : (∑ i∈Finset.range 32,cofactorVSlice (736+i))=4109447160348616 := by
  decide +kernel
private theorem cofactorV24 : (∑ i∈Finset.range 32,cofactorVSlice (768+i))=4097570465568456 := by
  decide +kernel
private theorem cofactorV25 : (∑ i∈Finset.range 32,cofactorVSlice (800+i))=4085710950608328 := by
  decide +kernel
private theorem cofactorV26 : (∑ i∈Finset.range 32,cofactorVSlice (832+i))=4073868615468232 := by
  decide +kernel
private theorem cofactorV27 : (∑ i∈Finset.range 32,cofactorVSlice (864+i))=4062043460148168 := by
  decide +kernel
private theorem cofactorV28 : (∑ i∈Finset.range 32,cofactorVSlice (896+i))=4050235484648136 := by
  decide +kernel
private theorem cofactorV29 : (∑ i∈Finset.range 32,cofactorVSlice (928+i))=4038444688968136 := by
  decide +kernel
private theorem cofactorV30 : (∑ i∈Finset.range 32,cofactorVSlice (960+i))=4026671073108168 := by
  decide +kernel
private theorem cofactorV31 : (∑ i∈Finset.range 32,cofactorVSlice (992+i))=4014914637068232 := by
  decide +kernel
private theorem cofactorV32 : (∑ i∈Finset.range 32,cofactorVSlice (1024+i))=4003175380848328 := by
  decide +kernel
private theorem cofactorV33 : (∑ i∈Finset.range 32,cofactorVSlice (1056+i))=3991453304448456 := by
  decide +kernel
private theorem cofactorV34 : (∑ i∈Finset.range 32,cofactorVSlice (1088+i))=3979748407868616 := by
  decide +kernel
private theorem cofactorV35 : (∑ i∈Finset.range 32,cofactorVSlice (1120+i))=3968060691108808 := by
  decide +kernel
private theorem cofactorV36 : (∑ i∈Finset.range 32,cofactorVSlice (1152+i))=3956390154169032 := by
  decide +kernel
private theorem cofactorV37 : (∑ i∈Finset.range 32,cofactorVSlice (1184+i))=3944736797049288 := by
  decide +kernel
private theorem cofactorV38 : (∑ i∈Finset.range 32,cofactorVSlice (1216+i))=3933100619749576 := by
  decide +kernel
private theorem cofactorV39 : (∑ i∈Finset.range 32,cofactorVSlice (1248+i))=3921481622269896 := by
  decide +kernel
private theorem cofactorV40 : (∑ i∈Finset.range 32,cofactorVSlice (1280+i))=3909879804610248 := by
  decide +kernel
private theorem cofactorV41 : (∑ i∈Finset.range 32,cofactorVSlice (1312+i))=3898295166770632 := by
  decide +kernel
private theorem cofactorV42 : (∑ i∈Finset.range 32,cofactorVSlice (1344+i))=3886727708751048 := by
  decide +kernel
private theorem cofactorV43 : (∑ i∈Finset.range 32,cofactorVSlice (1376+i))=3875177430551496 := by
  decide +kernel
private theorem cofactorV44 : (∑ i∈Finset.range 22,cofactorVSlice (1408+i))=2597157734581701 := by
  decide +kernel

private theorem cofactorV_total : fastVolume 1048575 24000947411 1429 22429=184259057392127525 := by
  have p0 : (∑ i∈Finset.range 32,cofactorVSlice i)=4387352770621128 := by simpa only [Nat.zero_add] using cofactorV0
  have p1 : (∑ i∈Finset.range 64,cofactorVSlice i)=8762433710601360 := join cofactorVSlice 32 32 4387352770621128 4375080939980232 p0 cofactorV1
  have p2 : (∑ i∈Finset.range 96,cofactorVSlice i)=13125259999760728 := join cofactorVSlice 64 32 8762433710601360 4362826289159368 p1 cofactorV2
  have p3 : (∑ i∈Finset.range 128,cofactorVSlice i)=17475848817919264 := join cofactorVSlice 96 32 13125259999760728 4350588818158536 p2 cofactorV3
  have p4 : (∑ i∈Finset.range 160,cofactorVSlice i)=21814217344897000 := join cofactorVSlice 128 32 17475848817919264 4338368526977736 p3 cofactorV4
  have p5 : (∑ i∈Finset.range 192,cofactorVSlice i)=26140382760513968 := join cofactorVSlice 160 32 21814217344897000 4326165415616968 p4 cofactorV5
  have p6 : (∑ i∈Finset.range 224,cofactorVSlice i)=30454362244590200 := join cofactorVSlice 192 32 26140382760513968 4313979484076232 p5 cofactorV6
  have p7 : (∑ i∈Finset.range 256,cofactorVSlice i)=34756172976945728 := join cofactorVSlice 224 32 30454362244590200 4301810732355528 p6 cofactorV7
  have p8 : (∑ i∈Finset.range 288,cofactorVSlice i)=39045832137400584 := join cofactorVSlice 256 32 34756172976945728 4289659160454856 p7 cofactorV8
  have p9 : (∑ i∈Finset.range 320,cofactorVSlice i)=43323356905774800 := join cofactorVSlice 288 32 39045832137400584 4277524768374216 p8 cofactorV9
  have p10 : (∑ i∈Finset.range 352,cofactorVSlice i)=47588764461888408 := join cofactorVSlice 320 32 43323356905774800 4265407556113608 p9 cofactorV10
  have p11 : (∑ i∈Finset.range 384,cofactorVSlice i)=51842071985561440 := join cofactorVSlice 352 32 47588764461888408 4253307523673032 p10 cofactorV11
  have p12 : (∑ i∈Finset.range 416,cofactorVSlice i)=56083296656613928 := join cofactorVSlice 384 32 51842071985561440 4241224671052488 p11 cofactorV12
  have p13 : (∑ i∈Finset.range 448,cofactorVSlice i)=60312455654865904 := join cofactorVSlice 416 32 56083296656613928 4229158998251976 p12 cofactorV13
  have p14 : (∑ i∈Finset.range 480,cofactorVSlice i)=64529566160137400 := join cofactorVSlice 448 32 60312455654865904 4217110505271496 p13 cofactorV14
  have p15 : (∑ i∈Finset.range 512,cofactorVSlice i)=68734645352248448 := join cofactorVSlice 480 32 64529566160137400 4205079192111048 p14 cofactorV15
  have p16 : (∑ i∈Finset.range 544,cofactorVSlice i)=72927710411019080 := join cofactorVSlice 512 32 68734645352248448 4193065058770632 p15 cofactorV16
  have p17 : (∑ i∈Finset.range 576,cofactorVSlice i)=77108778516269328 := join cofactorVSlice 544 32 72927710411019080 4181068105250248 p16 cofactorV17
  have p18 : (∑ i∈Finset.range 608,cofactorVSlice i)=81277866847819224 := join cofactorVSlice 576 32 77108778516269328 4169088331549896 p17 cofactorV18
  have p19 : (∑ i∈Finset.range 640,cofactorVSlice i)=85434992585488800 := join cofactorVSlice 608 32 81277866847819224 4157125737669576 p18 cofactorV19
  have p20 : (∑ i∈Finset.range 672,cofactorVSlice i)=89580172909098088 := join cofactorVSlice 640 32 85434992585488800 4145180323609288 p19 cofactorV20
  have p21 : (∑ i∈Finset.range 704,cofactorVSlice i)=93713424998467120 := join cofactorVSlice 672 32 89580172909098088 4133252089369032 p20 cofactorV21
  have p22 : (∑ i∈Finset.range 736,cofactorVSlice i)=97834766033415928 := join cofactorVSlice 704 32 93713424998467120 4121341034948808 p21 cofactorV22
  have p23 : (∑ i∈Finset.range 768,cofactorVSlice i)=101944213193764544 := join cofactorVSlice 736 32 97834766033415928 4109447160348616 p22 cofactorV23
  have p24 : (∑ i∈Finset.range 800,cofactorVSlice i)=106041783659333000 := join cofactorVSlice 768 32 101944213193764544 4097570465568456 p23 cofactorV24
  have p25 : (∑ i∈Finset.range 832,cofactorVSlice i)=110127494609941328 := join cofactorVSlice 800 32 106041783659333000 4085710950608328 p24 cofactorV25
  have p26 : (∑ i∈Finset.range 864,cofactorVSlice i)=114201363225409560 := join cofactorVSlice 832 32 110127494609941328 4073868615468232 p25 cofactorV26
  have p27 : (∑ i∈Finset.range 896,cofactorVSlice i)=118263406685557728 := join cofactorVSlice 864 32 114201363225409560 4062043460148168 p26 cofactorV27
  have p28 : (∑ i∈Finset.range 928,cofactorVSlice i)=122313642170205864 := join cofactorVSlice 896 32 118263406685557728 4050235484648136 p27 cofactorV28
  have p29 : (∑ i∈Finset.range 960,cofactorVSlice i)=126352086859174000 := join cofactorVSlice 928 32 122313642170205864 4038444688968136 p28 cofactorV29
  have p30 : (∑ i∈Finset.range 992,cofactorVSlice i)=130378757932282168 := join cofactorVSlice 960 32 126352086859174000 4026671073108168 p29 cofactorV30
  have p31 : (∑ i∈Finset.range 1024,cofactorVSlice i)=134393672569350400 := join cofactorVSlice 992 32 130378757932282168 4014914637068232 p30 cofactorV31
  have p32 : (∑ i∈Finset.range 1056,cofactorVSlice i)=138396847950198728 := join cofactorVSlice 1024 32 134393672569350400 4003175380848328 p31 cofactorV32
  have p33 : (∑ i∈Finset.range 1088,cofactorVSlice i)=142388301254647184 := join cofactorVSlice 1056 32 138396847950198728 3991453304448456 p32 cofactorV33
  have p34 : (∑ i∈Finset.range 1120,cofactorVSlice i)=146368049662515800 := join cofactorVSlice 1088 32 142388301254647184 3979748407868616 p33 cofactorV34
  have p35 : (∑ i∈Finset.range 1152,cofactorVSlice i)=150336110353624608 := join cofactorVSlice 1120 32 146368049662515800 3968060691108808 p34 cofactorV35
  have p36 : (∑ i∈Finset.range 1184,cofactorVSlice i)=154292500507793640 := join cofactorVSlice 1152 32 150336110353624608 3956390154169032 p35 cofactorV36
  have p37 : (∑ i∈Finset.range 1216,cofactorVSlice i)=158237237304842928 := join cofactorVSlice 1184 32 154292500507793640 3944736797049288 p36 cofactorV37
  have p38 : (∑ i∈Finset.range 1248,cofactorVSlice i)=162170337924592504 := join cofactorVSlice 1216 32 158237237304842928 3933100619749576 p37 cofactorV38
  have p39 : (∑ i∈Finset.range 1280,cofactorVSlice i)=166091819546862400 := join cofactorVSlice 1248 32 162170337924592504 3921481622269896 p38 cofactorV39
  have p40 : (∑ i∈Finset.range 1312,cofactorVSlice i)=170001699351472648 := join cofactorVSlice 1280 32 166091819546862400 3909879804610248 p39 cofactorV40
  have p41 : (∑ i∈Finset.range 1344,cofactorVSlice i)=173899994518243280 := join cofactorVSlice 1312 32 170001699351472648 3898295166770632 p40 cofactorV41
  have p42 : (∑ i∈Finset.range 1376,cofactorVSlice i)=177786722226994328 := join cofactorVSlice 1344 32 173899994518243280 3886727708751048 p41 cofactorV42
  have p43 : (∑ i∈Finset.range 1408,cofactorVSlice i)=181661899657545824 := join cofactorVSlice 1376 32 177786722226994328 3875177430551496 p42 cofactorV43
  have p44 : (∑ i∈Finset.range 1430,cofactorVSlice i)=184259057392127525 := join cofactorVSlice 1408 22 181661899657545824 2597157734581701 p43 cofactorV44
  exact p44

private def cofactorMSlice (k : ℕ) : ℕ := ∑ r∈Finset.range 2,fastMomentRow 1048575 24000947411 1429 22429 k r

private theorem cofactorM0 : (∑ i∈Finset.range 32,cofactorMSlice (0+i))=33491571123243252320 := by
  decide +kernel
private theorem cofactorM1 : (∑ i∈Finset.range 32,cofactorMSlice (32+i))=33491190916463013984 := by
  decide +kernel
private theorem cofactorM2 : (∑ i∈Finset.range 32,cofactorMSlice (64+i))=33490419093064214112 := by
  decide +kernel
private theorem cofactorM3 : (∑ i∈Finset.range 32,cofactorMSlice (96+i))=33489256752555859040 := by
  decide +kernel
private theorem cofactorM4 : (∑ i∈Finset.range 32,cofactorMSlice (128+i))=33487704994446955104 := by
  decide +kernel
private theorem cofactorM5 : (∑ i∈Finset.range 32,cofactorMSlice (160+i))=33485764918246508640 := by
  decide +kernel
private theorem cofactorM6 : (∑ i∈Finset.range 32,cofactorMSlice (192+i))=33483437623463525984 := by
  decide +kernel
private theorem cofactorM7 : (∑ i∈Finset.range 32,cofactorMSlice (224+i))=33480724209607013472 := by
  decide +kernel
private theorem cofactorM8 : (∑ i∈Finset.range 32,cofactorMSlice (256+i))=33477625776185977440 := by
  decide +kernel
private theorem cofactorM9 : (∑ i∈Finset.range 32,cofactorMSlice (288+i))=33474143422709424224 := by
  decide +kernel
private theorem cofactorM10 : (∑ i∈Finset.range 32,cofactorMSlice (320+i))=33470278248686360160 := by
  decide +kernel
private theorem cofactorM11 : (∑ i∈Finset.range 32,cofactorMSlice (352+i))=33466031353625791584 := by
  decide +kernel
private theorem cofactorM12 : (∑ i∈Finset.range 32,cofactorMSlice (384+i))=33461403837036724832 := by
  decide +kernel
private theorem cofactorM13 : (∑ i∈Finset.range 32,cofactorMSlice (416+i))=33456396798428166240 := by
  decide +kernel
private theorem cofactorM14 : (∑ i∈Finset.range 32,cofactorMSlice (448+i))=33451011337309122144 := by
  decide +kernel
private theorem cofactorM15 : (∑ i∈Finset.range 32,cofactorMSlice (480+i))=33445248553188598880 := by
  decide +kernel
private theorem cofactorM16 : (∑ i∈Finset.range 32,cofactorMSlice (512+i))=33439109545575602784 := by
  decide +kernel
private theorem cofactorM17 : (∑ i∈Finset.range 32,cofactorMSlice (544+i))=33432595413979140192 := by
  decide +kernel
private theorem cofactorM18 : (∑ i∈Finset.range 32,cofactorMSlice (576+i))=33425707257908217440 := by
  decide +kernel
private theorem cofactorM19 : (∑ i∈Finset.range 32,cofactorMSlice (608+i))=33418446176871840864 := by
  decide +kernel
private theorem cofactorM20 : (∑ i∈Finset.range 32,cofactorMSlice (640+i))=33410813270379016800 := by
  decide +kernel
private theorem cofactorM21 : (∑ i∈Finset.range 32,cofactorMSlice (672+i))=33402809637938751584 := by
  decide +kernel
private theorem cofactorM22 : (∑ i∈Finset.range 32,cofactorMSlice (704+i))=33394436379060051552 := by
  decide +kernel
private theorem cofactorM23 : (∑ i∈Finset.range 32,cofactorMSlice (736+i))=33385694593251923040 := by
  decide +kernel
private theorem cofactorM24 : (∑ i∈Finset.range 32,cofactorMSlice (768+i))=33376585380023372384 := by
  decide +kernel
private theorem cofactorM25 : (∑ i∈Finset.range 32,cofactorMSlice (800+i))=33367109838883405920 := by
  decide +kernel
private theorem cofactorM26 : (∑ i∈Finset.range 32,cofactorMSlice (832+i))=33357269069341029984 := by
  decide +kernel
private theorem cofactorM27 : (∑ i∈Finset.range 32,cofactorMSlice (864+i))=33347064170905250912 := by
  decide +kernel
private theorem cofactorM28 : (∑ i∈Finset.range 32,cofactorMSlice (896+i))=33336496243085075040 := by
  decide +kernel
private theorem cofactorM29 : (∑ i∈Finset.range 32,cofactorMSlice (928+i))=33325566385389508704 := by
  decide +kernel
private theorem cofactorM30 : (∑ i∈Finset.range 32,cofactorMSlice (960+i))=33314275697327558240 := by
  decide +kernel
private theorem cofactorM31 : (∑ i∈Finset.range 32,cofactorMSlice (992+i))=33302625278408229984 := by
  decide +kernel
private theorem cofactorM32 : (∑ i∈Finset.range 32,cofactorMSlice (1024+i))=33290616228140530272 := by
  decide +kernel
private theorem cofactorM33 : (∑ i∈Finset.range 32,cofactorMSlice (1056+i))=33278249646033465440 := by
  decide +kernel
private theorem cofactorM34 : (∑ i∈Finset.range 32,cofactorMSlice (1088+i))=33265526631596041824 := by
  decide +kernel
private theorem cofactorM35 : (∑ i∈Finset.range 32,cofactorMSlice (1120+i))=33252448284337265760 := by
  decide +kernel
private theorem cofactorM36 : (∑ i∈Finset.range 32,cofactorMSlice (1152+i))=33239015703766143584 := by
  decide +kernel
private theorem cofactorM37 : (∑ i∈Finset.range 32,cofactorMSlice (1184+i))=33225229989391681632 := by
  decide +kernel
private theorem cofactorM38 : (∑ i∈Finset.range 32,cofactorMSlice (1216+i))=33211092240722886240 := by
  decide +kernel
private theorem cofactorM39 : (∑ i∈Finset.range 32,cofactorMSlice (1248+i))=33196603557268763744 := by
  decide +kernel
private theorem cofactorM40 : (∑ i∈Finset.range 32,cofactorMSlice (1280+i))=33181765038538320480 := by
  decide +kernel
private theorem cofactorM41 : (∑ i∈Finset.range 32,cofactorMSlice (1312+i))=33166577784040562784 := by
  decide +kernel
private theorem cofactorM42 : (∑ i∈Finset.range 32,cofactorMSlice (1344+i))=33151042893284496992 := by
  decide +kernel
private theorem cofactorM43 : (∑ i∈Finset.range 32,cofactorMSlice (1376+i))=33135161465779129440 := by
  decide +kernel
private theorem cofactorM44 : (∑ i∈Finset.range 22,cofactorMSlice (1408+i))=22253597399498729454 := by
  decide +kernel

private theorem cofactorM_total : fastMoment 1048575 24000947411 1429 22429=1490485740158986501230 := by
  have p0 : (∑ i∈Finset.range 32,cofactorMSlice i)=33491571123243252320 := by simpa only [Nat.zero_add] using cofactorM0
  have p1 : (∑ i∈Finset.range 64,cofactorMSlice i)=66982762039706266304 := join cofactorMSlice 32 32 33491571123243252320 33491190916463013984 p0 cofactorM1
  have p2 : (∑ i∈Finset.range 96,cofactorMSlice i)=100473181132770480416 := join cofactorMSlice 64 32 66982762039706266304 33490419093064214112 p1 cofactorM2
  have p3 : (∑ i∈Finset.range 128,cofactorMSlice i)=133962437885326339456 := join cofactorMSlice 96 32 100473181132770480416 33489256752555859040 p2 cofactorM3
  have p4 : (∑ i∈Finset.range 160,cofactorMSlice i)=167450142879773294560 := join cofactorMSlice 128 32 133962437885326339456 33487704994446955104 p3 cofactorM4
  have p5 : (∑ i∈Finset.range 192,cofactorMSlice i)=200935907798019803200 := join cofactorMSlice 160 32 167450142879773294560 33485764918246508640 p4 cofactorM5
  have p6 : (∑ i∈Finset.range 224,cofactorMSlice i)=234419345421483329184 := join cofactorMSlice 192 32 200935907798019803200 33483437623463525984 p5 cofactorM6
  have p7 : (∑ i∈Finset.range 256,cofactorMSlice i)=267900069631090342656 := join cofactorMSlice 224 32 234419345421483329184 33480724209607013472 p6 cofactorM7
  have p8 : (∑ i∈Finset.range 288,cofactorMSlice i)=301377695407276320096 := join cofactorMSlice 256 32 267900069631090342656 33477625776185977440 p7 cofactorM8
  have p9 : (∑ i∈Finset.range 320,cofactorMSlice i)=334851838829985744320 := join cofactorMSlice 288 32 301377695407276320096 33474143422709424224 p8 cofactorM9
  have p10 : (∑ i∈Finset.range 352,cofactorMSlice i)=368322117078672104480 := join cofactorMSlice 320 32 334851838829985744320 33470278248686360160 p9 cofactorM10
  have p11 : (∑ i∈Finset.range 384,cofactorMSlice i)=401788148432297896064 := join cofactorMSlice 352 32 368322117078672104480 33466031353625791584 p10 cofactorM11
  have p12 : (∑ i∈Finset.range 416,cofactorMSlice i)=435249552269334620896 := join cofactorMSlice 384 32 401788148432297896064 33461403837036724832 p11 cofactorM12
  have p13 : (∑ i∈Finset.range 448,cofactorMSlice i)=468705949067762787136 := join cofactorMSlice 416 32 435249552269334620896 33456396798428166240 p12 cofactorM13
  have p14 : (∑ i∈Finset.range 480,cofactorMSlice i)=502156960405071909280 := join cofactorMSlice 448 32 468705949067762787136 33451011337309122144 p13 cofactorM14
  have p15 : (∑ i∈Finset.range 512,cofactorMSlice i)=535602208958260508160 := join cofactorMSlice 480 32 502156960405071909280 33445248553188598880 p14 cofactorM15
  have p16 : (∑ i∈Finset.range 544,cofactorMSlice i)=569041318503836110944 := join cofactorMSlice 512 32 535602208958260508160 33439109545575602784 p15 cofactorM16
  have p17 : (∑ i∈Finset.range 576,cofactorMSlice i)=602473913917815251136 := join cofactorMSlice 544 32 569041318503836110944 33432595413979140192 p16 cofactorM17
  have p18 : (∑ i∈Finset.range 608,cofactorMSlice i)=635899621175723468576 := join cofactorMSlice 576 32 602473913917815251136 33425707257908217440 p17 cofactorM18
  have p19 : (∑ i∈Finset.range 640,cofactorMSlice i)=669318067352595309440 := join cofactorMSlice 608 32 635899621175723468576 33418446176871840864 p18 cofactorM19
  have p20 : (∑ i∈Finset.range 672,cofactorMSlice i)=702728880622974326240 := join cofactorMSlice 640 32 669318067352595309440 33410813270379016800 p19 cofactorM20
  have p21 : (∑ i∈Finset.range 704,cofactorMSlice i)=736131690260913077824 := join cofactorMSlice 672 32 702728880622974326240 33402809637938751584 p20 cofactorM21
  have p22 : (∑ i∈Finset.range 736,cofactorMSlice i)=769526126639973129376 := join cofactorMSlice 704 32 736131690260913077824 33394436379060051552 p21 cofactorM22
  have p23 : (∑ i∈Finset.range 768,cofactorMSlice i)=802911821233225052416 := join cofactorMSlice 736 32 769526126639973129376 33385694593251923040 p22 cofactorM23
  have p24 : (∑ i∈Finset.range 800,cofactorMSlice i)=836288406613248424800 := join cofactorMSlice 768 32 802911821233225052416 33376585380023372384 p23 cofactorM24
  have p25 : (∑ i∈Finset.range 832,cofactorMSlice i)=869655516452131830720 := join cofactorMSlice 800 32 836288406613248424800 33367109838883405920 p24 cofactorM25
  have p26 : (∑ i∈Finset.range 864,cofactorMSlice i)=903012785521472860704 := join cofactorMSlice 832 32 869655516452131830720 33357269069341029984 p25 cofactorM26
  have p27 : (∑ i∈Finset.range 896,cofactorMSlice i)=936359849692378111616 := join cofactorMSlice 864 32 903012785521472860704 33347064170905250912 p26 cofactorM27
  have p28 : (∑ i∈Finset.range 928,cofactorMSlice i)=969696345935463186656 := join cofactorMSlice 896 32 936359849692378111616 33336496243085075040 p27 cofactorM28
  have p29 : (∑ i∈Finset.range 960,cofactorMSlice i)=1003021912320852695360 := join cofactorMSlice 928 32 969696345935463186656 33325566385389508704 p28 cofactorM29
  have p30 : (∑ i∈Finset.range 992,cofactorMSlice i)=1036336188018180253600 := join cofactorMSlice 960 32 1003021912320852695360 33314275697327558240 p29 cofactorM30
  have p31 : (∑ i∈Finset.range 1024,cofactorMSlice i)=1069638813296588483584 := join cofactorMSlice 992 32 1036336188018180253600 33302625278408229984 p30 cofactorM31
  have p32 : (∑ i∈Finset.range 1056,cofactorMSlice i)=1102929429524729013856 := join cofactorMSlice 1024 32 1069638813296588483584 33290616228140530272 p31 cofactorM32
  have p33 : (∑ i∈Finset.range 1088,cofactorMSlice i)=1136207679170762479296 := join cofactorMSlice 1056 32 1102929429524729013856 33278249646033465440 p32 cofactorM33
  have p34 : (∑ i∈Finset.range 1120,cofactorMSlice i)=1169473205802358521120 := join cofactorMSlice 1088 32 1136207679170762479296 33265526631596041824 p33 cofactorM34
  have p35 : (∑ i∈Finset.range 1152,cofactorMSlice i)=1202725654086695786880 := join cofactorMSlice 1120 32 1169473205802358521120 33252448284337265760 p34 cofactorM35
  have p36 : (∑ i∈Finset.range 1184,cofactorMSlice i)=1235964669790461930464 := join cofactorMSlice 1152 32 1202725654086695786880 33239015703766143584 p35 cofactorM36
  have p37 : (∑ i∈Finset.range 1216,cofactorMSlice i)=1269189899779853612096 := join cofactorMSlice 1184 32 1235964669790461930464 33225229989391681632 p36 cofactorM37
  have p38 : (∑ i∈Finset.range 1248,cofactorMSlice i)=1302400992020576498336 := join cofactorMSlice 1216 32 1269189899779853612096 33211092240722886240 p37 cofactorM38
  have p39 : (∑ i∈Finset.range 1280,cofactorMSlice i)=1335597595577845262080 := join cofactorMSlice 1248 32 1302400992020576498336 33196603557268763744 p38 cofactorM39
  have p40 : (∑ i∈Finset.range 1312,cofactorMSlice i)=1368779360616383582560 := join cofactorMSlice 1280 32 1335597595577845262080 33181765038538320480 p39 cofactorM40
  have p41 : (∑ i∈Finset.range 1344,cofactorMSlice i)=1401945938400424145344 := join cofactorMSlice 1312 32 1368779360616383582560 33166577784040562784 p40 cofactorM41
  have p42 : (∑ i∈Finset.range 1376,cofactorMSlice i)=1435096981293708642336 := join cofactorMSlice 1344 32 1401945938400424145344 33151042893284496992 p41 cofactorM42
  have p43 : (∑ i∈Finset.range 1408,cofactorMSlice i)=1468232142759487771776 := join cofactorMSlice 1376 32 1435096981293708642336 33135161465779129440 p42 cofactorM43
  have p44 : (∑ i∈Finset.range 1430,cofactorMSlice i)=1490485740158986501230 := join cofactorMSlice 1408 22 1468232142759487771776 22253597399498729454 p43 cofactorM44
  exact p44

private def primaryMSlice (k : ℕ) : ℕ := let n := 8012-k
  basic k n+(if k+1≤1430 then basic (k+1) n else 0)+
    (if k+2≤1430 then high k n (1430-k+1-2) else 0)

private theorem primaryM0 : (∑ i∈Finset.range 32,primaryMSlice (0+i))=14094849424008 := by
  decide +kernel
private theorem primaryM1 : (∑ i∈Finset.range 32,primaryMSlice (32+i))=13939752596872 := by
  decide +kernel
private theorem primaryM2 : (∑ i∈Finset.range 32,primaryMSlice (64+i))=13785535475848 := by
  decide +kernel
private theorem primaryM3 : (∑ i∈Finset.range 32,primaryMSlice (96+i))=13632197012360 := by
  decide +kernel
private theorem primaryM4 : (∑ i∈Finset.range 32,primaryMSlice (128+i))=13479736157832 := by
  decide +kernel
private theorem primaryM5 : (∑ i∈Finset.range 32,primaryMSlice (160+i))=13328151863688 := by
  decide +kernel
private theorem primaryM6 : (∑ i∈Finset.range 32,primaryMSlice (192+i))=13177443081352 := by
  decide +kernel
private theorem primaryM7 : (∑ i∈Finset.range 32,primaryMSlice (224+i))=13027608762248 := by
  decide +kernel
private theorem primaryM8 : (∑ i∈Finset.range 32,primaryMSlice (256+i))=12878647857800 := by
  decide +kernel
private theorem primaryM9 : (∑ i∈Finset.range 32,primaryMSlice (288+i))=12730559319432 := by
  decide +kernel
private theorem primaryM10 : (∑ i∈Finset.range 32,primaryMSlice (320+i))=12583342098568 := by
  decide +kernel
private theorem primaryM11 : (∑ i∈Finset.range 32,primaryMSlice (352+i))=12436995146632 := by
  decide +kernel
private theorem primaryM12 : (∑ i∈Finset.range 32,primaryMSlice (384+i))=12291517415048 := by
  decide +kernel
private theorem primaryM13 : (∑ i∈Finset.range 32,primaryMSlice (416+i))=12146907855240 := by
  decide +kernel
private theorem primaryM14 : (∑ i∈Finset.range 32,primaryMSlice (448+i))=12003165418632 := by
  decide +kernel
private theorem primaryM15 : (∑ i∈Finset.range 32,primaryMSlice (480+i))=11860289056648 := by
  decide +kernel
private theorem primaryM16 : (∑ i∈Finset.range 32,primaryMSlice (512+i))=11718277720712 := by
  decide +kernel
private theorem primaryM17 : (∑ i∈Finset.range 32,primaryMSlice (544+i))=11577130362248 := by
  decide +kernel
private theorem primaryM18 : (∑ i∈Finset.range 32,primaryMSlice (576+i))=11436845932680 := by
  decide +kernel
private theorem primaryM19 : (∑ i∈Finset.range 32,primaryMSlice (608+i))=11297423383432 := by
  decide +kernel
private theorem primaryM20 : (∑ i∈Finset.range 32,primaryMSlice (640+i))=11158861665928 := by
  decide +kernel
private theorem primaryM21 : (∑ i∈Finset.range 32,primaryMSlice (672+i))=11021159731592 := by
  decide +kernel
private theorem primaryM22 : (∑ i∈Finset.range 32,primaryMSlice (704+i))=10884316531848 := by
  decide +kernel
private theorem primaryM23 : (∑ i∈Finset.range 32,primaryMSlice (736+i))=10748331018120 := by
  decide +kernel
private theorem primaryM24 : (∑ i∈Finset.range 32,primaryMSlice (768+i))=10613202141832 := by
  decide +kernel
private theorem primaryM25 : (∑ i∈Finset.range 32,primaryMSlice (800+i))=10478928854408 := by
  decide +kernel
private theorem primaryM26 : (∑ i∈Finset.range 32,primaryMSlice (832+i))=10345510107272 := by
  decide +kernel
private theorem primaryM27 : (∑ i∈Finset.range 32,primaryMSlice (864+i))=10212944851848 := by
  decide +kernel
private theorem primaryM28 : (∑ i∈Finset.range 32,primaryMSlice (896+i))=10081232039560 := by
  decide +kernel
private theorem primaryM29 : (∑ i∈Finset.range 32,primaryMSlice (928+i))=9950370621832 := by
  decide +kernel
private theorem primaryM30 : (∑ i∈Finset.range 32,primaryMSlice (960+i))=9820359550088 := by
  decide +kernel
private theorem primaryM31 : (∑ i∈Finset.range 32,primaryMSlice (992+i))=9691197775752 := by
  decide +kernel
private theorem primaryM32 : (∑ i∈Finset.range 32,primaryMSlice (1024+i))=9562884250248 := by
  decide +kernel
private theorem primaryM33 : (∑ i∈Finset.range 32,primaryMSlice (1056+i))=9435417925000 := by
  decide +kernel
private theorem primaryM34 : (∑ i∈Finset.range 32,primaryMSlice (1088+i))=9308797751432 := by
  decide +kernel
private theorem primaryM35 : (∑ i∈Finset.range 32,primaryMSlice (1120+i))=9183022680968 := by
  decide +kernel
private theorem primaryM36 : (∑ i∈Finset.range 32,primaryMSlice (1152+i))=9058091665032 := by
  decide +kernel
private theorem primaryM37 : (∑ i∈Finset.range 32,primaryMSlice (1184+i))=8934003655048 := by
  decide +kernel
private theorem primaryM38 : (∑ i∈Finset.range 32,primaryMSlice (1216+i))=8810757602440 := by
  decide +kernel
private theorem primaryM39 : (∑ i∈Finset.range 32,primaryMSlice (1248+i))=8688352458632 := by
  decide +kernel
private theorem primaryM40 : (∑ i∈Finset.range 32,primaryMSlice (1280+i))=8566787175048 := by
  decide +kernel
private theorem primaryM41 : (∑ i∈Finset.range 32,primaryMSlice (1312+i))=8446060703112 := by
  decide +kernel
private theorem primaryM42 : (∑ i∈Finset.range 32,primaryMSlice (1344+i))=8326171994248 := by
  decide +kernel
private theorem primaryM43 : (∑ i∈Finset.range 32,primaryMSlice (1376+i))=8207119999880 := by
  decide +kernel
private theorem primaryM44 : (∑ i∈Finset.range 23,primaryMSlice (1408+i))=5699800349439 := by
  decide +kernel

private theorem primaryM_total : localMoment 8012 1430=490660059041887 := by
  have p0 : (∑ i∈Finset.range 32,primaryMSlice i)=14094849424008 := by simpa only [Nat.zero_add] using primaryM0
  have p1 : (∑ i∈Finset.range 64,primaryMSlice i)=28034602020880 := join primaryMSlice 32 32 14094849424008 13939752596872 p0 primaryM1
  have p2 : (∑ i∈Finset.range 96,primaryMSlice i)=41820137496728 := join primaryMSlice 64 32 28034602020880 13785535475848 p1 primaryM2
  have p3 : (∑ i∈Finset.range 128,primaryMSlice i)=55452334509088 := join primaryMSlice 96 32 41820137496728 13632197012360 p2 primaryM3
  have p4 : (∑ i∈Finset.range 160,primaryMSlice i)=68932070666920 := join primaryMSlice 128 32 55452334509088 13479736157832 p3 primaryM4
  have p5 : (∑ i∈Finset.range 192,primaryMSlice i)=82260222530608 := join primaryMSlice 160 32 68932070666920 13328151863688 p4 primaryM5
  have p6 : (∑ i∈Finset.range 224,primaryMSlice i)=95437665611960 := join primaryMSlice 192 32 82260222530608 13177443081352 p5 primaryM6
  have p7 : (∑ i∈Finset.range 256,primaryMSlice i)=108465274374208 := join primaryMSlice 224 32 95437665611960 13027608762248 p6 primaryM7
  have p8 : (∑ i∈Finset.range 288,primaryMSlice i)=121343922232008 := join primaryMSlice 256 32 108465274374208 12878647857800 p7 primaryM8
  have p9 : (∑ i∈Finset.range 320,primaryMSlice i)=134074481551440 := join primaryMSlice 288 32 121343922232008 12730559319432 p8 primaryM9
  have p10 : (∑ i∈Finset.range 352,primaryMSlice i)=146657823650008 := join primaryMSlice 320 32 134074481551440 12583342098568 p9 primaryM10
  have p11 : (∑ i∈Finset.range 384,primaryMSlice i)=159094818796640 := join primaryMSlice 352 32 146657823650008 12436995146632 p10 primaryM11
  have p12 : (∑ i∈Finset.range 416,primaryMSlice i)=171386336211688 := join primaryMSlice 384 32 159094818796640 12291517415048 p11 primaryM12
  have p13 : (∑ i∈Finset.range 448,primaryMSlice i)=183533244066928 := join primaryMSlice 416 32 171386336211688 12146907855240 p12 primaryM13
  have p14 : (∑ i∈Finset.range 480,primaryMSlice i)=195536409485560 := join primaryMSlice 448 32 183533244066928 12003165418632 p13 primaryM14
  have p15 : (∑ i∈Finset.range 512,primaryMSlice i)=207396698542208 := join primaryMSlice 480 32 195536409485560 11860289056648 p14 primaryM15
  have p16 : (∑ i∈Finset.range 544,primaryMSlice i)=219114976262920 := join primaryMSlice 512 32 207396698542208 11718277720712 p15 primaryM16
  have p17 : (∑ i∈Finset.range 576,primaryMSlice i)=230692106625168 := join primaryMSlice 544 32 219114976262920 11577130362248 p16 primaryM17
  have p18 : (∑ i∈Finset.range 608,primaryMSlice i)=242128952557848 := join primaryMSlice 576 32 230692106625168 11436845932680 p17 primaryM18
  have p19 : (∑ i∈Finset.range 640,primaryMSlice i)=253426375941280 := join primaryMSlice 608 32 242128952557848 11297423383432 p18 primaryM19
  have p20 : (∑ i∈Finset.range 672,primaryMSlice i)=264585237607208 := join primaryMSlice 640 32 253426375941280 11158861665928 p19 primaryM20
  have p21 : (∑ i∈Finset.range 704,primaryMSlice i)=275606397338800 := join primaryMSlice 672 32 264585237607208 11021159731592 p20 primaryM21
  have p22 : (∑ i∈Finset.range 736,primaryMSlice i)=286490713870648 := join primaryMSlice 704 32 275606397338800 10884316531848 p21 primaryM22
  have p23 : (∑ i∈Finset.range 768,primaryMSlice i)=297239044888768 := join primaryMSlice 736 32 286490713870648 10748331018120 p22 primaryM23
  have p24 : (∑ i∈Finset.range 800,primaryMSlice i)=307852247030600 := join primaryMSlice 768 32 297239044888768 10613202141832 p23 primaryM24
  have p25 : (∑ i∈Finset.range 832,primaryMSlice i)=318331175885008 := join primaryMSlice 800 32 307852247030600 10478928854408 p24 primaryM25
  have p26 : (∑ i∈Finset.range 864,primaryMSlice i)=328676685992280 := join primaryMSlice 832 32 318331175885008 10345510107272 p25 primaryM26
  have p27 : (∑ i∈Finset.range 896,primaryMSlice i)=338889630844128 := join primaryMSlice 864 32 328676685992280 10212944851848 p26 primaryM27
  have p28 : (∑ i∈Finset.range 928,primaryMSlice i)=348970862883688 := join primaryMSlice 896 32 338889630844128 10081232039560 p27 primaryM28
  have p29 : (∑ i∈Finset.range 960,primaryMSlice i)=358921233505520 := join primaryMSlice 928 32 348970862883688 9950370621832 p28 primaryM29
  have p30 : (∑ i∈Finset.range 992,primaryMSlice i)=368741593055608 := join primaryMSlice 960 32 358921233505520 9820359550088 p29 primaryM30
  have p31 : (∑ i∈Finset.range 1024,primaryMSlice i)=378432790831360 := join primaryMSlice 992 32 368741593055608 9691197775752 p30 primaryM31
  have p32 : (∑ i∈Finset.range 1056,primaryMSlice i)=387995675081608 := join primaryMSlice 1024 32 378432790831360 9562884250248 p31 primaryM32
  have p33 : (∑ i∈Finset.range 1088,primaryMSlice i)=397431093006608 := join primaryMSlice 1056 32 387995675081608 9435417925000 p32 primaryM33
  have p34 : (∑ i∈Finset.range 1120,primaryMSlice i)=406739890758040 := join primaryMSlice 1088 32 397431093006608 9308797751432 p33 primaryM34
  have p35 : (∑ i∈Finset.range 1152,primaryMSlice i)=415922913439008 := join primaryMSlice 1120 32 406739890758040 9183022680968 p34 primaryM35
  have p36 : (∑ i∈Finset.range 1184,primaryMSlice i)=424981005104040 := join primaryMSlice 1152 32 415922913439008 9058091665032 p35 primaryM36
  have p37 : (∑ i∈Finset.range 1216,primaryMSlice i)=433915008759088 := join primaryMSlice 1184 32 424981005104040 8934003655048 p36 primaryM37
  have p38 : (∑ i∈Finset.range 1248,primaryMSlice i)=442725766361528 := join primaryMSlice 1216 32 433915008759088 8810757602440 p37 primaryM38
  have p39 : (∑ i∈Finset.range 1280,primaryMSlice i)=451414118820160 := join primaryMSlice 1248 32 442725766361528 8688352458632 p38 primaryM39
  have p40 : (∑ i∈Finset.range 1312,primaryMSlice i)=459980905995208 := join primaryMSlice 1280 32 451414118820160 8566787175048 p39 primaryM40
  have p41 : (∑ i∈Finset.range 1344,primaryMSlice i)=468426966698320 := join primaryMSlice 1312 32 459980905995208 8446060703112 p40 primaryM41
  have p42 : (∑ i∈Finset.range 1376,primaryMSlice i)=476753138692568 := join primaryMSlice 1344 32 468426966698320 8326171994248 p41 primaryM42
  have p43 : (∑ i∈Finset.range 1408,primaryMSlice i)=484960258692448 := join primaryMSlice 1376 32 476753138692568 8207119999880 p42 primaryM43
  have p44 : (∑ i∈Finset.range 1431,primaryMSlice i)=490660059041887 := join primaryMSlice 1408 23 484960258692448 5699800349439 p43 primaryM44
  exact p44

private def auxMSlice (k : ℕ) : ℕ := let n := 8010-k
  basic k n+(if k+1≤1429 then basic (k+1) n else 0)+
    (if k+2≤1429 then high k n (1429-k+1-2) else 0)

private theorem auxM0 : (∑ i∈Finset.range 32,auxMSlice (0+i))=14082727500552 := by
  decide +kernel
private theorem auxM1 : (∑ i∈Finset.range 32,auxMSlice (32+i))=13927719763464 := by
  decide +kernel
private theorem auxM2 : (∑ i∈Finset.range 32,auxMSlice (64+i))=13773591470344 := by
  decide +kernel
private theorem auxM3 : (∑ i∈Finset.range 32,auxMSlice (96+i))=13620341572616 := by
  decide +kernel
private theorem auxM4 : (∑ i∈Finset.range 32,auxMSlice (128+i))=13467969021704 := by
  decide +kernel
private theorem auxM5 : (∑ i∈Finset.range 32,auxMSlice (160+i))=13316472769032 := by
  decide +kernel
private theorem auxM6 : (∑ i∈Finset.range 32,auxMSlice (192+i))=13165851766024 := by
  decide +kernel
private theorem auxM7 : (∑ i∈Finset.range 32,auxMSlice (224+i))=13016104964104 := by
  decide +kernel
private theorem auxM8 : (∑ i∈Finset.range 32,auxMSlice (256+i))=12867231314696 := by
  decide +kernel
private theorem auxM9 : (∑ i∈Finset.range 32,auxMSlice (288+i))=12719229769224 := by
  decide +kernel
private theorem auxM10 : (∑ i∈Finset.range 32,auxMSlice (320+i))=12572099279112 := by
  decide +kernel
private theorem auxM11 : (∑ i∈Finset.range 32,auxMSlice (352+i))=12425838795784 := by
  decide +kernel
private theorem auxM12 : (∑ i∈Finset.range 32,auxMSlice (384+i))=12280447270664 := by
  decide +kernel
private theorem auxM13 : (∑ i∈Finset.range 32,auxMSlice (416+i))=12135923655176 := by
  decide +kernel
private theorem auxM14 : (∑ i∈Finset.range 32,auxMSlice (448+i))=11992266900744 := by
  decide +kernel
private theorem auxM15 : (∑ i∈Finset.range 32,auxMSlice (480+i))=11849475958792 := by
  decide +kernel
private theorem auxM16 : (∑ i∈Finset.range 32,auxMSlice (512+i))=11707549780744 := by
  decide +kernel
private theorem auxM17 : (∑ i∈Finset.range 32,auxMSlice (544+i))=11566487318024 := by
  decide +kernel
private theorem auxM18 : (∑ i∈Finset.range 32,auxMSlice (576+i))=11426287522056 := by
  decide +kernel
private theorem auxM19 : (∑ i∈Finset.range 32,auxMSlice (608+i))=11286949344264 := by
  decide +kernel
private theorem auxM20 : (∑ i∈Finset.range 32,auxMSlice (640+i))=11148471736072 := by
  decide +kernel
private theorem auxM21 : (∑ i∈Finset.range 32,auxMSlice (672+i))=11010853648904 := by
  decide +kernel
private theorem auxM22 : (∑ i∈Finset.range 32,auxMSlice (704+i))=10874094034184 := by
  decide +kernel
private theorem auxM23 : (∑ i∈Finset.range 32,auxMSlice (736+i))=10738191843336 := by
  decide +kernel
private theorem auxM24 : (∑ i∈Finset.range 32,auxMSlice (768+i))=10603146027784 := by
  decide +kernel
private theorem auxM25 : (∑ i∈Finset.range 32,auxMSlice (800+i))=10468955538952 := by
  decide +kernel
private theorem auxM26 : (∑ i∈Finset.range 32,auxMSlice (832+i))=10335619328264 := by
  decide +kernel
private theorem auxM27 : (∑ i∈Finset.range 32,auxMSlice (864+i))=10203136347144 := by
  decide +kernel
private theorem auxM28 : (∑ i∈Finset.range 32,auxMSlice (896+i))=10071505547016 := by
  decide +kernel
private theorem auxM29 : (∑ i∈Finset.range 32,auxMSlice (928+i))=9940725879304 := by
  decide +kernel
private theorem auxM30 : (∑ i∈Finset.range 32,auxMSlice (960+i))=9810796295432 := by
  decide +kernel
private theorem auxM31 : (∑ i∈Finset.range 32,auxMSlice (992+i))=9681715746824 := by
  decide +kernel
private theorem auxM32 : (∑ i∈Finset.range 32,auxMSlice (1024+i))=9553483184904 := by
  decide +kernel
private theorem auxM33 : (∑ i∈Finset.range 32,auxMSlice (1056+i))=9426097561096 := by
  decide +kernel
private theorem auxM34 : (∑ i∈Finset.range 32,auxMSlice (1088+i))=9299557826824 := by
  decide +kernel
private theorem auxM35 : (∑ i∈Finset.range 32,auxMSlice (1120+i))=9173862933512 := by
  decide +kernel
private theorem auxM36 : (∑ i∈Finset.range 32,auxMSlice (1152+i))=9049011832584 := by
  decide +kernel
private theorem auxM37 : (∑ i∈Finset.range 32,auxMSlice (1184+i))=8925003475464 := by
  decide +kernel
private theorem auxM38 : (∑ i∈Finset.range 32,auxMSlice (1216+i))=8801836813576 := by
  decide +kernel
private theorem auxM39 : (∑ i∈Finset.range 32,auxMSlice (1248+i))=8679510798344 := by
  decide +kernel
private theorem auxM40 : (∑ i∈Finset.range 32,auxMSlice (1280+i))=8558024381192 := by
  decide +kernel
private theorem auxM41 : (∑ i∈Finset.range 32,auxMSlice (1312+i))=8437376513544 := by
  decide +kernel
private theorem auxM42 : (∑ i∈Finset.range 32,auxMSlice (1344+i))=8317566146824 := by
  decide +kernel
private theorem auxM43 : (∑ i∈Finset.range 32,auxMSlice (1376+i))=8198592232456 := by
  decide +kernel
private theorem auxM44 : (∑ i∈Finset.range 22,auxMSlice (1408+i))=5442027091719 := by
  decide +kernel

private theorem auxM_total : localMoment 8010 1429=489949728502375 := by
  have p0 : (∑ i∈Finset.range 32,auxMSlice i)=14082727500552 := by simpa only [Nat.zero_add] using auxM0
  have p1 : (∑ i∈Finset.range 64,auxMSlice i)=28010447264016 := join auxMSlice 32 32 14082727500552 13927719763464 p0 auxM1
  have p2 : (∑ i∈Finset.range 96,auxMSlice i)=41784038734360 := join auxMSlice 64 32 28010447264016 13773591470344 p1 auxM2
  have p3 : (∑ i∈Finset.range 128,auxMSlice i)=55404380306976 := join auxMSlice 96 32 41784038734360 13620341572616 p2 auxM3
  have p4 : (∑ i∈Finset.range 160,auxMSlice i)=68872349328680 := join auxMSlice 128 32 55404380306976 13467969021704 p3 auxM4
  have p5 : (∑ i∈Finset.range 192,auxMSlice i)=82188822097712 := join auxMSlice 160 32 68872349328680 13316472769032 p4 auxM5
  have p6 : (∑ i∈Finset.range 224,auxMSlice i)=95354673863736 := join auxMSlice 192 32 82188822097712 13165851766024 p5 auxM6
  have p7 : (∑ i∈Finset.range 256,auxMSlice i)=108370778827840 := join auxMSlice 224 32 95354673863736 13016104964104 p6 auxM7
  have p8 : (∑ i∈Finset.range 288,auxMSlice i)=121238010142536 := join auxMSlice 256 32 108370778827840 12867231314696 p7 auxM8
  have p9 : (∑ i∈Finset.range 320,auxMSlice i)=133957239911760 := join auxMSlice 288 32 121238010142536 12719229769224 p8 auxM9
  have p10 : (∑ i∈Finset.range 352,auxMSlice i)=146529339190872 := join auxMSlice 320 32 133957239911760 12572099279112 p9 auxM10
  have p11 : (∑ i∈Finset.range 384,auxMSlice i)=158955177986656 := join auxMSlice 352 32 146529339190872 12425838795784 p10 auxM11
  have p12 : (∑ i∈Finset.range 416,auxMSlice i)=171235625257320 := join auxMSlice 384 32 158955177986656 12280447270664 p11 auxM12
  have p13 : (∑ i∈Finset.range 448,auxMSlice i)=183371548912496 := join auxMSlice 416 32 171235625257320 12135923655176 p12 auxM13
  have p14 : (∑ i∈Finset.range 480,auxMSlice i)=195363815813240 := join auxMSlice 448 32 183371548912496 11992266900744 p13 auxM14
  have p15 : (∑ i∈Finset.range 512,auxMSlice i)=207213291772032 := join auxMSlice 480 32 195363815813240 11849475958792 p14 auxM15
  have p16 : (∑ i∈Finset.range 544,auxMSlice i)=218920841552776 := join auxMSlice 512 32 207213291772032 11707549780744 p15 auxM16
  have p17 : (∑ i∈Finset.range 576,auxMSlice i)=230487328870800 := join auxMSlice 544 32 218920841552776 11566487318024 p16 auxM17
  have p18 : (∑ i∈Finset.range 608,auxMSlice i)=241913616392856 := join auxMSlice 576 32 230487328870800 11426287522056 p17 auxM18
  have p19 : (∑ i∈Finset.range 640,auxMSlice i)=253200565737120 := join auxMSlice 608 32 241913616392856 11286949344264 p18 auxM19
  have p20 : (∑ i∈Finset.range 672,auxMSlice i)=264349037473192 := join auxMSlice 640 32 253200565737120 11148471736072 p19 auxM20
  have p21 : (∑ i∈Finset.range 704,auxMSlice i)=275359891122096 := join auxMSlice 672 32 264349037473192 11010853648904 p20 auxM21
  have p22 : (∑ i∈Finset.range 736,auxMSlice i)=286233985156280 := join auxMSlice 704 32 275359891122096 10874094034184 p21 auxM22
  have p23 : (∑ i∈Finset.range 768,auxMSlice i)=296972176999616 := join auxMSlice 736 32 286233985156280 10738191843336 p22 auxM23
  have p24 : (∑ i∈Finset.range 800,auxMSlice i)=307575323027400 := join auxMSlice 768 32 296972176999616 10603146027784 p23 auxM24
  have p25 : (∑ i∈Finset.range 832,auxMSlice i)=318044278566352 := join auxMSlice 800 32 307575323027400 10468955538952 p24 auxM25
  have p26 : (∑ i∈Finset.range 864,auxMSlice i)=328379897894616 := join auxMSlice 832 32 318044278566352 10335619328264 p25 auxM26
  have p27 : (∑ i∈Finset.range 896,auxMSlice i)=338583034241760 := join auxMSlice 864 32 328379897894616 10203136347144 p26 auxM27
  have p28 : (∑ i∈Finset.range 928,auxMSlice i)=348654539788776 := join auxMSlice 896 32 338583034241760 10071505547016 p27 auxM28
  have p29 : (∑ i∈Finset.range 960,auxMSlice i)=358595265668080 := join auxMSlice 928 32 348654539788776 9940725879304 p28 auxM29
  have p30 : (∑ i∈Finset.range 992,auxMSlice i)=368406061963512 := join auxMSlice 960 32 358595265668080 9810796295432 p29 auxM30
  have p31 : (∑ i∈Finset.range 1024,auxMSlice i)=378087777710336 := join auxMSlice 992 32 368406061963512 9681715746824 p30 auxM31
  have p32 : (∑ i∈Finset.range 1056,auxMSlice i)=387641260895240 := join auxMSlice 1024 32 378087777710336 9553483184904 p31 auxM32
  have p33 : (∑ i∈Finset.range 1088,auxMSlice i)=397067358456336 := join auxMSlice 1056 32 387641260895240 9426097561096 p32 auxM33
  have p34 : (∑ i∈Finset.range 1120,auxMSlice i)=406366916283160 := join auxMSlice 1088 32 397067358456336 9299557826824 p33 auxM34
  have p35 : (∑ i∈Finset.range 1152,auxMSlice i)=415540779216672 := join auxMSlice 1120 32 406366916283160 9173862933512 p34 auxM35
  have p36 : (∑ i∈Finset.range 1184,auxMSlice i)=424589791049256 := join auxMSlice 1152 32 415540779216672 9049011832584 p35 auxM36
  have p37 : (∑ i∈Finset.range 1216,auxMSlice i)=433514794524720 := join auxMSlice 1184 32 424589791049256 8925003475464 p36 auxM37
  have p38 : (∑ i∈Finset.range 1248,auxMSlice i)=442316631338296 := join auxMSlice 1216 32 433514794524720 8801836813576 p37 auxM38
  have p39 : (∑ i∈Finset.range 1280,auxMSlice i)=450996142136640 := join auxMSlice 1248 32 442316631338296 8679510798344 p38 auxM39
  have p40 : (∑ i∈Finset.range 1312,auxMSlice i)=459554166517832 := join auxMSlice 1280 32 450996142136640 8558024381192 p39 auxM40
  have p41 : (∑ i∈Finset.range 1344,auxMSlice i)=467991543031376 := join auxMSlice 1312 32 459554166517832 8437376513544 p40 auxM41
  have p42 : (∑ i∈Finset.range 1376,auxMSlice i)=476309109178200 := join auxMSlice 1344 32 467991543031376 8317566146824 p41 auxM42
  have p43 : (∑ i∈Finset.range 1408,auxMSlice i)=484507701410656 := join auxMSlice 1376 32 476309109178200 8198592232456 p42 auxM43
  have p44 : (∑ i∈Finset.range 1430,auxMSlice i)=489949728502375 := join auxMSlice 1408 22 484507701410656 5442027091719 p43 auxM44
  exact p44


attribute [local irreducible] volume moment rankKerD localMoment

private theorem ranks :
    rankKerD 8012 1430=84128092773 ∧ rankKerD 8010 1429=84030561755 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq,←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem literal (q H : ℕ) (hq : q=1 ∨ q=2) (low : 5*q≤H) (hi : H≤106*q) :
    2097152*(84128092773*(auxSeed q+1)+1657476*(auxSeed q+1430*H+1))+
        (auxSeed q-H+1)*184259057392127525+q*1492549817960095270296+2097152*(q*489949728502375) <
      (auxSeed q+1)*184467070950502913+2097152*(84030561755*(auxSeed q-H+1))+
        q*1490485740158986501230+2097152*(q*490660059041887) := by
  have ht : H≤auxSeed q := by unfold auxSeed; omega
  have hl : 5*(q:ℤ)≤H := by exact_mod_cast low
  have hh : (H:ℤ)≤106*(q:ℤ) := by exact_mod_cast hi
  have hq' : (1:ℤ)≤q := by omega
  apply Int.ofNat_lt.mp
  push_cast [Nat.cast_sub ht]
  linarith only [hl,hh,hq']

theorem actual_arithmetic (q H : ℕ) (hq : q=1 ∨ q=2) (lo : 5*q≤H) (hi : H≤106*q) :
    Arithmetic 2097152 1048575 W0 factorMin 8012 1430 206 22434 q (auxSeed q) H := by
  unfold Arithmetic
  rw [show W0-factorMin=24000947411 by decide,show 1430-1=1429 by decide,
    show 22434-5=22429 by decide,show 8012-2=8010 by decide]
  rw [fastVolume_eq _ _ _ _ (by decide),fastVolume_eq _ _ _ _ (by decide),
    fastMoment_eq _ _ _ _ (by decide),fastMoment_eq _ _ _ _ (by decide),
    sourceV_total,sourceM_total,cofactorV_total,cofactorM_total,
    primaryM_total,auxM_total,ranks.1,ranks.2]
  rw [show feeRows 8012 1430 206 22434= 1657476 by decide]
  exact literal q H hq lo hi

end ProximityPrize.SubmissionBinaryLower.B6407MixedP64
