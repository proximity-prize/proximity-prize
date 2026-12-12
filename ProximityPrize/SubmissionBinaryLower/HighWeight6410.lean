import ProximityPrize.SubmissionBinaryLower.SmallGateKerD6410
import ProximityPrize.SubmissionBinaryLower.ScalarEquation
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410HighWeight

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6402LocalMoments B6407TotalDegree B6410BoostedTicket
open B6407GateOrdinary (count)
open B6407MixedTotal (three)
open B6407HybridP64 (BadOn6407)
open B6401FactorBound (G_val)
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4000000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem moments_add (w s a b : ℕ) :
    moments w s (a+b)=moments w s a+∑ d∈Finset.range b,momentsAt w s (a+d) := by
  unfold moments
  rw [Finset.sum_range_add]

private theorem sourceChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (0+d))=(31328, 5220956, 5474561484400, 1030437155355950) := by decide +kernel
private theorem sourceSum256 : moments 1048575 200 256=(31328, 5220956, 5474561484400, 1030437155355950) := by
  simpa only [zero_add,moments] using sourceChunk0
private theorem sourceChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (256+d))=(51328, 19684224, 20640380060800, 8209491360172800) := by decide +kernel
private theorem sourceSum512 : moments 1048575 200 512=(82656, 24905180, 26114941545200, 9239928515528750) := by
  rw [show 512=256+256 from rfl,moments_add,sourceSum256,sourceChunk256]
  decide +kernel
private theorem sourceChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (512+d))=(51328, 32824192, 34418622006400, 22304597200096000) := by decide +kernel
private theorem sourceSum768 : moments 1048575 200 768=(133984, 57729372, 60533563551600, 31544525715624750) := by
  rw [show 768=512+256 from rfl,moments_add,sourceSum512,sourceChunk512]
  decide +kernel
private theorem sourceChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (768+d))=(51328, 45964160, 48196863952000, 43454162916166400) := by decide +kernel
private theorem sourceSum1024 : moments 1048575 200 1024=(185312, 103693532, 108730427503600, 74998688631791150) := by
  rw [show 1024=768+256 from rfl,moments_add,sourceSum768,sourceChunk768]
  decide +kernel
private theorem sourceChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (1024+d))=(51328, 59104128, 61975105897600, 71658188508384000) := by decide +kernel
private theorem sourceSum1280 : moments 1048575 200 1280=(236640, 162797660, 170705533401200, 146656877140175150) := by
  rw [show 1280=1024+256 from rfl,moments_add,sourceSum1024,sourceChunk1024]
  decide +kernel
private theorem sourceChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (1280+d))=(51328, 72244096, 75753347843200, 106916673976748800) := by decide +kernel
private theorem sourceSum1536 : moments 1048575 200 1536=(287968, 235041756, 246458881244400, 253573551116923950) := by
  rw [show 1536=1280+256 from rfl,moments_add,sourceSum1280,sourceChunk1280]
  decide +kernel
private theorem sourceChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (1536+d))=(51328, 85384064, 89531589788800, 149229619321260800) := by decide +kernel
private theorem sourceSum1792 : moments 1048575 200 1792=(339296, 320425820, 335990471033200, 402803170438184750) := by
  rw [show 1792=1536+256 from rfl,moments_add,sourceSum1536,sourceChunk1536]
  decide +kernel
private theorem sourceChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (1792+d))=(51328, 98524032, 103309831734400, 198597024541920000) := by decide +kernel
private theorem sourceSum2048 : moments 1048575 200 2048=(390624, 418949852, 439300302767600, 601400194980104750) := by
  rw [show 2048=1792+256 from rfl,moments_add,sourceSum1792,sourceChunk1792]
  decide +kernel
private theorem sourceChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (2048+d))=(51328, 111664000, 117088073680000, 255018889638726400) := by decide +kernel
private theorem sourceSum2304 : moments 1048575 200 2304=(441952, 530613852, 556388376447600, 856419084618831150) := by
  rw [show 2304=2048+256 from rfl,moments_add,sourceSum2048,sourceChunk2048]
  decide +kernel
private theorem sourceChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (2304+d))=(51328, 124803968, 130866315625600, 318495214611680000) := by decide +kernel
private theorem sourceSum2560 : moments 1048575 200 2560=(493280, 655417820, 687254692073200, 1174914299230511150) := by
  rw [show 2560=2304+256 from rfl,moments_add,sourceSum2304,sourceChunk2304]
  decide +kernel
private theorem sourceChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (2560+d))=(51328, 137943936, 144644557571200, 389025999460780800) := by decide +kernel
private theorem sourceSum2816 : moments 1048575 200 2816=(544608, 793361756, 831899249644400, 1563940298691291950) := by
  rw [show 2816=2560+256 from rfl,moments_add,sourceSum2560,sourceChunk2560]
  decide +kernel
private theorem sourceChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (2816+d))=(51328, 151083904, 158422799516800, 466611244186028800) := by decide +kernel
private theorem sourceSum3072 : moments 1048575 200 3072=(595936, 944445660, 990322049161200, 2030551542877320750) := by
  rw [show 3072=2816+256 from rfl,moments_add,sourceSum2816,sourceChunk2816]
  decide +kernel
private theorem sourceChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (3072+d))=(51328, 164223872, 172201041462400, 551250948787424000) := by decide +kernel
private theorem sourceSum3328 : moments 1048575 200 3328=(647264, 1108669532, 1162523090623600, 2581802491664744750) := by
  rw [show 3328=3072+256 from rfl,moments_add,sourceSum3072,sourceChunk3072]
  decide +kernel
private theorem sourceChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (3328+d))=(51328, 177363840, 185979283408000, 642945113264966400) := by decide +kernel
private theorem sourceSum3584 : moments 1048575 200 3584=(698592, 1286033372, 1348502374031600, 3224747604929711150) := by
  rw [show 3584=3328+256 from rfl,moments_add,sourceSum3328,sourceChunk3328]
  decide +kernel
private theorem sourceChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (3584+d))=(51328, 190503808, 199757525353600, 741693737618656000) := by decide +kernel
private theorem sourceSum3840 : moments 1048575 200 3840=(749920, 1476537180, 1548259899385200, 3966441342548367150) := by
  rw [show 3840=3584+256 from rfl,moments_add,sourceSum3584,sourceChunk3584]
  decide +kernel
private theorem sourceChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (3840+d))=(51328, 203643776, 213535767299200, 847496821848492800) := by decide +kernel
private theorem sourceSum4096 : moments 1048575 200 4096=(801248, 1680180956, 1761795666684400, 4813938164396859950) := by
  rw [show 4096=3840+256 from rfl,moments_add,sourceSum3840,sourceChunk3840]
  decide +kernel
private theorem sourceChunk4096 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (4096+d))=(51328, 216783744, 227314009244800, 960354365954476800) := by decide +kernel
private theorem sourceSum4352 : moments 1048575 200 4352=(852576, 1896964700, 1989109675929200, 5774292530351336750) := by
  rw [show 4352=4096+256 from rfl,moments_add,sourceSum4096,sourceChunk4096]
  decide +kernel
private theorem sourceChunk4352 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (4352+d))=(51328, 229923712, 241092251190400, 1080266369936608000) := by decide +kernel
private theorem sourceSum4608 : moments 1048575 200 4608=(903904, 2126888412, 2230201927119600, 6854558900287944750) := by
  rw [show 4608=4352+256 from rfl,moments_add,sourceSum4352,sourceChunk4352]
  decide +kernel
private theorem sourceChunk4608 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (4608+d))=(51328, 243063680, 254870493136000, 1207232833794886400) := by decide +kernel
private theorem sourceSum4864 : moments 1048575 200 4864=(955232, 2369952092, 2485072420255600, 8061791734082831150) := by
  rw [show 4864=4608+256 from rfl,moments_add,sourceSum4608,sourceChunk4608]
  decide +kernel
private theorem sourceChunk4864 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (4864+d))=(51328, 256203648, 268648735081600, 1341253757529312000) := by decide +kernel
private theorem sourceSum5120 : moments 1048575 200 5120=(1006560, 2626155740, 2753721155337200, 9403045491612143150) := by
  rw [show 5120=4864+256 from rfl,moments_add,sourceSum4864,sourceChunk4864]
  decide +kernel
private theorem sourceChunk5120 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (5120+d))=(51328, 269343616, 282426977027200, 1482329141139884800) := by decide +kernel
private theorem sourceSum5376 : moments 1048575 200 5376=(1057888, 2895499356, 3036148132364400, 10885374632752027950) := by
  rw [show 5376=5120+256 from rfl,moments_add,sourceSum5120,sourceChunk5120]
  decide +kernel
private theorem sourceChunk5376 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (5376+d))=(51328, 282483584, 296205218972800, 1630458984626604800) := by decide +kernel
private theorem sourceSum5632 : moments 1048575 200 5632=(1109216, 3177982940, 3332353351337200, 12515833617378632750) := by
  rw [show 5632=5376+256 from rfl,moments_add,sourceSum5376,sourceChunk5376]
  decide +kernel
private theorem sourceChunk5632 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (5632+d))=(51328, 295623552, 309983460918400, 1785643287989472000) := by decide +kernel
private theorem sourceSum5888 : moments 1048575 200 5888=(1160544, 3473606492, 3642336812255600, 14301476905368104750) := by
  rw [show 5888=5632+256 from rfl,moments_add,sourceSum5632,sourceChunk5632]
  decide +kernel
private theorem sourceChunk5888 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (5888+d))=(51328, 308763520, 323761702864000, 1947882051228486400) := by decide +kernel
private theorem sourceSum6144 : moments 1048575 200 6144=(1211872, 3782370012, 3966098515119600, 16249358956596591150) := by
  rw [show 6144=5888+256 from rfl,moments_add,sourceSum5888,sourceChunk5888]
  decide +kernel
private theorem sourceChunk6144 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (6144+d))=(51328, 321903488, 337539944809600, 2117175274343648000) := by decide +kernel
private theorem sourceSum6400 : moments 1048575 200 6400=(1263200, 4104273500, 4303638459929200, 18366534230940239150) := by
  rw [show 6400=6144+256 from rfl,moments_add,sourceSum6144,sourceChunk6144]
  decide +kernel
private theorem sourceChunk6400 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (6400+d))=(51328, 335043456, 351318186755200, 2293522957334956800) := by decide +kernel
private theorem sourceSum6656 : moments 1048575 200 6656=(1314528, 4439316956, 4654956646684400, 20660057188275195950) := by
  rw [show 6656=6400+256 from rfl,moments_add,sourceSum6400,sourceChunk6400]
  decide +kernel
private theorem sourceChunk6656 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (6656+d))=(51328, 348183424, 365096428700800, 2476925100202412800) := by decide +kernel
private theorem sourceSum6912 : moments 1048575 200 6912=(1365856, 4787500380, 5020053075385200, 23136982288477608750) := by
  rw [show 6912=6656+256 from rfl,moments_add,sourceSum6656,sourceChunk6656]
  decide +kernel
private theorem sourceChunk6912 : (∑ d∈Finset.range 153,momentsAt 1048575 200 (6912+d))=(30677, 214370876, 224783938241600, 1570852909836264200) := by decide +kernel
private theorem sourceSum7065 : moments 1048575 200 7065=(1396533, 5001871256, 5244837013626800, 24707835198313872950) := by
  rw [show 7065=6912+153 from rfl,moments_add,sourceSum6912,sourceChunk6912]
  decide +kernel
private theorem sourceChunk7065 : (∑ d∈Finset.range 17,momentsAt 1048575 200 (7065+d))=(3408, 24104784, 25275673542900, 178774924708812300) := by decide +kernel
private theorem sourceSum7082 : moments 1048575 200 7082=(1399941, 5025976040, 5270112687169700, 24886610123022685250) := by
  rw [show 7082=7065+17 from rfl,moments_add,sourceSum7065,sourceChunk7065]
  decide +kernel
private theorem sourceChunk7082 : (∑ d∈Finset.range 12,momentsAt 1048575 200 (7082+d))=(2406, 17052522, 17880848016150, 126730518083355900) := by decide +kernel
private theorem sourceSum7094 : moments 1048575 200 7094=(1402347, 5043028562, 5287993535185850, 25013340641106041150) := by
  rw [show 7094=7082+12 from rfl,moments_add,sourceSum7082,sourceChunk7082]
  decide +kernel

private theorem cofactorChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (0+d))=(31272, 5208244, 5461232010172, 1027396038733994) := by decide +kernel
private theorem cofactorSum256 : moments 1048575 199 256=(31272, 5208244, 5461232010172, 1027396038733994) := by
  simpa only [zero_add,moments] using cofactorChunk0
private theorem cofactorChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (256+d))=(51072, 19586176, 20537569430272, 8168648964053376) := by decide +kernel
private theorem cofactorSum512 : moments 1048575 199 512=(82344, 24794420, 25998801440444, 9196045002787370) := by
  rw [show 512=256+256 from rfl,moments_add,cofactorSum256,cofactorChunk256]
  decide +kernel
private theorem cofactorChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (512+d))=(51072, 32660608, 34247091964672, 22193523578804608) := by decide +kernel
private theorem cofactorSum768 : moments 1048575 199 768=(133416, 57455028, 60245893405116, 31389568581591978) := by
  rw [show 768=512+256 from rfl,moments_add,cofactorSum512,cofactorChunk512]
  decide +kernel
private theorem cofactorChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (768+d))=(51072, 45735040, 47956614499072, 43237673731168640) := by decide +kernel
private theorem cofactorSum1024 : moments 1048575 199 1024=(184488, 103190068, 108202507904188, 74627242312760618) := by
  rw [show 1024=768+256 from rfl,moments_add,cofactorSum768,cofactorChunk768]
  decide +kernel
private theorem cofactorChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (1024+d))=(51072, 58809472, 61666137033472, 71301099421145472) := by decide +kernel
private theorem cofactorSum1280 : moments 1048575 199 1280=(235560, 161999540, 169868644937660, 145928341733906090) := by
  rw [show 1280=1024+256 from rfl,moments_add,cofactorSum1024,cofactorChunk1024]
  decide +kernel
private theorem cofactorChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (1280+d))=(51072, 71883904, 75375659567872, 106383800648735104) := by decide +kernel
private theorem cofactorSum1536 : moments 1048575 199 1536=(286632, 233883444, 245244304505532, 252312142382641194) := by
  rw [show 1536=1280+256 from rfl,moments_add,cofactorSum1280,cofactorChunk1280]
  decide +kernel
private theorem cofactorChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (1536+d))=(51072, 84958336, 89085182102272, 148485777413937536) := by decide +kernel
private theorem cofactorSum1792 : moments 1048575 199 1792=(337704, 318841780, 334329486607804, 400797919796578730) := by
  rw [show 1792=1536+256 from rfl,moments_add,cofactorSum1536,cofactorChunk1536]
  decide +kernel
private theorem cofactorChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (1792+d))=(51072, 98032768, 102794704636672, 197607029716752768) := by decide +kernel
private theorem cofactorSum2048 : moments 1048575 199 2048=(388776, 416874548, 437124191244476, 598404949513331498) := by
  rw [show 2048=1792+256 from rfl,moments_add,cofactorSum1792,cofactorChunk1792]
  decide +kernel
private theorem cofactorChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (2048+d))=(51072, 111107200, 116504227171072, 253747557557180800) := by decide +kernel
private theorem cofactorSum2304 : moments 1048575 199 2304=(439848, 527981748, 553628418415548, 852152507070512298) := by
  rw [show 2304=2048+256 from rfl,moments_add,cofactorSum2048,cofactorChunk2048]
  decide +kernel
private theorem cofactorChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (2304+d))=(51072, 124181632, 130213749705472, 316907360935221632) := by decide +kernel
private theorem cofactorSum2560 : moments 1048575 199 2560=(490920, 652163380, 683842168121020, 1169059868005733930) := by
  rw [show 2560=2304+256 from rfl,moments_add,cofactorSum2304,cofactorChunk2304]
  decide +kernel
private theorem cofactorChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (2560+d))=(51072, 137256064, 143923272239872, 387086439850875264) := by decide +kernel
private theorem cofactorSum2816 : moments 1048575 199 2816=(541992, 789419444, 827765440360892, 1556146307856609194) := by
  rw [show 2816=2560+256 from rfl,moments_add,cofactorSum2560,cofactorChunk2560]
  decide +kernel
private theorem cofactorChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (2816+d))=(51072, 150330496, 157632794774272, 464284794304141696) := by decide +kernel
private theorem cofactorSum3072 : moments 1048575 199 3072=(593064, 939749940, 985398235135164, 2020431102160750890) := by
  rw [show 3072=2816+256 from rfl,moments_add,cofactorSum2816,cofactorChunk2816]
  decide +kernel
private theorem cofactorChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (3072+d))=(51072, 163404928, 171342317308672, 548502424295020928) := by decide +kernel
private theorem cofactorSum3328 : moments 1048575 199 3328=(644136, 1103154868, 1156740552443836, 2568933526455771818) := by
  rw [show 3328=3072+256 from rfl,moments_add,cofactorSum3072,cofactorChunk3072]
  decide +kernel
private theorem cofactorChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (3328+d))=(51072, 176479360, 185051839843072, 639739329823512960) := by decide +kernel
private theorem cofactorSum3584 : moments 1048575 199 3584=(695208, 1279634228, 1341792392286908, 3208672856279284778) := by
  rw [show 3584=3328+256 from rfl,moments_add,cofactorSum3328,cofactorChunk3328]
  decide +kernel
private theorem cofactorChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (3584+d))=(51072, 189553792, 198761362377472, 737995510889617792) := by decide +kernel
private theorem cofactorSum3840 : moments 1048575 199 3840=(746280, 1469188020, 1540553754664380, 3946668367168902570) := by
  rw [show 3840=3584+256 from rfl,moments_add,cofactorSum3584,cofactorChunk3584]
  decide +kernel
private theorem cofactorChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (3840+d))=(51072, 202628224, 212470884911872, 843270967493335424) := by decide +kernel
private theorem cofactorSum4096 : moments 1048575 199 4096=(797352, 1671816244, 1753024639576252, 4789939334662237994) := by
  rw [show 4096=3840+256 from rfl,moments_add,cofactorSum3840,cofactorChunk3840]
  decide +kernel
private theorem cofactorChunk4096 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (4096+d))=(51072, 215702656, 226180407446272, 955565699634665856) := by decide +kernel
private theorem cofactorSum4352 : moments 1048575 199 4352=(848424, 1887518900, 1979205047022524, 5745505034296903850) := by
  rw [show 4352=4096+256 from rfl,moments_add,cofactorSum4096,cofactorChunk4096]
  decide +kernel
private theorem cofactorChunk4352 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (4352+d))=(51072, 228777088, 239889929980672, 1074879707313609088) := by decide +kernel
private theorem cofactorSum4608 : moments 1048575 199 4608=(899496, 2116295988, 2219094977003196, 6820384741610512938) := by
  rw [show 4608=4352+256 from rfl,moments_add,cofactorSum4352,cofactorChunk4352]
  decide +kernel
private theorem cofactorChunk4608 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (4608+d))=(51072, 241851520, 253599452515072, 1201212990530165120) := by decide +kernel
private theorem cofactorSum4864 : moments 1048575 199 4864=(950568, 2358147508, 2472694429518268, 8021597732140678058) := by
  rw [show 4864=4608+256 from rfl,moments_add,cofactorSum4608,cofactorChunk4608]
  decide +kernel
private theorem cofactorChunk4864 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (4864+d))=(51072, 254925952, 267308975049472, 1334565549284333952) := by decide +kernel
private theorem cofactorSum5120 : moments 1048575 199 5120=(1001640, 2613073460, 2740003404567740, 9356163281425012010) := by
  rw [show 5120=4864+256 from rfl,moments_add,cofactorSum4864,cofactorChunk4864]
  decide +kernel
private theorem cofactorChunk5120 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (5120+d))=(51072, 268000384, 281018497583872, 1474937383576115584) := by decide +kernel
private theorem cofactorSum5376 : moments 1048575 199 5376=(1052712, 2881073844, 3021021902151612, 10831100665001127594) := by
  rw [show 5376=5120+256 from rfl,moments_add,cofactorSum5120,cofactorChunk5120]
  decide +kernel
private theorem cofactorChunk5376 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (5376+d))=(51072, 281074816, 294728020118272, 1622328493405510016) := by decide +kernel
private theorem cofactorSum5632 : moments 1048575 199 5632=(1103784, 3162148660, 3315749922269884, 12453429158406637610) := by
  rw [show 5632=5376+256 from rfl,moments_add,cofactorSum5376,cofactorChunk5376]
  decide +kernel
private theorem cofactorChunk5632 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (5632+d))=(51072, 294149248, 308437542652672, 1776738878772517248) := by decide +kernel
private theorem cofactorSum5888 : moments 1048575 199 5888=(1154856, 3456297908, 3624187464922556, 14230168037179154858) := by
  rw [show 5888=5632+256 from rfl,moments_add,cofactorSum5632,cofactorChunk5632]
  decide +kernel
private theorem cofactorChunk5888 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (5888+d))=(51072, 307223680, 322147065187072, 1938168539677137280) := by decide +kernel
private theorem cofactorSum6144 : moments 1048575 199 6144=(1205928, 3763521588, 3946334530109628, 16168336576856292138) := by
  rw [show 6144=5888+256 from rfl,moments_add,cofactorSum5888,cofactorChunk5888]
  decide +kernel
private theorem cofactorChunk6144 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (6144+d))=(51072, 320298112, 335856587721472, 2106617476119370112) := by decide +kernel
private theorem cofactorSum6400 : moments 1048575 199 6400=(1257000, 4083819700, 4282191117831100, 18274954052975662250) := by
  rw [show 6400=6144+256 from rfl,moments_add,cofactorSum6144,cofactorChunk6144]
  decide +kernel
private theorem cofactorChunk6400 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (6400+d))=(51072, 333372544, 349566110255872, 2282085688099215744) := by decide +kernel
private theorem cofactorSum6656 : moments 1048575 199 6656=(1308072, 4417192244, 4631757228086972, 20557039741074877994) := by
  rw [show 6656=6400+256 from rfl,moments_add,cofactorSum6400,cofactorChunk6400]
  decide +kernel
private theorem cofactorChunk6656 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (6656+d))=(51072, 346446976, 363275632790272, 2464573175616674176) := by decide +kernel
private theorem cofactorSum6912 : moments 1048575 199 6912=(1359144, 4763639220, 4995032860877244, 23021612916691552170) := by
  rw [show 6912=6656+256 from rfl,moments_add,cofactorSum6656,cofactorChunk6656]
  decide +kernel
private theorem cofactorChunk6912 : (∑ d∈Finset.range 148,momentsAt 1048575 199 (6912+d))=(29526, 206253910, 216272690747776, 1510829662388449010) := by decide +kernel
private theorem cofactorSum7060 : moments 1048575 199 7060=(1388670, 4969893130, 5211305551625020, 24532442579080001180) := by
  rw [show 7060=6912+148 from rfl,moments_add,cofactorSum6912,cofactorChunk6912]
  decide +kernel
private theorem cofactorChunk7060 : (∑ d∈Finset.range 17,momentsAt 1048575 199 (7060+d))=(3391, 23967588, 25131813250591, 177631741367239188) := by decide +kernel
private theorem cofactorSum7077 : moments 1048575 199 7077=(1392061, 4993860718, 5236437364875611, 24710074320447240368) := by
  rw [show 7077=7060+17 from rfl,moments_add,cofactorSum7060,cofactorChunk7060]
  decide +kernel
private theorem cofactorChunk7077 : (∑ d∈Finset.range 12,momentsAt 1048575 199 (7077+d))=(2394, 16955502, 17779115272044, 125920591548926802) := by decide +kernel
private theorem cofactorSum7089 : moments 1048575 199 7089=(1394455, 5010816220, 5254216480147655, 24835994911996167170) := by
  rw [show 7089=7077+12 from rfl,moments_add,cofactorSum7077,cofactorChunk7077]
  decide +kernel

private theorem local_2498_199 : rankKerD 2498 199=1196982349 ∧ localMoment 2498 199=2073255551852 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2499_199 : rankKerD 2499 199=1197959550 ∧ localMoment 2499 199=2075746330050 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2500_199 : rankKerD 2500 199=1198937150 ∧ localMoment 2500 199=2078239102450 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2500_200 : rankKerD 2500 200=1204709550 ∧ localMoment 2500 200=2088657580850 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_3447_199 : rankKerD 3447 199=2303826672 ∧ localMoment 3447 199=5447360039658 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_3450_200 : rankKerD 3450 200=2319131275 ∧ localMoment 3450 200=5488972757200 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

private def sourcePart0 (q : ℕ) (W : ℤ) : ℤ :=
  (W+1)*((100000000*(q:ℤ)+1)*1396533-q*5001871256)-
    ((100000000*(q:ℤ)+1)*5244837013626800-q*24707835198313872950)

private def cofactorPart0 (q H : ℕ) (W WF : ℤ) : ℤ :=
  (W-WF+2)*((100000000*(q:ℤ)-H+1)*1388670-q*4969893130)-
    ((100000000*(q:ℤ)-H+1)*5211305551625020-q*24532442579080001180)

def margin0 (q H : ℕ) (WF n₀ n₁ n₃ : ℤ) : ℤ :=
  let W := 7408134999+1900*n₃
  sourcePart0 q W-cofactorPart0 q H W WF-
    2*groupedCost 2500 200 950 q (100000000*q) H n₀ n₁ n₃

private theorem margin_affine0 (q H : ℕ)
    (lo : 5*q≤H) (hi : H≤106*q) (qp : 0<q) (WF n₀ n₁ n₃ : ℤ)
    (a : 0<margin0 q (5*q) WF n₀ n₁ n₃) (b : 0<margin0 q (106*q) WF n₀ n₁ n₃) :
    0<margin0 q H WF n₀ n₁ n₃ := by
  have eq : 101*(q:ℤ)*margin0 q H WF n₀ n₁ n₃=
      (106*(q:ℤ)-H)*margin0 q (5*q) WF n₀ n₁ n₃+
      ((H:ℤ)-5*q)*margin0 q (106*q) WF n₀ n₁ n₃ := by
    unfold margin0 sourcePart0 cofactorPart0 groupedCost localCost
    push_cast; ring
  by_contra! fail
  have z0 : 0≤106*(q:ℤ)-H := by omega
  have z1 : 0≤(H:ℤ)-5*q := by omega
  have no := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤101*(q:ℤ)) fail
  rcases (show 0<106*(q:ℤ)-H ∨ 0<(H:ℤ)-5*q by omega) with h|h
  · have a' := mul_pos h a; have b' := mul_nonneg z1 b.le; omega
  · have a' := mul_nonneg z0 a.le; have b' := mul_pos h b; omega

private theorem hw_arith0 (q H wf c3 : ℕ) (hq : q = 1 ∨ q = 2)
    (hH : H ≤ 106 * q) (wcap : wf ≤ 5872020) (hc3 : 0 ≤ c3) :
    let W := weight 2500 950 c3
    let T := 100000000 * q
    H ≤ T ∧ q * (200 + 2 * (2500 + 950)) ≤ T - H + 1 ∧ wf ≤ W ∧
      wY * 7064 ≤ W ∧ wY * (7064 - 5) ≤ W - wf ∧
      q * 7064 ≤ T + 1 ∧ q * (7064 - 5) ≤ T - H + 1 ∧
      (W : ℤ) = 7408134999 + 1900 * (c3 : ℤ) := by
  dsimp only [weight, wY]
  have hpos : 1 ≤ 2 * (2500 * 1481627 + 950 * c3) := by omega
  rcases hq with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
    (rw [Nat.cast_sub hpos]; push_cast; ring)

private theorem surplus_of_margin0 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hH : mixed q f.F≤106*q) (wcap : f.WF≤5872020) (hc3 : 0 ≤ (three f).card)
    (positive : 0<margin0 q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    Surplus f 2500 200 950 7064 (100000000*q) := by
  let W := weight 2500 950 (three f).card
  let H := mixed q f.F
  let T := 100000000*q
  have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
  obtain ⟨ht, loc, hw, sw, cw, st, ct, wc0⟩ := hw_arith0 q H f.WF (three f).card hq hH wcap hc3
  have wc : (W:ℤ)=7408134999+1900*(count f.k 3:ℤ) := by rw [← h3]; exact wc0
  have se := dimension_eq_moments 1048575 W 200 q T 7064 1 (by decide) (by decide) sw st
  have ce := dimension_eq_moments 1048575 (W-f.WF) 199 q (T-H) 7059 2 (by decide) (by decide) cw ct
  dsimp only at se ce
  rw [sourceSum7065] at se
  rw [cofactorSum7060] at ce
  dsimp only at se ce
  zify [hw,ht] at se ce
  have sl : (linearDimension wY W 200 q T 7064 1:ℤ)=sourcePart0 q W := by
    unfold sourcePart0
    change (linearDimension 1048575 W 200 q (100000000*q) 7064 1:ℤ) = _
    dsimp only [T] at se; push_cast at se; linear_combination se
  have cl : (linearDimension wY (W-f.WF) 199 q (T-H) 7059 2:ℤ)=cofactorPart0 q H W f.WF := by
    unfold cofactorPart0
    change (linearDimension 1048575 (W-f.WF) 199 q (100000000*q - H) 7059 2:ℤ) = _
    dsimp only [T] at ce; rw [Nat.cast_sub (by exact hw : f.WF ≤ W), Nat.cast_sub ht] at ce; push_cast at ce; linear_combination ce
  apply surplus_of_linear f 2500 200 950 7064 T kcap ht loc sw cw
  dsimp only; rw [sl,cl,wc]; unfold margin0 at positive; linarith only [positive]

private theorem encoded0 (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool) (WF n₀ n₁ n₃ : ℤ) :
    margin0 q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃=
      if q=1 then
        if upper=false then -769149429198215398492+138862024552190*WF+390950217260396*n₀+195435210625996*n₁-21516613355646*n₃
        else -769143809414202169538+138861884296520*WF+390949822390594*n₀+195435013231394*n₁-21473710135892*n₃
      else
        if upper=false then -1538298850704902848430+277724047715710*WF+781900430611190*n₀+390870419297590*n₁-43033226496188*n₃
        else -1538287611136876390522+277723767204370*WF+781899640871586*n₀+390870024508386*n₁-42947420056680*n₃
    := by
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [margin0,sourcePart0,cofactorPart0,groupedCost,localCost,local_2498_199.1, local_2498_199.2, local_2499_199.1, local_2499_199.2, local_2500_199.1, local_2500_199.2, local_2500_200.1, local_2500_200.2, local_3447_199.1, local_3447_199.2, local_3450_200.1, local_3450_200.2] <;> ring

private def witness0 (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,27,5384144159,100,3990,429062,273499909,5400185200,0,0⟩ else ⟨true,27,2692072080,200,4002,429050,273507500,5400185200,0,0⟩

private theorem price0 (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 2500 7864 8412967399 4194200 q (100021200*q) (40000000000000000*q) (witness0 q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem labels_branch0 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (n3lo : 0≤(three f).card) (n3hi : (three f).card≤9704)
    (low : 5540541≤f.WF) (high : f.WF≤5872020)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481627≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤40000000000000000*q := by
  have fp (upper : Bool) :
      0<margin0 q ((if upper then 106 else 5)*q) f.WF (count f.k 0) (count f.k 1) (count f.k 3) := by
    rw [encoded0 q hq upper]
    have wl : (5540541:ℤ)≤f.WF := by exact_mod_cast low
    have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
    have n3u : (count f.k 3:ℤ)≤9704 := by exact_mod_cast (h3 ▸ n3hi)
    have n3l : (0:ℤ)≤(count f.k 3:ℤ) := by exact_mod_cast (h3 ▸ n3lo)
    have n0 : 0≤(count f.k 0:ℤ) := by positivity
    have n1 : 0≤(count f.k 1:ℤ) := by positivity
    rcases hq with rfl|rfl <;> cases upper <;>
      simp only [ite_true, ite_false, show (2:ℕ) ≠ 1 by decide, show (true = false) ↔ False by decide] <;>
      linarith only [wl,n3u,n3l,n0,n1]
  have wt : weight 2500 950 (three f).card+200*(f.WF-(wY-1))≤8412967399 := by
    unfold weight; norm_num [wY]; omega
  have ht : 100000000*q+200*mixed q f.F≤100021200*q := by omega
  exact labels_of_surplus hq f 2500 200 950 7064 (100000000*q) 8412967399 (100021200*q) 20971 (40000000000000000*q) (witness0 q)
    (by decide) (by decide) (hhi.trans (Nat.mul_le_mul_right q (by decide))) kcap
    (surplus_of_margin0 hq f kcap hhi high n3lo (margin_affine0 q _ hlo hhi (by omega) _ _ _ _ (fp false) (fp true)))
    wt ht (price0 q hq) S P Az deg van many agree bad forced gap

private theorem scalar_branch0 {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = B6401FactorBound.cLiftZ F₀)
    (kcap : ∀ i, f.k i ≤ 3)
    (hlo : 5 * 1 ≤ mixed 1 f.F) (hhi : mixed 1 f.F ≤ 106 * 1)
    (n3lo : 0 ≤ (three f).card) (n3hi : (three f).card ≤ 9704)
    (low : 5540541 ≤ f.WF) (high : f.WF ≤ 5872020)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481627 ≤ (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i).card)
    (forced : ∀ P ∈ S, three f ⊆ Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) :
    S.card ≤ 8000 := by
  classical
  have fp (upper : Bool) :
      0 < margin0 1 ((if upper then 106 else 5) * 1) f.WF (count f.k 0) (count f.k 1) (count f.k 3) := by
    rw [encoded0 1 (Or.inl rfl) upper]
    have wl : (5540541 : ℤ) ≤ f.WF := by exact_mod_cast low
    have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
    have n3u : (count f.k 3 : ℤ) ≤ 9704 := by exact_mod_cast (h3 ▸ n3hi)
    have n3l : (0 : ℤ) ≤ (count f.k 3 : ℤ) := by exact_mod_cast (h3 ▸ n3lo)
    have n0 : 0 ≤ (count f.k 0 : ℤ) := by positivity
    have n1 : 0 ≤ (count f.k 1 : ℤ) := by positivity
    cases upper <;> simp only [ite_true, ite_false, show (true = false) ↔ False by decide] <;>
      linarith only [wl, n3u, n3l, n0, n1]
  have surp : Surplus f 2500 200 950 7064 (100000000 * 1) :=
    surplus_of_margin0 (Or.inl rfl) f kcap hhi high n3lo (margin_affine0 1 _ hlo hhi (by decide) _ _ _ _ (fp false) (fp true))
  let H := mixed 1 f.F
  let W := weight 2500 950 (three f).card
  have hT : H ≤ 100000000 * 1 := hhi.trans (by decide)
  have budget := surp
  unfold Surplus at budget
  rw [← f.fw] at budget
  obtain ⟨Q, E, qn, qd, exc, zcap, _, _, roots⟩ := B6407MixedTotal.regular_capture_cleared
    (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 200) (q := 1) (T := 100000000 * 1) (H := H) (J := 7064)
    (by decide) (by decide) hT BinaryIRSProfile.domain (B6407HybridP64.linePow u (fun _ => 0) 1)
    (B6407HybridP64.linePow_natDegree_le u (fun _ => 0) 1) f.k (depth f 2500 950) (fun _ => 0)
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 2500 0 950 1481627 (by decide) (by decide)
    (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun i => by simp [depth]) (fun i => by simp) (by simp [W, weight])
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => r.elim0) (fun r => r.elim0) (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using budget)
  simp only [Fintype.card_fin, zero_mul] at exc
  have emp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have ht : 100000000 * 1 + 200 * H ≤ 100021200 := by omega
  have hroom : (∅ : Finset K).card + 100021200 < Fintype.card K := by
    rw [Finset.card_empty, zero_add, BF64.card_ext3]; decide
  exact ((B6402ScalarEquation.count Q qn 100021200 (fun j a => (zcap j a).trans ht) ∅ hroom S fun z _ P hP => by
    have hvan : evalContact (evalZContact f.F z) P = 0 := by
      rw [lift, B6401FactorBound.evalZContact_cLiftZ]; exact onF P hP
    exact roots z (by simp [emp]) P (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i)
      (deg P hP) hvan (fun i => by rw [B6407HybridP64.eval_linePow]; simp) (many P hP) (forced P hP)).trans qd).trans (by decide)

private def sourcePart1 (q : ℕ) (W : ℤ) : ℤ :=
  (W+1)*((100000000*(q:ℤ)+1)*1399941-q*5025976040)-
    ((100000000*(q:ℤ)+1)*5270112687169700-q*24886610123022685250)

private def cofactorPart1 (q H : ℕ) (W WF : ℤ) : ℤ :=
  (W-WF+2)*((100000000*(q:ℤ)-H+1)*1392061-q*4993860718)-
    ((100000000*(q:ℤ)-H+1)*5236437364875611-q*24710074320447240368)

def margin1 (q H : ℕ) (WF n₀ n₁ n₃ : ℤ) : ℤ :=
  let W := 7408134999+1900*n₃
  sourcePart1 q W-cofactorPart1 q H W WF-
    2*groupedCost 2500 200 950 q (100000000*q) H n₀ n₁ n₃

private theorem margin_affine1 (q H : ℕ)
    (lo : 5*q≤H) (hi : H≤106*q) (qp : 0<q) (WF n₀ n₁ n₃ : ℤ)
    (a : 0<margin1 q (5*q) WF n₀ n₁ n₃) (b : 0<margin1 q (106*q) WF n₀ n₁ n₃) :
    0<margin1 q H WF n₀ n₁ n₃ := by
  have eq : 101*(q:ℤ)*margin1 q H WF n₀ n₁ n₃=
      (106*(q:ℤ)-H)*margin1 q (5*q) WF n₀ n₁ n₃+
      ((H:ℤ)-5*q)*margin1 q (106*q) WF n₀ n₁ n₃ := by
    unfold margin1 sourcePart1 cofactorPart1 groupedCost localCost
    push_cast; ring
  by_contra! fail
  have z0 : 0≤106*(q:ℤ)-H := by omega
  have z1 : 0≤(H:ℤ)-5*q := by omega
  have no := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤101*(q:ℤ)) fail
  rcases (show 0<106*(q:ℤ)-H ∨ 0<(H:ℤ)-5*q by omega) with h|h
  · have a' := mul_pos h a; have b' := mul_nonneg z1 b.le; omega
  · have a' := mul_nonneg z0 a.le; have b' := mul_pos h b; omega

private theorem hw_arith1 (q H wf c3 : ℕ) (hq : q = 1 ∨ q = 2)
    (hH : H ≤ 106 * q) (wcap : wf ≤ 5872020) (hc3 : 9705 ≤ c3) :
    let W := weight 2500 950 c3
    let T := 100000000 * q
    H ≤ T ∧ q * (200 + 2 * (2500 + 950)) ≤ T - H + 1 ∧ wf ≤ W ∧
      wY * 7081 ≤ W ∧ wY * (7081 - 5) ≤ W - wf ∧
      q * 7081 ≤ T + 1 ∧ q * (7081 - 5) ≤ T - H + 1 ∧
      (W : ℤ) = 7408134999 + 1900 * (c3 : ℤ) := by
  dsimp only [weight, wY]
  have hpos : 1 ≤ 2 * (2500 * 1481627 + 950 * c3) := by omega
  rcases hq with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
    (rw [Nat.cast_sub hpos]; push_cast; ring)

private theorem surplus_of_margin1 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hH : mixed q f.F≤106*q) (wcap : f.WF≤5872020) (hc3 : 9705 ≤ (three f).card)
    (positive : 0<margin1 q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    Surplus f 2500 200 950 7081 (100000000*q) := by
  let W := weight 2500 950 (three f).card
  let H := mixed q f.F
  let T := 100000000*q
  have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
  obtain ⟨ht, loc, hw, sw, cw, st, ct, wc0⟩ := hw_arith1 q H f.WF (three f).card hq hH wcap hc3
  have wc : (W:ℤ)=7408134999+1900*(count f.k 3:ℤ) := by rw [← h3]; exact wc0
  have se := dimension_eq_moments 1048575 W 200 q T 7081 1 (by decide) (by decide) sw st
  have ce := dimension_eq_moments 1048575 (W-f.WF) 199 q (T-H) 7076 2 (by decide) (by decide) cw ct
  dsimp only at se ce
  rw [sourceSum7082] at se
  rw [cofactorSum7077] at ce
  dsimp only at se ce
  zify [hw,ht] at se ce
  have sl : (linearDimension wY W 200 q T 7081 1:ℤ)=sourcePart1 q W := by
    unfold sourcePart1
    change (linearDimension 1048575 W 200 q (100000000*q) 7081 1:ℤ) = _
    dsimp only [T] at se; push_cast at se; linear_combination se
  have cl : (linearDimension wY (W-f.WF) 199 q (T-H) 7076 2:ℤ)=cofactorPart1 q H W f.WF := by
    unfold cofactorPart1
    change (linearDimension 1048575 (W-f.WF) 199 q (100000000*q - H) 7076 2:ℤ) = _
    dsimp only [T] at ce; rw [Nat.cast_sub (by exact hw : f.WF ≤ W), Nat.cast_sub ht] at ce; push_cast at ce; linear_combination ce
  apply surplus_of_linear f 2500 200 950 7081 T kcap ht loc sw cw
  dsimp only; rw [sl,cl,wc]; unfold margin1 at positive; linarith only [positive]

private theorem encoded1 (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool) (WF n₀ n₁ n₃ : ℤ) :
    margin1 q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃=
      if q=1 then
        if upper=false then -770941502523398629492+139201100571038*WF+390950217260396*n₀+195435210625996*n₁-18286841781246*n₃
        else -770935883832959082738+139200959972877*WF+390949822390594*n₀+195435013231394*n₁-18243287828592*n₃
      else
        if upper=false then -1541882997337347309730+278402199750015*WF+781900430611190*n₀+390870419297590*n₁-36573683379688*n₃
        else -1541871759956468216222+278401918553693*WF+781899640871586*n₀+390870024508386*n₁-36486575474380*n₃
    := by
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [margin1,sourcePart1,cofactorPart1,groupedCost,localCost,local_2498_199.1, local_2498_199.2, local_2499_199.1, local_2499_199.2, local_2500_199.1, local_2500_199.2, local_2500_200.1, local_2500_200.2, local_3447_199.1, local_3447_199.2, local_3450_200.1, local_3450_200.2] <;> ring

private def witness1 (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,27,5384144159,100,3990,429062,273499909,5400185200,0,0⟩ else ⟨true,27,2692072080,200,4002,429050,273507500,5400185200,0,0⟩

private theorem price1 (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 2500 7881 8412967399 4194200 q (100021200*q) (40000000000000000*q) (witness1 q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem labels_branch1 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (n3lo : 9705≤(three f).card) (n3hi : (three f).card≤16152)
    (low : 5540541≤f.WF) (high : f.WF≤5872020)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481627≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤40000000000000000*q := by
  have fp (upper : Bool) :
      0<margin1 q ((if upper then 106 else 5)*q) f.WF (count f.k 0) (count f.k 1) (count f.k 3) := by
    rw [encoded1 q hq upper]
    have wl : (5540541:ℤ)≤f.WF := by exact_mod_cast low
    have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
    have n3u : (count f.k 3:ℤ)≤16152 := by exact_mod_cast (h3 ▸ n3hi)
    have n3l : (9705:ℤ)≤(count f.k 3:ℤ) := by exact_mod_cast (h3 ▸ n3lo)
    have n0 : 0≤(count f.k 0:ℤ) := by positivity
    have n1 : 0≤(count f.k 1:ℤ) := by positivity
    rcases hq with rfl|rfl <;> cases upper <;>
      simp only [ite_true, ite_false, show (2:ℕ) ≠ 1 by decide, show (true = false) ↔ False by decide] <;>
      linarith only [wl,n3u,n3l,n0,n1]
  have wt : weight 2500 950 (three f).card+200*(f.WF-(wY-1))≤8412967399 := by
    unfold weight; norm_num [wY]; omega
  have ht : 100000000*q+200*mixed q f.F≤100021200*q := by omega
  exact labels_of_surplus hq f 2500 200 950 7081 (100000000*q) 8412967399 (100021200*q) 20971 (40000000000000000*q) (witness1 q)
    (by decide) (by decide) (hhi.trans (Nat.mul_le_mul_right q (by decide))) kcap
    (surplus_of_margin1 hq f kcap hhi high n3lo (margin_affine1 q _ hlo hhi (by omega) _ _ _ _ (fp false) (fp true)))
    wt ht (price1 q hq) S P Az deg van many agree bad forced gap

private theorem scalar_branch1 {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = B6401FactorBound.cLiftZ F₀)
    (kcap : ∀ i, f.k i ≤ 3)
    (hlo : 5 * 1 ≤ mixed 1 f.F) (hhi : mixed 1 f.F ≤ 106 * 1)
    (n3lo : 9705 ≤ (three f).card) (n3hi : (three f).card ≤ 16152)
    (low : 5540541 ≤ f.WF) (high : f.WF ≤ 5872020)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481627 ≤ (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i).card)
    (forced : ∀ P ∈ S, three f ⊆ Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) :
    S.card ≤ 8000 := by
  classical
  have fp (upper : Bool) :
      0 < margin1 1 ((if upper then 106 else 5) * 1) f.WF (count f.k 0) (count f.k 1) (count f.k 3) := by
    rw [encoded1 1 (Or.inl rfl) upper]
    have wl : (5540541 : ℤ) ≤ f.WF := by exact_mod_cast low
    have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
    have n3u : (count f.k 3 : ℤ) ≤ 16152 := by exact_mod_cast (h3 ▸ n3hi)
    have n3l : (9705 : ℤ) ≤ (count f.k 3 : ℤ) := by exact_mod_cast (h3 ▸ n3lo)
    have n0 : 0 ≤ (count f.k 0 : ℤ) := by positivity
    have n1 : 0 ≤ (count f.k 1 : ℤ) := by positivity
    cases upper <;> simp only [ite_true, ite_false, show (true = false) ↔ False by decide] <;>
      linarith only [wl, n3u, n3l, n0, n1]
  have surp : Surplus f 2500 200 950 7081 (100000000 * 1) :=
    surplus_of_margin1 (Or.inl rfl) f kcap hhi high n3lo (margin_affine1 1 _ hlo hhi (by decide) _ _ _ _ (fp false) (fp true))
  let H := mixed 1 f.F
  let W := weight 2500 950 (three f).card
  have hT : H ≤ 100000000 * 1 := hhi.trans (by decide)
  have budget := surp
  unfold Surplus at budget
  rw [← f.fw] at budget
  obtain ⟨Q, E, qn, qd, exc, zcap, _, _, roots⟩ := B6407MixedTotal.regular_capture_cleared
    (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 200) (q := 1) (T := 100000000 * 1) (H := H) (J := 7081)
    (by decide) (by decide) hT BinaryIRSProfile.domain (B6407HybridP64.linePow u (fun _ => 0) 1)
    (B6407HybridP64.linePow_natDegree_le u (fun _ => 0) 1) f.k (depth f 2500 950) (fun _ => 0)
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 2500 0 950 1481627 (by decide) (by decide)
    (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun i => by simp [depth]) (fun i => by simp) (by simp [W, weight])
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => r.elim0) (fun r => r.elim0) (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using budget)
  simp only [Fintype.card_fin, zero_mul] at exc
  have emp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have ht : 100000000 * 1 + 200 * H ≤ 100021200 := by omega
  have hroom : (∅ : Finset K).card + 100021200 < Fintype.card K := by
    rw [Finset.card_empty, zero_add, BF64.card_ext3]; decide
  exact ((B6402ScalarEquation.count Q qn 100021200 (fun j a => (zcap j a).trans ht) ∅ hroom S fun z _ P hP => by
    have hvan : evalContact (evalZContact f.F z) P = 0 := by
      rw [lift, B6401FactorBound.evalZContact_cLiftZ]; exact onF P hP
    exact roots z (by simp [emp]) P (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i)
      (deg P hP) hvan (fun i => by rw [B6407HybridP64.eval_linePow]; simp) (many P hP) (forced P hP)).trans qd).trans (by decide)

private def sourcePart2 (q : ℕ) (W : ℤ) : ℤ :=
  (W+1)*((100000000*(q:ℤ)+1)*1402347-q*5043028562)-
    ((100000000*(q:ℤ)+1)*5287993535185850-q*25013340641106041150)

private def cofactorPart2 (q H : ℕ) (W WF : ℤ) : ℤ :=
  (W-WF+2)*((100000000*(q:ℤ)-H+1)*1394455-q*5010816220)-
    ((100000000*(q:ℤ)-H+1)*5254216480147655-q*24835994911996167170)

def margin2 (q H : ℕ) (WF n₀ n₁ n₃ : ℤ) : ℤ :=
  let W := 7408134999+1900*n₃
  sourcePart2 q W-cofactorPart2 q H W WF-
    2*groupedCost 2500 200 950 q (100000000*q) H n₀ n₁ n₃

private theorem margin_affine2 (q H : ℕ)
    (lo : 5*q≤H) (hi : H≤106*q) (qp : 0<q) (WF n₀ n₁ n₃ : ℤ)
    (a : 0<margin2 q (5*q) WF n₀ n₁ n₃) (b : 0<margin2 q (106*q) WF n₀ n₁ n₃) :
    0<margin2 q H WF n₀ n₁ n₃ := by
  have eq : 101*(q:ℤ)*margin2 q H WF n₀ n₁ n₃=
      (106*(q:ℤ)-H)*margin2 q (5*q) WF n₀ n₁ n₃+
      ((H:ℤ)-5*q)*margin2 q (106*q) WF n₀ n₁ n₃ := by
    unfold margin2 sourcePart2 cofactorPart2 groupedCost localCost
    push_cast; ring
  by_contra! fail
  have z0 : 0≤106*(q:ℤ)-H := by omega
  have z1 : 0≤(H:ℤ)-5*q := by omega
  have no := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤101*(q:ℤ)) fail
  rcases (show 0<106*(q:ℤ)-H ∨ 0<(H:ℤ)-5*q by omega) with h|h
  · have a' := mul_pos h a; have b' := mul_nonneg z1 b.le; omega
  · have a' := mul_nonneg z0 a.le; have b' := mul_pos h b; omega

private theorem hw_arith2 (q H wf c3 : ℕ) (hq : q = 1 ∨ q = 2)
    (hH : H ≤ 106 * q) (wcap : wf ≤ 5872020) (hc3 : 16153 ≤ c3) :
    let W := weight 2500 950 c3
    let T := 100000000 * q
    H ≤ T ∧ q * (200 + 2 * (2500 + 950)) ≤ T - H + 1 ∧ wf ≤ W ∧
      wY * 7093 ≤ W ∧ wY * (7093 - 5) ≤ W - wf ∧
      q * 7093 ≤ T + 1 ∧ q * (7093 - 5) ≤ T - H + 1 ∧
      (W : ℤ) = 7408134999 + 1900 * (c3 : ℤ) := by
  dsimp only [weight, wY]
  have hpos : 1 ≤ 2 * (2500 * 1481627 + 950 * c3) := by omega
  rcases hq with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
    (rw [Nat.cast_sub hpos]; push_cast; ring)

private theorem surplus_of_margin2 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hH : mixed q f.F≤106*q) (wcap : f.WF≤5872020) (hc3 : 16153 ≤ (three f).card)
    (positive : 0<margin2 q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    Surplus f 2500 200 950 7093 (100000000*q) := by
  let W := weight 2500 950 (three f).card
  let H := mixed q f.F
  let T := 100000000*q
  have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
  obtain ⟨ht, loc, hw, sw, cw, st, ct, wc0⟩ := hw_arith2 q H f.WF (three f).card hq hH wcap hc3
  have wc : (W:ℤ)=7408134999+1900*(count f.k 3:ℤ) := by rw [← h3]; exact wc0
  have se := dimension_eq_moments 1048575 W 200 q T 7093 1 (by decide) (by decide) sw st
  have ce := dimension_eq_moments 1048575 (W-f.WF) 199 q (T-H) 7088 2 (by decide) (by decide) cw ct
  dsimp only at se ce
  rw [sourceSum7094] at se
  rw [cofactorSum7089] at ce
  dsimp only at se ce
  zify [hw,ht] at se ce
  have sl : (linearDimension wY W 200 q T 7093 1:ℤ)=sourcePart2 q W := by
    unfold sourcePart2
    change (linearDimension 1048575 W 200 q (100000000*q) 7093 1:ℤ) = _
    dsimp only [T] at se; push_cast at se; linear_combination se
  have cl : (linearDimension wY (W-f.WF) 199 q (T-H) 7088 2:ℤ)=cofactorPart2 q H W f.WF := by
    unfold cofactorPart2
    change (linearDimension 1048575 (W-f.WF) 199 q (100000000*q - H) 7088 2:ℤ) = _
    dsimp only [T] at ce; rw [Nat.cast_sub (by exact hw : f.WF ≤ W), Nat.cast_sub ht] at ce; push_cast at ce; linear_combination ce
  apply surplus_of_linear f 2500 200 950 7093 T kcap ht loc sw cw
  dsimp only; rw [sl,cl,wc]; unfold margin2 at positive; linarith only [positive]

private theorem encoded2 (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool) (WF n₀ n₁ n₃ : ℤ) :
    margin2 q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃=
      if q=1 then
        if upper=false then -772224924217140469642+139440483605960*WF+390950217260396*n₀+195435210625996*n₁-16007003353446*n₃
        else -772219309974748967538+139440342766005*WF+390949822390594*n₀+195435013231394*n₁-15962989992192*n₃
      else
        if upper=false then -1544449840711995863530+278880965817465*WF+781900430611190*n₀+390870419297590*n₁-32014006546888*n₃
        else -1544438612227212859322+278880684137555*WF+781899640871586*n₀+390870024508386*n₁-31925979824380*n₃
    := by
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [margin2,sourcePart2,cofactorPart2,groupedCost,localCost,local_2498_199.1, local_2498_199.2, local_2499_199.1, local_2499_199.2, local_2500_199.1, local_2500_199.2, local_2500_200.1, local_2500_200.2, local_3447_199.1, local_3447_199.2, local_3450_200.1, local_3450_200.2] <;> ring

private def witness2 (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,27,5384144159,100,3990,429062,273499909,5400185200,0,0⟩ else ⟨true,27,2692072080,200,4002,429050,273507500,5400185200,0,0⟩

private theorem price2 (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 2500 7893 8412967399 4194200 q (100021200*q) (40000000000000000*q) (witness2 q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem labels_branch2 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (n3lo : 16153≤(three f).card) (n3hi : (three f).card≤21128)
    (low : 5540541≤f.WF) (high : f.WF≤5872020)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481627≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤40000000000000000*q := by
  have fp (upper : Bool) :
      0<margin2 q ((if upper then 106 else 5)*q) f.WF (count f.k 0) (count f.k 1) (count f.k 3) := by
    rw [encoded2 q hq upper]
    have wl : (5540541:ℤ)≤f.WF := by exact_mod_cast low
    have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
    have n3u : (count f.k 3:ℤ)≤21128 := by exact_mod_cast (h3 ▸ n3hi)
    have n3l : (16153:ℤ)≤(count f.k 3:ℤ) := by exact_mod_cast (h3 ▸ n3lo)
    have n0 : 0≤(count f.k 0:ℤ) := by positivity
    have n1 : 0≤(count f.k 1:ℤ) := by positivity
    rcases hq with rfl|rfl <;> cases upper <;>
      simp only [ite_true, ite_false, show (2:ℕ) ≠ 1 by decide, show (true = false) ↔ False by decide] <;>
      linarith only [wl,n3u,n3l,n0,n1]
  have wt : weight 2500 950 (three f).card+200*(f.WF-(wY-1))≤8412967399 := by
    unfold weight; norm_num [wY]; omega
  have ht : 100000000*q+200*mixed q f.F≤100021200*q := by omega
  exact labels_of_surplus hq f 2500 200 950 7093 (100000000*q) 8412967399 (100021200*q) 20971 (40000000000000000*q) (witness2 q)
    (by decide) (by decide) (hhi.trans (Nat.mul_le_mul_right q (by decide))) kcap
    (surplus_of_margin2 hq f kcap hhi high n3lo (margin_affine2 q _ hlo hhi (by omega) _ _ _ _ (fp false) (fp true)))
    wt ht (price2 q hq) S P Az deg van many agree bad forced gap

private theorem scalar_branch2 {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = B6401FactorBound.cLiftZ F₀)
    (kcap : ∀ i, f.k i ≤ 3)
    (hlo : 5 * 1 ≤ mixed 1 f.F) (hhi : mixed 1 f.F ≤ 106 * 1)
    (n3lo : 16153 ≤ (three f).card) (n3hi : (three f).card ≤ 21128)
    (low : 5540541 ≤ f.WF) (high : f.WF ≤ 5872020)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481627 ≤ (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i).card)
    (forced : ∀ P ∈ S, three f ⊆ Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) :
    S.card ≤ 8000 := by
  classical
  have fp (upper : Bool) :
      0 < margin2 1 ((if upper then 106 else 5) * 1) f.WF (count f.k 0) (count f.k 1) (count f.k 3) := by
    rw [encoded2 1 (Or.inl rfl) upper]
    have wl : (5540541 : ℤ) ≤ f.WF := by exact_mod_cast low
    have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
    have n3u : (count f.k 3 : ℤ) ≤ 21128 := by exact_mod_cast (h3 ▸ n3hi)
    have n3l : (16153 : ℤ) ≤ (count f.k 3 : ℤ) := by exact_mod_cast (h3 ▸ n3lo)
    have n0 : 0 ≤ (count f.k 0 : ℤ) := by positivity
    have n1 : 0 ≤ (count f.k 1 : ℤ) := by positivity
    cases upper <;> simp only [ite_true, ite_false, show (true = false) ↔ False by decide] <;>
      linarith only [wl, n3u, n3l, n0, n1]
  have surp : Surplus f 2500 200 950 7093 (100000000 * 1) :=
    surplus_of_margin2 (Or.inl rfl) f kcap hhi high n3lo (margin_affine2 1 _ hlo hhi (by decide) _ _ _ _ (fp false) (fp true))
  let H := mixed 1 f.F
  let W := weight 2500 950 (three f).card
  have hT : H ≤ 100000000 * 1 := hhi.trans (by decide)
  have budget := surp
  unfold Surplus at budget
  rw [← f.fw] at budget
  obtain ⟨Q, E, qn, qd, exc, zcap, _, _, roots⟩ := B6407MixedTotal.regular_capture_cleared
    (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 200) (q := 1) (T := 100000000 * 1) (H := H) (J := 7093)
    (by decide) (by decide) hT BinaryIRSProfile.domain (B6407HybridP64.linePow u (fun _ => 0) 1)
    (B6407HybridP64.linePow_natDegree_le u (fun _ => 0) 1) f.k (depth f 2500 950) (fun _ => 0)
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 2500 0 950 1481627 (by decide) (by decide)
    (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun i => by simp [depth]) (fun i => by simp) (by simp [W, weight])
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => r.elim0) (fun r => r.elim0) (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using budget)
  simp only [Fintype.card_fin, zero_mul] at exc
  have emp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have ht : 100000000 * 1 + 200 * H ≤ 100021200 := by omega
  have hroom : (∅ : Finset K).card + 100021200 < Fintype.card K := by
    rw [Finset.card_empty, zero_add, BF64.card_ext3]; decide
  exact ((B6402ScalarEquation.count Q qn 100021200 (fun j a => (zcap j a).trans ht) ∅ hroom S fun z _ P hP => by
    have hvan : evalContact (evalZContact f.F z) P = 0 := by
      rw [lift, B6401FactorBound.evalZContact_cLiftZ]; exact onF P hP
    exact roots z (by simp [emp]) P (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i)
      (deg P hP) hvan (fun i => by rw [B6407HybridP64.eval_linePow]; simp) (many P hP) (forced P hP)).trans qd).trans (by decide)


/-- The order-three-boosted ticket removes the high-weight part of the native shell,
preserving `WF_HI_HW = 5540541` (`WF_CAP = 5540540`) at `64.16` via 3-branch `n₃` splitting. -/
theorem labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (ncap : (three f).card≤21128) (low : 5540541≤f.WF) (high : f.WF≤5872020)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481627≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤40000000000000000*q := by
  by_cases h1 : (three f).card ≤ 9704
  · exact labels_branch0 hq f kcap hlo hhi (Nat.zero_le _) h1 low high S P Az deg van many agree bad forced gap
  · by_cases h2 : (three f).card ≤ 16152
    · exact labels_branch1 hq f kcap hlo hhi (by omega) h2 low high S P Az deg van many agree bad forced gap
    · exact labels_branch2 hq f kcap hlo hhi (by omega) ncap low high S P Az deg van many agree bad forced gap

/-- Scalar list bound for the high-weight native shell (`5540541 ≤ f.WF ≤ 5872020`). -/
theorem scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = B6401FactorBound.cLiftZ F₀)
    (kcap : ∀ i, f.k i ≤ 3)
    (hlo : 5 * 1 ≤ mixed 1 f.F) (hhi : mixed 1 f.F ≤ 106 * 1)
    (ncap : (three f).card ≤ 21128) (low : 5540541 ≤ f.WF) (high : f.WF ≤ 5872020)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481627 ≤ (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i).card)
    (forced : ∀ P ∈ S, three f ⊆ Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) :
    S.card ≤ 8000 := by
  by_cases h1 : (three f).card ≤ 9704
  · exact scalar_branch0 f lift kcap hlo hhi (Nat.zero_le _) h1 low high S deg onF many forced
  · by_cases h2 : (three f).card ≤ 16152
    · exact scalar_branch1 f lift kcap hlo hhi (by omega) h2 low high S deg onF many forced
    · exact scalar_branch2 f lift kcap hlo hhi (by omega) ncap low high S deg onF many forced

end ProximityPrize.SubmissionBinaryLower.B6410HighWeight
