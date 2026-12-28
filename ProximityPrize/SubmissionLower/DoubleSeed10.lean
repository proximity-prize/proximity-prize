import ProximityPrize.SubmissionLower.BevelTangent
import ProximityPrize.SubmissionLower.TaxAdd1
import ProximityPrize.SubmissionLower.Firm10List2

set_option linter.all false
set_option Elab.async false

section UnitDoubleSeed10
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
namespace Aster71
namespace Biv
def joint10x4f23600_data : List TwinStep := [
  ⟨960981,2485,910,2009,30,105,4,512,1,411706267406601⟩,
  ⟨1461983,2561,934,2050,19,127,4,1024,6880283,1112057443058057⟩,
  ⟨1814653,2438,936,1952,15,129,3,64,686537,72035791871718⟩,
  ⟨2151118,1795,722,1420,8,125,2,1024,6990521,454634825542478⟩,
  ⟨2496816,1797,753,1440,8,125,2,2,15975,1005449057062⟩]
theorem joint10x4f23600 : Contact.TwinPlan 4 10 23600000000000000 135 56 :=
  twinTest.sound (xs:=joint10x4f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x5f23600_data : List TwinStep := [
  ⟨1610177,1587,598,1267,10,133,3,2048,2444833,390759153920355⟩,
  ⟨2090862,1395,556,1100,6,133,2,1024,1675405,165464625727266⟩,
  ⟨2567899,1476,613,1174,6,139,2,2048,4736565,482427222470824⟩,
  ⟨2675160,2512,921,1993,9,172,4,1,6191,1317664686394⟩]
theorem joint10x5f23600 : Contact.TwinPlan 5 10 23600000000000000 151 63 :=
  twinTest.sound (xs:=joint10x5f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x6f23600_data : List TwinStep := [
  ⟨1084530,2566,902,2085,29,55,3,8192,1,7162686110966565⟩,
  ⟨1541300,1622,604,1288,10,114,2,1024,2989811,220009515971512⟩,
  ⟨1941277,1908,743,1508,9,120,2,512,4087779,260205996702741⟩,
  ⟨2243038,2034,820,1627,10,125,2,4,42763,2917784356941⟩,
  ⟨2583898,2106,904,1683,9,129,2,128,2048187,131453780134276⟩,
  ⟨2853504,2124,913,1682,7,129,2,1,18268,1111447716699⟩]
theorem joint10x6f23600 : Contact.TwinPlan 6 10 23600000000000000 135 56 :=
  twinTest.sound (xs:=joint10x6f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x7f23600_data : List TwinStep := [
  ⟨1507800,2377,897,1821,7,120,1,512,14841559,862693192805253⟩,
  ⟨2052853,2001,799,1582,9,132,2,128,893783,87606138922580⟩,
  ⟨2438853,2020,836,1612,9,139,2,64,490563,51609303091906⟩,
  ⟨2984391,1315,583,1051,5,143,2,128,227849,22983097870280⟩,
  ⟨3031848,1315,583,1017,3,143,2,1,1806,180317036697⟩]
theorem joint10x7f23600 : Contact.TwinPlan 7 10 23600000000000000 151 63 :=
  twinTest.sound (xs:=joint10x7f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x8f23600_data : List TwinStep := [
  ⟨1649885,2562,863,2006,12,131,2,512,5269169,617475173215534⟩,
  ⟨2155268,1588,623,1257,7,134,2,512,1312511,134763699862497⟩,
  ⟨2583220,1624,684,1299,7,139,2,2048,7056153,726416280430566⟩,
  ⟨3022034,1965,889,1566,7,143,2,32,314897,30639447448426⟩,
  ⟨3210192,1958,889,1549,6,143,2,1,9731,955185075847⟩]
theorem joint10x8f23600 : Contact.TwinPlan 8 10 23600000000000000 151 63 :=
  twinTest.sound (xs:=joint10x8f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x9f23600_data : List TwinStep := [
  ⟨1861496,2111,763,1663,10,132,2,256,1511255,168385829373189⟩,
  ⟨2278244,2109,840,1685,10,136,2,512,4075315,436964852990256⟩,
  ⟨2669827,1017,430,809,4,142,2,65536,34760249,3653643634359276⟩,
  ⟨3193229,1682,801,1363,7,144,2,256,1467927,146518974691987⟩,
  ⟨3388536,1682,801,1372,7,182,4,1,2226,481888918469⟩]
theorem joint10x9f23600 : Contact.TwinPlan 9 10 23600000000000000 151 63 :=
  twinTest.sound (xs:=joint10x9f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x10f23600_data : List TwinStep := [
  ⟨1892063,2334,881,1838,11,134,2,1,10087,1095925469950⟩,
  ⟨2297414,1367,542,1086,6,137,2,1024,1439415,153736233799332⟩,
  ⟨2715535,1414,593,1135,6,140,2,256,498339,52265867911869⟩,
  ⟨3265101,1736,825,1404,7,146,2,512,3299427,335554598510991⟩,
  ⟨3566880,1709,825,1404,7,146,2,1,5892,639704020369⟩]
theorem joint10x10f23600 : Contact.TwinPlan 10 10 23600000000000000 151 63 :=
  twinTest.sound (xs:=joint10x10f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x11f23600_data : List TwinStep := [
  ⟨2069797,2328,850,1888,14,144,3,512,2433583,455735729923824⟩,
  ⟨2468020,1626,674,1296,7,139,2,512,1674917,174665572593644⟩,
  ⟨2916202,1873,818,1512,8,142,2,4096,27814363,2893035030599818⟩,
  ⟨3549248,2013,958,1638,8,148,2,128,1504419,156319119590863⟩,
  ⟨3745224,2006,955,1653,8,148,2,1,9574,1172629396573⟩]
theorem joint10x11f23600 : Contact.TwinPlan 11 10 23600000000000000 151 63 :=
  twinTest.sound (xs:=joint10x11f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x12f23600_data : List TwinStep := [
  ⟨2293112,2145,888,1720,10,134,2,16,160889,16081103535517⟩,
  ⟨2694764,1648,701,1321,7,141,2,512,1911747,200116573808426⟩,
  ⟨3222070,1018,454,821,4,146,2,8192,5028379,540032227640752⟩,
  ⟨3923568,1481,686,1217,6,153,2,1,2937,342062076818⟩]
theorem joint10x12f23600 : Contact.TwinPlan 12 10 23600000000000000 151 63 :=
  twinTest.sound (xs:=joint10x12f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x13f23600_data : List TwinStep := [
  ⟨2352648,2080,843,1674,10,135,2,64,512271,54059319704184⟩,
  ⟨2682990,1961,826,1613,11,155,3,8,31445,5305845790382⟩,
  ⟨3154187,1489,655,1202,6,146,2,4096,11183349,1206258180889704⟩,
  ⟨3896908,1401,681,1159,6,150,2,64,174893,19298147077767⟩,
  ⟨4101912,1392,681,1159,6,150,2,1,2205,287563319372⟩]
theorem joint10x13f23600 : Contact.TwinPlan 13 10 23600000000000000 151 63 :=
  twinTest.sound (xs:=joint10x13f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x14f23600_data : List TwinStep := [
  ⟨2560337,1998,821,1612,9,136,2,1,7774,766328380106⟩,
  ⟨2936425,1376,594,1115,6,141,2,1,1950,198150705796⟩,
  ⟨3469046,1860,855,1526,8,145,2,1,7916,803910736372⟩,
  ⟨4280256,1521,966,1210,4,131,1,1,19549,1107112163471⟩]
theorem joint10x14f23600 : Contact.TwinPlan 14 10 23600000000000000 149 62 :=
  twinTest.sound (xs:=joint10x14f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x15f23600_data : List TwinStep := [
  ⟨2605651,1595,650,1282,7,139,2,256,730775,78480571563834⟩,
  ⟨3020663,1678,721,1355,7,145,2,256,1038773,113819124530604⟩,
  ⟨3653704,1443,683,1183,6,149,2,128,371299,40486498540660⟩,
  ⟨4458600,1714,790,1405,6,158,2,1,5479,647349837525⟩]
theorem joint10x15f23600 : Contact.TwinPlan 15 10 23600000000000000 151 63 :=
  twinTest.sound (xs:=joint10x15f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x16f23600_data : List TwinStep := [
  ⟨2768324,1604,660,1299,7,140,2,16384,49583975,5361009173522229⟩,
  ⟨3229468,1678,741,1363,7,146,2,8192,36105183,3938686471157634⟩,
  ⟨3923316,1409,698,1168,6,149,2,16384,49151263,5292838623716342⟩,
  ⟨4636944,1659,726,1326,4,136,1,1,9862,694391574012⟩]
theorem joint10x16f23600 : Contact.TwinPlan 16 10 23600000000000000 151 63 :=
  twinTest.sound (xs:=joint10x16f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x17f23600_data : List TwinStep := [
  ⟨2570495,1490,624,1207,7,127,2,4096,14450927,977299644106072⟩,
  ⟨2768610,1547,652,1252,7,131,2,8192,33708467,2362488947515970⟩,
  ⟨3014702,1581,682,1285,7,134,2,4096,19602967,1395668791405865⟩,
  ⟨3426620,1382,629,1133,6,136,2,256,843461,59195468693065⟩,
  ⟨4085071,1384,649,1154,6,140,2,1024,3645187,267257335052638⟩,
  ⟨4815288,1389,647,1149,5,175,3,1,2294,259621134825⟩]
theorem joint10x17f23600 : Contact.TwinPlan 17 10 23600000000000000 134 56 :=
  twinTest.sound (xs:=joint10x17f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x18f23600_data : List TwinStep := [
  ⟨2689336,1443,590,1157,6,142,2,16384,31606175,3459493050744192⟩,
  ⟨3075990,1221,528,987,5,145,2,1024,1178361,129297767504166⟩,
  ⟨3648764,1205,562,990,5,148,2,1024,1381097,151486545397047⟩,
  ⟨4509221,1284,710,1117,7,174,3,4096,6232843,1071545635993612⟩,
  ⟨4993632,1269,710,1042,4,182,3,1,1619,274117401821⟩]
theorem joint10x18f23600 : Contact.TwinPlan 18 10 23600000000000000 151 63 :=
  twinTest.sound (xs:=joint10x18f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x19f23600_data : List TwinStep := [
  ⟨2926259,1279,545,1061,7,158,3,1,721,126006675295⟩,
  ⟨3396837,1224,548,997,5,147,2,1,1282,141293074206⟩,
  ⟨4131485,1250,612,1030,5,155,2,1,1719,199380976597⟩,
  ⟨5171976,1133,530,913,3,140,1,1,2328,175289830072⟩]
theorem joint10x19f23600 : Contact.TwinPlan 19 10 23600000000000000 150 63 :=
  twinTest.sound (xs:=joint10x19f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x20f23600_data : List TwinStep := [
  ⟨3024142,1382,591,1160,8,157,3,1,1044,173715332889⟩,
  ⟨3493458,1206,554,987,5,145,2,1,1442,141165066184⟩,
  ⟨4320490,1190,597,991,5,153,2,1,1644,172708850027⟩,
  ⟨5350320,746,410,597,2,164,2,1,333,35178777636⟩]
theorem joint10x20f23600 : Contact.TwinPlan 20 10 23600000000000000 147 61 :=
  twinTest.sound (xs:=joint10x20f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x21f23600_data : List TwinStep := [
  ⟨3356782,1209,531,989,5,146,2,4096,4743705,527315440141319⟩,
  ⟨4074264,1218,579,1011,5,151,2,128,188419,21344815272812⟩,
  ⟨5162637,1168,571,996,5,162,2,512,600747,81758095544295⟩,
  ⟨5528664,1149,587,1193,11,70,2,1,1,143533704599⟩]
theorem joint10x21f23600 : Contact.TwinPlan 21 10 23600000000000000 151 63 :=
  twinTest.sound (xs:=joint10x21f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x22f23600_data : List TwinStep := [
  ⟨3345597,1110,489,935,6,162,3,1,467,80226834322⟩,
  ⟨3965387,1147,551,954,5,150,2,1,1191,131153340054⟩,
  ⟨4966761,661,388,591,4,182,3,1,97,20671574509⟩,
  ⟨5707008,710,420,701,6,177,5,1,1,26924511013⟩]
theorem joint10x22f23600 : Contact.TwinPlan 22 10 23600000000000000 148 62 :=
  twinTest.sound (xs:=joint10x22f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x23f23600_data : List TwinStep := [
  ⟨3661071,1162,522,964,5,148,2,1,1021,117839711010⟩,
  ⟨4622003,980,521,818,4,157,2,1,786,92143423793⟩,
  ⟨5885352,950,514,792,3,165,2,1,761,93734720857⟩]
theorem joint10x23f23600 : Contact.TwinPlan 23 10 23600000000000000 150 63 :=
  twinTest.sound (xs:=joint10x23f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x24f23600_data : List TwinStep := [
  ⟨3355313,1047,465,890,6,154,3,1024,514915,64947706998628⟩,
  ⟨3662115,1071,493,912,6,161,3,2048,1214581,158275405414620⟩,
  ⟨4198371,1067,500,924,6,166,3,1024,600757,84476345409468⟩,
  ⟨5281912,989,513,871,5,174,3,1024,672997,86437870392259⟩,
  ⟨6063696,978,518,883,5,182,3,1,484,88302518785⟩]
theorem joint10x24f23600 : Contact.TwinPlan 24 10 23600000000000000 135 56 :=
  twinTest.sound (xs:=joint10x24f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x25f23600_data : List TwinStep := [
  ⟨3562757,1080,479,917,6,159,3,512,284281,37397370267107⟩,
  ⟨3958675,1064,479,921,6,160,3,2048,1128291,151159053912932⟩,
  ⟨4569048,1037,480,914,6,171,3,2048,944353,151067537443291⟩,
  ⟨5636871,478,224,412,2,154,2,131072,4795533,503927018850357⟩,
  ⟨6242040,476,235,417,2,154,2,1,34,4292304189⟩]
theorem joint10x25f23600 : Contact.TwinPlan 25 10 23600000000000000 135 56 :=
  twinTest.sound (xs:=joint10x25f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x26f23600_data : List TwinStep := [
  ⟨4187392,797,366,657,3,154,2,262144,62196037,7433359103225936⟩,
  ⟨5371135,777,396,661,3,159,2,256,71475,8887300451588⟩,
  ⟨6420384,794,395,752,5,175,2,1,84,33885313934⟩]
theorem joint10x26f23600 : Contact.TwinPlan 26 10 23600000000000000 151 63 :=
  twinTest.sound (xs:=joint10x26f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x27f23600_data : List TwinStep := [
  ⟨4473925,924,449,781,4,147,2,2,1229,115632887237⟩,
  ⟨5839867,892,452,781,4,158,2,2,1053,119433022087⟩,
  ⟨6598728,900,456,779,3,161,2,1,667,68640850882⟩]
theorem joint10x27f23600 : Contact.TwinPlan 27 10 23600000000000000 140 59 :=
  twinTest.sound (xs:=joint10x27f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x28f23600_data : List TwinStep := [
  ⟨4683536,765,372,643,3,148,2,4,1255,110885997036⟩,
  ⟨6192354,732,366,634,3,163,2,1,234,26637473564⟩,
  ⟨6777072,732,385,637,3,172,2,1,142,28862270432⟩]
theorem joint10x28f23600 : Contact.TwinPlan 28 10 23600000000000000 139 58 :=
  twinTest.sound (xs:=joint10x28f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x29f23600_data : List TwinStep := [
  ⟨4847787,785,387,655,3,151,2,2,705,63691168984⟩,
  ⟨6671665,761,399,661,3,167,2,1,318,36016234473⟩,
  ⟨6955416,753,392,662,3,167,2,1,1,30117938945⟩]
theorem joint10x29f23600 : Contact.TwinPlan 29 10 23600000000000000 139 58 :=
  twinTest.sound (xs:=joint10x29f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x30f23600_data : List TwinStep := [
  ⟨5043995,690,353,592,3,135,2,8,3235,159413908635⟩,
  ⟨6862954,712,378,586,2,120,1,1,1075,32859205942⟩,
  ⟨7133760,711,359,598,2,133,1,1,206,25187056366⟩]
theorem joint10x30f23600 : Contact.TwinPlan 30 10 23600000000000000 118 49 :=
  twinTest.sound (xs:=joint10x30f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x31f23600_data : List TwinStep := [
  ⟨5186727,647,334,563,3,125,2,1,490,15368766682⟩,
  ⟨6856602,573,347,521,3,110,1,1,490,15266484063⟩,
  ⟨7312104,558,349,525,3,156,2,1,1,13656044238⟩]
theorem joint10x31f23600 : Contact.TwinPlan 31 10 23600000000000000 103 43 :=
  twinTest.sound (xs:=joint10x31f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x32f23600_data : List TwinStep := [
  ⟨5480900,734,378,663,4,169,3,1,219,25114228866⟩,
  ⟨7490448,709,382,632,3,167,2,1,309,29153635726⟩]
theorem joint10x32f23600 : Contact.TwinPlan 32 10 23600000000000000 124 52 :=
  twinTest.sound (xs:=joint10x32f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x33f23600_data : List TwinStep := [
  ⟨5532189,600,319,530,3,111,2,1,899,11748750468⟩,
  ⟨7366849,642,378,587,3,95,1,1,2542,24385345532⟩,
  ⟨7668792,661,352,563,2,176,2,1,1,19811934014⟩]
theorem joint10x33f23600 : Contact.TwinPlan 33 10 23600000000000000 78 33 :=
  twinTest.sound (xs:=joint10x33f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x34f23600_data : List TwinStep := [
  ⟨5654297,538,293,487,3,101,2,1,1178,7828938949⟩,
  ⟨7447902,664,360,565,2,85,1,1,8157,24085269006⟩,
  ⟨7847136,694,347,641,3,113,1,1,1,21942752841⟩]
theorem joint10x34f23600 : Contact.TwinPlan 34 10 23600000000000000 63 26 :=
  twinTest.sound (xs:=joint10x34f23600_data) (by decide +kernel)
end Biv
namespace Biv
def joint10x35f23600_data : List TwinStep := [
  ⟨5774071,567,324,543,4,77,2,1,11869,10517744391⟩,
  ⟨7538256,283,174,288,2,179,3,8192,1,6740605633703⟩,
  ⟨8025480,291,179,299,2,180,3,1,1,962074375⟩]
theorem joint10x35f23600 : Contact.TwinPlan 35 10 23600000000000000 30 13 :=
  twinTest.sound (xs:=joint10x35f23600_data) (by decide +kernel)
end Biv
end Aster71
end UnitDoubleSeed10

section UnitFunded10
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem billfirm10x4f23600 : CompactBill 4 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x4f23600,135,56,[],
    finalPath [8006643927551493257961748846042152960, 111114505526714564608],Or.inl ⟨by decide,by decide,Biv.joint10x4f23600⟩,Passfirm10x4f23600.valid,?_⟩
  decide +kernel
theorem paid10x4 : Funded 4 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x4f23600,by decide +kernel⟩

theorem billfirm10x5f23600 : CompactBill 5 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x5f23600,151,63,[],
    finalPath [31275952841998020538913081429852160, 434041037212614656],Or.inl ⟨by decide,by decide,Biv.joint10x5f23600⟩,Passfirm10x5f23600.valid,?_⟩
  decide +kernel
theorem paid10x5 : Funded 5 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x5f23600,by decide +kernel⟩

theorem billfirm10x6f23600 : CompactBill 6 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x6f23600,135,56,[],
    finalPath [122171690789054767723506384764928, 1695472800497664],Or.inl ⟨by decide,by decide,Biv.joint10x6f23600⟩,Passfirm10x6f23600.valid,?_⟩
  decide +kernel
theorem paid10x6 : Funded 6 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x6f23600,by decide +kernel⟩

theorem billfirm10x7f23600 : CompactBill 7 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x7f23600,151,63,[],
    finalPath [325791175437479452953777738350592, 18764997328896],Or.inl ⟨by decide,by decide,Biv.joint10x7f23600⟩,Passfirm10x7f23600.valid,?_⟩
  decide +kernel
theorem paid10x7 : Funded 7 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x7f23600,by decide +kernel⟩

theorem billfirm10x8f23600 : CompactBill 8 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x8f23600,151,63,[],
    finalPath [1272621779052654113027679846400, 73299656704],Or.inl ⟨by decide,by decide,Biv.joint10x8f23600⟩,Passfirm10x8f23600.valid,?_⟩
  decide +kernel
theorem paid10x8 : Funded 8 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x8f23600,by decide +kernel⟩

theorem billfirm10x9f23600 : CompactBill 9 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x9f23600,151,63,[],
    finalPath [4971178824424430055999930368, 73299656704],Or.inl ⟨by decide,by decide,Biv.joint10x9f23600⟩,Passfirm10x9f23600.valid,?_⟩
  decide +kernel
theorem paid10x9 : Funded 9 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x9f23600,by decide +kernel⟩

theorem billfirm10x10f23600 : CompactBill 10 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x10f23600,151,63,[],
    finalPath [20632333988089597947543552, 285212672],Or.inl ⟨by decide,by decide,Biv.joint10x10f23600⟩,Passfirm10x10f23600.valid,?_⟩
  decide +kernel
theorem paid10x10 : Funded 10 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x10f23600,by decide +kernel⟩

theorem billfirm10x11f23600 : CompactBill 11 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x11f23600,151,63,[],
    finalPath [80595054640901977538560],Or.inl ⟨by decide,by decide,Biv.joint10x11f23600⟩,Passfirm10x11f23600.valid,?_⟩
  decide +kernel
theorem paid10x11 : Funded 11 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x11f23600,by decide +kernel⟩

theorem billfirm10x12f23600 : CompactBill 12 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x12f23600,151,63,[],
    finalPath [314824432118008905728],Or.inl ⟨by decide,by decide,Biv.joint10x12f23600⟩,Passfirm10x12f23600.valid,?_⟩
  decide +kernel
theorem paid10x12 : Funded 12 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x12f23600,by decide +kernel⟩

theorem billfirm10x13f23600 : CompactBill 13 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x13f23600,151,63,[],
    finalPath [1229782864946528256],Or.inl ⟨by decide,by decide,Biv.joint10x13f23600⟩,Passfirm10x13f23600.valid,?_⟩
  decide +kernel
theorem paid10x13 : Funded 13 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x13f23600,by decide +kernel⟩

theorem billfirm10x14f23600 : CompactBill 14 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x14f23600,149,62,[],
    finalPath [1229782864946528256],Or.inl ⟨by decide,by decide,Biv.joint10x14f23600⟩,Passfirm10x14f23600.valid,?_⟩
  decide +kernel
theorem paid10x14 : Funded 14 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x14f23600,by decide +kernel⟩

theorem billfirm10x15f23600 : CompactBill 15 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x15f23600,151,63,[],
    finalPath [4803766301753344],Or.inl ⟨by decide,by decide,Biv.joint10x15f23600⟩,Passfirm10x15f23600.valid,?_⟩
  decide +kernel
theorem paid10x15 : Funded 15 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x15f23600,by decide +kernel⟩

theorem billfirm10x16f23600 : CompactBill 16 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x16f23600,151,63,[],
    finalPath [18691697672192],Or.inl ⟨by decide,by decide,Biv.joint10x16f23600⟩,Passfirm10x16f23600.valid,?_⟩
  decide +kernel
theorem paid10x16 : Funded 16 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x16f23600,by decide +kernel⟩

theorem billfirm10x17f23600 : CompactBill 17 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x17f23600,134,56,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x17f23600⟩,Passfirm10x17f23600.valid,?_⟩
  decide +kernel
theorem paid10x17 : Funded 17 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x17f23600,by decide +kernel⟩

theorem billfirm10x18f23600 : CompactBill 18 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x18f23600,151,63,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x18f23600⟩,Passfirm10x18f23600.valid,?_⟩
  decide +kernel
theorem paid10x18 : Funded 18 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x18f23600,by decide +kernel⟩

theorem billfirm10x19f23600 : CompactBill 19 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x19f23600,150,63,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x19f23600⟩,Passfirm10x19f23600.valid,?_⟩
  decide +kernel
theorem paid10x19 : Funded 19 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x19f23600,by decide +kernel⟩

theorem billfirm10x20f23600 : CompactBill 20 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x20f23600,147,61,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x20f23600⟩,Passfirm10x20f23600.valid,?_⟩
  decide +kernel
theorem paid10x20 : Funded 20 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x20f23600,by decide +kernel⟩

theorem billfirm10x21f23600 : CompactBill 21 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x21f23600,151,63,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x21f23600⟩,Passfirm10x21f23600.valid,?_⟩
  decide +kernel
theorem paid10x21 : Funded 21 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x21f23600,by decide +kernel⟩

theorem billfirm10x22f23600 : CompactBill 22 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x22f23600,148,62,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x22f23600⟩,Passfirm10x22f23600.valid,?_⟩
  decide +kernel
theorem paid10x22 : Funded 22 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x22f23600,by decide +kernel⟩

theorem billfirm10x23f23600 : CompactBill 23 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x23f23600,150,63,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x23f23600⟩,Passfirm10x23f23600.valid,?_⟩
  decide +kernel
theorem paid10x23 : Funded 23 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x23f23600,by decide +kernel⟩

theorem billfirm10x24f23600 : CompactBill 24 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x24f23600,135,56,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x24f23600⟩,Passfirm10x24f23600.valid,?_⟩
  decide +kernel
theorem paid10x24 : Funded 24 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x24f23600,by decide +kernel⟩

theorem billfirm10x25f23600 : CompactBill 25 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x25f23600,135,56,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x25f23600⟩,Passfirm10x25f23600.valid,?_⟩
  decide +kernel
theorem paid10x25 : Funded 25 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x25f23600,by decide +kernel⟩

theorem billfirm10x26f23600 : CompactBill 26 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x26f23600,151,63,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x26f23600⟩,Passfirm10x26f23600.valid,?_⟩
  decide +kernel
theorem paid10x26 : Funded 26 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x26f23600,by decide +kernel⟩

theorem billfirm10x27f23600 : CompactBill 27 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x27f23600,140,59,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x27f23600⟩,Passfirm10x27f23600.valid,?_⟩
  decide +kernel
theorem paid10x27 : Funded 27 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x27f23600,by decide +kernel⟩

theorem billfirm10x28f23600 : CompactBill 28 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x28f23600,139,58,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x28f23600⟩,Passfirm10x28f23600.valid,?_⟩
  decide +kernel
theorem paid10x28 : Funded 28 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x28f23600,by decide +kernel⟩

theorem billfirm10x29f23600 : CompactBill 29 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x29f23600,139,58,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x29f23600⟩,Passfirm10x29f23600.valid,?_⟩
  decide +kernel
theorem paid10x29 : Funded 29 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x29f23600,by decide +kernel⟩

theorem billfirm10x30f23600 : CompactBill 30 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x30f23600,118,49,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x30f23600⟩,Passfirm10x30f23600.valid,?_⟩
  decide +kernel
theorem paid10x30 : Funded 30 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x30f23600,by decide +kernel⟩

theorem billfirm10x31f23600 : CompactBill 31 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x31f23600,103,43,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x31f23600⟩,Passfirm10x31f23600.valid,?_⟩
  decide +kernel
theorem paid10x31 : Funded 31 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x31f23600,by decide +kernel⟩

theorem billfirm10x32f23600 : CompactBill 32 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x32f23600,124,52,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x32f23600⟩,Passfirm10x32f23600.valid,?_⟩
  decide +kernel
theorem paid10x32 : Funded 32 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x32f23600,by decide +kernel⟩

theorem billfirm10x33f23600 : CompactBill 33 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x33f23600,78,33,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x33f23600⟩,Passfirm10x33f23600.valid,?_⟩
  decide +kernel
theorem paid10x33 : Funded 33 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x33f23600,by decide +kernel⟩

theorem billfirm10x34f23600 : CompactBill 34 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x34f23600,63,26,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x34f23600⟩,Passfirm10x34f23600.valid,?_⟩
  decide +kernel
theorem paid10x34 : Funded 34 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x34f23600,by decide +kernel⟩

theorem billfirm10x35f23600 : CompactBill 35 10 175000000000000000 23600000000000000 := by
  refine ⟨firm10x35f23600,30,13,[],
    finalPath [],Or.inl ⟨by decide,by decide,Biv.joint10x35f23600⟩,Passfirm10x35f23600.valid,?_⟩
  decide +kernel
theorem paid10x35 : Funded 35 10 :=
  ⟨175000000000000000,Climb.step (Climb.base) billfirm10x35f23600,by decide +kernel⟩

theorem fund10 (b : ℕ) (hl : 4≤b) (hh : b≤35) : Funded b 10 := by
  interval_cases b
  · exact paid10x4
  · exact paid10x5
  · exact paid10x6
  · exact paid10x7
  · exact paid10x8
  · exact paid10x9
  · exact paid10x10
  · exact paid10x11
  · exact paid10x12
  · exact paid10x13
  · exact paid10x14
  · exact paid10x15
  · exact paid10x16
  · exact paid10x17
  · exact paid10x18
  · exact paid10x19
  · exact paid10x20
  · exact paid10x21
  · exact paid10x22
  · exact paid10x23
  · exact paid10x24
  · exact paid10x25
  · exact paid10x26
  · exact paid10x27
  · exact paid10x28
  · exact paid10x29
  · exact paid10x30
  · exact paid10x31
  · exact paid10x32
  · exact paid10x33
  · exact paid10x34
  · exact paid10x35

end Aster71.Tests
end
end UnitFunded10

section UnitDoubleSeed11
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
namespace Aster71
namespace Biv
def joint11x4f25960_data : List TwinStep := [
  ⟨1367440,1947,734,1539,13,115,2,1,4646,455263363825⟩,
  ⟨1802540,1438,548,1150,9,132,3,1,934,137137440596⟩,
  ⟨2309390,1207,477,954,5,127,2,1,1143,90938892984⟩,
  ⟨2675160,1497,648,1206,7,148,3,1,2064,246389538104⟩]
theorem joint11x4f25960 : Contact.TwinPlan 4 11 25960000000000000 138 58 :=
  twinTest.sound (xs:=joint11x4f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x5f25960_data : List TwinStep := [
  ⟨1406880,2102,741,1704,18,151,8,1,553,457426212221⟩,
  ⟨1933810,2029,779,1626,12,133,3,1,4042,571333692284⟩,
  ⟨2428890,1603,648,1277,7,129,2,1,3557,301885922688⟩,
  ⟨2853504,1516,615,1210,6,150,3,2,3697,465200581296⟩]
theorem joint11x5f25960 : Contact.TwinPlan 5 11 25960000000000000 140 59 :=
  twinTest.sound (xs:=joint11x5f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x6f25960_data : List TwinStep := [
  ⟨1563948,1602,593,1229,5,113,1,1,6753,319761293207⟩,
  ⟨2115625,1167,447,920,5,126,2,1,841,72506324049⟩,
  ⟨2582483,986,399,785,4,132,2,2,1003,87897429204⟩,
  ⟨3031848,1917,798,1548,8,138,2,1,7736,711137407663⟩]
theorem joint11x6f25960 : Contact.TwinPlan 6 11 25960000000000000 140 59 :=
  twinTest.sound (xs:=joint11x6f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x7f25960_data : List TwinStep := [
  ⟨1296352,1944,662,1582,19,178,1,16384,1,4966420185828632⟩,
  ⟨1869816,1896,688,1516,11,127,3,1024,3180053,392550304202741⟩,
  ⟨2299924,1873,738,1501,9,121,2,2048,14686137,1047441017049983⟩,
  ⟨2716769,1448,606,1158,6,129,2,4096,12973699,913415657032133⟩,
  ⟨3184097,1514,670,1238,7,149,3,16,42805,4525912490407⟩,
  ⟨3210192,1514,670,1238,7,156,3,1,1352,265890552709⟩]
theorem joint11x7f25960 : Contact.TwinPlan 7 11 25960000000000000 133 56 :=
  twinTest.sound (xs:=joint11x7f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x8f25960_data : List TwinStep := [
  ⟨1414176,1966,707,1616,20,113,2,1024,1,362943903514756⟩,
  ⟨1978150,1755,668,1420,11,126,3,128,318765,39623984336057⟩,
  ⟨2324709,905,357,733,5,136,3,8192,1651047,202866498756689⟩,
  ⟨2751197,1554,641,1254,7,127,2,512,1997545,144577405977124⟩,
  ⟨3271799,1722,756,1395,7,133,2,32,236783,16739238812162⟩,
  ⟨3388536,1722,762,1403,7,133,2,1,5798,509301769548⟩]
theorem joint11x8f25960 : Contact.TwinPlan 8 11 25960000000000000 132 56 :=
  twinTest.sound (xs:=joint11x8f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x9f25960_data : List TwinStep := [
  ⟨1840830,1975,671,1567,10,128,2,64,216291,28205291388515⟩,
  ⟨2343755,1153,463,920,5,132,2,256,198305,20391554726561⟩,
  ⟨2866524,1231,513,987,5,140,2,2048,2271321,244338007005491⟩,
  ⟨3356836,1687,749,1319,4,128,1,4,48139,2905101424529⟩,
  ⟨3566880,1687,749,1325,4,128,1,1,11526,715916482036⟩]
theorem joint11x9f25960 : Contact.TwinPlan 9 11 25960000000000000 148 62 :=
  twinTest.sound (xs:=joint11x9f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x10f25960_data : List TwinStep := [
  ⟨1567619,1858,689,1548,19,135,2,2048,1,631142071686629⟩,
  ⟨1947208,1825,679,1468,11,119,2,8,31707,2955635347658⟩,
  ⟨2379368,1638,659,1319,8,122,2,256,1115659,80508645634660⟩,
  ⟨2712043,1288,532,1056,7,144,3,524288,511566821,62550132910993474⟩,
  ⟨3180159,1614,698,1314,7,132,2,512,2684765,196414981131683⟩,
  ⟨3745224,1604,709,1326,7,138,2,1,5158,411084667260⟩]
theorem joint11x10f25960 : Contact.TwinPlan 10 11 25960000000000000 133 56 :=
  twinTest.sound (xs:=joint11x10f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x11f25960_data : List TwinStep := [
  ⟨1532215,1680,619,1396,17,107,2,2048,1,415097747316621⟩,
  ⟨1677794,1670,626,1381,15,129,4,1024,470671,219999605507523⟩,
  ⟨1916176,1652,632,1366,13,135,4,64,57223,14613028872222⟩,
  ⟨2274726,1751,700,1433,11,135,3,128,345199,45302803248404⟩,
  ⟨2696500,1752,712,1414,8,127,2,256,1524357,112720124326739⟩,
  ⟨3007367,1616,686,1342,9,150,3,8,19975,2599233411017⟩,
  ⟨3516784,1646,740,1347,7,138,2,32,195705,15021864631011⟩,
  ⟨3923568,1614,745,1347,7,143,2,1,5714,479909599439⟩]
theorem joint11x11f25960 : Contact.TwinPlan 11 11 25960000000000000 133 56 :=
  twinTest.sound (xs:=joint11x11f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x12f25960_data : List TwinStep := [
  ⟨2218172,1603,674,1315,10,141,3,1,1753,281697225315⟩,
  ⟨2700509,1579,646,1271,7,136,2,1,2934,301936788111⟩,
  ⟨3198518,1434,613,1163,6,142,2,1,2269,238656090244⟩,
  ⟨3937573,1393,680,1131,5,148,2,1,3180,309067031308⟩,
  ⟨4101912,1407,691,1101,3,151,2,1,3162,329399894284⟩]
theorem joint11x12f25960 : Contact.TwinPlan 12 11 25960000000000000 145 61 :=
  twinTest.sound (xs:=joint11x12f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x13f25960_data : List TwinStep := [
  ⟨2360614,1582,623,1303,10,147,3,128,144439,30008327695498⟩,
  ⟨2853464,1412,578,1137,6,140,2,262144,463961595,51824427302825191⟩,
  ⟨3372290,1310,587,1058,5,146,2,4096,7311295,782812574574208⟩,
  ⟨4280256,960,490,752,2,130,1,1,1828,107957656066⟩]
theorem joint11x13f25960 : Contact.TwinPlan 13 11 25960000000000000 148 62 :=
  twinTest.sound (xs:=joint11x13f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x14f25960_data : List TwinStep := [
  ⟨2591302,1327,550,1073,6,135,2,4096,5921491,631069741038951⟩,
  ⟨3014705,1264,521,1015,5,144,2,65536,76297505,8679729293716614⟩,
  ⟨3631463,1278,599,1040,5,148,2,1024,1840625,198742536932736⟩,
  ⟨4458600,1472,738,1252,7,176,3,1,2176,379207894039⟩]
theorem joint11x14f25960 : Contact.TwinPlan 14 11 25960000000000000 148 62 :=
  twinTest.sound (xs:=joint11x14f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x15f25960_data : List TwinStep := [
  ⟨2704715,1630,657,1330,8,132,2,1024,3436837,333305065502587⟩,
  ⟨3079517,1450,626,1208,8,153,3,2048,2985259,452734327689483⟩,
  ⟨3648444,1483,675,1213,6,143,2,8,28529,2612337885229⟩,
  ⟨4636944,1035,539,835,3,128,1,1,2760,146974206009⟩]
theorem joint11x15f25960 : Contact.TwinPlan 15 11 25960000000000000 141 59 :=
  twinTest.sound (xs:=joint11x15f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x16f25960_data : List TwinStep := [
  ⟨2768643,1375,546,1111,6,133,2,256,444237,41602046152688⟩,
  ⟨3232979,1418,602,1154,6,139,2,8192,19474921,1832000121471517⟩,
  ⟨3853832,1433,652,1183,6,144,2,256,769701,73322004918219⟩,
  ⟨4791281,1204,604,1010,5,156,2,512,899749,96676681187584⟩,
  ⟨4815288,1204,604,1010,5,156,2,1,1,151286165777⟩]
theorem joint11x16f25960 : Contact.TwinPlan 16 11 25960000000000000 141 59 :=
  twinTest.sound (xs:=joint11x16f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x17f25960_data : List TwinStep := [
  ⟨2844131,1269,516,1052,7,148,3,1,715,111102069897⟩,
  ⟨3293800,1391,603,1136,6,139,2,1,2321,217044701878⟩,
  ⟨3766236,571,259,463,2,144,2,128,9595,894166397385⟩,
  ⟨4475795,1019,490,846,4,149,2,1,877,85876686906⟩,
  ⟨4993632,998,497,847,4,178,3,1,503,81989954688⟩]
theorem joint11x17f25960 : Contact.TwinPlan 17 11 25960000000000000 140 59 :=
  twinTest.sound (xs:=joint11x17f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x18f25960_data : List TwinStep := [
  ⟨3076388,1349,557,1103,6,141,2,262144,383513121,44716256420774891⟩,
  ⟨3573869,1023,451,832,4,149,2,1024,602621,70275321442528⟩,
  ⟨4394566,992,499,827,4,151,2,4096,3140801,350741291556957⟩,
  ⟨5171976,1025,492,870,4,182,3,8,3913,693553528600⟩]
theorem joint11x18f25960 : Contact.TwinPlan 18 11 25960000000000000 148 62 :=
  twinTest.sound (xs:=joint11x18f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x19f25960_data : List TwinStep := [
  ⟨2632407,1149,466,956,7,128,3,1024,954281,71455247046089⟩,
  ⟨2752093,1163,478,971,7,129,3,1024,1074261,78348187392715⟩,
  ⟨2864887,1168,487,978,7,131,3,4096,4545503,332614702074559⟩,
  ⟨3016427,1177,496,990,7,133,3,8192,9722733,713897110627552⟩,
  ⟨3206453,1181,508,999,7,136,3,128,161759,12043958869636⟩,
  ⟨3492166,1199,535,1021,7,141,3,128,191019,14278975117666⟩,
  ⟨3924209,1085,493,909,5,124,2,1024,2126519,90357136128304⟩,
  ⟨4593001,1087,521,927,5,128,2,512,1240047,53900641403888⟩,
  ⟨5350320,1096,517,927,4,135,2,1,2653,114856211654⟩]
theorem joint11x19f25960 : Contact.TwinPlan 19 11 25960000000000000 112 47 :=
  twinTest.sound (xs:=joint11x19f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x20f25960_data : List TwinStep := [
  ⟨3286268,1179,501,968,5,141,2,1,1015,108631823444⟩,
  ⟨3776137,1159,520,958,5,148,2,1,1019,117433692574⟩,
  ⟨4525279,1058,524,903,5,153,2,1,858,105814923976⟩,
  ⟨5528664,805,457,644,2,133,1,1,1049,66052935258⟩]
theorem joint11x20f25960 : Contact.TwinPlan 20 11 25960000000000000 145 61 :=
  twinTest.sound (xs:=joint11x20f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x21f25960_data : List TwinStep := [
  ⟨2979100,1064,443,889,6,141,3,32768,18232213,1883112210218001⟩,
  ⟨3174246,1064,452,895,6,143,3,16384,9682451,1001855544619613⟩,
  ⟨3460076,1073,471,909,6,147,3,512,343457,35702887429992⟩,
  ⟨3892939,1095,494,937,6,153,3,32,25037,2678781090456⟩,
  ⟨4564303,539,277,471,3,161,3,65536,3618731,432352997021236⟩,
  ⟨5635741,543,294,485,3,176,3,256,12447,2066822975259⟩,
  ⟨5707008,890,450,792,4,180,3,1,1,52910077002⟩]
theorem joint11x21f25960 : Contact.TwinPlan 21 11 25960000000000000 123 52 :=
  twinTest.sound (xs:=joint11x21f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x22f25960_data : List TwinStep := [
  ⟨3410320,974,416,800,4,140,2,512,272929,26266320178175⟩,
  ⟨4030437,1010,461,833,4,146,2,512,377885,36777076684444⟩,
  ⟨4962550,982,464,832,4,152,2,8192,5678157,603128721313536⟩,
  ⟨5885352,967,489,876,5,183,3,1,410,78962096858⟩]
theorem joint11x22f25960 : Contact.TwinPlan 22 11 25960000000000000 141 59 :=
  twinTest.sound (xs:=joint11x22f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x23f25960_data : List TwinStep := [
  ⟨3553557,981,422,806,4,141,2,1,559,54003847071⟩,
  ⟨4187490,968,443,807,4,146,2,1,612,61220018661⟩,
  ⟨5140367,973,455,827,4,155,2,1,615,69799937231⟩,
  ⟨6063696,510,284,507,4,181,3,1,1,6747026569⟩]
theorem joint11x23f25960 : Contact.TwinPlan 23 11 25960000000000000 140 59 :=
  twinTest.sound (xs:=joint11x23f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x24f25960_data : List TwinStep := [
  ⟨3684977,963,431,797,4,142,2,1024,589383,56751003444500⟩,
  ⟨4365999,941,436,789,4,149,2,8192,4353895,462898170345037⟩,
  ⟨5402083,920,438,792,4,159,2,2048,961091,119821821465983⟩,
  ⟨6242040,746,322,616,2,139,1,1,377,27131118216⟩]
theorem joint11x24f25960 : Contact.TwinPlan 24 11 25960000000000000 141 59 :=
  twinTest.sound (xs:=joint11x24f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x25f25960_data : List TwinStep := [
  ⟨3613507,911,393,756,4,143,2,1,382,40129071017⟩,
  ⟨4187345,914,418,767,4,147,2,1,452,48049627759⟩,
  ⟨5095794,871,420,751,4,181,3,1,255,44022430847⟩,
  ⟨6420384,760,389,630,2,139,1,1,671,44676799337⟩]
theorem joint11x25f25960 : Contact.TwinPlan 25 11 25960000000000000 140 59 :=
  twinTest.sound (xs:=joint11x25f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x26f25960_data : List TwinStep := [
  ⟨3932571,799,360,679,4,165,3,16,2343,387676920113⟩,
  ⟨4702656,837,407,717,4,177,3,1,215,36701803195⟩,
  ⟨5876280,787,416,709,4,183,3,1,203,37685511562⟩,
  ⟨6598728,780,374,749,5,156,1,1,50,30131015327⟩]
theorem joint11x26f25960 : Contact.TwinPlan 26 11 25960000000000000 140 59 :=
  twinTest.sound (xs:=joint11x26f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x27f25960_data : List TwinStep := [
  ⟨4179797,783,353,648,3,146,2,4,1069,101378247844⟩,
  ⟨5332576,750,378,637,3,154,2,4,1129,115965680384⟩,
  ⟨6777072,750,392,662,3,162,2,1,288,34443742007⟩]
theorem joint11x27f25960 : Contact.TwinPlan 27 11 25960000000000000 139 58 :=
  twinTest.sound (xs:=joint11x27f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x28f25960_data : List TwinStep := [
  ⟨4584690,781,373,653,3,149,2,32768,9665569,963603230439819⟩,
  ⟨5950238,763,379,658,3,159,2,8192,2232035,258700231040528⟩,
  ⟨6955416,739,378,695,4,165,2,1,114,29468835198⟩]
theorem joint11x28f25960 : Contact.TwinPlan 28 11 25960000000000000 141 59 :=
  twinTest.sound (xs:=joint11x28f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x29f25960_data : List TwinStep := [
  ⟨4727627,766,360,644,3,145,2,2,617,52185893112⟩,
  ⟨6080426,730,363,635,3,156,2,1,259,26262851740⟩,
  ⟨7133760,729,367,641,3,180,2,1,158,27743513782⟩]
theorem joint11x29f25960 : Contact.TwinPlan 29 11 25960000000000000 133 56 :=
  twinTest.sound (xs:=joint11x29f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x30f25960_data : List TwinStep := [
  ⟨4957969,728,349,620,3,151,2,1,218,22630212220⟩,
  ⟨6457454,691,350,611,3,164,2,2,343,44777279509⟩,
  ⟨7312104,697,354,625,3,172,2,1,97,23266190214⟩]
theorem joint11x30f25960 : Contact.TwinPlan 30 11 25960000000000000 139 58 :=
  twinTest.sound (xs:=joint11x30f25960_data) (by decide +kernel)
end Biv
namespace Biv
def joint11x31f25960_data : List TwinStep := [
  ⟨5021120,703,337,601,3,145,2,2,467,38478735619⟩,
  ⟨6412557,665,329,558,2,128,1,1,473,22452853312⟩,
  ⟨7490448,669,332,533,1,178,2,1,264,22160829047⟩]
theorem joint11x31f25960 : Contact.TwinPlan 31 11 25960000000000000 129 54 :=
  twinTest.sound (xs:=joint11x31f25960_data) (by decide +kernel)
end Biv
end Aster71
end UnitDoubleSeed11
