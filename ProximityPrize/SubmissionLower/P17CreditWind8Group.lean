import ProximityPrize.SubmissionLower.P17CreditAsh0Group
import ProximityPrize.SubmissionLower.P16CreditAsh3
import ProximityPrize.SubmissionLower.P17CreditElm0Group
import ProximityPrize.SubmissionLower.P16CreditElm4
import ProximityPrize.SubmissionLower.P16CreditElm5
import ProximityPrize.SubmissionLower.P17CreditShiftGroup
import ProximityPrize.SubmissionLower.P17CreditMast1Group
import ProximityPrize.SubmissionLower.P16CreditSectors
import ProximityPrize.SubmissionLower.P16CreditSurge0
import ProximityPrize.SubmissionLower.P17CreditTimber12Group
import ProximityPrize.SubmissionLower.P17CreditTimber15Group
import ProximityPrize.SubmissionLower.P17CreditWood13Group
import ProximityPrize.SubmissionLower.P17CreditWood2Group
import ProximityPrize.SubmissionLower.P17CreditWood5Group
import ProximityPrize.SubmissionLower.P17CreditSetGroup
import ProximityPrize.SubmissionLower.P16CreditParcel0
import ProximityPrize.SubmissionLower.P16CreditParcel1
import ProximityPrize.SubmissionLower.P16CreditParcel10
import ProximityPrize.SubmissionLower.P17CreditParcel2Group
import ProximityPrize.SubmissionLower.P16CreditParcel4
import ProximityPrize.SubmissionLower.P17CreditParcel5Group
import ProximityPrize.SubmissionLower.P17CreditParcel7Group
import ProximityPrize.SubmissionLower.P17CreditShelfGroup
import ProximityPrize.SubmissionLower.P17CreditWind0Group
import ProximityPrize.SubmissionLower.P17CreditWind10Group
import ProximityPrize.SubmissionLower.P17CreditWind16Group
import ProximityPrize.SubmissionLower.P17CreditWind2Group
import ProximityPrize.SubmissionLower.P17CreditWind23Group
import ProximityPrize.SubmissionLower.P17CreditWind27Group
import ProximityPrize.SubmissionLower.P17CreditWind4Group

section PartP16CreditWind8
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def serve52at151000 : Offers 11 6 151000000000000000 := book [
  (5,[⟨[],some [⟨3,6,3,3,7,100000,[622,686,776,919,1190,2807]⟩]⟩,⟨[],some [⟨3,6,3,3,5,110000,[1308,1695,3997]⟩]⟩,⟨[],some [⟨3,6,3,3,4,137500,[2084,4916]⟩]⟩,⟨[],some [⟨3,6,3,3,3,183333,[7000]⟩]⟩,⟨[],some [⟨3,6,3,3,3,150000,[7000]⟩]⟩,⟨[],some [⟨3,6,3,3,2,175000,[7000]⟩]⟩,⟨[],some [⟨3,6,3,3,3,116666,[1252,1624,3828]⟩]⟩,⟨[],some [⟨3,6,3,3,3,116666,[1198,1553,3662]⟩]⟩,⟨[],some [⟨3,6,3,3,3,116666,[1148,1488,3509]⟩]⟩,⟨[],some [⟨3,6,3,3,3,83333,[1102,1429,3369]⟩]⟩,⟨[],some [⟨3,6,3,3,4,137500,[1689,3984]⟩]⟩,⟨[],some [⟨3,6,3,3,3,150000,[1626,3836]⟩]⟩,⟨[],some [⟨3,6,3,3,3,116666,[1568,3699]⟩]⟩,⟨[],some [⟨3,6,3,3,2,175000,[1514,3572]⟩]⟩,⟨[],some [⟨3,6,3,3,2,175000,[1464,3452]⟩]⟩,⟨[],some [⟨3,6,3,3,2,175000,[1417,3341]⟩]⟩,⟨[],some [⟨3,6,3,3,1,350000,[1372,3237]⟩]⟩,⟨[],some [⟨3,6,3,3,1,350000,[1331,3138]⟩]⟩,⟨[],some [⟨3,6,3,3,1,250000,[1292,3046]⟩]⟩,⟨[],some [⟨3,6,3,3,1,250000,[1255,2959]⟩]⟩,⟨[],some [⟨3,6,3,3,1,250000,[1220,2877]⟩]⟩,⟨[],some [⟨3,6,3,3,1,250000,[1187,2799]⟩]⟩,⟨[],some [⟨3,6,3,3,1,250000,[1156,2725]⟩]⟩,lone ash14,lone ash14,lone ash14,lone ash14,lone ash14,lone ash14,lone ash14,lone ash14,lone ash14,lone ash14,lone ash14,lone ash14,lone sur39]),
  (4,[⟨[],some [⟨3,6,3,4,3,150000,[1876,4424]⟩]⟩,⟨[],some [⟨3,6,3,4,3,150000,[1876,4424]⟩]⟩,⟨[],some [⟨3,6,3,4,3,150000,[1876,4424]⟩]⟩,⟨[],some [⟨3,6,3,4,3,116666,[1876,4424]⟩]⟩,⟨[],some [⟨3,6,3,4,3,116666,[1876,4424]⟩]⟩,⟨[],some [⟨3,6,3,4,3,116666,[1876,4424]⟩]⟩,⟨[],some [⟨3,6,3,4,3,116666,[1876,4424]⟩]⟩,⟨[],some [⟨3,6,3,4,3,116666,[6300]⟩]⟩,⟨[],some [⟨3,6,3,4,3,116666,[6300]⟩]⟩,⟨[],some [⟨3,6,3,4,4,87500,[1148,1488,3509]⟩]⟩,⟨[],some [⟨3,6,3,4,3,116666,[1102,1429,3369]⟩]⟩,⟨[],some [⟨3,6,3,4,3,116666,[1060,1373,3240]⟩]⟩,⟨[],some [⟨3,6,3,4,3,116666,[1020,1323,3119]⟩]⟩,⟨[],some [⟨3,6,3,4,3,116666,[984,1275,3008]⟩]⟩,⟨[],some [⟨3,6,3,4,3,116666,[950,1232,2904]⟩]⟩,⟨[],some [⟨3,6,3,4,3,83333,[918,1191,2807]⟩]⟩,⟨[],some [⟨3,6,3,4,3,83333,[889,1152,2717]⟩]⟩,⟨[],some [⟨3,6,3,4,3,83333,[861,1116,2632]⟩]⟩,⟨[],some [⟨3,6,3,4,3,83333,[835,1082,2552]⟩]⟩,⟨[],some [⟨3,6,3,4,3,83333,[810,1051,2477]⟩]⟩,⟨[],some [⟨3,6,3,4,3,83333,[787,1021,2406]⟩]⟩,⟨[],some [⟨3,6,3,4,3,83333,[765,992,2340]⟩]⟩,⟨[],some [⟨3,6,3,4,3,83333,[745,965,2276]⟩]⟩,⟨[],some [⟨3,6,3,4,3,83333,[725,940,2216]⟩]⟩,lone ash23,lone ash23,lone ash23,lone ash23,lone ash23,lone ash23,lone ash23,lone ash23,lone ash23,lone ash23,lone ash23]),
  (2,[⟨[],some [⟨3,6,5,5,3,116666,[5727]⟩]⟩,⟨[],some [⟨3,6,3,5,3,150000,[1705,4022]⟩]⟩,⟨[],some [⟨3,6,3,5,3,116666,[1705,4022]⟩]⟩,⟨[],some [⟨3,6,3,5,3,116666,[1705,4022]⟩]⟩,⟨[],some [⟨3,6,3,5,3,116666,[1705,4022]⟩]⟩,⟨[],some [⟨3,6,3,5,3,116666,[1705,4022]⟩]⟩,⟨[],some [⟨3,6,3,5,4,87500,[1705,4022]⟩]⟩,⟨[],some [⟨3,6,3,5,4,87500,[1705,4022]⟩]⟩,⟨[],some [⟨3,6,3,5,4,87500,[1705,4022]⟩]⟩,⟨[],some [⟨3,6,3,5,4,87500,[1070,1387,3270]⟩]⟩,⟨[],some [⟨3,6,3,5,4,87500,[1070,1387,3270]⟩]⟩,⟨[],some [⟨3,6,3,5,4,87500,[1070,1387,3270]⟩]⟩,⟨[],some [⟨3,6,3,5,4,75000,[1070,1387,3270]⟩]⟩,⟨[],some [⟨3,6,3,5,6,58333,[774,915,1187,2797]⟩]⟩,⟨[],some [⟨3,6,3,5,6,41666,[588,665,786,1019,2404]⟩]⟩,⟨[],some [⟨3,6,3,5,6,41666,[567,641,758,983,2318]⟩]⟩,⟨[],some [⟨3,6,3,5,6,41666,[547,619,733,949,2238]⟩]⟩,⟨[],some [⟨3,6,3,5,6,41666,[529,598,708,918,2163]⟩]⟩,⟨[],some [⟨3,6,3,5,6,50000,[512,579,685,888,2094]⟩]⟩,⟨[],some [⟨3,6,3,5,7,35714,[409,452,511,605,784,1848]⟩]⟩,⟨[],some [⟨3,6,3,5,7,35714,[397,438,496,586,760,1792]⟩]⟩,⟨[],some [⟨3,6,3,5,7,35714,[385,425,482,569,737,1740]⟩]⟩,lone elm77,lone elm77,lone elm66,lone elm66,lone elm66,lone elm66,lone elm66,lone ash41,lone ash41,lone ash41,lone ash41,lone ash41,lone ash41]),
  (2,[⟨[],some [⟨3,6,6,6,3,116666,[5250]⟩]⟩,⟨[],some [⟨3,6,5,6,3,116666,[1563,3687]⟩]⟩,⟨[],some [⟨3,6,3,6,5,70000,[981,1271,2998]⟩]⟩,⟨[],some [⟨3,6,3,6,4,87500,[981,1271,2998]⟩]⟩,⟨[],some [⟨3,6,3,6,4,87500,[981,1271,2998]⟩]⟩,⟨[],some [⟨3,6,3,6,4,87500,[981,1271,2998]⟩]⟩,⟨[],some [⟨3,6,3,6,5,70000,[981,1271,2998]⟩]⟩,⟨[],some [⟨3,6,3,6,6,58333,[716,847,1098,2589]⟩]⟩,⟨[],some [⟨3,6,3,6,7,50000,[466,515,582,689,893,2105]⟩]⟩,⟨[],some [⟨3,6,3,6,8,31250,[397,431,476,538,637,825,1946]⟩]⟩,⟨[],some [⟨3,6,3,6,10,25000,[346,370,403,444,503,595,771,1818]⟩]⟩,⟨[],some [⟨3,6,3,6,10,25000,[346,370,403,444,503,595,771,1818]⟩]⟩,⟨[],some [⟨3,6,3,6,10,25000,[346,370,403,444,503,595,771,1818]⟩]⟩,⟨[],some [⟨3,6,3,6,12,20833,[275,290,308,331,359,397,449,531,688,1622]⟩]⟩,⟨[],some [⟨3,6,3,6,12,20833,[275,290,308,331,359,397,449,531,688,1622]⟩]⟩,⟨[],some [⟨3,6,3,6,16,15625,[228,238,250,265,281,301,328,361,409,484,627,1478]⟩]⟩,⟨[],some [⟨3,6,3,6,16,15625,[221,231,242,256,272,292,318,350,396,469,607,1432]⟩]⟩,⟨[],some [⟨3,6,3,6,16,15625,[213,224,234,247,264,282,306,339,383,453,587,1384]⟩]⟩,⟨[],some [⟨3,4,3,6,6,41666,[649,768,995,2346]⟩,⟨5,6,3,6,10,25000,[313,336,365,403,456,539,698,1648]⟩]⟩,⟨[],some [⟨3,4,3,6,6,35833,[629,743,964,2273]⟩,⟨5,6,3,6,10,25000,[303,326,353,390,442,522,677,1596]⟩]⟩,⟨[elm72,elm32],some [⟨3,6,3,6,2,125000,[1331,3138]⟩]⟩,⟨[ash53,elm32],some [⟨3,6,3,6,2,125000,[1292,3046]⟩]⟩,duo elm87 ash53,lone elm26,lone elm26,lone elm26,lone ash31,lone ash31,lone ash31,lone elm16,lone elm16,lone elm16]),
  (3,[⟨[],some [⟨3,6,6,7,4,87500,[905,1174,2767]⟩]⟩,⟨[],some [⟨3,6,5,7,6,58333,[661,782,1013,2390]⟩]⟩,⟨[],some [⟨3,6,3,7,12,20833,[254,267,285,305,332,366,415,489,635,1498]⟩]⟩,⟨[],some [⟨3,6,3,7,12,20833,[254,267,285,305,332,366,415,489,635,1498]⟩]⟩,⟨[],some [⟨3,6,3,7,12,20833,[254,267,285,305,332,366,415,489,635,1498]⟩]⟩,⟨[],some [⟨3,6,3,7,10,25000,[319,342,372,410,464,549,712,1678]⟩]⟩,⟨[],some [⟨3,6,3,7,12,20833,[254,267,285,305,332,366,415,489,635,1498]⟩]⟩,⟨[ash5],some [⟨3,6,3,7,10,25000,[319,342,372,410,464,549,712,1678]⟩]⟩,⟨[],some [⟨3,6,3,7,16,15625,[210,220,231,244,260,278,302,334,377,447,578,1365]⟩]⟩,⟨[],some [⟨3,6,3,5,6,41666,[905,1174,2767]⟩,⟨3,6,6,7,8,31250,[366,398,439,497,588,762,1796]⟩]⟩,⟨[],some [⟨3,6,3,5,6,41666,[661,782,1013,2390]⟩,⟨3,6,6,7,10,25000,[319,342,372,410,464,549,712,1678]⟩]⟩,⟨[elm81,elm54],some [⟨3,6,3,7,1,250000,[4846]⟩]⟩,⟨[elm81,elm54],some [⟨3,6,3,7,1,250000,[4846]⟩]⟩,⟨[elm42,elm54],some [⟨3,6,3,7,1,250000,[4846]⟩]⟩,⟨[elm42,elm54],some [⟨3,6,3,7,1,250000,[4846]⟩]⟩,⟨[elm42,elm32],some [⟨3,6,3,7,1,250000,[4846]⟩]⟩,⟨[ash13,elm32],some [⟨3,6,3,7,1,250000,[4846]⟩]⟩,⟨[elm19,elm32],some [⟨3,6,3,7,3,116666,[1417,3341]⟩]⟩,⟨[elm19,elm32],some [⟨3,6,3,7,4,87500,[1372,3237]⟩]⟩,⟨[elm19,elm32],some [⟨3,6,3,7,4,87500,[1331,3138]⟩]⟩,⟨[ash57,elm32],some [⟨3,6,3,7,3,83333,[810,1051,2477]⟩]⟩,⟨[ash57,elm32],some [⟨3,6,3,7,3,83333,[787,1021,2406]⟩]⟩,⟨[elm5,elm32],some [⟨3,6,3,7,3,83333,[765,992,2340]⟩]⟩,⟨[elm5,elm32],some [⟨3,6,3,7,3,83333,[745,965,2276]⟩]⟩,lone elm13,lone elm13,lone elm17,lone elm17]),
  (3,[⟨[],some [⟨3,6,8,8,6,41666,[484,548,648,840,1980]⟩]⟩,⟨[elm39,elm25],some [⟨3,6,6,8,1,250000,[4500]⟩]⟩,⟨[],some [⟨3,4,5,8,5,50000,[841,1089,2570]⟩,⟨5,6,5,8,7,35714,[400,441,499,590,766,1804]⟩]⟩,⟨[],some [⟨3,6,3,5,4,62500,[841,1089,2570]⟩,⟨3,4,6,8,4,62500,[1340,3160]⟩,⟨5,6,6,8,6,41666,[614,726,941,2219]⟩]⟩,⟨[ash52,elm25],some [⟨3,6,3,8,1,350000,[4500]⟩]⟩,⟨[ash52,elm25],some [⟨3,6,3,8,1,350000,[4500]⟩]⟩,⟨[ash52,elm25],some [⟨3,6,3,8,1,250000,[4500]⟩]⟩,⟨[ash52,elm25],some [⟨3,6,3,8,1,250000,[4500]⟩]⟩,⟨[ash52,elm25],some [⟨3,6,3,8,1,250000,[4500]⟩]⟩,⟨[ash52,elm25],some [⟨3,6,3,8,1,300000,[4500]⟩]⟩,⟨[ash27,elm54,elm25],some [⟨3,6,3,8,2,125000,[4500]⟩]⟩,⟨[elm38,elm25],some [⟨3,6,3,8,2,125000,[4500]⟩]⟩,⟨[elm6,elm25],some [⟨3,6,3,8,2,125000,[4500]⟩]⟩,⟨[elm6,elm25],some [⟨3,6,3,8,2,125000,[4500]⟩]⟩,⟨[elm6,elm30],some [⟨3,6,3,8,2,125000,[4500]⟩]⟩,⟨[elm6,elm49],some [⟨3,6,3,8,2,125000,[4500]⟩]⟩,⟨[ash38,elm49],some [⟨3,6,3,8,2,125000,[4500]⟩]⟩,⟨[elm15,elm49],some [⟨3,6,3,8,2,125000,[4500]⟩]⟩,⟨[elm15,elm49],some [⟨3,6,3,8,2,125000,[4500]⟩]⟩,⟨[elm31,elm49],some [⟨3,6,3,8,3,83333,[835,1082,2552]⟩]⟩,⟨[elm31,elm49],some [⟨3,6,3,8,3,83333,[810,1051,2477]⟩]⟩,⟨[elm8,elm49],some [⟨3,6,3,8,3,83333,[787,1021,2406]⟩]⟩,⟨[elm8,elm49,sur8],none⟩,⟨[elm36,elm49,sur29],none⟩]),
  (3,[⟨[elm18,elm25],some [⟨3,6,9,9,1,250000,[4200]⟩]⟩,⟨[elm18,elm25],some [⟨3,6,8,9,1,250000,[4200]⟩]⟩,⟨[ash11,elm25],some [⟨3,6,6,9,1,250000,[4200]⟩]⟩,⟨[ash11,elm25],some [⟨3,6,5,9,2,125000,[4200]⟩]⟩,⟨[ash11,elm25],some [⟨3,6,3,9,3,116666,[4200]⟩]⟩,⟨[ash11,elm25],some [⟨3,6,3,9,3,116666,[4200]⟩]⟩,⟨[elm41,elm25],some [⟨3,6,3,9,3,116666,[4200]⟩]⟩,⟨[elm41,elm25],some [⟨3,6,3,9,3,116666,[4200]⟩]⟩,⟨[elm41,elm25],some [⟨3,6,3,9,3,116666,[4200]⟩]⟩,⟨[elm41,elm25],some [⟨3,6,3,9,3,116666,[4200]⟩]⟩,⟨[elm41,elm25],some [⟨3,6,3,9,3,116666,[4200]⟩]⟩,⟨[elm41,elm25],some [⟨3,6,3,9,3,83333,[1251,2949]⟩]⟩,⟨[elm6,elm25],some [⟨3,6,3,9,3,83333,[1251,2949]⟩]⟩,⟨[elm6,elm25],some [⟨3,6,3,9,3,116666,[1251,2949]⟩]⟩,⟨[elm4,elm30],some [⟨3,6,3,9,3,100000,[1251,2949]⟩]⟩,⟨[elm4,elm49],some [⟨3,6,3,9,4,87500,[1251,2949]⟩]⟩,⟨[elm4,elm49],some [⟨3,6,3,9,3,116666,[785,1017,2398]⟩]⟩,⟨[elm4,elm49,sur27],none⟩]),
  (4,[⟨[elm0,elm25],some [⟨3,6,9,10,1,250000,[3937]⟩]⟩,⟨[elm0,elm18,elm25],some [⟨3,6,8,10,2,125000,[3937]⟩]⟩,⟨[elm0,elm18,elm25],some [⟨3,6,6,10,3,116666,[3937]⟩]⟩,⟨[elm0,elm18,elm25],some [⟨3,6,5,10,3,116666,[1172,2765]⟩]⟩,⟨[elm0,elm18,elm25],some [⟨3,6,3,10,6,41666,[537,635,824,1941]⟩]⟩,⟨[elm41,elm25],some [⟨3,6,3,10,6,41666,[537,635,824,1941]⟩]⟩,⟨[elm41],some [⟨3,6,3,10,7,35714,[350,385,437,517,669,1579]⟩]⟩,⟨[elm41],some [⟨3,6,3,10,7,35714,[350,385,437,517,669,1579]⟩]⟩,⟨[elm41],some [⟨3,6,3,10,7,35714,[350,385,437,517,669,1579]⟩]⟩,⟨[elm0,elm54],some [⟨3,6,3,10,7,35714,[350,385,437,517,669,1579]⟩]⟩]),
  (4,[⟨[elm0,elm18],some [⟨3,6,11,11,2,125000,[3705]⟩]⟩,⟨[elm0,elm18],some [⟨3,6,9,11,3,100000,[1103,2602]⟩]⟩,⟨[elm0,elm18],some [⟨3,6,8,11,5,50000,[692,897,2116]⟩]⟩,⟨[elm0,elm18],some [⟨3,6,6,11,7,35714,[329,363,411,486,630,1486]⟩]⟩])]
theorem s0provide52at151000 : sector serve52at151000 q52 876 215000000000000000 136 57 0 388 := portion (by decide +kernel)
theorem s1provide52at151000 : sector serve52at151000 q52 876 215000000000000000 136 57 388 402 := portion (by decide +kernel)
theorem s2provide52at151000 : sector serve52at151000 q52 876 215000000000000000 136 57 402 456 := portion (by decide +kernel)
theorem s3provide52at151000 : sector serve52at151000 q52 876 215000000000000000 136 57 456 589 := portion (by decide +kernel)
theorem s4provide52at151000 : sector serve52at151000 q52 876 215000000000000000 136 57 589 1024 := portion (by decide +kernel)
theorem provide52at151000 : Segment 11 6 151000000000000000 215000000000000000 :=
  Segment.high (x:=151000000000000000) (d:=876) (I:=serve52at151000) (Or.inr arc52) (by decide)
    q52Pass (allParts (sector.join (sector.join (sector.join (sector.join s0provide52at151000 s1provide52at151000) s2provide52at151000) s3provide52at151000) s4provide52at151000) (by decide +kernel))

def serve180at46000 : Offers 17 7 46000000000000000 := book [
  (8,[⟨[],some [⟨3,7,3,3,7,50000,[524,578,655,774,1003,2366]⟩]⟩,⟨[],some [⟨3,7,3,3,6,75000,[774,915,1187,2797]⟩]⟩,⟨[],some [⟨3,7,3,3,4,87500,[745,881,1143,2693]⟩]⟩,⟨[],some [⟨3,7,3,3,6,75000,[984,1275,3008]⟩]⟩,⟨[],some [⟨3,7,3,3,4,87500,[950,1232,2904]⟩]⟩,⟨[],some [⟨3,7,3,3,3,116666,[918,1191,2807]⟩]⟩,⟨[ash48],some [⟨3,7,3,3,3,83333,[889,1152,2717]⟩]⟩,lone ash48,lone ash26,lone ash26,lone ash4,lone ash42,lone ash42,lone ash42,lone ash42,lone ash42,lone ash7,lone ash7,lone ash7,lone ash7,lone ash7,lone ash7,lone ash7,lone sur26]),
  (4,[⟨[],some [⟨3,7,3,4,5,70000,[782,923,1198,2824]⟩]⟩,⟨[],some [⟨3,7,3,4,5,70000,[1070,1387,3270]⟩]⟩,⟨[],some [⟨3,7,3,4,4,87500,[1070,1387,3270]⟩]⟩,⟨[],some [⟨3,7,3,4,4,87500,[1705,4022]⟩]⟩,⟨[],some [⟨3,7,3,4,3,116666,[1705,4022]⟩]⟩,⟨[],some [⟨3,7,3,4,5,70000,[1060,1373,3240]⟩]⟩,⟨[ash8],some [⟨3,7,3,4,3,116666,[1020,1323,3119]⟩]⟩,lone elm85,lone ash46,lone ash46,lone ash20,lone ash20,lone ash26,lone ash26,lone ash4,lone ash4,lone ash4,lone ash4,lone ash4,lone ash4,lone ash7,lone ash7,lone ash7,lone ash7,lone ash7]),
  (2,[⟨[],some [⟨3,7,5,5,3,83333,[1563,3687]⟩]⟩,⟨[],some [⟨3,7,3,5,4,87500,[1563,3687]⟩]⟩,⟨[],some [⟨3,7,3,5,3,116666,[1563,3687]⟩]⟩,⟨[],some [⟨3,7,3,5,3,116666,[1563,3687]⟩]⟩,duo elm67 ash37,⟨[elm67,ash37],some [⟨3,7,3,5,1,350000,[5250]⟩]⟩,⟨[ash15],some [⟨3,7,3,5,1,250000,[5250]⟩]⟩,⟨[ash49],some [⟨3,7,3,5,1,250000,[5250]⟩]⟩,⟨[ash49],some [⟨3,7,3,5,1,250000,[5250]⟩]⟩,⟨[ash49],some [⟨3,7,3,5,1,250000,[5250]⟩]⟩,⟨[ash49],some [⟨3,7,3,5,2,175000,[1514,3572]⟩]⟩,⟨[ash25],some [⟨3,7,3,5,2,175000,[1464,3452]⟩]⟩,⟨[ash25],some [⟨3,7,3,5,2,125000,[1417,3341]⟩]⟩,⟨[ash25],some [⟨3,7,3,5,2,125000,[1372,3237]⟩]⟩,⟨[ash25],some [⟨3,7,3,5,2,125000,[1331,3138]⟩]⟩,⟨[ash25],some [⟨3,7,3,5,1,350000,[1292,3046]⟩]⟩,⟨[ash10],some [⟨3,7,3,5,1,350000,[1255,2959]⟩]⟩,⟨[ash10],some [⟨3,7,3,5,1,350000,[1220,2877]⟩]⟩,⟨[ash10],some [⟨3,7,3,5,1,250000,[1187,2799]⟩]⟩,lone ash10,lone ash10,lone ash10,lone ash10,lone ash10]),
  (2,[⟨[elm28],some [⟨3,7,6,6,1,250000,[4846]⟩]⟩,⟨[elm57],some [⟨3,7,5,6,1,250000,[4846]⟩]⟩,⟨[ash5],some [⟨3,7,3,6,1,350000,[4846]⟩]⟩,⟨[ash5],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash5],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash5],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash33],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash33],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash33],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash33],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash33],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash25,ash33],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash25,ash33],some [⟨3,7,3,6,2,125000,[1417,3341]⟩]⟩,⟨[ash25,ash33],some [⟨3,7,3,6,2,125000,[1372,3237]⟩]⟩,⟨[ash25,ash33],some [⟨3,7,3,6,2,125000,[1331,3138]⟩]⟩,⟨[ash25,ash33],some [⟨3,7,3,6,2,125000,[1292,3046]⟩]⟩,⟨[ash10,ash33],some [⟨3,7,3,6,2,125000,[1255,2959]⟩]⟩,⟨[ash10,ash33],some [⟨3,7,3,6,1,350000,[1220,2877]⟩]⟩,⟨[ash10,ash33],some [⟨3,7,3,6,1,350000,[1187,2799]⟩]⟩,duo ash10 sur40]),
  (3,[⟨[elm39],some [⟨3,7,6,7,1,250000,[4500]⟩]⟩,⟨[elm39],some [⟨3,7,5,7,1,250000,[4500]⟩]⟩,⟨[elm39],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,⟨[elm39],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,⟨[elm39],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,⟨[ash33],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,⟨[ash33],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,⟨[elm38,ash33],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,⟨[elm38,ash33],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,⟨[elm38,ash33],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,⟨[elm38,ash33],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,⟨[elm38,ash33],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,⟨[elm38,ash33],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,⟨[elm38,ash33],some [⟨3,7,3,7,2,125000,[1331,3138]⟩]⟩,duo elm38 sur46]),
  (3,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[⟨[elm9],some [⟨3,7,9,9,1,250000,[3937]⟩]⟩,⟨[elm9],some [⟨3,7,8,9,1,250000,[3937]⟩]⟩,⟨[elm9],some [⟨3,7,6,9,1,250000,[3937]⟩]⟩])]
theorem provide180at46000 : Segment 17 7 46000000000000000 126000000000000000 :=
  Segment.high (x:=46000000000000000) (d:=1615) (I:=serve180at46000) (Or.inl Spectrum.ready17_7_46000_206_86) (by decide)
    q180Pass (by decide +kernel)

def serve148at46000 : Offers 13 7 46000000000000000 := book [
  (10,[⟨[],some [⟨3,7,3,3,4,87500,[1876,4424]⟩]⟩,⟨[],some [⟨3,7,3,3,6,75000,[1148,1488,3509]⟩]⟩,⟨[],some [⟨3,7,3,3,4,87500,[1102,1429,3369]⟩]⟩,⟨[],some [⟨3,7,3,3,3,116666,[1060,1373,3240]⟩]⟩,⟨[],some [⟨3,7,3,3,3,116666,[1020,1323,3119]⟩]⟩]),
  (5,[⟨[],some [⟨3,7,3,4,5,90000,[1070,1387,3270]⟩]⟩,⟨[],some [⟨3,7,3,4,4,87500,[1070,1387,3270]⟩]⟩,⟨[],some [⟨3,7,3,4,4,87500,[1705,4022]⟩]⟩,⟨[],some [⟨3,7,3,4,3,116666,[1705,4022]⟩]⟩,⟨[],some [⟨3,7,3,4,3,116666,[1705,4022]⟩]⟩,⟨[],some [⟨3,7,3,4,3,116666,[5727]⟩]⟩,⟨[],some [⟨3,7,3,4,3,116666,[5727]⟩]⟩,⟨[],some [⟨3,7,3,4,3,83333,[5727]⟩]⟩,⟨[],some [⟨3,7,3,4,3,83333,[1060,1373,3240]⟩]⟩,lone ash8,lone elm85,lone ash46,lone ash46]),
  (2,[⟨[],some [⟨3,7,5,5,3,116666,[5250]⟩]⟩,⟨[],some [⟨3,7,3,5,4,87500,[1563,3687]⟩]⟩,⟨[],some [⟨3,7,3,5,3,116666,[1563,3687]⟩]⟩,⟨[],some [⟨3,7,3,5,3,116666,[1563,3687]⟩]⟩,⟨[],some [⟨3,7,3,5,3,83333,[1563,3687]⟩]⟩,⟨[],some [⟨3,7,3,5,3,116666,[5250]⟩]⟩,⟨[],some [⟨3,7,3,5,3,116666,[5250]⟩]⟩,lone ash37,⟨[ash37],some [⟨3,7,3,5,1,250000,[5250]⟩]⟩,duo elm67 elm73,duo elm88 elm73,⟨[ash49,elm73],some [⟨3,7,3,5,1,250000,[5250]⟩]⟩,⟨[ash49,elm73],some [⟨3,7,3,5,1,250000,[5250]⟩]⟩,⟨[ash49,elm73],some [⟨3,7,3,5,1,250000,[5250]⟩]⟩,lone ash49,lone ash49,lone ash49,⟨[ash49,elm73],some [⟨3,7,3,5,1,250000,[1372,3237]⟩]⟩,⟨[ash49,elm73],some [⟨3,7,3,5,1,250000,[1331,3138]⟩]⟩]),
  (2,[⟨[elm76],some [⟨3,7,6,6,1,250000,[4846]⟩]⟩,⟨[ash44],some [⟨3,7,5,6,1,250000,[4846]⟩]⟩,⟨[ash44],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash44,elm69],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash44,elm69],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash44,elm69],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash5],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash5],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash33],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash33],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash33],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash33],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash33],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash33],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash33],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash25,ash33],some [⟨3,7,3,6,1,250000,[4846]⟩]⟩,⟨[ash25,ash33],some [⟨3,7,3,6,1,250000,[1417,3341]⟩]⟩,lone ash25,lone ash25,lone ash25,lone ash10,lone ash10]),
  (3,[lone elm39,⟨[elm39],some [⟨3,7,5,7,1,250000,[4500]⟩]⟩,⟨[elm39],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,⟨[elm39],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,⟨[elm39],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,⟨[elm39],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,⟨[elm39],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,⟨[ash33],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,⟨[ash33],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,⟨[ash33],some [⟨3,7,3,7,1,250000,[4500]⟩]⟩,lone ash33,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (3,[lone elm39,lone elm39,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash33,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[⟨[elm39],some [⟨3,7,9,9,1,250000,[3937]⟩]⟩,⟨[elm39],some [⟨3,7,8,9,1,250000,[3937]⟩]⟩,⟨[elm9],some [⟨3,7,6,9,1,250000,[3937]⟩]⟩,⟨[elm9],some [⟨3,7,5,9,1,250000,[3937]⟩]⟩,⟨[elm9],some [⟨3,7,3,9,1,350000,[3937]⟩]⟩,⟨[elm9],some [⟨3,7,3,9,1,350000,[3937]⟩]⟩])]
theorem provide148at46000 : Segment 13 7 46000000000000000 78000000000000000 :=
  Segment.high (x:=46000000000000000) (d:=2148) (I:=serve148at46000) (Or.inl Spectrum.ready13_7_46000_208_87) (by decide)
    q148Pass (by decide +kernel)

def serve47at46000 : Offers 19 5 46000000000000000 := book [
  (11,[⟨[],some [⟨3,5,3,3,2,175000,[1464,3452]⟩]⟩,⟨[],some [⟨3,5,3,3,1,350000,[1417,3341]⟩]⟩,⟨[],some [⟨3,5,3,3,1,350000,[1372,3237]⟩]⟩,⟨[],some [⟨3,5,3,3,1,250000,[1331,3138]⟩]⟩]),
  (6,[⟨[],some [⟨3,5,3,4,3,83333,[1102,1429,3369]⟩]⟩,⟨[],some [⟨3,5,3,4,4,112500,[1689,3984]⟩]⟩,⟨[],some [⟨3,5,3,4,3,150000,[1626,3836]⟩]⟩,⟨[],some [⟨3,5,3,4,2,225000,[1568,3699]⟩]⟩,⟨[],some [⟨3,5,3,4,2,175000,[1514,3572]⟩]⟩,⟨[],some [⟨3,5,3,4,2,175000,[1464,3452]⟩]⟩,⟨[],some [⟨3,5,3,4,2,175000,[1417,3341]⟩]⟩,⟨[],some [⟨3,5,3,4,2,125000,[1372,3237]⟩]⟩,⟨[],some [⟨3,5,3,4,1,350000,[1331,3138]⟩]⟩,⟨[],some [⟨3,5,3,4,1,350000,[1292,3046]⟩]⟩,lone ash60,lone ash42]),
  (2,[⟨[],some [⟨3,5,5,5,1,250000,[6300]⟩]⟩,⟨[],some [⟨3,5,3,5,1,350000,[6300]⟩]⟩,⟨[],some [⟨3,5,3,5,1,250000,[6300]⟩]⟩,⟨[],some [⟨3,5,3,5,2,225000,[1830,4315]⟩]⟩,⟨[],some [⟨3,5,3,5,2,225000,[1757,4143]⟩]⟩,⟨[],some [⟨3,5,3,5,2,175000,[1689,3984]⟩]⟩,⟨[],some [⟨3,5,3,5,2,175000,[1626,3836]⟩]⟩,⟨[],some [⟨3,5,3,5,2,175000,[1568,3699]⟩]⟩,⟨[],some [⟨3,5,3,5,2,175000,[1514,3572]⟩]⟩,⟨[],some [⟨3,5,3,5,2,175000,[1464,3452]⟩]⟩,⟨[ash48],some [⟨3,5,3,5,1,250000,[1417,3341]⟩]⟩,⟨[ash48],some [⟨3,5,3,5,1,250000,[1372,3237]⟩]⟩,⟨[ash26],some [⟨3,5,3,5,1,250000,[1331,3138]⟩]⟩,⟨[ash26],some [⟨3,5,3,5,1,250000,[1292,3046]⟩]⟩,⟨[ash35],some [⟨3,5,3,5,1,250000,[1255,2959]⟩]⟩,⟨[ash35],some [⟨3,5,3,5,1,250000,[1220,2877]⟩]⟩,⟨[ash35],some [⟨3,5,3,5,1,250000,[1187,2799]⟩]⟩,⟨[ash35],some [⟨3,5,3,5,1,250000,[1156,2725]⟩]⟩,lone ash23]),
  (2,[⟨[],some [⟨3,5,6,6,1,250000,[5727]⟩]⟩,⟨[],some [⟨3,5,5,6,1,250000,[5727]⟩]⟩,⟨[],some [⟨3,5,3,6,1,250000,[5727]⟩]⟩,⟨[],some [⟨3,5,3,6,1,250000,[5727]⟩]⟩,⟨[],some [⟨3,5,3,6,1,250000,[5727]⟩]⟩,⟨[],some [⟨3,5,3,6,2,175000,[1689,3984]⟩]⟩,lone ash8,lone elm85,lone ash46,lone ash46,lone ash20,lone ash20,lone ash50,lone ash50,lone elm77,lone elm77,lone elm66,lone elm66,lone ash23,lone ash23,lone ash23,lone ash41]),
  (3,[lone ash37,lone ash37,lone ash15,lone ash15,lone ash49,lone ash49,lone elm47,lone elm32,lone elm32,lone elm32,lone elm32,lone elm32,lone elm32,lone elm32,lone elm32,lone elm32,lone elm32,lone elm32,lone elm32,lone elm32]),
  (3,[lone ash56,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm49,lone elm49,lone elm49,lone elm49,lone elm49,lone elm49,lone elm49,lone elm49,lone elm49]),
  (3,[⟨[elm30],some [⟨3,5,9,9,1,250000,[4500]⟩]⟩,⟨[elm30],some [⟨3,5,8,9,1,250000,[4500]⟩]⟩,⟨[elm30],some [⟨3,5,6,9,1,250000,[4500]⟩]⟩,⟨[elm30],some [⟨3,5,5,9,1,250000,[4500]⟩]⟩,⟨[elm30],some [⟨3,5,3,9,1,250000,[4500]⟩]⟩,⟨[elm30],some [⟨3,5,3,9,1,250000,[4500]⟩]⟩,⟨[elm30],some [⟨3,5,3,9,1,250000,[4500]⟩]⟩,⟨[elm49],some [⟨3,5,3,9,1,250000,[4500]⟩]⟩,⟨[elm49],some [⟨3,5,3,9,1,250000,[4500]⟩]⟩,⟨[elm49],some [⟨3,5,3,9,1,250000,[4500]⟩]⟩,⟨[elm49],some [⟨3,5,3,9,1,250000,[4500]⟩]⟩,⟨[elm49],some [⟨3,5,3,9,2,175000,[1331,3138]⟩]⟩]),
  (4,[⟨[elm30],some [⟨3,5,9,10,1,250000,[4200]⟩]⟩,⟨[elm30],some [⟨3,5,8,10,1,250000,[4200]⟩]⟩,⟨[elm30],some [⟨3,5,6,10,1,250000,[4200]⟩]⟩,⟨[elm30],some [⟨3,5,5,10,1,250000,[4200]⟩]⟩,⟨[elm30],some [⟨3,5,3,10,2,125000,[4200]⟩]⟩])]
theorem provide47at46000 : Segment 19 5 46000000000000000 145000000000000000 :=
  Segment.high (x:=46000000000000000) (d:=2607) (I:=serve47at46000) (Or.inr arc47) (by decide)
    q47Pass (by decide +kernel)

def serve166at112000 : Offers 4 10 112000000000000000 := book [
  (7,[⟨[],some [⟨9,10,3,3,2,125000,[4846]⟩]⟩,⟨[],some [⟨9,10,3,3,2,125000,[4846]⟩]⟩,⟨[],some [⟨9,10,3,3,2,125000,[4846]⟩]⟩,⟨[],some [⟨9,10,3,3,1,250000,[4846]⟩]⟩,⟨[],some [⟨9,10,3,3,1,250000,[4846]⟩]⟩,lone ash44,lone ash44,lone ash17,lone ash17,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur40,lone sur23]),
  (4,[⟨[],some [⟨9,10,3,4,1,350000,[4500]⟩]⟩,⟨[],some [⟨9,10,3,4,1,300000,[4500]⟩]⟩,lone ash9,lone ash9,lone ash9,lone ash9,lone ash36,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[⟨[],some [⟨9,10,5,5,1,250000,[4200]⟩]⟩,lone ash3,lone ash3,lone ash3,lone ash3,lone elm74,lone elm74,lone elm74,lone elm74,lone ash21,lone elm18,lone elm18,lone elm18,lone elm18,lone elm18,lone elm18,lone elm18,lone elm54,lone elm54,lone elm54,lone elm18,lone elm18,lone elm18]),
  (2,[lone elm12,lone ash3,lone ash3,lone ash3,lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone elm18,lone elm18,lone elm18,lone elm18,lone elm18,lone elm18,lone elm18]),
  (3,[lone elm43,lone elm43,lone elm43,lone elm43,lone elm35,lone elm35,lone elm35,lone elm35])]
theorem provide166at112000 : Segment 4 10 112000000000000000 175000000000000000 :=
  Segment.high (x:=83500000000000000) (d:=1342) (I:=serve166at112000) (Or.inl Spectrum.ready4_10_83500_160_67) (by decide)
    q166Pass (by decide +kernel)
end Pine71.Credits
end PartP16CreditWind8

section PartP16CreditWhole
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers
theorem collect5at2 : Segment 2 5 (openingPrice 2 5) (purse 2 5) := (Segment.low start5at2)

theorem collect5at3 : Segment 3 5 (openingPrice 3 5) (purse 3 5) := (Segment.low start5at3)

theorem collect5at4 : Segment 4 5 (openingPrice 4 5) (purse 4 5) := (Segment.low start5at4)

theorem collect5at5 : Segment 5 5 (openingPrice 5 5) (purse 5 5) := (Segment.low start5at5)

theorem collect5at6 : Segment 6 5 (openingPrice 6 5) (purse 6 5) := (Segment.join (Segment.low start5at6) provide21at46000 (by decide))

theorem collect5at7 : Segment 7 5 (openingPrice 7 5) (purse 7 5) := (Segment.join (Segment.low start5at7) provide23at46000 (by decide))

theorem collect5at8 : Segment 8 5 (openingPrice 8 5) (purse 8 5) := (Segment.join (Segment.low start5at8) provide25at46000 (by decide))

theorem collect5at9 : Segment 9 5 (openingPrice 9 5) (purse 9 5) := (Segment.join (Segment.low start5at9) provide27at46000 (by decide))

theorem collect5at10 : Segment 10 5 (openingPrice 10 5) (purse 10 5) := (Segment.join (Segment.low start5at10) provide29at46000 (by decide))

theorem collect5at11 : Segment 11 5 (openingPrice 11 5) (purse 11 5) := (Segment.join (Segment.low start5at11) provide31at46000 (by decide))

theorem collect5at12 : Segment 12 5 (openingPrice 12 5) (purse 12 5) := (Segment.join (Segment.low start5at12) provide33at46000 (by decide))

theorem collect5at13 : Segment 13 5 (openingPrice 13 5) (purse 13 5) := (Segment.join (Segment.low start5at13) provide35at46000 (by decide))

theorem collect5at14 : Segment 14 5 (openingPrice 14 5) (purse 14 5) := (Segment.join (Segment.low start5at14) provide37at46000 (by decide))

theorem collect5at15 : Segment 15 5 (openingPrice 15 5) (purse 15 5) := (Segment.join (Segment.join (Segment.low start5at15) provide39at46000 (by decide)) provide12at132000 (by decide))

theorem collect5at16 : Segment 16 5 (openingPrice 16 5) (purse 16 5) := (Segment.join (Segment.low start5at16) provide41at46000 (by decide))

theorem collect5at17 : Segment 17 5 (openingPrice 17 5) (purse 17 5) := (Segment.join (Segment.low start5at17) provide43at46000 (by decide))

theorem collect5at18 : Segment 18 5 (openingPrice 18 5) (purse 18 5) := (Segment.join (Segment.low start5at18) provide45at46000 (by decide))

theorem collect5at19 : Segment 19 5 (openingPrice 19 5) (purse 19 5) := (Segment.join (Segment.low start5at19) provide47at46000 (by decide))

theorem collect5at20 : Segment 20 5 (openingPrice 20 5) (purse 20 5) := (Segment.join (Segment.low start5at20) provide49at46000 (by decide))

theorem collect6at2 : Segment 2 6 (openingPrice 2 6) (purse 2 6) := (Segment.join (Segment.low start6at2) provide54at46000 (by decide))

theorem collect6at3 : Segment 3 6 (openingPrice 3 6) (purse 3 6) := (Segment.join (Segment.low start6at3) provide56at46000 (by decide))

theorem collect6at4 : Segment 4 6 (openingPrice 4 6) (purse 4 6) := (Segment.join (Segment.low start6at4) provide58at46000 (by decide))

theorem collect6at5 : Segment 5 6 (openingPrice 5 6) (purse 5 6) := (Segment.join (Segment.low start6at5) provide60at46000 (by decide))

theorem collect6at6 : Segment 6 6 (openingPrice 6 6) (purse 6 6) := (Segment.join (Segment.join (Segment.low start6at6) provide62at46000 (by decide)) provide63at87500 (by decide))

theorem collect6at7 : Segment 7 6 (openingPrice 7 6) (purse 7 6) := (Segment.join (Segment.join (Segment.low start6at7) provide3at46000 (by decide)) provide4at151000 (by decide))

theorem collect6at8 : Segment 8 6 (openingPrice 8 6) (purse 8 6) := (Segment.join (Segment.join (Segment.join (Segment.low start6at8) provide6at46000 (by decide)) provide7at126000 (by decide)) provide8at171800 (by decide))

theorem collect6at9 : Segment 9 6 (openingPrice 9 6) (purse 9 6) := (Segment.join (Segment.join (Segment.low start6at9) provide65at46000 (by decide)) provide66at151000 (by decide))

theorem collect6at10 : Segment 10 6 (openingPrice 10 6) (purse 10 6) := (Segment.join (Segment.join (Segment.low start6at10) provide68at46000 (by decide)) provide69at151000 (by decide))

theorem collect6at11 : Segment 11 6 (openingPrice 11 6) (purse 11 6) := (Segment.join (Segment.join (Segment.low start6at11) provide51at46000 (by decide)) provide52at151000 (by decide))

theorem collect6at12 : Segment 12 6 (openingPrice 12 6) (purse 12 6) := (Segment.join (Segment.join (Segment.join (Segment.join (Segment.low start6at12) provide71at46000 (by decide)) provide72at126000 (by decide)) provide73at171800 (by decide)) provide74at210000 (by decide))

theorem collect6at13 : Segment 13 6 (openingPrice 13 6) (purse 13 6) := (Segment.join (Segment.join (Segment.join (Segment.join (Segment.low start6at13) provide76at46000 (by decide)) provide77at126000 (by decide)) provide78at171800 (by decide)) provide79at193000 (by decide))

theorem collect6at14 : Segment 14 6 (openingPrice 14 6) (purse 14 6) := (Segment.join (Segment.join (Segment.low start6at14) provide81at46000 (by decide)) provide82at151000 (by decide))

theorem collect6at15 : Segment 15 6 (openingPrice 15 6) (purse 15 6) := (Segment.join (Segment.join (Segment.low start6at15) provide84at46000 (by decide)) provide85at151000 (by decide))

theorem collect6at16 : Segment 16 6 (openingPrice 16 6) (purse 16 6) := (Segment.join (Segment.join (Segment.low start6at16) provide93at46000 (by decide)) provide94at151000 (by decide))

theorem collect6at17 : Segment 17 6 (openingPrice 17 6) (purse 17 6) := (Segment.join (Segment.join (Segment.join (Segment.low start6at17) provide96at46000 (by decide)) provide97at151000 (by decide)) provide0at214000 (by decide))

theorem collect6at18 : Segment 18 6 (openingPrice 18 6) (purse 18 6) := (Segment.join (Segment.low start6at18) provide99at46000 (by decide))

theorem collect6at19 : Segment 19 6 (openingPrice 19 6) (purse 19 6) := (Segment.join (Segment.low start6at19) provide101at46000 (by decide))

theorem collect6at20 : Segment 20 6 (openingPrice 20 6) (purse 20 6) := (Segment.join (Segment.low start6at20) provide106at46000 (by decide))

theorem collect6at21 : Segment 21 6 (openingPrice 21 6) (purse 21 6) := (Segment.join (Segment.low start6at21) provide108at46000 (by decide))

theorem collect6at22 : Segment 22 6 (openingPrice 22 6) (purse 22 6) := (Segment.join (Segment.low start6at22) provide110at46000 (by decide))

theorem collect7at3 : Segment 3 7 (openingPrice 3 7) (purse 3 7) := (Segment.join (Segment.low start7at3) provide123at46000 (by decide))

theorem collect7at4 : Segment 4 7 (openingPrice 4 7) (purse 4 7) := (Segment.join (Segment.low start7at4) provide125at46000 (by decide))

theorem collect7at5 : Segment 5 7 (openingPrice 5 7) (purse 5 7) := (Segment.join (Segment.join (Segment.low start7at5) provide127at46000 (by decide)) provide128at106000 (by decide))

theorem collect7at6 : Segment 6 7 (openingPrice 6 7) (purse 6 7) := (Segment.join (Segment.low start7at6) provide130at46000 (by decide))

theorem collect7at7 : Segment 7 7 (openingPrice 7 7) (purse 7 7) := (Segment.join (Segment.low start7at7) provide132at46000 (by decide))

theorem collect7at8 : Segment 8 7 (openingPrice 8 7) (purse 8 7) := (Segment.join (Segment.low start7at8) provide134at46000 (by decide))

theorem collect7at9 : Segment 9 7 (openingPrice 9 7) (purse 9 7) := (Segment.join (Segment.join (Segment.low start7at9) provide136at46000 (by decide)) provide9at166000 (by decide))

theorem collect7at10 : Segment 10 7 (openingPrice 10 7) (purse 10 7) := (Segment.join (Segment.join (Segment.low start7at10) provide138at46000 (by decide)) provide139at151000 (by decide))

theorem collect7at11 : Segment 11 7 (openingPrice 11 7) (purse 11 7) := (Segment.join (Segment.join (Segment.low start7at11) provide116at46000 (by decide)) provide117at151000 (by decide))

theorem collect7at12 : Segment 12 7 (openingPrice 12 7) (purse 12 7) := (Segment.join (Segment.join (Segment.join (Segment.low start7at12) provide119at46000 (by decide)) provide120at126000 (by decide)) provide121at171800 (by decide))

theorem collect7at13 : Segment 13 7 (openingPrice 13 7) (purse 13 7) := (Segment.join (Segment.join (Segment.join (Segment.join (Segment.low start7at13) provide148at46000 (by decide)) provide149at78000 (by decide)) provide150at146000 (by decide)) provide151at183000 (by decide))

theorem collect7at14 : Segment 14 7 (openingPrice 14 7) (purse 14 7) := (Segment.join (Segment.join (Segment.join (Segment.low start7at14) provide153at46000 (by decide)) provide154at99000 (by decide)) provide155at160000 (by decide))

theorem collect7at15 : Segment 15 7 (openingPrice 15 7) (purse 15 7) := (Segment.join (Segment.join (Segment.join (Segment.join (Segment.low start7at15) provide157at46000 (by decide)) provide158at99000 (by decide)) provide159at160000 (by decide)) provide160at193000 (by decide))

theorem collect7at16 : Segment 16 7 (openingPrice 16 7) (purse 16 7) := (Segment.join (Segment.join (Segment.join (Segment.low start7at16) provide162at46000 (by decide)) provide163at126000 (by decide)) provide164at171800 (by decide))

theorem collect7at17 : Segment 17 7 (openingPrice 17 7) (purse 17 7) := (Segment.join (Segment.join (Segment.join (Segment.join (Segment.low start7at17) provide180at46000 (by decide)) provide181at126000 (by decide)) provide182at171800 (by decide)) provide1at192000 (by decide))

theorem collect7at18 : Segment 18 7 (openingPrice 18 7) (purse 18 7) := (Segment.join (Segment.join (Segment.join (Segment.join (Segment.low start7at18) provide184at46000 (by decide)) provide185at74500 (by decide)) provide10at151000 (by decide)) provide11at198000 (by decide))

theorem collect7at19 : Segment 19 7 (openingPrice 19 7) (purse 19 7) := (Segment.join (Segment.low start7at19) provide187at46000 (by decide))

theorem collect7at20 : Segment 20 7 (openingPrice 20 7) (purse 20 7) := (Segment.join (Segment.low start7at20) provide189at46000 (by decide))

theorem collect7at21 : Segment 21 7 (openingPrice 21 7) (purse 21 7) := (Segment.join (Segment.low start7at21) provide191at46000 (by decide))

theorem collect7at22 : Segment 22 7 (openingPrice 22 7) (purse 22 7) := (Segment.join (Segment.low start7at22) provide193at46000 (by decide))

theorem collect7at23 : Segment 23 7 (openingPrice 23 7) (purse 23 7) := (Segment.join (Segment.low start7at23) provide195at46000 (by decide))

theorem collect7at24 : Segment 24 7 (openingPrice 24 7) (purse 24 7) := (Segment.join (Segment.low start7at24) provide112at46000 (by decide))

theorem collect7at25 : Segment 25 7 (openingPrice 25 7) (purse 25 7) := (Segment.join (Segment.low start7at25) provide114at46000 (by decide))

theorem collect8at3 : Segment 3 8 (openingPrice 3 8) (purse 3 8) := (Segment.join (Segment.low start8at3) provide284at46000 (by decide))

theorem collect8at4 : Segment 4 8 (openingPrice 4 8) (purse 4 8) := (Segment.join (Segment.low start8at4) provide286at46000 (by decide))

theorem collect8at5 : Segment 5 8 (openingPrice 5 8) (purse 5 8) := (Segment.join (Segment.low start8at5) provide288at46000 (by decide))

theorem collect8at6 : Segment 6 8 (openingPrice 6 8) (purse 6 8) := (Segment.join (Segment.low start8at6) provide290at46000 (by decide))

theorem collect8at7 : Segment 7 8 (openingPrice 7 8) (purse 7 8) := (Segment.join (Segment.low start8at7) provide292at46000 (by decide))

theorem collect8at8 : Segment 8 8 (openingPrice 8 8) (purse 8 8) := (Segment.join (Segment.low start8at8) provide294at46000 (by decide))

theorem collect8at9 : Segment 9 8 (openingPrice 9 8) (purse 9 8) := (Segment.join (Segment.low start8at9) provide224at46000 (by decide))

theorem collect8at10 : Segment 10 8 (openingPrice 10 8) (purse 10 8) := (Segment.join (Segment.low start8at10) provide226at46000 (by decide))

theorem collect8at11 : Segment 11 8 (openingPrice 11 8) (purse 11 8) := (Segment.join (Segment.low start8at11) provide228at46000 (by decide))

theorem collect8at12 : Segment 12 8 (openingPrice 12 8) (purse 12 8) := (Segment.join (Segment.low start8at12) provide230at46000 (by decide))

theorem collect8at13 : Segment 13 8 (openingPrice 13 8) (purse 13 8) := (Segment.join (Segment.join (Segment.low start8at13) provide232at46000 (by decide)) provide13at120100 (by decide))

theorem collect8at14 : Segment 14 8 (openingPrice 14 8) (purse 14 8) := (Segment.join (Segment.join (Segment.low start8at14) provide234at46000 (by decide)) provide14at120100 (by decide))

theorem collect8at15 : Segment 15 8 (openingPrice 15 8) (purse 15 8) := (Segment.join (Segment.low start8at15) provide236at46000 (by decide))

theorem collect8at16 : Segment 16 8 (openingPrice 16 8) (purse 16 8) := (Segment.join (Segment.join (Segment.low start8at16) provide197at46000 (by decide)) provide15at160000 (by decide))

theorem collect8at17 : Segment 17 8 (openingPrice 17 8) (purse 17 8) := (Segment.join (Segment.join (Segment.join (Segment.low start8at17) provide199at46000 (by decide)) provide200at74500 (by decide)) provide381at160000 (by decide))

theorem collect8at18 : Segment 18 8 (openingPrice 18 8) (purse 18 8) := (Segment.join (Segment.join (Segment.low start8at18) provide202at46000 (by decide)) provide203at74500 (by decide))

theorem collect8at19 : Segment 19 8 (openingPrice 19 8) (purse 19 8) := (Segment.join (Segment.join (Segment.low start8at19) provide205at46000 (by decide)) provide206at74500 (by decide))

theorem collect8at20 : Segment 20 8 (openingPrice 20 8) (purse 20 8) := (Segment.join (Segment.join (Segment.low start8at20) provide208at46000 (by decide)) provide209at64500 (by decide))

theorem collect8at21 : Segment 21 8 (openingPrice 21 8) (purse 21 8) := (Segment.join (Segment.join (Segment.low start8at21) provide211at46000 (by decide)) provide212at74500 (by decide))

theorem collect8at22 : Segment 22 8 (openingPrice 22 8) (purse 22 8) := (Segment.join (Segment.join (Segment.low start8at22) provide214at46000 (by decide)) provide215at74500 (by decide))

theorem collect8at23 : Segment 23 8 (openingPrice 23 8) (purse 23 8) := (Segment.join (Segment.low start8at23) provide296at46000 (by decide))

theorem collect8at24 : Segment 24 8 (openingPrice 24 8) (purse 24 8) := (Segment.join (Segment.low start8at24) provide298at46000 (by decide))

theorem collect8at25 : Segment 25 8 (openingPrice 25 8) (purse 25 8) := (Segment.join (Segment.low start8at25) provide300at46000 (by decide))

theorem collect8at26 : Segment 26 8 (openingPrice 26 8) (purse 26 8) := (Segment.join (Segment.low start8at26) provide302at46000 (by decide))

theorem collect8at27 : Segment 27 8 (openingPrice 27 8) (purse 27 8) := (Segment.join (Segment.low start8at27) provide304at46000 (by decide))

theorem collect9at3 : Segment 3 9 (openingPrice 3 9) (purse 3 9) := (Segment.join (Segment.join (Segment.join (Segment.join provide237at13464 provide238at34000 (by decide)) provide238at46000 (by decide)) provide239at63500 (by decide)) provide239at112000 (by decide))

theorem collect9at4 : Segment 4 9 (openingPrice 4 9) (purse 4 9) := (Segment.join (Segment.join (Segment.join (Segment.join provide240at13755 provide241at34000 (by decide)) provide241at46000 (by decide)) provide242at63500 (by decide)) provide242at112000 (by decide))

theorem collect9at5 : Segment 5 9 (openingPrice 5 9) (purse 5 9) := (Segment.join (Segment.join (Segment.join (Segment.join provide243at14046 provide244at27500 (by decide)) provide244at46000 (by decide)) provide245at63500 (by decide)) provide245at112000 (by decide))

theorem collect9at6 : Segment 6 9 (openingPrice 6 9) (purse 6 9) := (Segment.join (Segment.join (Segment.join (Segment.join provide246at14337 provide247at34000 (by decide)) provide247at46000 (by decide)) provide248at63500 (by decide)) provide248at112000 (by decide))

theorem collect9at7 : Segment 7 9 (openingPrice 7 9) (purse 7 9) := (Segment.join (Segment.join (Segment.join (Segment.join provide249at14628 provide250at34000 (by decide)) provide250at46000 (by decide)) provide251at63500 (by decide)) provide251at112000 (by decide))

theorem collect9at8 : Segment 8 9 (openingPrice 8 9) (purse 8 9) := (Segment.join (Segment.join (Segment.join provide252at14919 provide252at46000 (by decide)) provide253at55000 (by decide)) provide253at112000 (by decide))

theorem collect9at9 : Segment 9 9 (openingPrice 9 9) (purse 9 9) := (Segment.join (Segment.join (Segment.join provide254at15210 provide254at46000 (by decide)) provide255at55000 (by decide)) provide255at112000 (by decide))

theorem collect9at10 : Segment 10 9 (openingPrice 10 9) (purse 10 9) := (Segment.join (Segment.join (Segment.join provide305at15501 provide305at46000 (by decide)) provide306at55000 (by decide)) provide306at112000 (by decide))

theorem collect9at11 : Segment 11 9 (openingPrice 11 9) (purse 11 9) := (Segment.join (Segment.join (Segment.join provide307at15792 provide307at46000 (by decide)) provide308at55000 (by decide)) provide308at112000 (by decide))

theorem collect9at12 : Segment 12 9 (openingPrice 12 9) (purse 12 9) := (Segment.join (Segment.join (Segment.join (Segment.join provide309at16083 provide310at34000 (by decide)) provide310at46000 (by decide)) provide311at63500 (by decide)) provide311at112000 (by decide))

theorem collect9at13 : Segment 13 9 (openingPrice 13 9) (purse 13 9) := (Segment.join (Segment.join (Segment.join (Segment.join provide312at16374 provide313at34000 (by decide)) provide313at46000 (by decide)) provide314at63500 (by decide)) provide314at112000 (by decide))

theorem collect9at14 : Segment 14 9 (openingPrice 14 9) (purse 14 9) := (Segment.join (Segment.join (Segment.join (Segment.join provide315at16665 provide316at34000 (by decide)) provide316at46000 (by decide)) provide317at63500 (by decide)) provide317at112000 (by decide))

theorem collect9at15 : Segment 15 9 (openingPrice 15 9) (purse 15 9) := (Segment.join (Segment.join (Segment.join (Segment.join provide318at16956 provide319at34000 (by decide)) provide319at46000 (by decide)) provide320at63500 (by decide)) provide320at112000 (by decide))

theorem collect9at16 : Segment 16 9 (openingPrice 16 9) (purse 16 9) := (Segment.join (Segment.join (Segment.join provide321at17247 provide321at46000 (by decide)) provide322at55000 (by decide)) provide322at112000 (by decide))

theorem collect9at17 : Segment 17 9 (openingPrice 17 9) (purse 17 9) := (Segment.join (Segment.join (Segment.join provide323at17538 provide323at46000 (by decide)) provide324at64000 (by decide)) provide324at112000 (by decide))

theorem collect9at18 : Segment 18 9 (openingPrice 18 9) (purse 18 9) := (Segment.join (Segment.join (Segment.join provide325at17829 provide325at46000 (by decide)) provide326at55000 (by decide)) provide326at112000 (by decide))

theorem collect9at19 : Segment 19 9 (openingPrice 19 9) (purse 19 9) := (Segment.join (Segment.join (Segment.join provide327at18120 provide327at46000 (by decide)) provide328at55000 (by decide)) provide328at112000 (by decide))

theorem collect9at20 : Segment 20 9 (openingPrice 20 9) (purse 20 9) := (Segment.join (Segment.join (Segment.join provide329at18411 provide329at46000 (by decide)) provide330at55000 (by decide)) provide330at112000 (by decide))

theorem collect9at21 : Segment 21 9 (openingPrice 21 9) (purse 21 9) := (Segment.join (Segment.join (Segment.join provide331at18702 provide331at46000 (by decide)) provide332at55000 (by decide)) provide332at112000 (by decide))

theorem collect9at22 : Segment 22 9 (openingPrice 22 9) (purse 22 9) := (Segment.join (Segment.join (Segment.join provide333at18765 provide333at46000 (by decide)) provide334at55000 (by decide)) provide334at112000 (by decide))

theorem collect9at23 : Segment 23 9 (openingPrice 23 9) (purse 23 9) := (Segment.join (Segment.join (Segment.join provide335at18765 provide335at46000 (by decide)) provide336at55000 (by decide)) provide336at112000 (by decide))

theorem collect9at24 : Segment 24 9 (openingPrice 24 9) (purse 24 9) := (Segment.join (Segment.join provide86at18765 provide86at46000 (by decide)) provide86at112000 (by decide))

theorem collect9at25 : Segment 25 9 (openingPrice 25 9) (purse 25 9) := (Segment.join (Segment.join provide87at18765 provide87at46000 (by decide)) provide87at112000 (by decide))

theorem collect9at26 : Segment 26 9 (openingPrice 26 9) (purse 26 9) := (Segment.join (Segment.join provide88at18765 provide88at46000 (by decide)) provide88at112000 (by decide))

theorem collect9at27 : Segment 27 9 (openingPrice 27 9) (purse 27 9) := (Segment.join (Segment.join provide89at18765 provide89at46000 (by decide)) provide89at112000 (by decide))

theorem collect9at28 : Segment 28 9 (openingPrice 28 9) (purse 28 9) := (Segment.join (Segment.join provide90at18765 provide90at46000 (by decide)) provide90at112000 (by decide))

theorem collect9at29 : Segment 29 9 (openingPrice 29 9) (purse 29 9) := (Segment.join (Segment.join provide91at18765 provide91at46000 (by decide)) provide91at112000 (by decide))

theorem collect10at4 : Segment 4 10 (openingPrice 4 10) (purse 4 10) := (Segment.join (Segment.join (Segment.join provide165at15154 provide165at46000 (by decide)) provide166at83500 (by decide)) provide166at112000 (by decide))

theorem collect10at5 : Segment 5 10 (openingPrice 5 10) (purse 5 10) := (Segment.join (Segment.join (Segment.join provide167at15445 provide167at46000 (by decide)) provide168at83500 (by decide)) provide168at112000 (by decide))

theorem collect10at6 : Segment 6 10 (openingPrice 6 10) (purse 6 10) := (Segment.join (Segment.join (Segment.join provide169at15736 provide169at46000 (by decide)) provide170at83500 (by decide)) provide170at112000 (by decide))

theorem collect10at7 : Segment 7 10 (openingPrice 7 10) (purse 7 10) := (Segment.join (Segment.join (Segment.join provide171at16027 provide171at46000 (by decide)) provide172at83500 (by decide)) provide172at112000 (by decide))

theorem collect10at8 : Segment 8 10 (openingPrice 8 10) (purse 8 10) := (Segment.join (Segment.join (Segment.join provide173at16318 provide173at46000 (by decide)) provide174at83500 (by decide)) provide174at112000 (by decide))

theorem collect10at9 : Segment 9 10 (openingPrice 9 10) (purse 9 10) := (Segment.join (Segment.join (Segment.join provide175at16609 provide175at46000 (by decide)) provide176at83500 (by decide)) provide176at112000 (by decide))

theorem collect10at10 : Segment 10 10 (openingPrice 10 10) (purse 10 10) := (Segment.join (Segment.join (Segment.join provide177at16900 provide177at46000 (by decide)) provide178at63500 (by decide)) provide178at112000 (by decide))

theorem collect10at11 : Segment 11 10 (openingPrice 11 10) (purse 11 10) := (Segment.join (Segment.join (Segment.join provide256at17191 provide256at46000 (by decide)) provide257at83500 (by decide)) provide257at112000 (by decide))

theorem collect10at12 : Segment 12 10 (openingPrice 12 10) (purse 12 10) := (Segment.join (Segment.join (Segment.join provide258at17482 provide258at46000 (by decide)) provide259at98000 (by decide)) provide259at112000 (by decide))

theorem collect10at13 : Segment 13 10 (openingPrice 13 10) (purse 13 10) := (Segment.join (Segment.join (Segment.join provide260at17773 provide260at46000 (by decide)) provide261at83500 (by decide)) provide261at112000 (by decide))

theorem collect10at14 : Segment 14 10 (openingPrice 14 10) (purse 14 10) := (Segment.join (Segment.join (Segment.join provide262at18064 provide262at46000 (by decide)) provide263at83500 (by decide)) provide263at112000 (by decide))

theorem collect10at15 : Segment 15 10 (openingPrice 15 10) (purse 15 10) := (Segment.join (Segment.join (Segment.join provide264at18355 provide264at46000 (by decide)) provide265at83500 (by decide)) provide265at112000 (by decide))

theorem collect10at16 : Segment 16 10 (openingPrice 16 10) (purse 16 10) := (Segment.join (Segment.join (Segment.join provide266at18646 provide266at46000 (by decide)) provide267at83500 (by decide)) provide267at112000 (by decide))

theorem collect10at17 : Segment 17 10 (openingPrice 17 10) (purse 17 10) := (Segment.join (Segment.join (Segment.join provide268at18937 provide268at46000 (by decide)) provide269at83500 (by decide)) provide269at112000 (by decide))

theorem collect10at18 : Segment 18 10 (openingPrice 18 10) (purse 18 10) := (Segment.join (Segment.join (Segment.join provide337at19228 provide337at46000 (by decide)) provide338at83500 (by decide)) provide338at112000 (by decide))

theorem collect10at19 : Segment 19 10 (openingPrice 19 10) (purse 19 10) := (Segment.join (Segment.join (Segment.join provide339at19519 provide339at46000 (by decide)) provide340at83500 (by decide)) provide340at112000 (by decide))

theorem collect10at20 : Segment 20 10 (openingPrice 20 10) (purse 20 10) := (Segment.join (Segment.join (Segment.join provide341at19810 provide341at46000 (by decide)) provide342at83500 (by decide)) provide342at112000 (by decide))

theorem collect10at21 : Segment 21 10 (openingPrice 21 10) (purse 21 10) := (Segment.join (Segment.join (Segment.join provide343at20101 provide343at46000 (by decide)) provide344at83500 (by decide)) provide344at112000 (by decide))

theorem collect10at22 : Segment 22 10 (openingPrice 22 10) (purse 22 10) := (Segment.join (Segment.join (Segment.join provide345at20392 provide345at46000 (by decide)) provide346at83500 (by decide)) provide346at112000 (by decide))

theorem collect10at23 : Segment 23 10 (openingPrice 23 10) (purse 23 10) := (Segment.join (Segment.join (Segment.join provide347at20683 provide347at46000 (by decide)) provide348at83500 (by decide)) provide348at112000 (by decide))

theorem collect10at24 : Segment 24 10 (openingPrice 24 10) (purse 24 10) := (Segment.join (Segment.join (Segment.join provide349at20850 provide349at46000 (by decide)) provide350at83500 (by decide)) provide350at112000 (by decide))

theorem collect10at25 : Segment 25 10 (openingPrice 25 10) (purse 25 10) := (Segment.join (Segment.join provide270at20850 provide270at46000 (by decide)) provide270at112000 (by decide))

theorem collect10at26 : Segment 26 10 (openingPrice 26 10) (purse 26 10) := (Segment.join (Segment.join provide271at20850 provide271at46000 (by decide)) provide271at112000 (by decide))

theorem collect10at27 : Segment 27 10 (openingPrice 27 10) (purse 27 10) := (Segment.join (Segment.join provide272at20850 provide272at46000 (by decide)) provide272at112000 (by decide))

theorem collect10at28 : Segment 28 10 (openingPrice 28 10) (purse 28 10) := (Segment.join (Segment.join provide273at20850 provide273at46000 (by decide)) provide273at112000 (by decide))

theorem collect10at29 : Segment 29 10 (openingPrice 29 10) (purse 29 10) := (Segment.join (Segment.join provide274at20850 provide274at46000 (by decide)) provide274at112000 (by decide))

theorem collect10at30 : Segment 30 10 (openingPrice 30 10) (purse 30 10) := (Segment.join (Segment.join provide275at20850 provide275at46000 (by decide)) provide275at112000 (by decide))

theorem collect11at4 : Segment 4 11 (openingPrice 4 11) (purse 4 11) := (Segment.join (Segment.join provide351at16553 provide351at46000 (by decide)) provide351at112000 (by decide))

theorem collect11at5 : Segment 5 11 (openingPrice 5 11) (purse 5 11) := (Segment.join (Segment.join provide352at16844 provide352at46000 (by decide)) provide352at112000 (by decide))

theorem collect11at6 : Segment 6 11 (openingPrice 6 11) (purse 6 11) := (Segment.join (Segment.join provide353at17135 provide353at46000 (by decide)) provide353at112000 (by decide))

theorem collect11at7 : Segment 7 11 (openingPrice 7 11) (purse 7 11) := (Segment.join (Segment.join provide354at17426 provide354at46000 (by decide)) provide354at112000 (by decide))

theorem collect11at8 : Segment 8 11 (openingPrice 8 11) (purse 8 11) := (Segment.join (Segment.join provide355at17717 provide355at46000 (by decide)) provide355at112000 (by decide))

theorem collect11at9 : Segment 9 11 (openingPrice 9 11) (purse 9 11) := (Segment.join (Segment.join provide356at18008 provide356at46000 (by decide)) provide356at112000 (by decide))

theorem collect11at10 : Segment 10 11 (openingPrice 10 11) (purse 10 11) := (Segment.join (Segment.join provide357at18299 provide357at46000 (by decide)) provide357at112000 (by decide))

theorem collect11at11 : Segment 11 11 (openingPrice 11 11) (purse 11 11) := (Segment.join (Segment.join provide140at18590 provide140at46000 (by decide)) provide140at112000 (by decide))

theorem collect11at12 : Segment 12 11 (openingPrice 12 11) (purse 12 11) := (Segment.join (Segment.join provide141at18881 provide141at46000 (by decide)) provide141at112000 (by decide))

theorem collect11at13 : Segment 13 11 (openingPrice 13 11) (purse 13 11) := (Segment.join (Segment.join provide142at19172 provide142at46000 (by decide)) provide142at112000 (by decide))

theorem collect11at14 : Segment 14 11 (openingPrice 14 11) (purse 14 11) := (Segment.join (Segment.join provide143at19463 provide143at46000 (by decide)) provide143at112000 (by decide))

theorem collect11at15 : Segment 15 11 (openingPrice 15 11) (purse 15 11) := (Segment.join (Segment.join provide144at19754 provide144at46000 (by decide)) provide144at112000 (by decide))

theorem collect11at16 : Segment 16 11 (openingPrice 16 11) (purse 16 11) := (Segment.join (Segment.join provide145at20045 provide145at46000 (by decide)) provide145at112000 (by decide))

theorem collect11at17 : Segment 17 11 (openingPrice 17 11) (purse 17 11) := (Segment.join (Segment.join provide146at20336 provide146at46000 (by decide)) provide146at112000 (by decide))

theorem collect11at18 : Segment 18 11 (openingPrice 18 11) (purse 18 11) := (Segment.join (Segment.join provide358at20627 provide358at46000 (by decide)) provide358at112000 (by decide))

theorem collect11at19 : Segment 19 11 (openingPrice 19 11) (purse 19 11) := (Segment.join (Segment.join provide359at20918 provide359at46000 (by decide)) provide359at112000 (by decide))

theorem collect11at20 : Segment 20 11 (openingPrice 20 11) (purse 20 11) := (Segment.join (Segment.join provide360at21209 provide360at46000 (by decide)) provide360at112000 (by decide))

theorem collect11at21 : Segment 21 11 (openingPrice 21 11) (purse 21 11) := (Segment.join (Segment.join provide361at21500 provide361at46000 (by decide)) provide361at112000 (by decide))

theorem collect11at22 : Segment 22 11 (openingPrice 22 11) (purse 22 11) := (Segment.join (Segment.join provide362at21791 provide362at46000 (by decide)) provide362at112000 (by decide))

theorem collect11at23 : Segment 23 11 (openingPrice 23 11) (purse 23 11) := (Segment.join (Segment.join provide363at22082 provide363at46000 (by decide)) provide363at112000 (by decide))

theorem collect11at24 : Segment 24 11 (openingPrice 24 11) (purse 24 11) := (Segment.join (Segment.join provide364at22373 provide364at46000 (by decide)) provide364at112000 (by decide))

theorem collect11at25 : Segment 25 11 (openingPrice 25 11) (purse 25 11) := (Segment.join (Segment.join (Segment.join provide365at22664 provide365at46000 (by decide)) provide366at83500 (by decide)) provide366at112000 (by decide))

theorem collect11at26 : Segment 26 11 (openingPrice 26 11) (purse 26 11) := (Segment.join (Segment.join (Segment.join provide367at22935 provide367at46000 (by decide)) provide368at83500 (by decide)) provide368at112000 (by decide))

theorem collect11at27 : Segment 27 11 (openingPrice 27 11) (purse 27 11) := (Segment.join (Segment.join (Segment.join provide369at22935 provide369at46000 (by decide)) provide370at83500 (by decide)) provide370at112000 (by decide))

theorem collect11at28 : Segment 28 11 (openingPrice 28 11) (purse 28 11) := (Segment.join (Segment.join provide371at22935 provide371at46000 (by decide)) provide371at112000 (by decide))

theorem collect11at29 : Segment 29 11 (openingPrice 29 11) (purse 29 11) := (Segment.join (Segment.join provide372at22935 provide372at46000 (by decide)) provide372at112000 (by decide))

theorem collect11at30 : Segment 30 11 (openingPrice 30 11) (purse 30 11) := (Segment.join (Segment.join provide373at22935 provide373at46000 (by decide)) provide373at112000 (by decide))

theorem collect12at4 : Segment 4 12 (openingPrice 4 12) (purse 4 12) := (Segment.join (Segment.join provide216at17952 provide216at46000 (by decide)) provide216at112000 (by decide))

theorem collect12at5 : Segment 5 12 (openingPrice 5 12) (purse 5 12) := (Segment.join (Segment.join provide217at18243 provide217at46000 (by decide)) provide217at112000 (by decide))

theorem collect12at6 : Segment 6 12 (openingPrice 6 12) (purse 6 12) := (Segment.join (Segment.join provide218at18534 provide218at46000 (by decide)) provide218at112000 (by decide))

theorem collect12at7 : Segment 7 12 (openingPrice 7 12) (purse 7 12) := (Segment.join (Segment.join provide219at18825 provide219at46000 (by decide)) provide219at112000 (by decide))

theorem collect12at8 : Segment 8 12 (openingPrice 8 12) (purse 8 12) := (Segment.join (Segment.join provide220at19116 provide220at46000 (by decide)) provide220at112000 (by decide))

theorem collect12at9 : Segment 9 12 (openingPrice 9 12) (purse 9 12) := (Segment.join (Segment.join provide221at19407 provide221at46000 (by decide)) provide221at112000 (by decide))

theorem collect12at10 : Segment 10 12 (openingPrice 10 12) (purse 10 12) := (Segment.join (Segment.join provide222at19698 provide222at46000 (by decide)) provide222at112000 (by decide))

theorem collect12at11 : Segment 11 12 (openingPrice 11 12) (purse 11 12) := (Segment.join (Segment.join provide374at19989 provide374at46000 (by decide)) provide374at112000 (by decide))

theorem collect12at12 : Segment 12 12 (openingPrice 12 12) (purse 12 12) := (Segment.join (Segment.join provide375at20280 provide375at46000 (by decide)) provide375at112000 (by decide))

theorem collect12at13 : Segment 13 12 (openingPrice 13 12) (purse 13 12) := (Segment.join (Segment.join provide376at20571 provide376at46000 (by decide)) provide376at112000 (by decide))

theorem collect12at14 : Segment 14 12 (openingPrice 14 12) (purse 14 12) := (Segment.join (Segment.join provide377at20862 provide377at46000 (by decide)) provide377at112000 (by decide))

theorem collect12at15 : Segment 15 12 (openingPrice 15 12) (purse 15 12) := (Segment.join (Segment.join provide378at21153 provide378at46000 (by decide)) provide378at112000 (by decide))

theorem collect12at16 : Segment 16 12 (openingPrice 16 12) (purse 16 12) := (Segment.join (Segment.join provide379at21444 provide379at46000 (by decide)) provide379at112000 (by decide))

theorem collect12at17 : Segment 17 12 (openingPrice 17 12) (purse 17 12) := (Segment.join (Segment.join provide380at21735 provide380at46000 (by decide)) provide380at112000 (by decide))

theorem collect12at18 : Segment 18 12 (openingPrice 18 12) (purse 18 12) := (Segment.join (Segment.join provide276at22026 provide276at46000 (by decide)) provide276at112000 (by decide))

theorem collect12at19 : Segment 19 12 (openingPrice 19 12) (purse 19 12) := (Segment.join (Segment.join provide277at22317 provide277at46000 (by decide)) provide277at112000 (by decide))

theorem collect12at20 : Segment 20 12 (openingPrice 20 12) (purse 20 12) := (Segment.join (Segment.join provide278at22608 provide278at46000 (by decide)) provide278at112000 (by decide))

theorem collect12at21 : Segment 21 12 (openingPrice 21 12) (purse 21 12) := (Segment.join (Segment.join provide279at22899 provide279at46000 (by decide)) provide279at112000 (by decide))

theorem collect12at22 : Segment 22 12 (openingPrice 22 12) (purse 22 12) := (Segment.join (Segment.join provide280at23190 provide280at46000 (by decide)) provide280at112000 (by decide))

theorem collect12at23 : Segment 23 12 (openingPrice 23 12) (purse 23 12) := (Segment.join (Segment.join provide281at23481 provide281at46000 (by decide)) provide281at112000 (by decide))

theorem collect12at24 : Segment 24 12 (openingPrice 24 12) (purse 24 12) := (Segment.join (Segment.join provide282at23772 provide282at46000 (by decide)) provide282at112000 (by decide))

theorem collect12at25 : Segment 25 12 (openingPrice 25 12) (purse 25 12) := (Segment.join (Segment.join provide102at24063 provide102at46000 (by decide)) provide102at112000 (by decide))

theorem collect12at26 : Segment 26 12 (openingPrice 26 12) (purse 26 12) := (Segment.join (Segment.join provide103at24354 provide103at46000 (by decide)) provide103at112000 (by decide))

theorem collect12at27 : Segment 27 12 (openingPrice 27 12) (purse 27 12) := (Segment.join (Segment.join provide104at24645 provide104at46000 (by decide)) provide104at112000 (by decide))

def archive : List (ℕ × List Receipt) := [
  (2,[⟨2,5,collect5at2⟩,⟨3,5,collect5at3⟩,⟨4,5,collect5at4⟩,⟨5,5,collect5at5⟩,⟨6,5,collect5at6⟩,⟨7,5,collect5at7⟩,⟨8,5,collect5at8⟩,⟨9,5,collect5at9⟩,⟨10,5,collect5at10⟩,⟨11,5,collect5at11⟩,⟨12,5,collect5at12⟩,⟨13,5,collect5at13⟩,⟨14,5,collect5at14⟩,⟨15,5,collect5at15⟩,⟨16,5,collect5at16⟩,⟨17,5,collect5at17⟩,⟨18,5,collect5at18⟩,⟨19,5,collect5at19⟩,⟨20,5,collect5at20⟩]),
  (2,[⟨2,6,collect6at2⟩,⟨3,6,collect6at3⟩,⟨4,6,collect6at4⟩,⟨5,6,collect6at5⟩,⟨6,6,collect6at6⟩,⟨7,6,collect6at7⟩,⟨8,6,collect6at8⟩,⟨9,6,collect6at9⟩,⟨10,6,collect6at10⟩,⟨11,6,collect6at11⟩,⟨12,6,collect6at12⟩,⟨13,6,collect6at13⟩,⟨14,6,collect6at14⟩,⟨15,6,collect6at15⟩,⟨16,6,collect6at16⟩,⟨17,6,collect6at17⟩,⟨18,6,collect6at18⟩,⟨19,6,collect6at19⟩,⟨20,6,collect6at20⟩,⟨21,6,collect6at21⟩,⟨22,6,collect6at22⟩]),
  (3,[⟨3,7,collect7at3⟩,⟨4,7,collect7at4⟩,⟨5,7,collect7at5⟩,⟨6,7,collect7at6⟩,⟨7,7,collect7at7⟩,⟨8,7,collect7at8⟩,⟨9,7,collect7at9⟩,⟨10,7,collect7at10⟩,⟨11,7,collect7at11⟩,⟨12,7,collect7at12⟩,⟨13,7,collect7at13⟩,⟨14,7,collect7at14⟩,⟨15,7,collect7at15⟩,⟨16,7,collect7at16⟩,⟨17,7,collect7at17⟩,⟨18,7,collect7at18⟩,⟨19,7,collect7at19⟩,⟨20,7,collect7at20⟩,⟨21,7,collect7at21⟩,⟨22,7,collect7at22⟩,⟨23,7,collect7at23⟩,⟨24,7,collect7at24⟩,⟨25,7,collect7at25⟩]),
  (3,[⟨3,8,collect8at3⟩,⟨4,8,collect8at4⟩,⟨5,8,collect8at5⟩,⟨6,8,collect8at6⟩,⟨7,8,collect8at7⟩,⟨8,8,collect8at8⟩,⟨9,8,collect8at9⟩,⟨10,8,collect8at10⟩,⟨11,8,collect8at11⟩,⟨12,8,collect8at12⟩,⟨13,8,collect8at13⟩,⟨14,8,collect8at14⟩,⟨15,8,collect8at15⟩,⟨16,8,collect8at16⟩,⟨17,8,collect8at17⟩,⟨18,8,collect8at18⟩,⟨19,8,collect8at19⟩,⟨20,8,collect8at20⟩,⟨21,8,collect8at21⟩,⟨22,8,collect8at22⟩,⟨23,8,collect8at23⟩,⟨24,8,collect8at24⟩,⟨25,8,collect8at25⟩,⟨26,8,collect8at26⟩,⟨27,8,collect8at27⟩]),
  (3,[⟨3,9,collect9at3⟩,⟨4,9,collect9at4⟩,⟨5,9,collect9at5⟩,⟨6,9,collect9at6⟩,⟨7,9,collect9at7⟩,⟨8,9,collect9at8⟩,⟨9,9,collect9at9⟩,⟨10,9,collect9at10⟩,⟨11,9,collect9at11⟩,⟨12,9,collect9at12⟩,⟨13,9,collect9at13⟩,⟨14,9,collect9at14⟩,⟨15,9,collect9at15⟩,⟨16,9,collect9at16⟩,⟨17,9,collect9at17⟩,⟨18,9,collect9at18⟩,⟨19,9,collect9at19⟩,⟨20,9,collect9at20⟩,⟨21,9,collect9at21⟩,⟨22,9,collect9at22⟩,⟨23,9,collect9at23⟩,⟨24,9,collect9at24⟩,⟨25,9,collect9at25⟩,⟨26,9,collect9at26⟩,⟨27,9,collect9at27⟩,⟨28,9,collect9at28⟩,⟨29,9,collect9at29⟩]),
  (4,[⟨4,10,collect10at4⟩,⟨5,10,collect10at5⟩,⟨6,10,collect10at6⟩,⟨7,10,collect10at7⟩,⟨8,10,collect10at8⟩,⟨9,10,collect10at9⟩,⟨10,10,collect10at10⟩,⟨11,10,collect10at11⟩,⟨12,10,collect10at12⟩,⟨13,10,collect10at13⟩,⟨14,10,collect10at14⟩,⟨15,10,collect10at15⟩,⟨16,10,collect10at16⟩,⟨17,10,collect10at17⟩,⟨18,10,collect10at18⟩,⟨19,10,collect10at19⟩,⟨20,10,collect10at20⟩,⟨21,10,collect10at21⟩,⟨22,10,collect10at22⟩,⟨23,10,collect10at23⟩,⟨24,10,collect10at24⟩,⟨25,10,collect10at25⟩,⟨26,10,collect10at26⟩,⟨27,10,collect10at27⟩,⟨28,10,collect10at28⟩,⟨29,10,collect10at29⟩,⟨30,10,collect10at30⟩]),
  (4,[⟨4,11,collect11at4⟩,⟨5,11,collect11at5⟩,⟨6,11,collect11at6⟩,⟨7,11,collect11at7⟩,⟨8,11,collect11at8⟩,⟨9,11,collect11at9⟩,⟨10,11,collect11at10⟩,⟨11,11,collect11at11⟩,⟨12,11,collect11at12⟩,⟨13,11,collect11at13⟩,⟨14,11,collect11at14⟩,⟨15,11,collect11at15⟩,⟨16,11,collect11at16⟩,⟨17,11,collect11at17⟩,⟨18,11,collect11at18⟩,⟨19,11,collect11at19⟩,⟨20,11,collect11at20⟩,⟨21,11,collect11at21⟩,⟨22,11,collect11at22⟩,⟨23,11,collect11at23⟩,⟨24,11,collect11at24⟩,⟨25,11,collect11at25⟩,⟨26,11,collect11at26⟩,⟨27,11,collect11at27⟩,⟨28,11,collect11at28⟩,⟨29,11,collect11at29⟩,⟨30,11,collect11at30⟩]),
  (4,[⟨4,12,collect12at4⟩,⟨5,12,collect12at5⟩,⟨6,12,collect12at6⟩,⟨7,12,collect12at7⟩,⟨8,12,collect12at8⟩,⟨9,12,collect12at9⟩,⟨10,12,collect12at10⟩,⟨11,12,collect12at11⟩,⟨12,12,collect12at12⟩,⟨13,12,collect12at13⟩,⟨14,12,collect12at14⟩,⟨15,12,collect12at15⟩,⟨16,12,collect12at16⟩,⟨17,12,collect12at17⟩,⟨18,12,collect12at18⟩,⟨19,12,collect12at19⟩,⟨20,12,collect12at20⟩,⟨21,12,collect12at21⟩,⟨22,12,collect12at22⟩,⟨23,12,collect12at23⟩,⟨24,12,collect12at24⟩,⟨25,12,collect12at25⟩,⟨26,12,collect12at26⟩,⟨27,12,collect12at27⟩])]

theorem whole : Paid := receipts (ls:=archive) (by decide +kernel)
end Pine71.Credits
end PartP16CreditWhole
