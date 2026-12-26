import ProximityPrize.SubmissionBinaryLower.TiltedCommon69
set_option linter.all false
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
open B6401Params
open B6401ContactKerD B6407IntSmallCerts
open B6410WeightedQuadratic (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402DimensionBudget B6402Moments B6402LocalMoments B6402SeedCoordinates B6402MixedDegree
open B6402FilteredJets (localWeight)
open B6407WeightedQuadratic (Model)
open B6410WeightedQuadratic (A mult mult_le)
open B6407HybridP64 (BadOn6407)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def slice0_0can:Plan:=⟨(8388598/1048575),(136105007/16777200),2,10,6,6,7,8,0,106222621,8506563,972861551,1000000000,3439285725696,(547938392533/73448587706499072),⟨237475198,42534722,67336310,0,427636558,427636558,0,3100198⟩⟩
private theorem slice0_0can_ok68 : Valid slice0_0can ∧ Priced slice0_0can :=
  tested68_sound slice0_0can (by decide +kernel) (fastPoints68 slice0_0can ⟨0,0,427636558,0,402834974⟩ ⟨67336310,0,427636554,0,427636558⟩ (by decide +kernel))
theorem slice0_0can_cover:Covers 6 6 7 8 0 (8388598/1048575) (136105007/16777200):=
  cover_leaf slice0_0can slice0_0can_ok68.1 slice0_0can_ok68.2
def slice0_1can:Plan:=⟨(136105007/16777200),(22998741/2796200),2,10,6,6,7,8,0,105986691,8624528,972861551,1000000000,3439285727424,(2919021900751/391725801101328384),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_1can_ok68 : Valid slice0_1can ∧ Priced slice0_1can :=
  tested68_sound slice0_1can (by decide +kernel) (fastPoints68 slice0_1can ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_1can_cover:Covers 6 6 7 8 0 (136105007/16777200) (22998741/2796200):=
  cover_leaf slice0_1can slice0_1can_ok68.1 slice0_1can_ok68.2
def slice0_2can:Plan:=⟨(22998741/2796200),(27975977/3355440),2,10,6,6,7,8,0,105750761,8742493,968993311,1000000000,3439285727424,(1090741802947/146313090730819584),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_2can_ok68 : Valid slice0_2can ∧ Priced slice0_2can :=
  tested68_sound slice0_2can (by decide +kernel) (fastPoints68 slice0_2can ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_2can_cover:Covers 6 6 7 8 0 (22998741/2796200) (27975977/3355440):=
  cover_leaf slice0_2can slice0_2can_ok68.1 slice0_2can_ok68.2
def slice0_3can:Plan:=⟨(27975977/3355440),(35441831/4194300),2,10,6,6,7,8,0,105514831,8860458,968993311,1000000000,3439285727424,(2179044679519/292626181461639168),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_3can_ok68 : Valid slice0_3can ∧ Priced slice0_3can :=
  tested68_sound slice0_3can (by decide +kernel) (fastPoints68 slice0_3can ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_3can_cover:Covers 6 6 7 8 0 (27975977/3355440) (35441831/4194300):=
  cover_leaf slice0_3can slice0_3can_ok68.1 slice0_3can_ok68.2
def slice0_4can:Plan:=⟨(35441831/4194300),(47884921/5592400),2,10,6,6,7,8,0,105278901,8978423,965155710,1000000000,3439285725696,(90691906381/12144469365227520),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem slice0_4can_ok68 : Valid slice0_4can ∧ Priced slice0_4can :=
  tested68_sound slice0_4can (by decide +kernel) (fastPoints68 slice0_4can ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem slice0_4can_cover:Covers 6 6 7 8 0 (35441831/4194300) (47884921/5592400):=
  cover_leaf slice0_4can slice0_4can_ok68.1 slice0_4can_ok68.2
def slice0_5can:Plan:=⟨(47884921/5592400),(72771101/8388600),2,10,6,6,7,8,0,105042971,9096388,965155710,1000000000,3439285725696,(2174166826769/291467264765460480),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem slice0_5can_ok68 : Valid slice0_5can ∧ Priced slice0_5can :=
  tested68_sound slice0_5can (by decide +kernel) (fastPoints68 slice0_5can ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem slice0_5can_cover:Covers 6 6 7 8 0 (47884921/5592400) (72771101/8388600):=
  cover_leaf slice0_5can slice0_5can_ok68.1 slice0_5can_ok68.2
def slice0_6can:Plan:=⟨(72771101/8388600),(147429641/16777200),2,10,6,6,7,8,0,104807041,9214353,961348387,1000000000,3439285725696,(8666078861617/1161269966876442624),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem slice0_6can_ok68 : Valid slice0_6can ∧ Priced slice0_6can :=
  tested68_sound slice0_6can (by decide +kernel) (fastPoints68 slice0_6can ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem slice0_6can_cover:Covers 6 6 7 8 0 (72771101/8388600) (147429641/16777200):=
  cover_leaf slice0_6can slice0_6can_ok68.1 slice0_6can_ok68.2
def slice0_7can:Plan:=⟨(147429641/16777200),(89/10),2,10,6,6,7,8,0,104571111,9332318,961348387,1000000000,3439285725696,(8656525819987/1161269966876442624),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem slice0_7can_ok68 : Valid slice0_7can ∧ Priced slice0_7can :=
  tested68_sound slice0_7can (by decide +kernel) (fastPoints68 slice0_7can ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem slice0_7can_cover:Covers 6 6 7 8 0 (147429641/16777200) (89/10):=
  cover_leaf slice0_7can slice0_7can_ok68.1 slice0_7can_ok68.2
theorem cover0:Covers 6 6 7 8 0 (8388598/1048575) (89/10):= (join (join (join slice0_0can_cover slice0_1can_cover) (join slice0_2can_cover slice0_3can_cover)) (join (join slice0_4can_cover slice0_5can_cover) (join slice0_6can_cover slice0_7can_cover)))
def slice1_0can:Plan:=⟨(11534323/1048575),(155566567/13981000),2,10,8,4,10,11,0,99900761,11667493,928387844,1000000000,3525033455552,(1049468159017/140181870515060736),⟨3819444,0,636574,0,2630471,461720209,0,57870⟩⟩
private theorem slice1_0can_ok68 : Valid slice1_0can ∧ Priced slice1_0can :=
  tested68_sound slice1_0can (by decide +kernel) (fastPoints68 slice1_0can ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem slice1_0can_cover:Covers 8 4 10 11 0 (11534323/1048575) (155566567/13981000):=
  cover_leaf slice1_0can slice1_0can_ok68.1 slice1_0can_ok68.2
def slice1_1can:Plan:=⟨(155566567/13981000),(236013241/20971500),2,10,8,4,10,11,0,99634421,11800663,924864547,1000000000,3525033455552,(1048228346317/139649870481850368),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem slice1_1can_ok68 : Valid slice1_1can ∧ Priced slice1_1can :=
  tested68_sound slice1_1can (by decide +kernel) (fastPoints68 slice1_1can ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem slice1_1can_cover:Covers 8 4 10 11 0 (155566567/13981000) (236013241/20971500):=
  cover_leaf slice1_1can slice1_1can_ok68.1 slice1_1can_ok68.2
def slice1_2can:Plan:=⟨(236013241/20971500),(477353263/41943000),2,10,8,4,10,11,0,99368083,11933832,924864547,1000000000,3525033455552,(1044665237477/139649870481850368),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem slice1_2can_ok68 : Valid slice1_2can ∧ Priced slice1_2can :=
  tested68_sound slice1_2can (by decide +kernel) (fastPoints68 slice1_2can ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem slice1_2can_cover:Covers 8 4 10 11 0 (236013241/20971500) (477353263/41943000):=
  cover_leaf slice1_2can slice1_2can_ok68.1 slice1_2can_ok68.2
def slice1_3can:Plan:=⟨(477353263/41943000),(2877/250),2,10,8,4,10,11,0,99101743,12067002,921367892,1000000000,3525033455552,(1043450993417/139121893255938048),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem slice1_3can_ok68 : Valid slice1_3can ∧ Priced slice1_3can :=
  tested68_sound slice1_3can (by decide +kernel) (fastPoints68 slice1_3can ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem slice1_3can_cover:Covers 8 4 10 11 0 (477353263/41943000) (2877/250):=
  cover_leaf slice1_3can slice1_3can_ok68.1 slice1_3can_ok68.2
theorem cover1:Covers 8 4 10 11 0 (11534323/1048575) (2877/250):= (join (join slice1_0can_cover slice1_1can_cover) (join slice1_2can_cover slice1_3can_cover))
def slice2_0can:Plan:=⟨(10485748/1048575),(458227191/44739200),1,10,8,8,9,10,1,86333373,10739700,1061881634,10000000000,25313333333056,(273060190175/71261670160203776),⟨5358796296,570023148,1938657407,0,2180705376,1477580376,0,66550926⟩⟩
private theorem slice2_0can_ok68 : Valid slice2_0can ∧ Priced slice2_0can :=
  tested68_sound slice2_0can (by decide +kernel) (fastPoints68 slice2_0can ⟨0,0,1477580376,0,812071116⟩ ⟨1938657407,0,1477580376,0,2180705375⟩ (by decide +kernel))
theorem slice2_0can_cover:Covers 8 8 9 10 1 (10485748/1048575) (458227191/44739200):=
  cover_leaf slice2_0can slice2_0can_ok68.1 slice2_0can_ok68.2
def slice2_1can:Plan:=⟨(458227191/44739200),(111274759/10737408),2,6,8,8,9,10,1,77865595,10866676,1136139146,1000000000,2253000001664,(2436205479715/686205066905911296),⟨69444444,8680556,17361111,0,99206349,99206349,0,0⟩⟩
private theorem slice2_1can_ok68 : Valid slice2_1can ∧ Priced slice2_1can :=
  tested68_sound slice2_1can (by decide +kernel) (fastPoints68 slice2_1can ⟨0,0,99206349,0,99206349⟩ ⟨17361111,0,90525794,0,99206349⟩ (by decide +kernel))
theorem slice2_1can_cover:Covers 8 8 9 10 1 (458227191/44739200) (111274759/10737408):=
  cover_leaf slice2_1can slice2_1can_ok68.1 slice2_1can_ok68.2
def slice2_2can:Plan:=⟨(111274759/10737408),(22696571/2164800),2,7,8,8,9,10,1,83520843,10993652,1075946302,1000000000,2515571517440,(469969107563/108308301078331392),⟨14880952,0,14880952,0,44370040,56770833,0,1240079⟩⟩
private theorem slice2_2can_ok68 : Valid slice2_2can ∧ Priced slice2_2can :=
  tested68_sound slice2_2can (by decide +kernel) (fastPoints68 slice2_2can ⟨0,0,56770830,0,44370040⟩ ⟨14880952,0,41889878,0,44370040⟩ (by decide +kernel))
theorem slice2_2can_cover:Covers 8 8 9 10 1 (111274759/10737408) (22696571/2164800):=
  cover_leaf slice2_2can slice2_2can_ok68.1 slice2_2can_ok68.2
def slice2_3can:Plan:=⟨(22696571/2164800),(23145371/2182400),2,7,8,8,9,10,1,83266891,11120628,1075946302,1000000000,2515571517440,(469427427947/108308301078331392),⟨0,0,0,0,44370040,56770833,0,1240079⟩⟩
private theorem slice2_3can_ok68 : Valid slice2_3can ∧ Priced slice2_3can :=
  tested68_sound slice2_3can (by decide +kernel) (fastPoints68 slice2_3can ⟨0,0,56770830,0,44370040⟩ ⟨0,0,56770830,0,44370040⟩ (by decide +kernel))
theorem slice2_3can_cover:Covers 8 8 9 10 1 (22696571/2164800) (23145371/2182400):=
  cover_leaf slice2_3can slice2_3can_ok68.1 slice2_3can_ok68.2
def slice2_4can:Plan:=⟨(23145371/2182400),(1439693231/134217600),2,8,8,8,9,10,1,88922139,11247604,1021810599,1000000000,2809857156096,(1618364612153/308576468349222912),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem slice2_4can_ok68 : Valid slice2_4can ∧ Priced slice2_4can :=
  tested68_sound slice2_4can (by decide +kernel) (fastPoints68 slice2_4can ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem slice2_4can_cover:Covers 8 8 9 10 1 (23145371/2182400) (1439693231/134217600):=
  cover_leaf slice2_4can slice2_4can_ok68.1 slice2_4can_ok68.2
def slice2_5can:Plan:=⟨(1439693231/134217600),(264717481/24403200),2,8,8,8,9,10,1,88668187,11374580,1021810599,1000000000,2809857156096,(1616522063417/308576468349222912),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem slice2_5can_ok68 : Valid slice2_5can ∧ Priced slice2_5can :=
  tested68_sound slice2_5can (by decide +kernel) (fastPoints68 slice2_5can ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem slice2_5can_cover:Covers 8 8 9 10 1 (1439693231/134217600) (264717481/24403200):=
  cover_leaf slice2_5can slice2_5can_ok68.1 slice2_5can_ok68.2
def slice2_6can:Plan:=⟨(264717481/24403200),(24536651/2236960),2,8,8,8,9,10,1,88414235,11501556,1017544163,1000000000,2809857156096,(1614679514681/307288047819423744),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem slice2_6can_ok68 : Valid slice2_6can ∧ Priced slice2_6can :=
  tested68_sound slice2_6can (by decide +kernel) (fastPoints68 slice2_6can ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem slice2_6can_cover:Covers 8 8 9 10 1 (264717481/24403200) (24536651/2236960):=
  cover_leaf slice2_6can slice2_6can_ok68.1 slice2_6can_ok68.2
def slice2_7can:Plan:=⟨(24536651/2236960),(2976903949/268435200),2,8,8,8,9,10,1,88160283,11628532,1017544163,1000000000,2809857156096,(1612836965945/307288047819423744),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem slice2_7can_ok68 : Valid slice2_7can ∧ Priced slice2_7can :=
  tested68_sound slice2_7can (by decide +kernel) (fastPoints68 slice2_7can ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem slice2_7can_cover:Covers 8 8 9 10 1 (24536651/2236960) (2976903949/268435200):=
  cover_leaf slice2_7can slice2_7can_ok68.1 slice2_7can_ok68.2
def slice2_8can:Plan:=⟨(2976903949/268435200),(1504704889/134217600),2,10,8,8,9,10,1,99724733,11755507,928387844,10000000000,35203827160320,(1048648748677/140181870515060736),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem slice2_8can_ok68 : Valid slice2_8can ∧ Priced slice2_8can :=
  tested68_sound slice2_8can (by decide +kernel) (fastPoints68 slice2_8can ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem slice2_8can_cover:Covers 8 8 9 10 1 (2976903949/268435200) (1504704889/134217600):=
  cover_leaf slice2_8can slice2_8can_ok68.1 slice2_8can_ok68.2
def slice2_9can:Plan:=⟨(1504704889/134217600),(768605359/67108800),1,8,8,8,9,10,1,79154414,12009459,1080717686,1000000000,2251333335040,(459883808957/145051472424337408),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_9can_ok68 : Valid slice2_9can ∧ Priced slice2_9can :=
  tested68_sound slice2_9can (by decide +kernel) (fastPoints68 slice2_9can ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_9can_cover:Covers 8 8 9 10 1 (1504704889/134217600) (768605359/67108800):=
  cover_leaf slice2_9can slice2_9can_ok68.1 slice2_9can_ok68.2
def slice2_10can:Plan:=⟨(768605359/67108800),(523238849/44739200),1,7,8,8,9,10,1,75945862,12263411,1100234046,1000000000,2095180555008,(237364057423/83064889081331712),⟨0,0,0,0,0,62270930,0,6227093⟩⟩
private theorem slice2_10can_ok68 : Valid slice2_10can ∧ Priced slice2_10can :=
  tested68_sound slice2_10can (by decide +kernel) (fastPoints68 slice2_10can ⟨0,0,62270930,0,0⟩ ⟨0,0,62270930,0,0⟩ (by decide +kernel))
theorem slice2_10can_cover:Covers 8 8 9 10 1 (768605359/67108800) (523238849/44739200):=
  cover_leaf slice2_10can slice2_10can_ok68.1 slice2_10can_ok68.2
def slice2_11can:Plan:=⟨(523238849/44739200),(200277797/16777200),1,7,8,8,9,10,1,75691910,12517363,1095289171,1000000000,2095180555008,(237027507535/82691563519475712),⟨0,0,0,0,0,62270930,0,6227093⟩⟩
private theorem slice2_11can_ok68 : Valid slice2_11can ∧ Priced slice2_11can :=
  tested68_sound slice2_11can (by decide +kernel) (fastPoints68 slice2_11can ⟨0,0,62270930,0,0⟩ ⟨0,0,62270930,0,0⟩ (by decide +kernel))
theorem slice2_11can_cover:Covers 8 8 9 10 1 (523238849/44739200) (200277797/16777200):=
  cover_leaf slice2_11can slice2_11can_ok68.1 slice2_11can_ok68.2
def slice2_12can:Plan:=⟨(200277797/16777200),(277872339/22369600),1,8,8,8,9,10,1,78138607,13025266,1052707704,1000000000,2251333335040,(2052190678303/635814163255394304),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_12can_ok68 : Valid slice2_12can ∧ Priced slice2_12can :=
  tested68_sound slice2_12can (by decide +kernel) (fastPoints68 slice2_12can ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_12can_cover:Covers 8 8 9 10 1 (200277797/16777200) (277872339/22369600):=
  cover_leaf slice2_12can slice2_12can_ok68.1 slice2_12can_ok68.2
def slice2_13can:Plan:=⟨(277872339/22369600),(433061423/33554400),1,8,8,8,9,10,1,77630703,13533170,1039240218,1000000000,2251333335040,(2046496566559/627680074077831168),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_13can_ok68 : Valid slice2_13can ∧ Priced slice2_13can :=
  tested68_sound slice2_13can (by decide +kernel) (fastPoints68 slice2_13can ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_13can_cover:Covers 8 8 9 10 1 (277872339/22369600) (433061423/33554400):=
  cover_leaf slice2_13can slice2_13can_ok68.1 slice2_13can_ok68.2
def slice2_14can:Plan:=⟨(433061423/33554400),(35945147/2684352),1,7,8,8,9,10,1,74168199,14041074,1052707704,1000000000,2095180555008,(311692849085/105969027209232384),⟨0,0,0,0,0,62270930,0,6227093⟩⟩
private theorem slice2_14can_ok68 : Valid slice2_14can ∧ Priced slice2_14can :=
  tested68_sound slice2_14can (by decide +kernel) (fastPoints68 slice2_14can ⟨0,0,62270930,0,0⟩ ⟨0,0,62270930,0,0⟩ (by decide +kernel))
theorem slice2_14can_cover:Covers 8 8 9 10 1 (433061423/33554400) (35945147/2684352):=
  cover_leaf slice2_14can slice2_14can_ok68.1 slice2_14can_ok68.2
def slice2_15can:Plan:=⟨(35945147/2684352),(38797271/2796200),1,7,8,8,9,10,1,73660296,14548977,1039240218,1000000000,2095180555008,(103615165895/34871115226546176),⟨0,0,0,0,0,62270930,0,6227093⟩⟩
private theorem slice2_15can_ok68 : Valid slice2_15can ∧ Priced slice2_15can :=
  tested68_sound slice2_15can (by decide +kernel) (fastPoints68 slice2_15can ⟨0,0,62270930,0,0⟩ ⟨0,0,62270930,0,0⟩ (by decide +kernel))
theorem slice2_15can_cover:Covers 8 8 9 10 1 (35945147/2684352) (38797271/2796200):=
  cover_leaf slice2_15can slice2_15can_ok68.1 slice2_15can_ok68.2
def slice2_16can:Plan:=⟨(38797271/2796200),(45279371/3050400),1,14,8,8,9,10,1,93326689,15564784,871920557,1000000000,3139333333504,(2124350888585/351081588471103488),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_16can_ok68 : Valid slice2_16can ∧ Priced slice2_16can :=
  tested68_sound slice2_16can (by decide +kernel) (fastPoints68 slice2_16can ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_16can_cover:Covers 8 8 9 10 1 (38797271/2796200) (45279371/3050400):=
  cover_leaf slice2_16can slice2_16can_ok68.1 slice2_16can_ok68.2
def slice2_17can:Plan:=⟨(45279371/3050400),(53057891/3355440),1,10,8,8,9,10,1,80492482,16580591,924864547,1000000000,2609111110656,(1171845751897/279299740963700736),⟨0,0,0,0,0,49672068,0,4967207⟩⟩
private theorem slice2_17can_ok68 : Valid slice2_17can ∧ Priced slice2_17can :=
  tested68_sound slice2_17can (by decide +kernel) (fastPoints68 slice2_17can ⟨0,0,49672068,0,0⟩ ⟨0,0,49672068,0,0⟩ (by decide +kernel))
theorem slice2_17can_cover:Covers 8 8 9 10 1 (45279371/3050400) (53057891/3355440):=
  cover_leaf slice2_17can slice2_17can_ok68.1 slice2_17can_ok68.2
def slice2_18can:Plan:=⟨(53057891/3355440),(187694913/11184800),1,10,8,8,9,10,1,79476674,17596399,907641729,1000000000,2609111110656,(4651664217145/1096394496339345408),⟨0,0,0,0,0,49672068,0,4967207⟩⟩
private theorem slice2_18can_ok68 : Valid slice2_18can ∧ Priced slice2_18can :=
  tested68_sound slice2_18can (by decide +kernel) (fastPoints68 slice2_18can ⟨0,0,49672068,0,0⟩ ⟨0,0,49672068,0,0⟩ (by decide +kernel))
theorem slice2_18can_cover:Covers 8 8 9 10 1 (53057891/3355440) (187694913/11184800):=
  cover_leaf slice2_18can slice2_18can_ok68.1 slice2_18can_ok68.2
def slice2_19can:Plan:=⟨(187694913/11184800),(74448821/4194300),1,10,8,8,9,10,1,78460867,18612206,887802548,1000000000,2609111110656,(256494276131/59579420452585472),⟨0,0,0,0,0,49672068,0,4967207⟩⟩
private theorem slice2_19can_ok68 : Valid slice2_19can ∧ Priced slice2_19can :=
  tested68_sound slice2_19can (by decide +kernel) (fastPoints68 slice2_19can ⟨0,0,49672068,0,0⟩ ⟨0,0,49672068,0,0⟩ (by decide +kernel))
theorem slice2_19can_cover:Covers 8 8 9 10 1 (187694913/11184800) (74448821/4194300):=
  cover_leaf slice2_19can slice2_19can_ok68.1 slice2_19can_ok68.2
theorem cover2:Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300):= (join (join (join (join slice2_0can_cover slice2_1can_cover) (join slice2_2can_cover (join slice2_3can_cover slice2_4can_cover))) (join (join slice2_5can_cover slice2_6can_cover) (join slice2_7can_cover (join slice2_8can_cover slice2_9can_cover)))) (join (join (join slice2_10can_cover slice2_11can_cover) (join slice2_12can_cover (join slice2_13can_cover slice2_14can_cover))) (join (join slice2_15can_cover slice2_16can_cover) (join slice2_17can_cover (join slice2_18can_cover slice2_19can_cover)))))
def slice3_0can:Plan:=⟨(9437173/1048575),(25515321/2796200),2,10,6,6,8,9,0,104099255,9568246,957570983,1000000000,3444999997312,(8637419898691/1156707015632879616),⟨0,0,0,0,0,453067863,26041667,2893519⟩⟩
private theorem slice3_0can_ok68 : Valid slice3_0can ∧ Priced slice3_0can :=
  tested68_sound slice3_0can (by decide +kernel) (fastPoints68 slice3_0can ⟨0,0,4,26041667,0⟩ ⟨0,0,4,26041667,0⟩ (by decide +kernel))
theorem slice3_0can_cover:Covers 6 6 8 9 0 (9437173/1048575) (25515321/2796200):=
  cover_leaf slice3_0can slice3_0can_ok68.1 slice3_0can_ok68.2
def slice3_1can:Plan:=⟨(25515321/2796200),(38797271/4194300),2,10,6,6,8,9,0,103837111,9699318,953823149,1000000000,3444999999616,(8626805425987/1152179783753269248),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem slice3_1can_ok68 : Valid slice3_1can ∧ Priced slice3_1can :=
  tested68_sound slice3_1can (by decide +kernel) (fastPoints68 slice3_1can ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem slice3_1can_cover:Covers 6 6 8 9 0 (25515321/2796200) (38797271/4194300):=
  cover_leaf slice3_1can slice3_1can_ok68.1 slice3_1can_ok68.2
def slice3_2can:Plan:=⟨(38797271/4194300),(78643121/8388600),2,10,6,6,8,9,0,103574965,9830391,953823149,1000000000,3444999999616,(477551725427/64009987986292736),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem slice3_2can_ok68 : Valid slice3_2can ∧ Priced slice3_2can :=
  tested68_sound slice3_2can (by decide +kernel) (fastPoints68 slice3_2can ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem slice3_2can_cover:Covers 6 6 8 9 0 (38797271/4194300) (78643121/8388600):=
  cover_leaf slice3_2can slice3_2can_ok68.1 slice3_2can_ok68.2
def slice3_3can:Plan:=⟨(78643121/8388600),(19/2),2,10,6,6,8,9,0,103312821,9961463,950104537,1000000000,3444999999616,(476973697907/63760436159315968),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem slice3_3can_ok68 : Valid slice3_3can ∧ Priced slice3_3can :=
  tested68_sound slice3_3can (by decide +kernel) (fastPoints68 slice3_3can ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem slice3_3can_cover:Covers 6 6 8 9 0 (78643121/8388600) (19/2):=
  cover_leaf slice3_3can slice3_3can_ok68.1 slice3_3can_ok68.2
theorem cover3:Covers 6 6 8 9 0 (9437173/1048575) (19/2):= (join (join slice3_0can_cover slice3_1can_cover) (join slice3_2can_cover slice3_3can_cover))
def slice4_0can:Plan:=⟨(10485748/1048575),(28311521/2796200),2,10,8,4,8,10,0,102002105,10616821,942753625,1000000000,3524571430400,(2838039921119/379602748833792000),⟨300843254,42534722,43154762,0,436140780,0,3173144,62004⟩⟩
private theorem slice4_0can_ok68 : Valid slice4_0can ∧ Priced slice4_0can :=
  tested68_sound slice4_0can (by decide +kernel) (fastPoints68 slice4_0can ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,3173144,3173144⟩ (by decide +kernel))
theorem slice4_0can_cover:Covers 8 4 8 10 0 (10485748/1048575) (28311521/2796200):=
  cover_leaf slice4_0can slice4_0can_ok68.1 slice4_0can_ok68.2
def slice4_1can:Plan:=⟨(28311521/2796200),(42991571/4194300),2,10,8,4,8,10,0,101739961,10747893,939120660,1000000000,3524571430400,(2834645287391/378139923909181440),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem slice4_1can_ok68 : Valid slice4_1can ∧ Priced slice4_1can :=
  tested68_sound slice4_1can (by decide +kernel) (fastPoints68 slice4_1can ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem slice4_1can_cover:Covers 8 4 8 10 0 (28311521/2796200) (42991571/4194300):=
  cover_leaf slice4_1can slice4_1can_ok68.1 slice4_1can_ok68.2
def slice4_2can:Plan:=⟨(42991571/4194300),(87031721/8388600),2,10,8,4,8,10,0,101477815,10878966,939120660,1000000000,3524571430400,(33102862639/4431327233310720),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem slice4_2can_ok68 : Valid slice4_2can ∧ Priced slice4_2can :=
  tested68_sound slice4_2can (by decide +kernel) (fastPoints68 slice4_2can ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem slice4_2can_cover:Covers 8 4 8 10 0 (42991571/4194300) (87031721/8388600):=
  cover_leaf slice4_2can slice4_2can_ok68.1 slice4_2can_ok68.2
def slice4_3can:Plan:=⟨(87031721/8388600),(21/2),2,10,8,4,8,10,0,101215671,11010038,935515588,1000000000,3524571430400,(33063885103/4414316369412096),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem slice4_3can_ok68 : Valid slice4_3can ∧ Priced slice4_3can :=
  tested68_sound slice4_3can (by decide +kernel) (fastPoints68 slice4_3can ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem slice4_3can_cover:Covers 8 4 8 10 0 (87031721/8388600) (21/2):=
  cover_leaf slice4_3can slice4_3can_ok68.1 slice4_3can_ok68.2
theorem cover4:Covers 8 4 8 10 0 (10485748/1048575) (21/2):= (join (join slice4_0can_cover slice4_1can_cover) (join slice4_2can_cover slice4_3can_cover))
