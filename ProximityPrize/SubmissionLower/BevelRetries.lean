import ProximityPrize.SubmissionLower.Arc033
import ProximityPrize.SubmissionLower.Arc037
import ProximityPrize.SubmissionLower.Dues
import ProximityPrize.SubmissionLower.Grid01
import ProximityPrize.SubmissionLower.Grid02
import ProximityPrize.SubmissionLower.Grid03
import ProximityPrize.SubmissionLower.ExtraTrials
import ProximityPrize.SubmissionLower.TrialChoice
import ProximityPrize.SubmissionLower.Arc052
import ProximityPrize.SubmissionLower.Arc119
set_option linter.all false
set_option Elab.async false

section AgMerge_LiftCases
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def liftSide : Trial := ⟨1317,15,11,109,[]⟩
namespace PassliftSide
theorem projection_ok : checkProjection liftSide = true := by decide +kernel
def home3 : List (List Window) := [
  [⟨1,7,33,240,306289237,1,1⟩,⟨8,143,280,5680,1246795339,4,1⟩,⟨144,214,5720,8520,2741910081,1,1⟩],
  [⟨2,102,99,4040,1736829410,4,1⟩,⟨103,214,4080,8520,3840203214,1,1⟩],
  [⟨2,214,165,8520,3267544366,4,1⟩],
  [⟨2,214,231,8520,4028713374,4,1⟩],
  [⟨3,214,297,8520,4816947065,1,4⟩],
  [⟨3,214,363,8520,5637631235,1,4⟩],
  [⟨3,214,429,8520,6495611781,1,4⟩],
  [⟨4,213,495,8480,7375162646,1,5⟩,⟨214,214,8520,8520,10858094463,1,1⟩]]
theorem home3_ok : scanChunk liftSide false 11 3 home3 = true := by decide +kernel
def home11 : List (List Window) := [
  [⟨4,209,561,8320,8223568115,1,5⟩,⟨210,214,8360,8520,12147067900,1,1⟩],
  [⟨4,205,627,8160,9091857913,4,5⟩,⟨206,214,8200,8520,13481106038,1,1⟩],
  [⟨5,203,693,8080,10041332750,4,5⟩,⟨204,214,8120,8520,14863631534,1,1⟩],
  [⟨5,214,759,8520,19215182776,1,1⟩],
  [⟨5,214,825,8520,22941308616,1,1⟩],
  [⟨6,214,891,8520,24904003543,1,1⟩],
  [⟨6,214,957,8520,26938240699,1,1⟩],
  [⟨6,214,1023,8520,29046728058,4,1⟩]]
theorem home11_ok : scanChunk liftSide false 19 11 home11 = true := by decide +kernel
def home19 : List (List Window) := [
  [⟨7,214,1089,8520,31231920708,4,1⟩],
  [⟨7,214,1155,8520,33496036902,4,1⟩],
  [⟨7,214,1221,8520,35841074355,4,1⟩],
  [⟨8,214,1287,8520,38268826458,4,1⟩],
  [⟨8,214,1353,8520,40780898141,4,1⟩],
  [⟨8,214,1419,8520,43378721177,4,1⟩],
  [⟨9,214,1485,8520,46063568770,4,1⟩],
  [⟨9,214,1551,8520,48836569328,4,1⟩]]
theorem home19_ok : scanChunk liftSide false 27 19 home19 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨9,214,1617,8520,51698719350,4,1⟩],
  [⟨10,214,1683,8520,54650895407,4,1⟩],
  [⟨10,214,1749,8520,57693865207,4,1⟩],
  [⟨10,214,1815,8520,64874918045,4,1⟩],
  [⟨11,214,1881,8520,68266077195,4,1⟩],
  [⟨11,214,1947,8520,71752848640,4,1⟩],
  [⟨11,214,2013,8520,75335738035,4,1⟩],
  [⟨12,214,2079,8520,79015178833,4,1⟩]]
theorem home27_ok : scanChunk liftSide false 35 27 home27 = true := by decide +kernel
def home35 : List (List Window) := [
  [⟨12,214,2145,8520,82791538873,4,1⟩],
  [⟨12,214,2211,8520,86665126375,4,1⟩],
  [⟨13,214,2277,8520,90636195371,4,1⟩],
  [⟨13,214,2343,8520,94704950635,4,1⟩],
  [⟨13,214,2409,8520,98871552137,5,1⟩],
  [⟨14,214,2475,8520,103136119076,5,1⟩],
  [⟨14,214,2541,8520,107498733524,5,1⟩],
  [⟨14,214,2607,8520,111959443714,5,1⟩]]
theorem home35_ok : scanChunk liftSide false 43 35 home35 = true := by decide +kernel
def home43 : List (List Window) := [
  [⟨15,214,2673,8520,116518267012,5,1⟩],
  [⟨15,214,2739,8520,121175192599,5,1⟩],
  [⟨15,214,2805,8520,125930183889,5,1⟩],
  [⟨16,214,2871,8520,130783180721,5,1⟩],
  [⟨16,214,2937,8520,135734101322,5,1⟩],
  [⟨16,214,3003,8520,140782844097,5,1⟩],
  [⟨17,214,3069,8520,145929289235,5,1⟩],
  [⟨17,214,3135,8520,151173300162,5,1⟩]]
theorem home43_ok : scanChunk liftSide false 51 43 home43 = true := by decide +kernel
def home51 : List (List Window) := [
  [⟨17,214,3201,8520,160175303836,5,1⟩],
  [⟨18,214,3267,8520,165719356637,5,1⟩],
  [⟨18,214,3333,8520,171362148523,5,1⟩],
  [⟨18,214,3399,8520,177103491777,6,1⟩],
  [⟨19,214,3465,8520,182943186677,6,1⟩],
  [⟨19,214,3531,8520,188881022342,6,1⟩],
  [⟨19,214,3597,8520,194916777501,6,1⟩],
  [⟨20,214,3663,8520,201050221184,6,1⟩]]
theorem home51_ok : scanChunk liftSide false 59 51 home51 = true := by decide +kernel
def home59 : List (List Window) := [
  [⟨20,214,3729,8520,207281113361,6,1⟩],
  [⟨20,214,3795,8520,213609205517,6,1⟩],
  [⟨21,214,3861,8520,220034241173,6,1⟩],
  [⟨21,214,3927,8520,226555956369,6,1⟩],
  [⟨21,214,3993,8520,233174080093,6,1⟩],
  [⟨22,214,4059,8520,239888334679,6,1⟩],
  [⟨22,214,4125,8520,246698436173,7,1⟩],
  [⟨22,214,4191,8520,253604094657,7,1⟩]]
theorem home59_ok : scanChunk liftSide false 67 59 home59 = true := by decide +kernel
def home67 : List (List Window) := [
  [⟨23,214,4257,8520,260605014551,7,1⟩],
  [⟨23,214,4323,8520,267700894892,7,1⟩],
  [⟨23,214,4389,8520,274891429581,7,1⟩],
  [⟨24,214,4455,8520,282176307616,7,1⟩],
  [⟨24,214,4521,8520,289555213298,7,1⟩],
  [⟨24,214,4587,8520,297027826429,8,1⟩],
  [⟨25,214,4653,8520,304593822481,8,1⟩],
  [⟨25,214,4719,8520,312252872766,8,1⟩]]
theorem home67_ok : scanChunk liftSide false 75 67 home67 = true := by decide +kernel
def home75 : List (List Window) := [
  [⟨25,214,4785,8520,320004644573,8,1⟩],
  [⟨26,214,4851,8520,327848801311,8,1⟩],
  [⟨26,214,4917,8520,335785002631,9,1⟩],
  [⟨26,214,4983,8520,343812904536,9,1⟩],
  [⟨27,214,5049,8520,351932159489,9,1⟩],
  [⟨27,214,5115,8520,360142416504,10,1⟩],
  [⟨27,214,5181,8520,368443321239,10,1⟩],
  [⟨28,214,5247,8520,376834516068,10,1⟩]]
theorem home75_ok : scanChunk liftSide false 83 75 home75 = true := by decide +kernel
def home83 : List (List Window) := [
  [⟨28,214,5313,8520,385315640160,11,1⟩],
  [⟨28,214,5379,8520,393886329544,11,1⟩],
  [⟨29,214,5445,8520,403325760840,11,1⟩],
  [⟨29,214,5511,8520,412089852924,12,1⟩],
  [⟨29,214,5577,8520,420942551333,13,1⟩]]
theorem home83_ok : scanChunk liftSide false 88 83 home83 = true := by decide +kernel
def home : List (List Window) := (home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++[])))))))))))
def far3 : List (List Window) := [
  [⟨1,107,0,0,0,0,0⟩],
  [⟨2,107,0,0,0,0,0⟩],
  [⟨2,107,0,0,0,0,0⟩],
  [⟨2,107,0,0,0,0,0⟩],
  [⟨3,107,0,0,0,0,0⟩],
  [⟨3,107,0,0,0,0,0⟩],
  [⟨3,107,0,0,0,0,0⟩],
  [⟨4,107,0,0,0,0,0⟩]]
theorem far3_ok : scanChunk liftSide true 11 3 far3 = true := by decide +kernel
def far11 : List (List Window) := [
  [⟨4,107,0,0,0,0,0⟩],
  [⟨4,107,0,0,0,0,0⟩],
  [⟨5,107,0,0,0,0,0⟩],
  [⟨5,107,0,0,0,0,0⟩],
  [⟨5,107,0,0,0,0,0⟩],
  [⟨6,107,0,0,0,0,0⟩],
  [⟨6,107,0,0,0,0,0⟩],
  [⟨6,107,0,0,0,0,0⟩]]
theorem far11_ok : scanChunk liftSide true 19 11 far11 = true := by decide +kernel
def far19 : List (List Window) := [
  [⟨7,107,0,0,0,0,0⟩],
  [⟨7,107,0,0,0,0,0⟩],
  [⟨7,107,0,0,0,0,0⟩],
  [⟨8,107,0,0,0,0,0⟩],
  [⟨8,107,0,0,0,0,0⟩],
  [⟨8,107,0,0,0,0,0⟩],
  [⟨9,107,0,0,0,0,0⟩],
  [⟨9,107,0,0,0,0,0⟩]]
theorem far19_ok : scanChunk liftSide true 27 19 far19 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨9,107,0,0,0,0,0⟩],
  [⟨10,107,0,0,0,0,0⟩],
  [⟨10,107,0,0,0,0,0⟩],
  [⟨10,107,1815,4240,26158249471,1,1⟩],
  [⟨11,107,1881,4240,27368153860,1,1⟩],
  [⟨11,107,1947,4240,28604575844,1,1⟩],
  [⟨11,107,2013,4240,29867680915,1,1⟩],
  [⟨12,107,2079,4240,31157606147,1,1⟩]]
theorem far27_ok : scanChunk liftSide true 35 27 far27 = true := by decide +kernel
def far35 : List (List Window) := [
  [⟨12,107,2145,4240,32474461861,1,1⟩],
  [⟨12,107,2211,4240,33818333195,1,1⟩],
  [⟨13,107,2277,4240,35189281592,1,1⟩],
  [⟨13,107,2343,4240,36587346197,1,1⟩],
  [⟨13,107,2409,4240,38012545175,1,1⟩],
  [⟨14,107,2475,4240,39464876945,1,1⟩],
  [⟨14,107,2541,4240,40944321333,1,1⟩],
  [⟨14,107,2607,4240,42450840653,1,1⟩]]
theorem far35_ok : scanChunk liftSide true 43 35 far35 = true := by decide +kernel
def far43 : List (List Window) := [
  [⟨15,107,2673,4240,43984380714,1,1⟩]]
theorem far43_ok : scanChunk liftSide true 44 43 far43 = true := by decide +kernel
def far : List (List Window) := (far3++(far11++(far19++(far27++(far35++(far43++[]))))))
theorem coverage : scans liftSide home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin (M:=[]) home83_ok (by decide +kernel))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin (M:=[]) far43_ok (by decide +kernel)))))))⟩
theorem valid : liftSide.Checked := by
  have h := coverage
  let W := liftSide
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PassliftSide

end Aster71.Tests
end
end AgMerge_LiftCases

section AgMerge_Grid00
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box3_29 : Contact.GridCertificate 132040 29 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨787,592,900,11,5549565,57506078005⟩,
    ⟨787,592,869,9,5707296,62057126796⟩]) (by decide +kernel)
theorem box3_41 : Contact.GridCertificate 132040 41 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨1416,1065,1615,14,7847532,823890512075⟩]) (by decide +kernel)
theorem box4_26 : Contact.GridCertificate 132040 26 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨3531,2655,4019,56,4592416,21731425354669⟩,
    ⟨787,592,895,11,5350590,58020112054⟩]) (by decide +kernel)
theorem box4_36 : Contact.GridCertificate 132040 36 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨829,624,929,9,6830389,86003617231⟩,
    ⟨829,624,928,8,7134120,94153160517⟩]) (by decide +kernel)
theorem box5_27 : Contact.GridCertificate 132040 27 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[⟨766,504,846,11,4771788,36370331232⟩,
    ⟨766,504,829,9,5707296,40134938182⟩]) (by decide +kernel)
theorem box5_37 : Contact.GridCertificate 132040 37 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[⟨602,453,652,6,6786447,23748004129⟩,
    ⟨602,453,642,5,7490826,26278139826⟩]) (by decide +kernel)
theorem box6_24 : Contact.GridCertificate 132040 24 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[⟨1533,1005,1620,24,3667200,510810234212⟩,
    ⟨686,452,725,9,4623831,23078724133⟩,
    ⟨688,453,737,8,5350590,26292275789⟩]) (by decide +kernel)
theorem box6_33 : Contact.GridCertificate 132040 33 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[⟨766,504,858,9,6093952,45446418312⟩,
    ⟨766,504,811,7,6955767,47591342732⟩]) (by decide +kernel)
theorem box7_34 : Contact.GridCertificate 132040 34 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[⟨883,621,979,10,6079979,96559674881⟩,
    ⟨808,532,860,7,7312473,63875251025⟩]) (by decide +kernel)
theorem box8_27 : Contact.GridCertificate 132040 27 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[⟨1169,615,1158,14,3770244,118327912029⟩,
    ⟨1173,617,1169,14,3889294,121999142074⟩,
    ⟨1107,623,1138,13,4517795,121963013506⟩,
    ⟨687,453,714,7,5715173,28380422688⟩,
    ⟨829,624,885,8,6242355,90031024018⟩]) (by decide +kernel)
theorem box8_31 : Contact.GridCertificate 132040 31 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[⟨766,504,810,9,4939216,41820821620⟩,
    ⟨766,504,811,9,4959010,41949005810⟩,
    ⟨726,478,772,7,6517793,39032667939⟩,
    ⟨726,478,763,6,6955767,42354519502⟩]) (by decide +kernel)
theorem box11_6 : Contact.GridCertificate 132040 6 11 (Raw.primary.price 11) :=
  grid_sound (xs:=[⟨1759,637,1400,19,958078,209610425969⟩,
    ⟨1598,592,1315,17,1368195,161514222175⟩,
    ⟨1597,592,1316,17,1379485,161816329742⟩,
    ⟨1873,693,1549,19,1536873,311897450819⟩,
    ⟨1871,693,1552,19,1575777,313387492005⟩,
    ⟨1596,591,1334,16,1696274,169319704067⟩,
    ⟨1596,591,1337,16,1724092,170258616213⟩,
    ⟨1597,592,1346,16,1791728,173631953742⟩,
    ⟨1790,676,1514,18,1859329,286019412246⟩,
    ⟨1573,604,1338,16,1904881,177433018847⟩,
    ⟨1884,731,1606,19,1957826,376059810471⟩,
    ⟨1882,731,1609,19,1999892,377787049268⟩,
    ⟨1883,731,1616,19,2054599,381854540829⟩,
    ⟨1882,731,1619,19,2084777,383597969851⟩,
    ⟨1884,732,1625,19,2118359,388107821883⟩,
    ⟨1883,732,1627,19,2134164,389278390699⟩,
    ⟨2071,819,1794,21,2190341,591464852833⟩,
    ⟨1754,706,1527,18,2221119,316540360039⟩,
    ⟨2042,819,1781,21,2254054,580745785783⟩,
    ⟨2071,830,1807,21,2290073,617494126480⟩,
    ⟨1875,760,1639,19,2319018,425425577401⟩,
    ⟨2062,837,1809,21,2372143,629017527232⟩,
    ⟨1943,799,1713,20,2414804,512055472346⟩,
    ⟨2036,837,1801,21,2458259,621936313248⟩,
    ⟨1807,732,1592,18,2470937,376055057762⟩,
    ⟨2052,857,1819,21,2523264,667017306602⟩,
    ⟨1808,732,1601,18,2561488,381287191400⟩,
    ⟨2022,858,1807,21,2609806,657342092052⟩,
    ⟨2016,857,1807,21,2644903,655772769487⟩,
    ⟨1752,757,1572,18,2705224,388600347979⟩,
    ⟨1912,840,1727,20,2764667,574871127959⟩,
    ⟨1750,771,1584,18,2848574,410367438421⟩,
    ⟨1752,772,1597,18,2974615,419731777250⟩,
    ⟨1750,771,1598,18,2998188,419279575976⟩,
    ⟨1719,814,1276,0,3032001,454812915519⟩]) (by decide +kernel)
end Aster71.Biv
end
end AgMerge_Grid00

section AgMerge_Grid04
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box3_18 : Contact.GridCertificate 132040 18 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨7600,5074,8683,182,2996221,244489862304562⟩,
    ⟨1000,658,1143,20,3745413,81035749371⟩]) (by decide +kernel)
theorem box3_23 : Contact.GridCertificate 132040 23 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨635,478,704,11,4054745,18723210300⟩,
    ⟨635,478,720,10,4637178,21299604813⟩]) (by decide +kernel)
theorem box3_32 : Contact.GridCertificate 132040 32 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨635,478,728,8,6242355,26706505860⟩]) (by decide +kernel)
theorem box3_38 : Contact.GridCertificate 132040 38 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨1142,859,1278,12,7043955,313043213338⟩,
    ⟨1142,859,1290,11,7312473,344412552136⟩]) (by decide +kernel)
theorem box3_45 : Contact.GridCertificate 132040 45 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨1663,1251,1893,15,8560944,1702057984029⟩]) (by decide +kernel)
theorem box4_18 : Contact.GridCertificate 132040 18 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨3433,2259,3692,76,2700755,9531219959934⟩,
    ⟨688,453,740,13,3333883,17095180376⟩,
    ⟨688,453,762,12,3923766,19490174421⟩]) (by decide +kernel)
theorem box4_30 : Contact.GridCertificate 132040 30 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨602,453,687,8,5759411,20910931034⟩,
    ⟨602,453,679,7,6064002,22468392372⟩]) (by decide +kernel)
theorem box4_40 : Contact.GridCertificate 132040 40 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨923,694,1033,9,7625420,144601701646⟩,
    ⟨923,694,1033,8,7847532,158943502148⟩]) (by decide +kernel)
theorem box5_31 : Contact.GridCertificate 132040 31 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[⟨635,478,716,8,5822801,27045191165⟩,
    ⟨635,478,707,7,6420708,28913021233⟩]) (by decide +kernel)
theorem box6_27 : Contact.GridCertificate 132040 27 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[⟨726,478,782,10,4566243,29478274177⟩,
    ⟨726,478,779,8,5885649,34238416862⟩]) (by decide +kernel)
theorem box6_37 : Contact.GridCertificate 132040 37 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[⟨923,694,1042,10,6777903,141963304423⟩,
    ⟨923,694,994,8,7669179,149607954856⟩]) (by decide +kernel)
theorem box7_26 : Contact.GridCertificate 132040 26 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[⟨1382,811,1443,19,4008491,293380614127⟩,
    ⟨1387,811,1450,19,4042422,296960060437⟩,
    ⟨726,478,782,9,5116770,32725931071⟩,
    ⟨726,478,753,7,5885649,35663721558⟩]) (by decide +kernel)
theorem box11_5 : Contact.GridCertificate 132040 5 11 (Raw.primary.price 11) :=
  grid_sound (xs:=[⟨1684,623,1365,18,1197625,191312548406⟩,
    ⟨1682,623,1367,18,1226322,192005372633⟩,
    ⟨1435,532,1182,15,1421092,105711986016⟩,
    ⟨1434,531,1185,15,1447756,106027664784⟩,
    ⟨1953,731,1623,20,1589070,380112502452⟩,
    ⟨1951,731,1625,20,1617748,381263600817⟩,
    ⟨1953,732,1641,20,1732784,391555567107⟩,
    ⟨1951,731,1643,20,1755302,391760501597⟩,
    ⟨1436,531,1207,14,1804625,112986800662⟩,
    ⟨1435,531,1210,14,1842699,113678282102⟩,
    ⟨1765,676,1503,18,1923320,280839075157⟩,
    ⟨2066,802,1763,21,1970252,544752919577⟩,
    ⟨1712,693,1474,18,2009046,280020839615⟩,
    ⟨1714,693,1480,18,2051994,282848898853⟩,
    ⟨1713,693,1483,18,2081184,284260349944⟩,
    ⟨1712,693,1483,18,2085684,284255061320⟩,
    ⟨1874,743,1618,19,2138554,394817956414⟩,
    ⟨1741,707,1512,18,2174855,309680048011⟩,
    ⟨1861,743,1616,19,2208935,393536939304⟩,
    ⟨1570,629,1365,16,2211245,200969604782⟩,
    ⟨1751,705,1528,18,2255027,316168842888⟩,
    ⟨2027,819,1774,21,2286695,574981523798⟩,
    ⟨1777,721,1552,18,2306943,342955161161⟩,
    ⟨1675,682,1467,17,2343038,274008888508⟩,
    ⟨2046,837,1800,21,2399908,621157200807⟩,
    ⟨2034,837,1796,21,2437807,617638998885⟩,
    ⟨1874,771,1656,19,2491724,448519121167⟩,
    ⟨1874,771,1657,19,2501652,449183094501⟩,
    ⟨1876,772,1665,19,2565821,455660876688⟩,
    ⟨1937,816,1733,20,2644455,548431820442⟩,
    ⟨1940,837,1742,20,2717904,583501202082⟩,
    ⟨1343,592,1215,14,2775373,140852217566⟩,
    ⟨1343,592,1221,14,2853648,142553977905⟩]) (by decide +kernel)
theorem box12_4 : Contact.GridCertificate 132040 4 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[⟨1223,452,988,12,1273902,57167169949⟩,
    ⟨1221,452,989,12,1300613,57309252568⟩,
    ⟨1619,589,1328,15,1597867,180133449432⟩,
    ⟨1223,452,1014,11,1811759,62185431137⟩,
    ⟨1223,453,1027,11,1991537,64429094704⟩,
    ⟨1221,452,1030,11,2041670,64629194323⟩,
    ⟨1560,621,1339,15,2193481,202089531132⟩,
    ⟨1561,621,1341,15,2206021,202838501966⟩,
    ⟨1179,477,1017,11,2338223,69153015276⟩,
    ⟨1178,477,1020,11,2395698,69653150624⟩,
    ⟨1312,531,1141,12,2533530,109291933289⟩,
    ⟨1312,531,1143,12,2563116,109763955672⟩,
    ⟨1558,622,1365,14,2712879,217761634110⟩,
    ⟨1560,621,1378,14,2847529,222191671307⟩,
    ⟨1558,622,1378,14,2853648,222875135109⟩]) (by decide +kernel)
end Aster71.Biv
end
end AgMerge_Grid04

section AgMerge_Grid05
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box3_19 : Contact.GridCertificate 132040 19 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨1204,906,1393,28,3244701,213355651091⟩,
    ⟨1204,906,1380,23,3923766,241836404551⟩]) (by decide +kernel)
theorem box3_24 : Contact.GridCertificate 132040 24 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨602,453,678,10,4442738,16257562743⟩,
    ⟨602,453,676,9,4815531,17514952863⟩]) (by decide +kernel)
theorem box3_34 : Contact.GridCertificate 132040 34 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨923,694,1058,11,6599061,126106473815⟩]) (by decide +kernel)
theorem box4_19 : Contact.GridCertificate 132040 19 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨1376,906,1508,29,3055430,267259647081⟩,
    ⟨601,452,677,11,3957237,15338098671⟩,
    ⟨602,453,651,9,4102119,16316086018⟩]) (by decide +kernel)
theorem box4_21 : Contact.GridCertificate 132040 21 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨688,453,762,13,3594115,18514848387⟩,
    ⟨688,453,769,11,4458825,21399260981⟩]) (by decide +kernel)
theorem box4_31 : Contact.GridCertificate 132040 31 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨787,592,888,10,5869943,62016404525⟩,
    ⟨787,592,886,9,6242355,66923786479⟩]) (by decide +kernel)
theorem box4_41 : Contact.GridCertificate 132040 41 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨923,694,1055,9,8025885,152587975583⟩]) (by decide +kernel)
theorem box4_42 : Contact.GridCertificate 132040 42 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨923,694,1061,9,8146369,155050583796⟩,
    ⟨923,694,1011,7,8204238,168358844732⟩]) (by decide +kernel)
theorem box5_32 : Contact.GridCertificate 132040 32 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[⟨670,504,737,8,5790728,32881956460⟩,
    ⟨670,504,730,7,6599061,35503382163⟩]) (by decide +kernel)
theorem box6_28 : Contact.GridCertificate 132040 28 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[⟨808,532,884,11,4833259,47609784872⟩,
    ⟨808,532,879,9,6064002,54179531435⟩]) (by decide +kernel)
theorem box6_38 : Contact.GridCertificate 132040 38 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[⟨923,694,1047,10,6840675,144012324113⟩,
    ⟨923,694,1017,8,7847532,158355568060⟩]) (by decide +kernel)
theorem box7_27 : Contact.GridCertificate 132040 27 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[⟨1281,732,1344,17,4238340,211709725068⟩,
    ⟨688,453,738,8,5461783,27284905929⟩,
    ⟨688,453,730,7,6064002,29194434071⟩]) (by decide +kernel)
theorem box12_5 : Contact.GridCertificate 132040 5 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[⟨1222,453,997,12,1377166,58688179835⟩,
    ⟨1566,589,1296,15,1665650,169504911695⟩,
    ⟨1436,531,1197,13,1880831,119982414836⟩,
    ⟨1434,531,1200,13,1934652,120722863075⟩,
    ⟨1358,503,1145,12,2096605,99631180359⟩,
    ⟨1360,504,1157,12,2228521,102593358755⟩,
    ⟨1359,504,1160,12,2268781,103245097838⟩,
    ⟨1384,562,1200,13,2415205,133999354688⟩,
    ⟨1383,560,1203,13,2458148,133922615747⟩,
    ⟨1314,531,1147,12,2596561,110719931317⟩,
    ⟨1312,531,1148,12,2630952,110952230733⟩,
    ⟨1506,621,1332,14,2771198,204222016227⟩,
    ⟨1504,622,1332,14,2790334,204840352250⟩,
    ⟨1502,623,1342,14,2922643,209249220142⟩,
    ⟨1443,655,1309,14,3032001,216469422447⟩]) (by decide +kernel)
theorem box12_13 : Contact.GridCertificate 132040 13 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[⟨1223,453,1037,11,2025147,65997324350⟩,
    ⟨1213,461,1030,11,2132136,67015857446⟩,
    ⟨1332,510,1134,12,2204224,99810030885⟩,
    ⟨1321,510,1134,12,2301947,99798755554⟩,
    ⟨1216,479,1048,11,2375748,75127134161⟩,
    ⟨1331,520,1151,12,2441083,107381489245⟩,
    ⟨1326,531,1152,12,2510681,111968129639⟩,
    ⟨1310,532,1145,12,2572935,110670518874⟩,
    ⟨1308,531,1145,12,2590999,110269528565⟩,
    ⟨1310,531,1150,12,2634759,111462198578⟩,
    ⟨1309,532,1152,12,2658923,112343302385⟩,
    ⟨1333,541,1171,12,2713589,120832372829⟩,
    ⟨1227,497,1080,11,2741399,86818644259⟩,
    ⟨1223,497,1080,11,2781820,86811484323⟩,
    ⟨1440,584,1276,13,2848541,167937362277⟩,
    ⟨1243,504,1101,11,2886111,93554793509⟩,
    ⟨1223,508,1088,11,2930195,92233197651⟩,
    ⟨1311,553,1175,12,3010052,127086583350⟩,
    ⟨1240,518,1109,11,3084228,100466694574⟩,
    ⟨1319,565,1189,12,3153528,136477674733⟩,
    ⟨1205,531,1092,11,3232698,101483809004⟩,
    ⟨1207,532,1102,11,3386331,104167961159⟩,
    ⟨1178,560,1089,11,3535756,111954330338⟩,
    ⟨1176,560,1091,11,3602005,112447218168⟩,
    ⟨1177,561,1106,11,3852515,116685050541⟩,
    ⟨1177,561,1123,11,4107880,121113190655⟩,
    ⟨988,658,1001,11,4407894,123095375651⟩,
    ⟨1179,478,1099,9,4458825,91556850935⟩]) (by decide +kernel)
end Aster71.Biv
end
end AgMerge_Grid05

section AgMerge_Grid06
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box3_20 : Contact.GridCertificate 132040 20 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨1204,906,1388,26,3496261,224316567907⟩,
    ⟨1204,906,1378,22,4102119,250433533108⟩]) (by decide +kernel)
theorem box3_25 : Contact.GridCertificate 132040 25 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨635,478,711,10,4635460,20774244824⟩,
    ⟨635,478,710,9,4993884,22491308498⟩]) (by decide +kernel)
theorem box3_35 : Contact.GridCertificate 132040 35 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨875,658,996,10,6777414,103654520494⟩]) (by decide +kernel)
theorem box4_20 : Contact.GridCertificate 132040 20 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨948,624,1045,19,3303756,63265835621⟩,
    ⟨4624,3477,5406,86,4180062,59314817155484⟩,
    ⟨4624,3477,5176,73,4280472,60687605342505⟩]) (by decide +kernel)
theorem box4_22 : Contact.GridCertificate 132040 22 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨726,478,796,13,3716521,23335565891⟩,
    ⟨726,478,806,11,4637178,27260011823⟩]) (by decide +kernel)
theorem box4_32 : Contact.GridCertificate 132040 32 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨746,561,833,9,6050819,50793638285⟩,
    ⟨746,561,832,8,6420708,55521876822⟩]) (by decide +kernel)
theorem box5_23 : Contact.GridCertificate 132040 23 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[⟨725,478,786,12,3840752,25107215604⟩,
    ⟨726,478,799,10,4993884,29783022730⟩]) (by decide +kernel)
theorem box5_33 : Contact.GridCertificate 132040 33 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[⟨1577,1186,1770,19,5974863,1076815121163⟩,
    ⟨688,453,750,7,6777414,29828651722⟩]) (by decide +kernel)
theorem box6_29 : Contact.GridCertificate 132040 29 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[⟨766,504,837,10,5062703,39417652951⟩,
    ⟨766,504,826,8,6242355,44825572573⟩]) (by decide +kernel)
theorem box7_28 : Contact.GridCertificate 132040 28 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[⟨766,502,813,10,4525917,37589196995⟩,
    ⟨764,503,816,10,4599972,38098589693⟩,
    ⟨705,531,773,8,5975514,43515716473⟩,
    ⟨707,532,765,7,6242355,46943428129⟩]) (by decide +kernel)
theorem box7_30 : Contact.GridCertificate 132040 30 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[⟨808,532,877,10,5169670,51735929732⟩,
    ⟨808,532,871,8,6599061,59474351302⟩]) (by decide +kernel)
theorem box11_4 : Contact.GridCertificate 132040 4 11 (Raw.primary.price 11) :=
  grid_sound (xs:=[⟨1409,473,1131,14,1066715,78529261255⟩,
    ⟨1410,478,1135,14,1139384,80623536705⟩,
    ⟨1974,729,1621,21,1359904,372667537905⟩,
    ⟨1976,732,1627,21,1394285,378791552662⟩,
    ⟨1977,730,1631,20,1507961,383873846620⟩,
    ⟨1976,732,1636,20,1557302,388689920274⟩,
    ⟨1949,721,1631,20,1665639,375328041718⟩,
    ⟨1976,732,1654,20,1704703,399317102256⟩,
    ⟨1514,561,1273,15,1789039,139684915727⟩,
    ⟨1514,561,1275,15,1807344,140225264902⟩,
    ⟨1436,531,1211,14,1847286,113908857989⟩,
    ⟨1429,531,1209,14,1878556,113438078818⟩,
    ⟨1402,533,1192,14,1918002,110280441460⟩,
    ⟨1941,769,1662,20,1987812,442217450881⟩,
    ⟨1936,767,1662,20,2022834,440035381206⟩,
    ⟨1941,769,1674,20,2089881,450130438392⟩,
    ⟨1943,768,1682,20,2139213,454349350788⟩,
    ⟨1941,772,1685,20,2176369,460787155166⟩,
    ⟨1558,630,1356,16,2215544,198264612492⟩,
    ⟨1560,629,1360,16,2240502,199114601808⟩,
    ⟨1555,629,1358,16,2252902,198373844354⟩,
    ⟨1668,671,1457,17,2283243,261217336506⟩,
    ⟨1673,682,1464,17,2333371,272609200615⟩,
    ⟨1663,684,1460,17,2365127,272251446211⟩,
    ⟨1801,763,1593,19,2404438,399010702623⟩,
    ⟨1808,732,1588,18,2435829,373713808198⟩,
    ⟨1810,732,1594,18,2488554,377195122630⟩,
    ⟨1808,732,1599,18,2556432,380079811870⟩,
    ⟨1703,694,1512,17,2606331,305296271808⟩,
    ⟨1714,694,1525,17,2644678,311844207086⟩,
    ⟨1714,694,1271,0,2675295,312345407281⟩]) (by decide +kernel)
theorem box12_7 : Contact.GridCertificate 132040 7 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[⟨1360,503,1122,13,1596390,92793813578⟩,
    ⟨1358,503,1124,13,1628167,93200453232⟩,
    ⟨1434,531,1194,13,1860750,119243128615⟩,
    ⟨1434,531,1197,13,1897389,119983834720⟩,
    ⟨1434,534,1211,13,2060117,124750248717⟩,
    ⟨1360,504,1154,12,2190084,101946076595⟩,
    ⟨1358,503,1157,12,2235276,102218136480⟩,
    ⟨1180,477,1019,11,2345854,69499017013⟩,
    ⟨1178,477,1021,11,2396355,69831261896⟩,
    ⟨1313,531,1141,12,2514064,109304705174⟩,
    ⟨1312,531,1143,12,2554642,109775118373⟩,
    ⟨1312,531,1152,12,2676950,111913510947⟩,
    ⟨1312,531,1154,12,2701842,112391327552⟩,
    ⟨1118,453,986,10,2803696,60076115249⟩,
    ⟨1116,452,988,10,2849266,60114341437⟩,
    ⟨1243,504,1104,11,2976981,94152703902⟩,
    ⟨1242,503,1107,11,3025745,94411634097⟩,
    ⟨1397,623,1264,13,3178862,185901105605⟩,
    ⟨1397,623,1279,13,3388707,191335377463⟩]) (by decide +kernel)
end Aster71.Biv
end
end AgMerge_Grid06

section AgMerge_Grid07
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box3_21 : Contact.GridCertificate 132040 21 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨1204,906,1394,25,3689730,234459302378⟩,
    ⟨1204,906,1379,21,4280472,261128715510⟩]) (by decide +kernel)
theorem box3_26 : Contact.GridCertificate 132040 26 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨602,453,670,9,4833540,17229079029⟩,
    ⟨602,453,669,8,5172237,18839019020⟩]) (by decide +kernel)
theorem box3_36 : Contact.GridCertificate 132040 36 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[⟨973,732,1115,11,6955767,163531968014⟩]) (by decide +kernel)
theorem box4_23 : Contact.GridCertificate 132040 23 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨1649,1226,1916,31,4067855,921327667009⟩,
    ⟨1663,1251,1908,26,4815531,1088203291540⟩]) (by decide +kernel)
theorem box4_33 : Contact.GridCertificate 132040 33 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[⟨602,453,675,7,6385789,22300206997⟩,
    ⟨602,453,668,6,6599061,24482178301⟩]) (by decide +kernel)
theorem box5_24 : Contact.GridCertificate 132040 24 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[⟨688,453,750,11,4063848,21102979836⟩,
    ⟨688,453,752,9,5172237,24540163152⟩]) (by decide +kernel)
theorem box5_34 : Contact.GridCertificate 132040 34 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[⟨707,532,793,8,6479558,44816120922⟩,
    ⟨707,532,785,7,6955767,48337710677⟩]) (by decide +kernel)
theorem box6_30 : Contact.GridCertificate 132040 30 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[⟨726,478,784,9,5208674,32071432108⟩,
    ⟨726,478,809,8,6420708,37715874918⟩]) (by decide +kernel)
theorem box7_29 : Contact.GridCertificate 132040 29 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[⟨948,624,1010,12,4766843,92365711715⟩,
    ⟨973,732,1084,11,6261191,166222781918⟩,
    ⟨973,732,1046,9,6420708,177059005385⟩]) (by decide +kernel)
theorem box7_31 : Contact.GridCertificate 132040 31 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[⟨766,504,827,9,5427876,42646689854⟩,
    ⟨766,504,808,7,6777414,48177972444⟩]) (by decide +kernel)
theorem box12_6 : Contact.GridCertificate 132040 6 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[⟨1434,531,1181,14,1510557,114016772716⟩,
    ⟨1514,560,1257,14,1778931,146138910315⟩,
    ⟨1512,560,1259,14,1816021,146711050540⟩,
    ⟨1514,561,1276,14,1966441,152135288134⟩,
    ⟨1513,561,1277,14,1980005,152426968672⟩,
    ⟨1515,589,1288,14,2144046,170191649599⟩,
    ⟨1513,590,1288,14,2162534,170721983909⟩,
    ⟨1514,589,1302,14,2313719,174773281989⟩,
    ⟨1513,590,1303,14,2334845,175652340556⟩,
    ⟨1313,531,1136,12,2436503,108126030744⟩,
    ⟨1312,531,1139,12,2497844,108827513792⟩,
    ⟨1313,531,1149,12,2631402,111196724425⟩,
    ⟨1118,453,982,10,2745577,59477132013⟩,
    ⟨1116,452,985,10,2813930,59665443997⟩,
    ⟨1460,591,1296,13,2964500,178544764332⟩,
    ⟨1462,592,1308,13,3091468,183234886675⟩,
    ⟨1460,591,1311,13,3136434,183648184255⟩,
    ⟨1384,657,1262,13,3210354,205456332356⟩]) (by decide +kernel)
theorem box12_12 : Contact.GridCertificate 132040 12 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[⟨1219,448,1030,11,1758463,63607192963⟩,
    ⟨1223,453,1032,11,2035494,65214811671⟩,
    ⟨1377,497,1162,12,2099142,101063122352⟩,
    ⟨1360,504,1156,12,2201748,102391546668⟩,
    ⟨1283,511,1106,12,2292802,94125782727⟩,
    ⟨1192,476,1030,11,2351035,71115218205⟩,
    ⟨1189,479,1030,11,2387957,71955068927⟩,
    ⟨1191,478,1034,11,2416742,72362963019⟩,
    ⟨1318,531,1144,12,2479429,110046470145⟩,
    ⟨1314,532,1146,12,2553159,110911459185⟩,
    ⟨1299,529,1139,12,2591040,108052299404⟩,
    ⟨1314,532,1154,12,2657303,112828566100⟩,
    ⟨1316,532,1159,12,2693958,114039205154⟩,
    ⟨1219,498,1074,11,2750145,85953114266⟩,
    ⟨1234,497,1088,11,2788504,88416010604⟩,
    ⟨1248,505,1100,11,2818702,93710858358⟩,
    ⟨1244,504,1100,11,2871048,93343964740⟩,
    ⟨1239,504,1100,11,2928145,93333980274⟩,
    ⟨1285,559,1155,12,2994970,124335521749⟩,
    ⟨1282,559,1155,12,3026432,124324037180⟩,
    ⟨1283,559,1159,12,3074090,125388931518⟩,
    ⟨1280,561,1162,12,3148011,127058580153⟩,
    ⟨1279,561,1166,12,3206570,128128267198⟩,
    ⟨1207,532,1100,11,3361041,103695668907⟩,
    ⟨1175,560,1085,11,3508613,110915064518⟩,
    ⟨1178,561,1090,11,3565257,112593019639⟩,
    ⟨1178,561,1104,11,3815903,116158114242⟩,
    ⟨1178,561,1122,11,4092185,120836091494⟩,
    ⟨1045,656,1038,11,4280472,134983921143⟩]) (by decide +kernel)
end Aster71.Biv
end
end AgMerge_Grid07

section AgMerge_Arc048
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def garden (b u : ℕ) :=
  (u=3 ∧ 10≤b ∧ b≤14) ∨
  (u=4 ∧ 5≤b ∧ b≤17) ∨
  (u=5 ∧ 2≤b ∧ b≤19) ∨
  (u=6 ∧ 2≤b ∧ b≤21) ∨
  (u=7 ∧ 3≤b ∧ b≤24) ∨
  (u=8 ∧ 3≤b ∧ b≤26) ∨
  (u=9 ∧ 3≤b ∧ b≤28) ∨
  (u=10 ∧ 4≤b ∧ b≤26) ∨
  (u=11 ∧ 7≤b ∧ b≤21) ∨
  (u=12 ∧ 14≤b ∧ b≤15)

theorem routes {b u : ℕ} (p : possible broad b u) (he : u ≤ 12) :
    garden b u ∨ graphI b u (primary.price u) true ∨
      Contact.GridCertificate 132040 b u (primary.price u) := by
  obtain ⟨hl,hu,hb,hx⟩ := p
  interval_cases u
  · have hx' : broad.limit 3 = 45 := by decide +kernel
    rw [hx'] at hx
    have hm : 1 ≤ b := by omega
    by_cases h₁ : b < 10
    · right;left;interval_cases b <;> decide +kernel
    by_cases hg : 10 ≤ b ∧ b ≤ 14
    · left;unfold garden;omega
    have hbl : 14 < b := by omega
    right;right;interval_cases b
    · exact box3_15
    · exact box3_16
    · exact box3_17
    · exact box3_18
    · exact box3_19
    · exact box3_20
    · exact box3_21
    · exact box3_22
    · exact box3_23
    · exact box3_24
    · exact box3_25
    · exact box3_26
    · exact box3_27
    · exact box3_28
    · exact box3_29
    · exact box3_30
    · exact box3_31
    · exact box3_32
    · exact box3_33
    · exact box3_34
    · exact box3_35
    · exact box3_36
    · exact box3_37
    · exact box3_38
    · exact box3_39
    · exact box3_40
    · exact box3_41
    · exact box3_42
    · exact box3_43
    · exact box3_44
    · exact box3_45
  · have hx' : broad.limit 4 = 42 := by decide +kernel
    rw [hx'] at hx
    have hm : 2 ≤ b := by omega
    by_cases h₁ : b < 5
    · right;left;interval_cases b <;> decide +kernel
    by_cases hg : 5 ≤ b ∧ b ≤ 17
    · left;unfold garden;omega
    have hbl : 17 < b := by omega
    right;right;interval_cases b
    · exact box4_18
    · exact box4_19
    · exact box4_20
    · exact box4_21
    · exact box4_22
    · exact box4_23
    · exact box4_24
    · exact box4_25
    · exact box4_26
    · exact box4_27
    · exact box4_28
    · exact box4_29
    · exact box4_30
    · exact box4_31
    · exact box4_32
    · exact box4_33
    · exact box4_34
    · exact box4_35
    · exact box4_36
    · exact box4_37
    · exact box4_38
    · exact box4_39
    · exact box4_40
    · exact box4_41
    · exact box4_42
  · have hx' : broad.limit 5 = 40 := by decide +kernel
    rw [hx'] at hx
    have hm : 2 ≤ b := by omega
    by_cases hg : 2 ≤ b ∧ b ≤ 19
    · left;unfold garden;omega
    have hbl : 19 < b := by omega
    right;right;interval_cases b
    · exact box5_20
    · exact box5_21
    · exact box5_22
    · exact box5_23
    · exact box5_24
    · exact box5_25
    · exact box5_26
    · exact box5_27
    · exact box5_28
    · exact box5_29
    · exact box5_30
    · exact box5_31
    · exact box5_32
    · exact box5_33
    · exact box5_34
    · exact box5_35
    · exact box5_36
    · exact box5_37
    · exact box5_38
    · exact box5_39
    · exact box5_40
  · have hx' : broad.limit 6 = 38 := by decide +kernel
    rw [hx'] at hx
    have hm : 2 ≤ b := by omega
    by_cases hg : 2 ≤ b ∧ b ≤ 21
    · left;unfold garden;omega
    have hbl : 21 < b := by omega
    right;right;interval_cases b
    · exact box6_22
    · exact box6_23
    · exact box6_24
    · exact box6_25
    · exact box6_26
    · exact box6_27
    · exact box6_28
    · exact box6_29
    · exact box6_30
    · exact box6_31
    · exact box6_32
    · exact box6_33
    · exact box6_34
    · exact box6_35
    · exact box6_36
    · exact box6_37
    · exact box6_38
  · have hx' : broad.limit 7 = 36 := by decide +kernel
    rw [hx'] at hx
    have hm : 3 ≤ b := by omega
    by_cases hg : 3 ≤ b ∧ b ≤ 24
    · left;unfold garden;omega
    have hbl : 24 < b := by omega
    right;right;interval_cases b
    · exact box7_25
    · exact box7_26
    · exact box7_27
    · exact box7_28
    · exact box7_29
    · exact box7_30
    · exact box7_31
    · exact box7_32
    · exact box7_33
    · exact box7_34
    · exact box7_35
    · exact box7_36
  · have hx' : broad.limit 8 = 33 := by decide +kernel
    rw [hx'] at hx
    have hm : 3 ≤ b := by omega
    by_cases hg : 3 ≤ b ∧ b ≤ 26
    · left;unfold garden;omega
    have hbl : 26 < b := by omega
    right;right;interval_cases b
    · exact box8_27
    · exact box8_28
    · exact box8_29
    · exact box8_30
    · exact box8_31
    · exact box8_32
    · exact box8_33
  · have hx' : broad.limit 9 = 30 := by decide +kernel
    rw [hx'] at hx
    have hm : 3 ≤ b := by omega
    by_cases hg : 3 ≤ b ∧ b ≤ 28
    · left;unfold garden;omega
    have hbl : 28 < b := by omega
    right;right;interval_cases b
    · exact box9_29
    · exact box9_30
  · have hx' : broad.limit 10 = 26 := by decide +kernel
    rw [hx'] at hx
    have hm : 4 ≤ b := by omega
    by_cases hg : 4 ≤ b ∧ b ≤ 26
    · left;unfold garden;omega
    have hbl : 26 < b := by omega
    omega
  · have hx' : broad.limit 11 = 21 := by decide +kernel
    rw [hx'] at hx
    have hm : 4 ≤ b := by omega
    by_cases hg : 7 ≤ b ∧ b ≤ 21
    · left;unfold garden;omega
    have hbh : b < 7 := by omega
    right;right;interval_cases b
    · exact box11_4
    · exact box11_5
    · exact box11_6
  · have hx' : broad.limit 12 = 15 := by decide +kernel
    rw [hx'] at hx
    have hm : 4 ≤ b := by omega
    by_cases hg : 14 ≤ b ∧ b ≤ 15
    · left;unfold garden;omega
    have hbh : b < 14 := by omega
    right;right;interval_cases b
    · exact box12_4
    · exact box12_5
    · exact box12_6
    · exact box12_7
    · exact box12_8
    · exact box12_9
    · exact box12_10
    · exact box12_11
    · exact box12_12
    · exact box12_13
end Aster71.Tests
end
end AgMerge_Arc048

section AgMerge_Arc053
set_option autoImplicit false

section Arc053
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def nextTry (b u : ℕ) :=
  if u=3 then afterThree else if b≤6 then afterShort else if b=7 then afterMiddle else afterFour
def lastTry (_ u v : ℕ) :=
  if u+v=6 then lastSix else if u+v=7 then lastLow else if u+v=8 then lastEven else lastHigh

def endTry (V : Trial) (j : ℕ) := if V.t+j<12 then tightTen else tightTop
def pairDue (t : ℕ) : ℕ :=
  if t=6 then 21180000000000000 else if t=7 then 61400000000000000 else
  if t=8 then 101620000000000000 else 97810000000000000

theorem early {b u : ℕ} (hu : 3≤u) (hv : u≤4) (hb : b≤32) :
    graphI b u (due u) true ∨ Contact.GridCertificate 132040 b u (primary.price u) := by
  interval_cases u
  · by_cases he : b ≤ 14
    · left; interval_cases b <;> decide +kernel
    right
    interval_cases b
    · exact box3_15
    · exact box3_16
    · exact box3_17
    · exact box3_18
    · exact box3_19
    · exact box3_20
    · exact box3_21
    · exact box3_22
    · exact box3_23
    · exact box3_24
    · exact box3_25
    · exact box3_26
    · exact box3_27
    · exact box3_28
    · exact box3_29
    · exact box3_30
    · exact box3_31
    · exact box3_32
  · by_cases he : b ≤ 17
    · left; interval_cases b <;> decide +kernel
    right
    interval_cases b
    · exact box4_18
    · exact box4_19
    · exact box4_20
    · exact box4_21
    · exact box4_22
    · exact box4_23
    · exact box4_24
    · exact box4_25
    · exact box4_26
    · exact box4_27
    · exact box4_28
    · exact box4_29
    · exact box4_30
    · exact box4_31
    · exact box4_32

theorem next_checked (b u : ℕ) : (nextTry b u).Checked := by
  unfold nextTry
  split_ifs
  · exact PassafterThree.valid
  · exact PassafterShort.valid
  · exact PassafterMiddle.valid
  · exact PassafterFour.valid
theorem last_checked (b u v : ℕ) : (lastTry b u v).Checked := by
  unfold lastTry
  split_ifs
  · exact PasslastSix.valid
  · exact PasslastLow.valid
  · exact PasslastEven.valid
  · exact PasslastHigh.valid

theorem end_checked (V : Trial) (j : ℕ) : (endTry V j).Checked := by
  unfold endTry
  split
  · exact PasstightTen.valid
  · exact PasstightTop.valid

theorem end_stop (V : Trial) (j : ℕ) {b t : ℕ} (h : possible (endTry V j) b t) : False := by
  have hh : limits (endTry V j) (fun _ _ => false) = true := by
    unfold endTry
    split <;> decide +kernel
  exact Bool.false_ne_true (limits_sound hh h)

def thirdI (V : Trial) :=
  limits V (fun g j =>
    let U := endTry V j
    decide (graphI g j (V.price j) true ∨
      (U.r≤V.r+g ∧ U.t≤V.t+j ∧ U.z=75 ∧ Ahead g j (V.price j) U.z ∧
        pairDue V.t + due j + 229 + U.price (98-V.t-j) < target ∧
        g≤32 ∧ j≤12 ∧ g≤broad.limit j ∧ (j≤4 ∨ primary.price j ≤ due j))))

theorem third_ok (b u v : ℕ) : thirdI (lastTry b u v) = true := by
  unfold lastTry
  split_ifs <;> decide +kernel

def retryI (b u : ℕ) :=
  let W := nextTry b u
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
    firstDue b u + 229 + W.price (98-u) < target) &&
  limits W (fun e v =>
    let V := lastTry b u v
    decide (graphI e v (W.price v) true ∨
      (V.r≤b+e ∧ V.t≤u+v ∧
       Ahead b u (primary.price u) V.z ∧ Ahead e v (W.price v) V.z ∧
       firstDue b u + due v + 229 + V.price (98-u-v) < target ∧
       e≤32 ∧ (v≤4 ∨ primary.price v ≤ due v) ∧
       firstDue b u + due v ≤ pairDue V.t ∧
       Ahead b u (primary.price u) 75 ∧ Ahead e v (W.price v) 75)))

theorem retry_ok {b u : ℕ} (hg : garden b u) (hu : u ≤ 4) : retryI b u = true := by
  unfold garden at hg
  have hl : 3 ≤ u := by omega
  interval_cases u
  · have ha : 10 ≤ b := by omega
    have hb : b ≤ 14 := by omega
    interval_cases b <;> decide +kernel
  · have ha : 5 ≤ b := by omega
    have hb : b ≤ 17 := by omega
    interval_cases b <;> decide +kernel
end Aster71.Tests
end
end Arc053

section Arc064
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def outlying (b u : ℕ) :=
  (u=11 ∧ 15≤b ∧ b≤17)

instance {b u} : Decidable (outlying b u) := by unfold outlying;infer_instance

def boostPrice (b u : ℕ) :=
  if outlying b u then millionBillion 135 else primary.price u

def test (_ _ : ℕ) : Trial := liftSide

theorem test_ok (b u : ℕ) :
    (test b u).Checked ∧ limits (test b u) (fun e i => decide (graphI e i ((test b u).price i) true)) = true :=
  ⟨PassliftSide.valid,by unfold test;decide +kernel⟩

def boostI (b u : ℕ) :=
  let W := test b u
  decide (boostPrice b u = primary.price u ∨ (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
    boostPrice b u + 229 + W.price (98-u) < target))

theorem test_ready {b u : ℕ} (_hg : garden b u) (_hu : 5 ≤ u) : boostI b u = true := by
  by_cases h : outlying b u
  · obtain ⟨rfl,hl,hh⟩ := h
    interval_cases b <;> decide +kernel
  unfold boostI
  exact decide_eq_true (Or.inl (by unfold boostPrice;rw [ite_eq_right h]))

def wideGarden (b u : ℕ) :=
  narrow b u ∨
  (u=7 ∧ b=24) ∨ (u=8 ∧ 25≤b ∧ b≤26) ∨ (u=9 ∧ 26≤b ∧ b≤28) ∨
  (u=10 ∧ (b=4 ∨ b=5 ∨ 24≤b ∧ b≤26)) ∨
  (u=11 ∧ (7≤b ∧ b≤14 ∨ 18≤b ∧ b≤21)) ∨ (u=12 ∧ 14≤b ∧ b≤15)

theorem reduce_pairs {b u : ℕ} (hg : garden b u) (hu : 5 ≤ u) :
    wideGarden b u ∨ Contact.GridCertificate 132040 b u (boostPrice b u) := by
  by_cases hn : wideGarden b u
  · exact Or.inl hn
  unfold wideGarden narrow at hn
  unfold garden at hg
  right
  have he : outlying b u := by
    unfold outlying
    rcases hg with ⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩ <;>
      norm_num at hn ⊢ <;> omega
  rw [boostPrice,ite_eq_left he]
  obtain ⟨rfl,hl,hh⟩ := he
  interval_cases b
  · exact box11_15
  · exact box11_16
  · exact box11_17

end Aster71.Tests
end
end Arc064
end AgMerge_Arc053

set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]


structure Inlet (ρ : K →+* k) (fam : Family) (R : Form k) (E : Type)
    [Field E] [Algebra (Polynomial k) E] : Prop where
  seed : Seed fam (fieldJet E ρ fam) R
  small : Fits fam 132040
  table : Nonempty (Concrete k fam (fieldJet E ρ fam))

namespace Inlet
variable {δ : ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
theorem tall_cost (h : Rich fam jets R H n) (g : Inlet ρ fam R E)
    (hh : (H.totalDegree+Raw.index H)*178353 ≤ altitude d H)
    (hd : d ≤ 132040) (ht : Fits fam d) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (229+H.totalDegree) (98+Raw.index H) := by
  obtain ⟨P₀,hs,h₀⟩ := new_seed (E:=E) ρ fam (fun {_} hz => g.small _ hz) g.seed.count
  obtain ⟨G,hb,hn,t,hg,ha⟩ := remove_tall h.toAtom hh hs.ne
    ((altitude_mono hd P₀).trans_lt hs.height) h₀
    (full_box.mpr ⟨hs.degree,hs.order⟩)
  obtain ⟨table⟩ := g.table
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ _
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  apply read_congruent (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (ht z hz))
    hs (μ:=fun _ => t) (H:=H) _ h₁
  · rw [sum_const,smul_eq_mul,hc,mul_comm]
    exact hg
  exact fun i => ⟨0,by rw [mul_zero,sub_zero];exact ha i⟩

theorem grid_cost (h : Rich fam jets R H n) (g : Inlet ρ fam R E)
    (hd : Fits fam d) (hm : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hg : Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨F,hF,hn,he⟩ := hm.pick h.toAtom hμ IRSProfile.card_index hg
  obtain ⟨table⟩ := g.table
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh

theorem grid_reject (g : Inlet ρ fam R E) (h : Rich fam jets R H n)
    (hh : GridCertificate d H.totalDegree (Raw.index H) n)
    (hd : d ≤ 132040) (hf : Fits fam d) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178353 ≤ altitude d H
  · exact hh.tall.sound.not_ge (tall_cost h g he hd hf).le
  have hs := Aster71.Bevel.slope_range H
  rcases hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
    (Aster71.Bevel.topSlope H) hs.1 hs.2 with ⟨a,w,m,e,δ,hm,hg,hc⟩ | ⟨a,w,y,m,e,δ,hm,hg,hc⟩ | ⟨a,w,m,e,δ,hm,hg,hc⟩
  · exact hc.sound.not_ge (grid_cost h g hf hm hg).le
  · exact hc.sound.not_ge (Aster71.Contact.slope_cost h g.table hf hm hg).le
  exact tight_cost h g.seed g.table hf hm hg hc

theorem early_bound_wide (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n)
    (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 32) :
    (hits fam jets H).card ≤ due (Raw.index H) := by
  obtain ⟨q⟩ := src.table
  rcases early h.full.low hu hb with he|hc
  · exact h.graph q src.seed (graph_sound he) (fun _ => rfl)
  have he : (hits fam jets H).card ≤ primary.price (Raw.index H) :=
    le_of_not_gt (fun hm => grid_reject src ⟨h.toAtom,h.full,hm⟩ hc le_rfl src.small)
  exact he.trans (by
    have hh := h.full.low
    generalize Raw.index H = i at hu hh ⊢
    interval_cases i <;> decide +kernel)


theorem early_bound (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n)
    (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 30) :
    (hits fam jets H).card ≤ due (Raw.index H) := by
  exact early_bound_wide src h hu (hb.trans (by decide))

theorem initial_bound (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n) (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 30) :
    (hits fam jets H).card ≤ firstDue H.totalDegree (Raw.index H) := by
  obtain ⟨q⟩ := src.table
  unfold firstDue
  split
  · rename_i he
    apply h.graph q src.seed _ (fun _ => rfl)
    apply graph_sound
    rw [he.1]
    have hh := he.2
    generalize H.totalDegree = i at hh ⊢
    interval_cases i <;> decide +kernel
  split
  · rename_i he
    apply h.graph q src.seed _ (fun _ => rfl)
    apply graph_sound
    rw [he.1,he.2]
    decide +kernel
  exact early_bound src h hu hb

theorem short_next (b u : ℕ) : limits (nextTry b u) (fun e v => decide (v≤12 ∧ e≤broad.limit v)) = true := by
  unfold nextTry
  split_ifs <;> decide +kernel

theorem beyond_four (src : Inlet ρ fam R E)
    (h : Rich fam jets R H (primary.price (Raw.index H))) (pick : ShortPick fam jets R H) (hg : garden H.totalDegree (Raw.index H)) :
    5 ≤ Raw.index H := by
  obtain ⟨q⟩ := src.table
  by_contra! hsmall
  have hu : Raw.index H ≤ 4 := by omega
  have hb : H.totalDegree ≤ 30 := by unfold garden at hg;omega
  have hn := initial_bound src h hu hb
  have htest := retry_ok hg hu
  rw [retryI,Bool.and_eq_true,decide_eq_true_eq] at htest
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := htest
  have hd := h.reserve q.toSetup h₁ h₂ h₃.sound
  obtain ⟨G,hG⟩ := src.seed.retry q.toSetup h.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 229) _) h₄)
  obtain ⟨h',hk⟩ := hG.focus q src.seed (next_checked _ _) hd
  have ht := of_decide_eq_true (limits_sound h₅ (h'.possible src.seed hk))
  rcases ht with he|⟨hd₁,hd₂,hf₁,hf₂,fee,hb',hs,hpair,h75,h75'⟩
  · exact h'.reject q src.seed (graph_sound he)
  have hm : (hits fam jets G).card ≤ due (Raw.index G) := by
    by_cases hq : Raw.index G ≤ 4
    · exact early_bound_wide src h' hq hb'
    have hh := of_decide_eq_true (limits_sound (short_next _ _) (h'.possible src.seed hk))
    exact (pick.1 G h'.toAtom hh (by unfold priority;omega)).trans (hs.resolve_left hq)
  have hp := hG.reserve q.toSetup h h' hd₁ hd₂ hf₁.sound hf₂.sound
  obtain ⟨Q,hQ⟩ := src.seed.retry_two q.toSetup hG h hn hm fee
  obtain ⟨hq,hq'⟩ := hQ.focus q src.seed (last_checked _ _ _) hp
  have ht := third_ok H.totalDegree (Raw.index H) (Raw.index G)
  have he := of_decide_eq_true (limits_sound ht (hq.possible src.seed hq'))
  rcases he with he | ⟨hb₃,hu₃,hz,hoff,htot,hbq,hjq,hgq,hsq⟩
  · exact hq.reject q src.seed (graph_sound he)
  have hqsmall : (hits fam jets Q).card ≤ due (Raw.index Q) := by
    by_cases hj : Raw.index Q ≤ 4
    · exact early_bound_wide src hq hj hbq
    exact (pick.1 Q hq.toAtom ⟨hjq,hgq⟩ (by unfold priority;omega)).trans (hsq.resolve_left hj)
  let V := lastTry H.totalDegree (Raw.index H) (Raw.index G)
  let U := endTry V (Raw.index Q)
  have hu₇₅ : U.z = 75 := hz
  have ha₁ : Offset H.totalDegree (Raw.index H) (primary.price (Raw.index H)) U.z := by
    rw [hu₇₅]
    exact h75.sound
  have ha₂ : Offset G.totalDegree (Raw.index G)
      ((nextTry H.totalDegree (Raw.index H)).price (Raw.index G)) U.z := by
    rw [hu₇₅]
    exact h75'.sound
  have hr : Reserve fam jets R (H*G*Q) U := by
    refine ⟨hQ.joint,?_⟩
    rw [map_mul]
    have h12 := (h.prior q.toSetup ha₁).two (h'.prior q.toSetup ha₂) hG.coprime
    rw [← map_mul] at h12
    exact (h12.two (hq.prior q.toSetup hoff.sound) hQ.coprime).narrow le_rfl le_rfl
      (hb₃.trans (Nat.add_le_add_right hd₁ _)) (hu₃.trans (Nat.add_le_add_right hd₂ _)) le_rfl
  have hused : (hits fam jets (H*G*Q)).card ≤ pairDue V.t + due (Raw.index Q) := by
    unfold hits
    rw [locus_mul,locus_mul]
    exact (card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans ((Nat.add_le_add hn hm).trans hpair)) hqsmall)
  have hleft : 98 - Raw.index (H*G*Q) ≤ 98 - V.t - Raw.index Q := by
    rw [index_mul (mul_ne_zero h.prime.ne_zero h'.prime.ne_zero) hq.prime.ne_zero,
      index_mul h.prime.ne_zero h'.prime.ne_zero]
    exact (Nat.sub_le_sub_left (Nat.add_le_add_right hd₂ _) _).trans (Nat.sub_sub ..).ge
  obtain ⟨P₁,hZ⟩ := src.seed.retry (W:=U) q.toSetup hQ.joint
    (lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_right hused 229) (U.price_mono hleft)) htot)
  obtain ⟨hz',hx⟩ := hZ.focus q src.seed (end_checked _ _) hr
  exact end_stop _ _ (hz'.possible src.seed hx)

end Inlet
end Aster71.Contact
end
end
