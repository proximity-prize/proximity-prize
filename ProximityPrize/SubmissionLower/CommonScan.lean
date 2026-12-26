import ProximityPrize.SubmissionLower.Arc034
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000
noncomputable section
namespace Aster71.Tests.Opening
open Layers Raw Census Finset
def normal : Trial := ⟨2720,0,0,0,[]⟩
def middle : Trial := ⟨3000,0,0,0,[]⟩
def tall : Trial := ⟨4200,0,0,0,[]⟩
theorem run3 : coverI normal false 3 172 46 [⟨46,49,1800,1920,1878050701,1,1⟩,⟨50,65,1960,2560,2167612347,1,1⟩,⟨66,92,2600,3640,2583732777,1,1⟩,⟨93,132,3680,5240,3099258154,1,1⟩,⟨133,172,5280,6840,3540606394,1,1⟩] = true := by decide +kernel
theorem run4 : coverI normal false 4 209 42 [⟨42,62,1640,2440,2961816245,1,1⟩,⟨63,209,2480,8320,5461263313,1,1⟩] = true := by decide +kernel
theorem run5 : coverI normal false 5 209 40 [⟨40,82,1560,3240,4382891527,1,1⟩,⟨83,209,3280,8320,7021620973,1,1⟩] = true := by decide +kernel
theorem run6 : coverI normal false 6 209 37 [⟨37,42,1440,1640,2130638885,1,1⟩,⟨43,126,1680,5000,6653261837,1,1⟩,⟨127,209,5040,8320,8592805873,1,1⟩] = true := by decide +kernel
theorem run7 : coverI normal false 7 209 35 [⟨35,45,1360,1760,2611671160,1,1⟩,⟨46,209,1800,8320,10179549934,1,1⟩] = true := by decide +kernel
theorem run8 : coverI normal false 8 209 32 [⟨32,43,1240,1680,2951834639,1,1⟩,⟨44,209,1720,8320,11785781018,1,1⟩] = true := by decide +kernel
theorem run9 : coverI normal false 9 209 29 [⟨29,40,1120,1560,3234467935,1,1⟩,⟨41,209,1600,8320,13415035954,1,1⟩] = true := by decide +kernel
theorem run10 : coverI normal false 10 209 24 [⟨24,29,920,1120,3087372911,1,1⟩,⟨30,119,1160,4720,11262328819,1,1⟩,⟨120,209,4760,8320,15070608405,1,1⟩] = true := by decide +kernel
theorem run11 : coverI normal false 11 199 18 [⟨18,23,680,880,3269726092,1,1⟩,⟨24,111,920,4400,12052688290,1,1⟩,⟨112,199,4440,7920,16327343018,1,1⟩] = true := by decide +kernel
theorem run12 : coverI normal false 12 199 12 [⟨12,17,627,640,3416936720,1,1⟩,⟨18,63,680,2480,11233647946,1,1⟩,⟨64,199,2520,7920,17995496473,1,1⟩] = true := by decide +kernel
theorem run13 : coverI normal false 13 199 5 [⟨5,17,693,693,6868519907,1,1⟩,⟨18,108,693,4280,16810186849,1,1⟩,⟨109,199,4320,7920,19696466342,1,1⟩] = true := by decide +kernel
theorem run14 : coverI normal false 14 199 5 [⟨5,29,759,1120,9387200774,1,1⟩,⟨30,199,1160,7920,21432747557,1,1⟩] = true := by decide +kernel
theorem run15 : coverI normal false 15 199 5 [⟨5,53,825,2080,13640140736,1,1⟩,⟨54,199,2120,7920,23206710537,1,1⟩] = true := by decide +kernel
theorem run16 : coverI normal false 16 209 6 [⟨6,56,891,2200,15041749087,1,1⟩,⟨57,209,2240,8320,25720424916,1,1⟩] = true := by decide +kernel
theorem run17 : coverI normal false 17 209 6 [⟨6,56,957,2200,16067616617,1,1⟩,⟨57,209,2240,8320,27639094120,1,1⟩] = true := by decide +kernel
theorem run18 : coverI normal false 18 209 6 [⟨6,56,1023,2200,17102714432,1,1⟩,⟨57,209,2240,8320,29604957982,1,1⟩] = true := by decide +kernel
theorem run19 : coverI normal false 19 209 7 [⟨7,57,1089,2240,18312742897,1,1⟩,⟨58,209,2280,8320,31620026684,1,1⟩] = true := by decide +kernel
theorem run20 : coverI normal false 20 209 7 [⟨7,57,1155,2240,19377400132,1,1⟩,⟨58,209,2280,8320,33686186413,1,1⟩] = true := by decide +kernel
theorem run21 : coverI normal false 21 209 7 [⟨7,57,1221,2240,20452247743,1,1⟩,⟨58,209,2280,8320,35805202861,1,1⟩] = true := by decide +kernel
theorem run22 : coverI normal false 22 209 8 [⟨8,58,1287,2280,21733319223,1,1⟩,⟨59,209,2320,8320,37978725141,1,1⟩] = true := by decide +kernel
theorem run23 : coverI normal false 23 209 8 [⟨8,58,1353,2280,22840166106,1,1⟩,⟨59,209,2320,8320,40208290001,1,1⟩] = true := by decide +kernel
theorem run24 : coverI normal false 24 209 8 [⟨8,58,1419,2280,23958034307,1,1⟩,⟨59,209,2320,8320,42495326316,1,1⟩] = true := by decide +kernel
theorem run25 : coverI normal false 25 209 9 [⟨9,59,1485,2320,25315384913,1,1⟩,⟨60,209,2360,8320,44841159751,1,1⟩] = true := by decide +kernel
theorem run26 : coverI normal false 26 209 9 [⟨9,59,1551,2320,26467543767,1,1⟩,⟨60,209,2360,8320,47247017542,1,1⟩] = true := by decide +kernel
theorem run27 : coverI normal false 27 209 9 [⟨9,59,1617,2320,27631425393,1,1⟩,⟨60,209,2360,8320,49714033348,1,1⟩] = true := by decide +kernel
theorem run28 : coverI normal false 28 209 10 [⟨10,59,1683,2320,28807133441,1,1⟩,⟨60,209,2360,8320,52243252082,1,1⟩] = true := by decide +kernel
theorem run29 : coverI normal false 29 209 10 [⟨10,59,1749,2320,29994751129,1,1⟩,⟨60,209,2360,8320,55656721826,1,1⟩] = true := by decide +kernel
theorem run30 : coverI normal false 30 209 10 [⟨10,59,1815,2320,31194341532,1,1⟩,⟨60,209,2360,8320,59443729737,1,1⟩] = true := by decide +kernel
theorem run31 : coverI normal false 31 209 11 [⟨11,60,1881,2360,32708212904,1,1⟩,⟨61,209,2400,8320,62848854898,1,1⟩] = true := by decide +kernel
theorem run32 : coverI normal false 32 209 11 [⟨11,60,1947,2360,33945537588,1,1⟩,⟨61,209,2400,8320,66901403812,1,1⟩] = true := by decide +kernel
theorem run33 : coverI normal false 33 209 11 [⟨11,60,2013,2360,35195251690,1,1⟩,⟨61,209,2400,8320,71106607924,1,1⟩] = true := by decide +kernel
theorem run34 : coverI normal false 34 209 12 [⟨12,61,2079,2400,36800321713,1,1⟩,⟨62,209,2440,8320,74845956984,1,1⟩] = true := by decide +kernel
theorem run35 : coverI normal false 35 209 12 [⟨12,61,2145,2400,38089513717,1,1⟩,⟨62,209,2440,8320,79327118810,1,1⟩] = true := by decide +kernel
theorem run36 : coverI normal false 36 209 12 [⟨12,61,2211,2400,39391387109,1,1⟩,⟨62,209,2440,8320,83967350791,1,1⟩] = true := by decide +kernel
theorem run37 : coverI normal false 37 209 13 [⟨13,62,2277,2440,41092876782,1,1⟩,⟨63,209,2480,8320,88050318710,1,1⟩] = true := by decide +kernel
theorem run38 : coverI normal false 38 209 13 [⟨13,62,2343,2440,42435806607,1,1⟩,⟨63,209,2480,8320,92975798462,1,1⟩] = true := by decide +kernel
theorem run39 : coverI normal false 39 209 13 [⟨13,62,2409,2440,43791587785,1,1⟩,⟨63,209,2480,8320,98066215403,1,1⟩] = true := by decide +kernel
theorem run40 : coverI normal false 40 209 14 [⟨14,62,2475,2475,45404821873,1,1⟩,⟨63,209,2480,8320,103323853003,1,1⟩] = true := by decide +kernel
theorem run41 : coverI normal false 41 209 14 [⟨14,62,2541,2541,47271798152,1,1⟩,⟨63,209,2541,8320,107437661126,1,1⟩] = true := by decide +kernel
theorem run42 : coverI normal false 42 209 14 [⟨14,62,2607,2607,49184093569,1,1⟩,⟨63,209,2607,8320,111529627962,1,1⟩] = true := by decide +kernel
theorem run43 : coverI normal false 43 209 15 [⟨15,63,2673,2673,51317971988,1,1⟩,⟨64,209,2673,8320,115704312433,1,1⟩] = true := by decide +kernel
theorem run44 : coverI normal false 44 209 15 [⟨15,63,2739,2739,53331222278,1,1⟩,⟨64,209,2739,8320,119961921964,1,1⟩] = true := by decide +kernel
theorem run45 : coverI normal false 45 209 15 [⟨15,63,2805,2805,55393151761,1,1⟩,⟨64,209,2805,8320,124302629836,1,1⟩] = true := by decide +kernel
theorem run46 : coverI normal false 46 209 16 [⟨16,64,2871,2871,57702454729,1,1⟩,⟨65,209,2871,8320,128726577494,1,1⟩] = true := by decide +kernel
theorem run47 : coverI normal false 47 209 16 [⟨16,64,2937,2937,59872935731,1,1⟩,⟨65,209,2937,8320,133233876697,1,1⟩] = true := by decide +kernel
theorem run48 : coverI normal false 48 209 16 [⟨16,64,3003,3003,62095582977,1,1⟩,⟨65,209,3003,8320,137824611514,1,1⟩] = true := by decide +kernel
theorem run49 : coverI normal false 49 209 17 [⟨17,65,3069,3069,64593824561,1,1⟩,⟨66,209,3069,8320,142498840172,1,1⟩] = true := by decide +kernel
theorem run50 : coverI normal false 50 209 17 [⟨17,113,3135,4480,90578650561,1,1⟩,⟨114,209,4520,8320,124898986573,1,1⟩] = true := by decide +kernel
theorem run51 : coverI normal false 51 209 17 [⟨17,113,3201,4480,112194108368,1,1⟩,⟨114,209,4520,8320,152049178144,1,1⟩] = true := by decide +kernel
theorem run52 : coverI normal false 52 209 18 [⟨18,113,3267,4480,115283048472,1,1⟩,⟨114,209,4520,8320,157175106698,1,1⟩] = true := by decide +kernel
theorem run53 : coverI normal false 53 209 18 [⟨18,113,3333,4480,118410141832,1,1⟩,⟨114,209,4520,8320,163649683341,1,1⟩] = true := by decide +kernel
theorem run54 : coverI normal false 54 209 18 [⟨18,113,3399,4480,121575284484,1,1⟩,⟨114,209,4520,8320,170284937258,1,1⟩] = true := by decide +kernel
theorem run55 : coverI normal false 55 209 19 [⟨19,114,3465,4520,125596359641,1,1⟩,⟨115,209,4560,8320,176303852140,1,1⟩] = true := by decide +kernel
theorem run56 : coverI normal false 56 209 19 [⟨19,114,3531,4520,128865165005,1,1⟩,⟨115,209,4560,8320,183233945792,1,1⟩] = true := by decide +kernel
theorem run57 : coverI normal false 57 209 19 [⟨19,114,3597,4520,132172169038,1,1⟩,⟨115,209,4560,8320,190328013094,1,1⟩] = true := by decide +kernel
theorem run58 : coverI normal false 58 209 20 [⟨20,114,3663,4520,135517203200,1,1⟩,⟨115,209,4560,8320,197587328010,1,1⟩] = true := by decide +kernel
theorem run59 : coverI normal false 59 209 20 [⟨20,114,3729,4520,138900083464,1,1⟩,⟨115,209,4560,8320,205013135300,1,1⟩] = true := by decide +kernel
theorem run60 : coverI normal false 60 209 20 [⟨20,114,3795,4520,142320610801,1,1⟩,⟨115,209,4560,8320,212606651052,1,1⟩] = true := by decide +kernel
theorem run61 : coverI normal false 61 209 21 [⟨21,115,3861,4560,146772513643,1,1⟩,⟨116,209,4600,8320,219408844860,1,1⟩] = true := by decide +kernel
theorem run62 : coverI normal false 62 209 21 [⟨21,115,3927,4560,150299072556,1,1⟩,⟨116,209,4600,8320,227306749440,1,1⟩] = true := by decide +kernel
theorem run63 : coverI normal false 63 209 21 [⟨21,115,3993,4560,153863176275,1,1⟩,⟨116,209,4600,8320,235375097998,1,1⟩] = true := by decide +kernel
theorem run64 : coverI normal false 64 209 22 [⟨22,115,4059,4560,157464572709,1,1⟩,⟨116,209,4600,8320,243614992257,1,1⟩] = true := by decide +kernel
theorem run65 : coverI normal false 65 209 22 [⟨22,115,4125,4560,161102996875,1,1⟩,⟨116,209,4600,8320,252027507885,1,1⟩] = true := by decide +kernel
theorem run66 : coverI normal false 66 209 22 [⟨22,115,4191,4560,164778171260,1,1⟩,⟨116,209,4600,8320,260613694955,1,1⟩] = true := by decide +kernel
theorem run67 : coverI normal false 67 209 23 [⟨23,116,4257,4600,169680695294,1,1⟩,⟨117,209,4640,8320,268210967854,1,1⟩] = true := by decide +kernel
theorem run68 : coverI normal false 68 209 23 [⟨23,116,4323,4600,173463415980,1,1⟩,⟨117,209,4640,8320,277108944712,1,1⟩] = true := by decide +kernel
theorem run69 : coverI normal false 69 209 23 [⟨23,116,4389,4600,177282577367,1,1⟩,⟨117,209,4640,8320,286182830826,1,1⟩] = true := by decide +kernel
theorem run70 : coverI normal false 70 209 24 [⟨24,116,4455,4600,181137857557,1,1⟩,⟨117,209,4640,8320,295433574045,1,1⟩] = true := by decide +kernel
theorem run71 : coverI normal false 71 209 24 [⟨24,116,4521,4600,185028923657,1,1⟩,⟨117,209,4640,8320,304862098791,1,1⟩] = true := by decide +kernel
theorem run72 : coverI normal false 72 209 24 [⟨24,116,4587,4600,188955432037,1,1⟩,⟨117,209,4640,8320,314469306425,1,1⟩] = true := by decide +kernel
theorem run73 : coverI normal false 73 209 25 [⟨25,117,4653,4653,194600478348,1,1⟩,⟨118,209,4680,8320,322867392242,1,1⟩] = true := by decide +kernel
theorem run74 : coverI normal false 74 209 25 [⟨25,117,4719,4719,200069935059,1,1⟩,⟨118,209,4719,8320,331413866869,1,1⟩] = true := by decide +kernel
theorem run75 : coverI normal false 75 209 25 [⟨25,117,4785,4785,205647449626,1,1⟩,⟨118,209,4785,8320,339113809785,1,1⟩] = true := by decide +kernel
theorem run76 : coverI normal false 76 209 26 [⟨26,117,4851,4851,211334309486,1,1⟩,⟨118,209,4851,8320,346902350070,1,1⟩] = true := by decide +kernel
theorem run77 : coverI normal false 77 209 26 [⟨26,117,4917,4917,217131797719,1,1⟩,⟨118,209,4917,8320,354779211943,1,1⟩] = true := by decide +kernel
theorem run78 : coverI normal false 78 209 26 [⟨26,117,4983,4983,223041193101,1,1⟩,⟨118,209,4983,8320,362744112649,1,1⟩] = true := by decide +kernel
theorem run79 : coverI normal false 79 209 27 [⟨27,118,5049,5049,229734666937,1,1⟩,⟨119,209,5049,8320,370796762732,1,1⟩] = true := by decide +kernel
theorem run80 : coverI normal false 80 209 27 [⟨27,118,5115,5115,235890242126,1,1⟩,⟨119,209,5115,8320,378936866286,1,1⟩] = true := by decide +kernel
theorem run81 : coverI normal false 81 209 27 [⟨27,118,5181,5181,242161835756,1,1⟩,⟨119,209,5181,8320,387164121197,1,1⟩] = true := by decide +kernel
theorem run82 : coverI normal false 82 209 28 [⟨28,118,5247,5247,248550709992,1,1⟩,⟨119,209,5247,8320,395478219361,1,1⟩] = true := by decide +kernel
theorem run83 : coverI normal false 83 209 28 [⟨28,118,5313,5313,255058122994,1,1⟩,⟨119,209,5313,8320,403878846896,1,1⟩] = true := by decide +kernel
theorem run84 : coverI normal false 84 209 28 [⟨28,118,5379,5379,261685328988,1,1⟩,⟨119,209,5379,8320,412365684333,1,1⟩] = true := by decide +kernel
theorem run85 : coverI normal false 85 209 29 [⟨29,119,5445,5445,269220143358,1,1⟩,⟨120,209,5445,8320,420938406800,1,1⟩] = true := by decide +kernel
theorem run86 : coverI normal false 86 209 29 [⟨29,119,5511,5511,276111019809,1,1⟩,⟨120,209,5511,8320,429596684187,1,1⟩] = true := by decide +kernel
theorem run87 : coverI normal false 87 209 29 [⟨29,119,5577,5577,283125728740,1,1⟩,⟨120,209,5577,8320,438340181311,1,1⟩] = true := by decide +kernel
theorem run88 : coverI normal false 88 209 30 [⟨30,119,5643,5643,290265509359,1,1⟩,⟨120,209,5643,8320,447168558055,1,1⟩] = true := by decide +kernel
theorem run89 : coverI normal false 89 209 30 [⟨30,119,5709,5709,297531597335,1,1⟩,⟨120,209,5709,8320,456081469517,1,1⟩] = true := by decide +kernel
theorem run90 : coverI normal false 90 209 30 [⟨30,119,5775,5775,304925224873,1,1⟩,⟨120,209,5775,8320,465078566128,1,1⟩] = true := by decide +kernel
theorem shelf : coverI middle false 3 180 173 [⟨173,180,6880,7160,3804220965,1,1⟩] = true := by decide +kernel
theorem peak : coverI tall false 3 209 181 [⟨181,209,7200,8320,4851593536,1,1⟩] = true := by decide +kernel
theorem rim11 : coverI middle false 11 209 200 [⟨200,209,7960,8320,17547993319,1,1⟩] = true := by decide +kernel
theorem rim12 : coverI middle false 12 209 200 [⟨200,209,7960,8320,19335087790,1,1⟩] = true := by decide +kernel
theorem rim13 : coverI middle false 13 209 200 [⟨200,209,7960,8320,21155970095,1,1⟩] = true := by decide +kernel
theorem rim14 : coverI middle false 14 209 200 [⟨200,209,7960,8320,23013236134,1,1⟩] = true := by decide +kernel
theorem rim15 : coverI middle false 15 209 200 [⟨200,209,7960,8320,24909357318,1,1⟩] = true := by decide +kernel
theorem rim {b u : ℕ} (hl : 11≤u) (hu : u≤15) (hb : 200≤b) (ha : b≤209) :
    Afford b u 0 0 0 (3000*u*1000000000000) := by
  interval_cases u
  · exact covered (b:=b) rim11 (by decide) hb ha
  · exact covered (b:=b) rim12 (by decide) hb ha
  · exact covered (b:=b) rim13 (by decide) hb ha
  · exact covered (b:=b) rim14 (by decide) hb ha
  · exact covered (b:=b) rim15 (by decide) hb ha
theorem along {b u : ℕ} (hl : 3≤u) (hu : u≤90) (hb : b≤209)
    (hd : u≤3*b) (gap : u≤12 → broad.limit u < b) (he : u≤3 → b≤172)
    (hr : 11≤u → u≤15 → b≤199) :
    Afford b u 0 0 0 (2720*u*1000000000000) := by
  interval_cases u
  · have hg := gap (by decide)
    norm_num [Trial.limit,broad] at hg
    exact covered (b:=b) run3 (by decide) (by omega) (by omega)
  · have hg := gap (by decide)
    norm_num [Trial.limit,broad] at hg
    exact covered (b:=b) run4 (by decide) (by omega) hb
  · have hg := gap (by decide)
    norm_num [Trial.limit,broad] at hg
    exact covered (b:=b) run5 (by decide) (by omega) hb
  · have hg := gap (by decide)
    norm_num [Trial.limit,broad] at hg
    exact covered (b:=b) run6 (by decide) (by omega) hb
  · have hg := gap (by decide)
    norm_num [Trial.limit,broad] at hg
    exact covered (b:=b) run7 (by decide) (by omega) hb
  · have hg := gap (by decide)
    norm_num [Trial.limit,broad] at hg
    exact covered (b:=b) run8 (by decide) (by omega) hb
  · have hg := gap (by decide)
    norm_num [Trial.limit,broad] at hg
    exact covered (b:=b) run9 (by decide) (by omega) hb
  · have hg := gap (by decide)
    norm_num [Trial.limit,broad] at hg
    exact covered (b:=b) run10 (by decide) (by omega) hb
  · have hg := gap (by decide)
    norm_num [Trial.limit,broad] at hg
    exact covered (b:=b) run11 (by decide) (by omega) (by omega)
  · have hg := gap (by decide)
    norm_num [Trial.limit,broad] at hg
    exact covered (b:=b) run12 (by decide) (by omega) (by omega)
  · exact covered (b:=b) run13 (by decide) (by omega) (by omega)
  · exact covered (b:=b) run14 (by decide) (by omega) (by omega)
  · exact covered (b:=b) run15 (by decide) (by omega) (by omega)
  · exact covered (b:=b) run16 (by decide) (by omega) hb
  · exact covered (b:=b) run17 (by decide) (by omega) hb
  · exact covered (b:=b) run18 (by decide) (by omega) hb
  · exact covered (b:=b) run19 (by decide) (by omega) hb
  · exact covered (b:=b) run20 (by decide) (by omega) hb
  · exact covered (b:=b) run21 (by decide) (by omega) hb
  · exact covered (b:=b) run22 (by decide) (by omega) hb
  · exact covered (b:=b) run23 (by decide) (by omega) hb
  · exact covered (b:=b) run24 (by decide) (by omega) hb
  · exact covered (b:=b) run25 (by decide) (by omega) hb
  · exact covered (b:=b) run26 (by decide) (by omega) hb
  · exact covered (b:=b) run27 (by decide) (by omega) hb
  · exact covered (b:=b) run28 (by decide) (by omega) hb
  · exact covered (b:=b) run29 (by decide) (by omega) hb
  · exact covered (b:=b) run30 (by decide) (by omega) hb
  · exact covered (b:=b) run31 (by decide) (by omega) hb
  · exact covered (b:=b) run32 (by decide) (by omega) hb
  · exact covered (b:=b) run33 (by decide) (by omega) hb
  · exact covered (b:=b) run34 (by decide) (by omega) hb
  · exact covered (b:=b) run35 (by decide) (by omega) hb
  · exact covered (b:=b) run36 (by decide) (by omega) hb
  · exact covered (b:=b) run37 (by decide) (by omega) hb
  · exact covered (b:=b) run38 (by decide) (by omega) hb
  · exact covered (b:=b) run39 (by decide) (by omega) hb
  · exact covered (b:=b) run40 (by decide) (by omega) hb
  · exact covered (b:=b) run41 (by decide) (by omega) hb
  · exact covered (b:=b) run42 (by decide) (by omega) hb
  · exact covered (b:=b) run43 (by decide) (by omega) hb
  · exact covered (b:=b) run44 (by decide) (by omega) hb
  · exact covered (b:=b) run45 (by decide) (by omega) hb
  · exact covered (b:=b) run46 (by decide) (by omega) hb
  · exact covered (b:=b) run47 (by decide) (by omega) hb
  · exact covered (b:=b) run48 (by decide) (by omega) hb
  · exact covered (b:=b) run49 (by decide) (by omega) hb
  · exact covered (b:=b) run50 (by decide) (by omega) hb
  · exact covered (b:=b) run51 (by decide) (by omega) hb
  · exact covered (b:=b) run52 (by decide) (by omega) hb
  · exact covered (b:=b) run53 (by decide) (by omega) hb
  · exact covered (b:=b) run54 (by decide) (by omega) hb
  · exact covered (b:=b) run55 (by decide) (by omega) hb
  · exact covered (b:=b) run56 (by decide) (by omega) hb
  · exact covered (b:=b) run57 (by decide) (by omega) hb
  · exact covered (b:=b) run58 (by decide) (by omega) hb
  · exact covered (b:=b) run59 (by decide) (by omega) hb
  · exact covered (b:=b) run60 (by decide) (by omega) hb
  · exact covered (b:=b) run61 (by decide) (by omega) hb
  · exact covered (b:=b) run62 (by decide) (by omega) hb
  · exact covered (b:=b) run63 (by decide) (by omega) hb
  · exact covered (b:=b) run64 (by decide) (by omega) hb
  · exact covered (b:=b) run65 (by decide) (by omega) hb
  · exact covered (b:=b) run66 (by decide) (by omega) hb
  · exact covered (b:=b) run67 (by decide) (by omega) hb
  · exact covered (b:=b) run68 (by decide) (by omega) hb
  · exact covered (b:=b) run69 (by decide) (by omega) hb
  · exact covered (b:=b) run70 (by decide) (by omega) hb
  · exact covered (b:=b) run71 (by decide) (by omega) hb
  · exact covered (b:=b) run72 (by decide) (by omega) hb
  · exact covered (b:=b) run73 (by decide) (by omega) hb
  · exact covered (b:=b) run74 (by decide) (by omega) hb
  · exact covered (b:=b) run75 (by decide) (by omega) hb
  · exact covered (b:=b) run76 (by decide) (by omega) hb
  · exact covered (b:=b) run77 (by decide) (by omega) hb
  · exact covered (b:=b) run78 (by decide) (by omega) hb
  · exact covered (b:=b) run79 (by decide) (by omega) hb
  · exact covered (b:=b) run80 (by decide) (by omega) hb
  · exact covered (b:=b) run81 (by decide) (by omega) hb
  · exact covered (b:=b) run82 (by decide) (by omega) hb
  · exact covered (b:=b) run83 (by decide) (by omega) hb
  · exact covered (b:=b) run84 (by decide) (by omega) hb
  · exact covered (b:=b) run85 (by decide) (by omega) hb
  · exact covered (b:=b) run86 (by decide) (by omega) hb
  · exact covered (b:=b) run87 (by decide) (by omega) hb
  · exact covered (b:=b) run88 (by decide) (by omega) hb
  · exact covered (b:=b) run89 (by decide) (by omega) hb
  · exact covered (b:=b) run90 (by decide) (by omega) hb
end Aster71.Tests.Opening
end
