import ProximityPrize.SubmissionLower.Arc034
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000
noncomputable section
namespace Aster71.Tests.Opening
open Layers Raw Census Finset
def normal : Trial := ⟨288,0,0,0,[]⟩
def tall : Trial := ⟨370,0,0,0,[]⟩
theorem run3 : coverI normal false 3 184 44 [⟨44,52,1720,2040,1963940490,1,1⟩,⟨53,85,2080,3360,2518836065,1,1⟩,⟨86,135,3400,5360,3180316703,1,1⟩,⟨136,184,5400,7320,3716186560,1,1⟩] = true := by decide +kernel
theorem run4 : coverI normal false 4 198 40 [⟨40,79,1560,3120,3395825481,1,1⟩,⟨80,198,3160,7880,5392140547,1,1⟩] = true := by decide +kernel
theorem run5 : coverI normal false 5 198 37 [⟨37,77,1440,3040,4308076761,1,1⟩,⟨78,198,3080,7880,6931657668,1,1⟩] = true := by decide +kernel
theorem run6 : coverI normal false 6 198 35 [⟨35,75,1360,2960,5197360893,1,1⟩,⟨76,198,3000,7880,8480773978,1,1⟩] = true := by decide +kernel
theorem run7 : coverI normal false 7 198 33 [⟨33,74,1280,2920,6106127643,1,1⟩,⟨75,198,2960,7880,10043859312,1,1⟩] = true := by decide +kernel
theorem run8 : coverI normal false 8 198 30 [⟨30,72,1160,2840,6958370455,1,1⟩,⟨73,198,2880,7880,11624499753,1,1⟩] = true := by decide +kernel
theorem run9 : coverI normal false 9 198 26 [⟨26,69,1000,2720,7732465495,1,1⟩,⟨70,198,2760,7880,13225907341,1,1⟩] = true := by decide +kernel
theorem run10 : coverI normal false 10 198 21 [⟨21,43,800,1680,3879305115,1,1⟩,⟨44,198,1720,7880,14851067545,1,1⟩] = true := by decide +kernel
theorem run11 : coverI normal false 11 198 14 [⟨14,25,561,960,3870518242,1,1⟩,⟨26,198,1000,7880,16502799582,1,1⟩] = true := by decide +kernel
theorem run12 : coverI normal false 12 198 6 [⟨6,12,627,627,3356731196,1,1⟩,⟨13,59,627,2320,11478683908,1,1⟩,⟨60,198,2360,7880,18183783100,1,1⟩] = true := by decide +kernel
theorem run13 : coverI normal false 13 198 5 [⟨5,29,693,1120,8789852943,1,1⟩,⟨30,198,1160,7880,19896570589,1,1⟩] = true := by decide +kernel
theorem run14 : coverI normal false 14 198 5 [⟨5,53,759,2080,12838716351,1,1⟩,⟨54,198,2120,7880,21643593405,1,1⟩] = true := by decide +kernel
theorem run15 : coverI normal false 15 198 5 [⟨5,53,825,2080,13831317706,1,1⟩,⟨54,198,2120,7880,23427164938,1,1⟩] = true := by decide +kernel
theorem run16 : coverI normal false 16 198 6 [⟨6,54,891,2120,14972611031,1,1⟩,⟨55,198,2160,7880,25249482600,1,1⟩] = true := by decide +kernel
theorem run17 : coverI normal false 17 198 6 [⟨6,54,957,2120,15991460929,1,1⟩,⟨55,198,2160,7880,27112629462,1,1⟩] = true := by decide +kernel
theorem run18 : coverI normal false 18 198 6 [⟨6,54,1023,2120,17019029077,1,1⟩,⟨55,198,2160,7880,29018575954,1,1⟩] = true := by decide +kernel
theorem run19 : coverI normal false 19 198 7 [⟨7,102,1089,4040,25195655482,1,1⟩,⟨103,198,4080,7880,30969181812,1,1⟩] = true := by decide +kernel
theorem run20 : coverI normal false 20 198 7 [⟨7,102,1155,4040,26707908503,1,1⟩,⟨103,198,4080,7880,32966198379,1,1⟩] = true := by decide +kernel
theorem run21 : coverI normal false 21 198 7 [⟨7,102,1221,4040,28242381085,1,1⟩,⟨103,198,4080,7880,35011271240,1,1⟩] = true := by decide +kernel
theorem run22 : coverI normal false 22 198 8 [⟨8,103,1287,4080,29961298971,1,1⟩,⟨104,198,4120,7880,37105943206,1,1⟩] = true := by decide +kernel
theorem run23 : coverI normal false 23 198 8 [⟨8,103,1353,4080,31552466220,1,1⟩,⟨104,198,4120,7880,39251657571,1,1⟩] = true := by decide +kernel
theorem run24 : coverI normal false 24 198 8 [⟨8,103,1419,4080,33168218040,1,1⟩,⟨104,198,4120,7880,41449761628,1,1⟩] = true := by decide +kernel
theorem run25 : coverI normal false 25 198 9 [⟨9,103,1485,4080,34809158965,1,1⟩,⟨104,198,4120,7880,43701510360,1,1⟩] = true := by decide +kernel
theorem run26 : coverI normal false 26 198 9 [⟨9,103,1551,4080,36475854587,1,1⟩,⟨104,198,4120,7880,46008070275,1,1⟩] = true := by decide +kernel
theorem run27 : coverI normal false 27 198 9 [⟨9,103,1617,4080,38168832433,1,1⟩,⟨104,198,4120,7880,48370523327,1,1⟩] = true := by decide +kernel
theorem run28 : coverI normal false 28 198 10 [⟨10,104,1683,4120,40115811096,1,1⟩,⟨105,198,4160,7880,50789870878,1,1⟩] = true := by decide +kernel
theorem run29 : coverI normal false 29 198 10 [⟨10,104,1749,4120,41875140451,1,1⟩,⟨105,198,4160,7880,53267037662,1,1⟩] = true := by decide +kernel
theorem run30 : coverI normal false 30 198 10 [⟨10,104,1815,4120,43662513241,1,1⟩,⟨105,198,4160,7880,55802875713,1,1⟩] = true := by decide +kernel
theorem run31 : coverI normal false 31 198 11 [⟨11,104,1881,4120,45478321397,1,1⟩,⟨105,198,4160,7880,58398168236,1,1⟩] = true := by decide +kernel
theorem run32 : coverI normal false 32 198 11 [⟨11,104,1947,4120,47322923225,1,1⟩,⟨105,198,4160,7880,61053633383,1,1⟩] = true := by decide +kernel
theorem run33 : coverI normal false 33 198 11 [⟨11,104,2013,4120,49196644434,1,1⟩,⟨105,198,4160,7880,63769927926,1,1⟩] = true := by decide +kernel
theorem run34 : coverI normal false 34 198 12 [⟨12,105,2079,4160,51406692558,1,1⟩,⟨106,198,4200,7880,66547650799,1,1⟩] = true := by decide +kernel
theorem run35 : coverI normal false 35 198 12 [⟨12,58,2145,2280,37438802320,1,1⟩,⟨59,198,2320,7880,78662144189,1,1⟩] = true := by decide +kernel
theorem run36 : coverI normal false 36 198 12 [⟨12,58,2211,2280,38704844805,1,1⟩,⟨59,198,2320,7880,83203480790,1,1⟩] = true := by decide +kernel
theorem run37 : coverI normal false 37 198 13 [⟨13,59,2277,2320,40374952449,1,1⟩,⟨60,198,2360,7880,87151387497,1,1⟩] = true := by decide +kernel
theorem run38 : coverI normal false 38 198 13 [⟨13,59,2343,2343,41831304858,1,1⟩,⟨60,198,2360,7880,91963028621,1,1⟩] = true := by decide +kernel
theorem run39 : coverI normal false 39 198 13 [⟨13,59,2409,2409,43603548306,1,1⟩,⟨60,198,2409,7880,95941601529,1,1⟩] = true := by decide +kernel
theorem run40 : coverI normal false 40 198 14 [⟨14,60,2475,2475,45573293800,1,1⟩,⟨61,198,2475,7880,99662593736,1,1⟩] = true := by decide +kernel
theorem run41 : coverI normal false 41 198 14 [⟨14,60,2541,2541,47437472666,1,1⟩,⟨61,198,2541,7880,103459359885,1,1⟩] = true := by decide +kernel
theorem run42 : coverI normal false 42 198 14 [⟨14,60,2607,2607,49346091980,1,1⟩,⟨61,198,2607,7880,107332190636,1,1⟩] = true := by decide +kernel
theorem run43 : coverI normal false 43 198 15 [⟨15,60,2673,2673,51300147173,1,1⟩,⟨61,198,2673,7880,111281338305,1,1⟩] = true := by decide +kernel
theorem run44 : coverI normal false 44 198 15 [⟨15,60,2739,2739,53300648226,1,1⟩,⟨61,198,2739,7880,115307019321,1,1⟩] = true := by decide +kernel
theorem run45 : coverI normal false 45 198 15 [⟨15,60,2805,2805,55348618652,1,1⟩,⟨61,198,2805,7880,119409416523,1,1⟩] = true := by decide +kernel
theorem run46 : coverI normal false 46 198 16 [⟨16,107,2871,4240,77843354476,1,1⟩,⟨108,198,4280,7880,104824513030,1,1⟩] = true := by decide +kernel
theorem run47 : coverI normal false 47 198 16 [⟨16,107,2937,4240,80204225524,1,1⟩,⟨108,198,4280,7880,108434550650,1,1⟩] = true := by decide +kernel
theorem run48 : coverI normal false 48 198 16 [⟨16,107,3003,4240,82597313970,1,1⟩,⟨108,198,4280,7880,112109968772,1,1⟩] = true := by decide +kernel
theorem run49 : coverI normal false 49 198 17 [⟨17,107,3069,4240,85022562690,1,1⟩,⟨108,198,4280,7880,115850825591,1,1⟩] = true := by decide +kernel
theorem run50 : coverI normal false 50 198 17 [⟨17,107,3135,4240,87479896688,1,1⟩,⟨108,198,4280,7880,120740068920,1,1⟩] = true := by decide +kernel
theorem run51 : coverI normal false 51 198 17 [⟨17,107,3201,4240,89969223753,1,1⟩,⟨108,198,4280,7880,125952176588,1,1⟩] = true := by decide +kernel
theorem run52 : coverI normal false 52 198 18 [⟨18,108,3267,4280,93133842954,1,1⟩,⟨109,198,4320,7880,130690480090,1,1⟩] = true := by decide +kernel
theorem run53 : coverI normal false 53 198 18 [⟨18,108,3333,4280,95710168439,1,1⟩,⟨109,198,4320,7880,136149283387,1,1⟩] = true := by decide +kernel
theorem run54 : coverI normal false 54 198 18 [⟨18,108,3399,4280,98318613478,1,1⟩,⟨109,198,4320,7880,141745271725,1,1⟩] = true := by decide +kernel
theorem run55 : coverI normal false 55 198 19 [⟨19,108,3465,4280,100959025411,1,1⟩,⟨109,198,4320,7880,147479570486,1,1⟩] = true := by decide +kernel
theorem run56 : coverI normal false 56 198 19 [⟨19,108,3531,4280,103631237177,1,1⟩,⟨109,198,4320,7880,153353277738,1,1⟩] = true := by decide +kernel
theorem run57 : coverI normal false 57 198 19 [⟨19,108,3597,4280,106335067807,1,1⟩,⟨109,198,4320,7880,159367464771,1,1⟩] = true := by decide +kernel
theorem run58 : coverI normal false 58 198 20 [⟨20,109,3663,4320,109861205504,1,1⟩,⟨110,198,4360,7880,164762146501,1,1⟩] = true := by decide +kernel
theorem run59 : coverI normal false 59 198 20 [⟨20,109,3729,4320,112654084811,1,1⟩,⟨110,198,4360,7880,171031444857,1,1⟩] = true := by decide +kernel
theorem run60 : coverI normal false 60 198 20 [⟨20,109,3795,4320,115478475416,1,1⟩,⟨110,198,4360,7880,177443621502,1,1⟩] = true := by decide +kernel
theorem run61 : coverI normal false 61 198 21 [⟨21,109,3861,4320,118334147384,1,1⟩,⟨110,198,4360,7880,183999641328,1,1⟩] = true := by decide +kernel
theorem run62 : coverI normal false 62 198 21 [⟨21,109,3927,4320,121220858943,1,1⟩,⟨110,198,4360,7880,190700445066,1,1⟩] = true := by decide +kernel
theorem run63 : coverI normal false 63 198 21 [⟨21,109,3993,4320,124138356838,1,1⟩,⟨110,198,4360,7880,197546949735,1,1⟩] = true := by decide +kernel
theorem run64 : coverI normal false 64 198 22 [⟨22,110,4059,4360,128043347706,1,1⟩,⟨111,198,4400,7880,203608198910,1,1⟩] = true := by decide +kernel
theorem run65 : coverI normal false 65 198 22 [⟨22,110,4125,4360,131051154818,1,1⟩,⟨111,198,4400,7880,210716232610,1,1⟩] = true := by decide +kernel
theorem run66 : coverI normal false 66 198 22 [⟨22,110,4191,4360,134089450543,1,1⟩,⟨111,198,4400,7880,217971904625,1,1⟩] = true := by decide +kernel
theorem run67 : coverI normal false 67 198 23 [⟨23,110,4257,4360,137157941117,1,1⟩,⟨111,198,4400,7880,225376037567,1,1⟩] = true := by decide +kernel
theorem run68 : coverI normal false 68 198 23 [⟨23,110,4323,4360,140256322762,1,1⟩,⟨111,198,4400,7880,232929432458,1,1⟩] = true := by decide +kernel
theorem run69 : coverI normal false 69 198 23 [⟨23,110,4389,4389,143865956624,1,1⟩,⟨111,198,4400,7880,240632869087,1,1⟩] = true := by decide +kernel
theorem run70 : coverI normal false 70 198 24 [⟨24,111,4455,4455,148622167822,1,1⟩,⟨112,198,4455,7880,246948471703,1,1⟩] = true := by decide +kernel
theorem run71 : coverI normal false 71 198 24 [⟨24,111,4521,4521,153023284430,1,1⟩,⟨112,198,4521,7880,253037217417,1,1⟩] = true := by decide +kernel
theorem run72 : coverI normal false 72 198 24 [⟨24,111,4587,4587,157515989302,1,1⟩,⟨112,198,4587,7880,259200222183,1,1⟩] = true := by decide +kernel
theorem run73 : coverI normal false 73 198 25 [⟨25,111,4653,4653,162101414085,1,1⟩,⟨112,198,4653,7880,265437239071,1,1⟩] = true := by decide +kernel
theorem run74 : coverI normal false 74 198 25 [⟨25,111,4719,4719,166780686350,1,1⟩,⟨112,198,4719,7880,271748014793,1,1⟩] = true := by decide +kernel
theorem run75 : coverI normal false 75 198 25 [⟨25,111,4785,4785,171554929655,1,1⟩,⟨112,198,4785,7880,278132289967,1,1⟩] = true := by decide +kernel
theorem run76 : coverI normal false 76 198 26 [⟨26,112,4851,4851,176974272576,1,1⟩,⟨113,198,4851,7880,284589799359,1,1⟩] = true := by decide +kernel
theorem run77 : coverI normal false 77 198 26 [⟨26,112,4917,4917,181957654841,1,1⟩,⟨113,198,4917,7880,291120272109,1,1⟩] = true := by decide +kernel
theorem run78 : coverI normal false 78 198 26 [⟨26,112,4983,4983,187039620164,1,1⟩,⟨113,198,4983,7880,297723431940,1,1⟩] = true := by decide +kernel
theorem run79 : coverI normal false 79 198 27 [⟨27,112,5049,5049,192221276741,1,1⟩,⟨113,198,5049,7880,304398997356,1,1⟩] = true := by decide +kernel
theorem run80 : coverI normal false 80 198 27 [⟨27,112,5115,5115,197503729103,1,1⟩,⟨113,198,5115,7880,311146681821,1,1⟩] = true := by decide +kernel
theorem run81 : coverI normal false 81 198 27 [⟨27,112,5181,5181,202888078205,1,1⟩,⟨113,198,5181,7880,317966193931,1,1⟩] = true := by decide +kernel
theorem run82 : coverI normal false 82 198 28 [⟨28,113,5247,5247,209023341155,1,1⟩,⟨114,198,5247,7880,324857237571,1,1⟩] = true := by decide +kernel
theorem run83 : coverI normal false 83 198 28 [⟨28,113,5313,5313,214632192726,1,1⟩,⟨114,198,5313,7880,331819512058,1,1⟩] = true := by decide +kernel
theorem run84 : coverI normal false 84 198 28 [⟨28,113,5379,5379,220346487298,1,1⟩,⟨114,198,5379,7880,338852712282,1,1⟩] = true := by decide +kernel
theorem run85 : coverI normal false 85 198 29 [⟨29,113,5445,5445,226167312269,1,1⟩,⟨114,156,5445,6200,274953423623,1,1⟩,⟨157,177,6240,7040,290006462651,1,1⟩,⟨178,198,7080,7880,303391803870,1,1⟩] = true := by decide +kernel
theorem peak : coverI tall false 3 198 185 [⟨185,198,7360,7880,4369926281,1,1⟩] = true := by decide +kernel
theorem along {b u : ℕ} (hl : 3≤u) (hu : u≤85) (hb : b≤198)
    (hd : u≤3*b) (gap : u≤12 → broad.limit u < b) (he : u≤3 → b≤184) :
    Afford b u 0 0 0 (288*u*10000000000000) := by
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
    exact covered (b:=b) run11 (by decide) (by omega) hb
  · have hg := gap (by decide)
    norm_num [Trial.limit,broad] at hg
    exact covered (b:=b) run12 (by decide) (by omega) hb
  · exact covered (b:=b) run13 (by decide) (by omega) hb
  · exact covered (b:=b) run14 (by decide) (by omega) hb
  · exact covered (b:=b) run15 (by decide) (by omega) hb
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
end Aster71.Tests.Opening
end
