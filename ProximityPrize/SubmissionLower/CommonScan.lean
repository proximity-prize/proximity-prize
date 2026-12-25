import ProximityPrize.SubmissionLower.Arc034
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000
noncomputable section
namespace Aster71.Tests.Opening
open Layers Raw Census Finset
def normal : Trial := ⟨288,0,0,0,[]⟩
def tall : Trial := ⟨315,0,0,0,[]⟩
theorem run3 : coverI normal false 3 187 43 [⟨43,45,1680,1760,1825381155,1,1⟩,⟨46,54,1800,2120,2002695211,1,1⟩,⟨55,88,2160,3480,2564250750,1,1⟩,⟨89,138,3520,5480,3216805006,1,1⟩,⟨139,187,5520,7440,3747797035,1,1⟩] = true := by decide +kernel
theorem run4 : coverI normal false 4 195 39 [⟨39,58,1520,2280,2906785059,1,1⟩,⟨59,195,2320,7760,5352823409,1,1⟩] = true := by decide +kernel
theorem run5 : coverI normal false 5 195 36 [⟨36,40,1400,1560,3098494696,1,1⟩,⟨41,118,1600,4680,5343032509,1,1⟩,⟨119,195,4720,7760,6881069812,1,1⟩] = true := by decide +kernel
theorem run6 : coverI normal false 6 195 34 [⟨34,44,1320,1720,3976828768,1,1⟩,⟨45,195,1760,7760,8418712232,1,1⟩] = true := by decide +kernel
theorem run7 : coverI normal false 7 195 31 [⟨31,33,1200,1280,4074097081,1,1⟩,⟨34,114,1320,4520,7595782533,1,1⟩,⟨115,195,4560,7760,9970036965,1,1⟩] = true := by decide +kernel
theorem run8 : coverI normal false 8 195 28 [⟨28,33,1080,1280,4710510984,1,1⟩,⟨34,114,1320,4520,8779759340,1,1⟩,⟨115,195,4560,7760,11538553876,1,1⟩] = true := by decide +kernel
theorem run9 : coverI normal false 9 195 25 [⟨25,46,960,1800,6313848490,1,1⟩,⟨47,195,1840,7760,13127403497,1,1⟩] = true := by decide +kernel
theorem run10 : coverI normal false 10 195 19 [⟨19,24,720,920,5123760525,1,1⟩,⟨25,110,960,4360,10976656372,1,1⟩,⟨111,195,4400,7760,14739503696,1,1⟩] = true := by decide +kernel
theorem run11 : coverI normal false 11 195 13 [⟨13,24,561,920,6725482534,1,1⟩,⟨25,110,960,4360,12170983800,1,1⟩,⟨111,195,4400,7760,16377609748,1,1⟩] = true := by decide +kernel
theorem run12 : coverI normal false 12 195 4 [⟨4,4,779,779,5420682949,1,1⟩,⟨5,10,627,627,5855260078,1,1⟩,⟨11,34,627,1320,8765180852,1,1⟩,⟨35,195,1360,7760,18044340984,1,1⟩] = true := by decide +kernel
theorem run13 : coverI normal false 13 195 5 [⟨5,28,693,1080,8687801605,1,1⟩,⟨29,195,1120,7760,19742193204,1,1⟩] = true := by decide +kernel
theorem run14 : coverI normal false 14 195 5 [⟨5,52,759,2040,12780029711,1,1⟩,⟨53,195,2080,7760,21473544725,1,1⟩] = true := by decide +kernel
theorem run15 : coverI normal false 15 195 5 [⟨5,52,825,2040,13768583425,1,1⟩,⟨53,195,2080,7760,23240659539,1,1⟩] = true := by decide +kernel
theorem run16 : coverI normal false 16 195 6 [⟨6,53,891,2080,14907452480,1,1⟩,⟨54,195,2120,7760,25045689279,1,1⟩] = true := by decide +kernel
theorem run17 : coverI normal false 17 195 6 [⟨6,53,957,2080,15922280166,1,1⟩,⟨54,195,2120,7760,26890674788,1,1⟩] = true := by decide +kernel
theorem run18 : coverI normal false 18 195 6 [⟨6,53,1023,2080,16945778822,1,1⟩,⟨54,195,2120,7760,28777547735,1,1⟩] = true := by decide +kernel
theorem run19 : coverI normal false 19 195 7 [⟨7,101,1089,4000,25180894264,1,1⟩,⟨102,195,4040,7760,30708132457,1,1⟩] = true := by decide +kernel
theorem run20 : coverI normal false 20 195 7 [⟨7,101,1155,4000,26691550380,1,1⟩,⟨102,195,4040,7760,32684148115,1,1⟩] = true := by decide +kernel
theorem run21 : coverI normal false 21 195 7 [⟨7,101,1221,4000,28224266543,1,1⟩,⟨102,195,4040,7760,34707211190,1,1⟩] = true := by decide +kernel
theorem run22 : coverI normal false 22 195 8 [⟨8,101,1287,4000,29779749166,1,1⟩,⟨102,195,4040,7760,36778838297,1,1⟩] = true := by decide +kernel
theorem run23 : coverI normal false 23 195 8 [⟨8,101,1353,4000,31358664497,1,1⟩,⟨102,195,4040,7760,38900449280,1,1⟩] = true := by decide +kernel
theorem run24 : coverI normal false 24 195 8 [⟨8,101,1419,4000,32961639330,1,1⟩,⟨102,195,4040,7760,41073370542,1,1⟩] = true := by decide +kernel
theorem run25 : coverI normal false 25 195 9 [⟨9,102,1485,4040,34783466539,1,1⟩,⟨103,195,4080,7760,43298838564,1,1⟩] = true := by decide +kernel
theorem run26 : coverI normal false 26 195 9 [⟨9,102,1551,4040,36447536914,1,1⟩,⟨103,195,4080,7760,45578003566,1,1⟩] = true := by decide +kernel
theorem run27 : coverI normal false 27 195 9 [⟨9,102,1617,4040,38137689588,1,1⟩,⟨103,195,4080,7760,47911933245,1,1⟩] = true := by decide +kernel
theorem run28 : coverI normal false 28 195 10 [⟨10,102,1683,4040,39854410055,1,1⟩,⟨103,195,4080,7760,50301616578,1,1⟩] = true := by decide +kernel
theorem run29 : coverI normal false 29 195 10 [⟨10,102,1749,4040,41598148021,1,1⟩,⟨103,195,4080,7760,52747967616,1,1⟩] = true := by decide +kernel
theorem run30 : coverI normal false 30 195 10 [⟨10,102,1815,4040,43369318356,1,1⟩,⟨103,195,4080,7760,55251829262,1,1⟩] = true := by decide +kernel
theorem run31 : coverI normal false 31 195 11 [⟨11,103,1881,4080,45435187192,1,1⟩,⟨104,195,4120,7760,57813976994,1,1⟩] = true := by decide +kernel
theorem run32 : coverI normal false 32 195 11 [⟨11,103,1947,4080,47275933897,1,1⟩,⟨104,195,4120,7760,60435122505,1,1⟩] = true := by decide +kernel
theorem run33 : coverI normal false 33 195 11 [⟨11,103,2013,4080,49145576356,1,1⟩,⟨104,195,4120,7760,63115917243,1,1⟩] = true := by decide +kernel
theorem run34 : coverI normal false 34 195 12 [⟨12,103,2079,4080,51044406009,1,1⟩,⟨104,195,4120,7760,65856955843,1,1⟩] = true := by decide +kernel
theorem run35 : coverI normal false 35 195 12 [⟨12,57,2145,2240,37290996855,1,1⟩,⟨58,195,2280,7760,78829428567,1,1⟩] = true := by decide +kernel
theorem run36 : coverI normal false 36 195 12 [⟨12,57,2211,2240,38550783031,1,1⟩,⟨58,195,2280,7760,83370409950,1,1⟩] = true := by decide +kernel
theorem run37 : coverI normal false 37 195 13 [⟨13,58,2277,2280,40216976371,1,1⟩,⟨59,195,2320,7760,87302973080,1,1⟩] = true := by decide +kernel
theorem run38 : coverI normal false 38 195 13 [⟨13,58,2343,2343,41933127192,1,1⟩,⟨59,195,2343,7760,91659127046,1,1⟩] = true := by decide +kernel
theorem run39 : coverI normal false 39 195 13 [⟨13,58,2409,2409,43709888296,1,1⟩,⟨59,195,2409,7760,95268753114,1,1⟩] = true := by decide +kernel
theorem run40 : coverI normal false 40 195 14 [⟨14,59,2475,2475,45684685626,1,1⟩,⟨60,195,2475,7760,98952708804,1,1⟩] = true := by decide +kernel
theorem run41 : coverI normal false 41 195 14 [⟨14,59,2541,2541,47553414053,1,1⟩,⟨60,195,2541,7760,102711327321,1,1⟩] = true := by decide +kernel
theorem run42 : coverI normal false 42 195 14 [⟨14,59,2607,2607,49466591583,1,1⟩,⟨60,195,2607,7760,106544901181,1,1⟩] = true := by decide +kernel
theorem run43 : coverI normal false 43 195 15 [⟨15,60,2673,2673,51600874864,1,1⟩,⟨61,195,2673,7760,110453684777,1,1⟩] = true := by decide +kernel
theorem run44 : coverI normal false 44 195 15 [⟨15,60,2739,2739,53613087185,1,1⟩,⟨61,195,2739,7760,114437896788,1,1⟩] = true := by decide +kernel
theorem run45 : coverI normal false 45 195 15 [⟨15,60,2805,2805,55673019902,1,1⟩,⟨61,195,2805,7760,118497722441,1,1⟩] = true := by decide +kernel
theorem run46 : coverI normal false 46 195 16 [⟨16,105,2871,4160,77207820861,1,1⟩,⟨106,195,4200,7760,103600629742,1,1⟩] = true := by decide +kernel
theorem run47 : coverI normal false 47 195 16 [⟨16,105,2937,4160,79540978777,1,1⟩,⟨106,195,4200,7760,107158492633,1,1⟩] = true := by decide +kernel
theorem run48 : coverI normal false 48 195 16 [⟨16,105,3003,4160,81905625348,1,1⟩,⟨106,195,4200,7760,110882399952,1,1⟩] = true := by decide +kernel
theorem run49 : coverI normal false 49 195 17 [⟨17,106,3069,4200,84880440909,1,1⟩,⟨107,195,4240,7760,115276658935,1,1⟩] = true := by decide +kernel
theorem run50 : coverI normal false 50 195 17 [⟨17,106,3135,4200,87329767121,1,1⟩,⟨107,195,4240,7760,120327141207,1,1⟩] = true := by decide +kernel
theorem run51 : coverI normal false 51 195 17 [⟨17,106,3201,4200,89810840935,1,1⟩,⟨107,195,4240,7760,125510812126,1,1⟩] = true := by decide +kernel
theorem run52 : coverI normal false 52 195 18 [⟨18,106,3267,4200,92323552756,1,1⟩,⟨107,195,4240,7760,130828877070,1,1⟩] = true := by decide +kernel
theorem run53 : coverI normal false 53 195 18 [⟨18,106,3333,4200,94867776960,1,1⟩,⟨107,195,4240,7760,136282512391,1,1⟩] = true := by decide +kernel
theorem run54 : coverI normal false 54 195 18 [⟨18,106,3399,4200,97443372450,1,1⟩,⟨107,195,4240,7760,141872865974,1,1⟩] = true := by decide +kernel
theorem run55 : coverI normal false 55 195 19 [⟨19,107,3465,4240,100767542269,1,1⟩,⟨108,195,4280,7760,146909714140,1,1⟩] = true := by decide +kernel
theorem run56 : coverI normal false 56 195 19 [⟨19,107,3531,4240,103430320057,1,1⟩,⟨108,195,4280,7760,152749355963,1,1⟩] = true := by decide +kernel
theorem run57 : coverI normal false 57 195 19 [⟨19,107,3597,4240,106124467740,1,1⟩,⟨108,195,4280,7760,158728338638,1,1⟩] = true := by decide +kernel
theorem run58 : coverI normal false 58 195 20 [⟨20,107,3663,4240,108849789808,1,1⟩,⟨108,195,4280,7760,164847696724,1,1⟩] = true := by decide +kernel
theorem run59 : coverI normal false 59 195 20 [⟨20,107,3729,4240,111606077655,1,1⟩,⟨108,195,4280,7760,171108439080,1,1⟩] = true := by decide +kernel
theorem run60 : coverI normal false 60 195 20 [⟨20,107,3795,4240,114393109984,1,1⟩,⟨108,195,4280,7760,177511549356,1,1⟩] = true := by decide +kernel
theorem run61 : coverI normal false 61 195 21 [⟨21,108,3861,4280,118085075972,1,1⟩,⟨109,195,4320,7760,183203884473,1,1⟩] = true := by decide +kernel
theorem run62 : coverI normal false 62 195 21 [⟨21,108,3927,4280,120960915473,1,1⟩,⟨109,195,4320,7760,189863535566,1,1⟩] = true := by decide +kernel
theorem run63 : coverI normal false 63 195 21 [⟨21,108,3993,4280,123867286998,1,1⟩,⟨109,195,4320,7760,196667685282,1,1⟩] = true := by decide +kernel
theorem run64 : coverI normal false 64 195 22 [⟨22,108,4059,4280,126803924516,1,1⟩,⟨109,195,4320,7760,203617216909,1,1⟩] = true := by decide +kernel
theorem run65 : coverI normal false 65 195 22 [⟨22,108,4125,4280,129770551028,1,1⟩,⟨109,195,4320,7760,210712990846,1,1⟩] = true := by decide +kernel
theorem run66 : coverI normal false 66 195 22 [⟨22,108,4191,4280,132766878845,1,1⟩,⟨109,195,4320,7760,217955845008,1,1⟩] = true := by decide +kernel
theorem run67 : coverI normal false 67 195 23 [⟨23,109,4257,4320,136843047776,1,1⟩,⟨110,195,4360,7760,224310513414,1,1⟩] = true := by decide +kernel
theorem run68 : coverI normal false 68 195 23 [⟨23,109,4323,4323,139977723629,1,1⟩,⟨110,195,4360,7760,231815289429,1,1⟩] = true := by decide +kernel
theorem run69 : coverI normal false 69 195 23 [⟨23,109,4389,4389,144193854221,1,1⟩,⟨110,195,4389,7760,238676393330,1,1⟩] = true := by decide +kernel
theorem run70 : coverI normal false 70 195 24 [⟨24,109,4455,4455,148499227989,1,1⟩,⟨110,195,4455,7760,244621252299,1,1⟩] = true := by decide +kernel
theorem run71 : coverI normal false 71 195 24 [⟨24,109,4521,4521,152894990979,1,1⟩,⟨110,195,4521,7760,250639558686,1,1⟩] = true := by decide +kernel
theorem run72 : coverI normal false 72 195 24 [⟨24,109,4587,4587,157382285114,1,1⟩,⟨110,195,4587,7760,256731072834,1,1⟩] = true := by decide +kernel
theorem run73 : coverI normal false 73 195 25 [⟨25,110,4653,4653,162467095626,1,1⟩,⟨111,195,4653,7760,262895548339,1,1⟩] = true := by decide +kernel
theorem run74 : coverI normal false 74 195 25 [⟨25,110,4719,4719,167155979655,1,1⟩,⟨111,195,4719,7760,269132732326,1,1⟩] = true := by decide +kernel
theorem run75 : coverI normal false 75 195 25 [⟨25,110,4785,4785,171940063120,1,1⟩,⟨111,195,4785,7760,275442365712,1,1⟩] = true := by decide +kernel
theorem run76 : coverI normal false 76 195 26 [⟨26,110,4851,4851,176820471996,1,1⟩,⟨111,195,4851,7760,281824183451,1,1⟩] = true := by decide +kernel
theorem run77 : coverI normal false 77 195 26 [⟨26,110,4917,4917,181798328392,1,1⟩,⟨111,195,4917,7760,288277914760,1,1⟩] = true := by decide +kernel
theorem run78 : coverI normal false 78 195 26 [⟨26,110,4983,4983,186874750621,1,1⟩,⟨111,195,4983,7760,294803283327,1,1⟩] = true := by decide +kernel
theorem run79 : coverI normal false 79 195 27 [⟨27,111,5049,5049,192650324263,1,1⟩,⟨112,195,5049,7760,301400007512,1,1⟩] = true := by decide +kernel
theorem run80 : coverI normal false 80 195 27 [⟨27,111,5115,5115,197943928443,1,1⟩,⟨112,195,5115,7760,308067800523,1,1⟩] = true := by decide +kernel
theorem run81 : coverI normal false 81 195 27 [⟨27,111,5181,5181,203339697681,1,1⟩,⟨112,195,5181,7760,314806370593,1,1⟩] = true := by decide +kernel
theorem run82 : coverI normal false 82 195 28 [⟨28,111,5247,5247,208838735808,1,1⟩,⟨112,195,5247,7760,321615421131,1,1⟩] = true := by decide +kernel
theorem run83 : coverI normal false 83 195 28 [⟨28,111,5313,5313,214442143239,1,1⟩,⟨112,195,5313,7760,328494650872,1,1⟩] = true := by decide +kernel
theorem run84 : coverI normal false 84 195 28 [⟨28,111,5379,5379,220151017057,1,1⟩,⟨112,195,5379,7760,335443754013,1,1⟩] = true := by decide +kernel
theorem peak : coverI tall false 3 195 188 [⟨188,195,7480,7760,4002806823,1,1⟩] = true := by decide +kernel

theorem along {b u : ℕ} (hl : 3≤u) (hu : u≤84) (hb : b≤195)
    (hd : u≤3*b) (gap : u≤11 → broad.limit u < b) (he : u≤3 → b≤187) :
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
  · exact covered (b:=b) run12 (by decide) (by omega) hb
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
end Aster71.Tests.Opening
end
