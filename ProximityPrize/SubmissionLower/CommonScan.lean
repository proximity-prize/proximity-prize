import ProximityPrize.SubmissionLower.Arc034
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000
noncomputable section
namespace Aster71.Tests.Opening
open Layers Raw Census Finset
def normal : Trial := ⟨292,0,0,0,[]⟩
def tall : Trial := ⟨370,0,0,0,[]⟩
theorem run3 : coverI normal false 3 184 44 [⟨44,44,1720,1720,1811552774,1,1⟩,⟨45,49,1760,1920,1913554271,1,1⟩,⟨50,66,1960,2600,2225682837,1,1⟩,⟨67,125,2640,4960,3072235355,1,1⟩,⟨126,184,5000,7320,3731653150,1,1⟩] = true := by decide +kernel
theorem run4 : coverI normal false 4 197 40 [⟨40,49,1560,1920,2679697339,1,1⟩,⟨50,123,1960,4880,4261863761,1,1⟩,⟨124,197,4920,7840,5400914422,1,1⟩] = true := by decide +kernel
theorem run5 : coverI normal false 5 197 37 [⟨37,37,1440,1440,2990852964,1,1⟩,⟨38,57,1480,2240,3718869483,1,1⟩,⟨58,197,2280,7840,6942954899,1,1⟩] = true := by decide +kernel
theorem run6 : coverI normal false 6 197 35 [⟨35,45,1360,1760,4038202598,1,1⟩,⟨46,197,1800,7840,8494508559,1,1⟩] = true := by decide +kernel
theorem run7 : coverI normal false 7 197 33 [⟨33,53,1280,2080,5186984041,1,1⟩,⟨54,197,2120,7840,10059902863,1,1⟩] = true := by decide +kernel
theorem run8 : coverI normal false 8 197 30 [⟨30,50,1160,1960,5821456989,1,1⟩,⟨51,197,2000,7840,11642682231,1,1⟩] = true := by decide +kernel
theorem run9 : coverI normal false 9 197 26 [⟨26,36,1000,1400,5611260297,1,1⟩,⟨37,197,1440,7840,13246018754,1,1⟩] = true := by decide +kernel
theorem run10 : coverI normal false 10 197 21 [⟨21,32,800,1240,5930530656,1,1⟩,⟨33,197,1280,7840,14872860147,1,1⟩] = true := by decide +kernel
theorem run11 : coverI normal false 11 197 14 [⟨14,19,561,720,6052575185,1,1⟩,⟨20,64,760,2520,9470434943,1,1⟩,⟨65,197,2560,7840,16525990338,1,1⟩] = true := by decide +kernel
theorem run12 : coverI normal false 12 197 6 [⟨6,6,627,627,5687537109,1,1⟩,⟨7,18,627,680,6486544439,1,1⟩,⟨19,108,720,4280,14743135537,1,1⟩,⟨109,197,4320,7840,18208056322,1,1⟩] = true := by decide +kernel
theorem run13 : coverI normal false 13 197 5 [⟨5,29,693,1120,8908083692,1,1⟩,⟨30,197,1160,7840,19921580668,1,1⟩] = true := by decide +kernel
theorem run14 : coverI normal false 14 197 5 [⟨5,53,759,2080,12999654699,1,1⟩,⟨54,197,2120,7840,21668967589,1,1⟩] = true := by decide +kernel
theorem run15 : coverI normal false 15 197 5 [⟨5,53,825,2080,14005770113,1,1⟩,⟨54,197,2120,7840,23452506119,1,1⟩] = true := by decide +kernel
theorem run16 : coverI normal false 16 197 6 [⟨6,53,891,2080,15020132167,1,1⟩,⟨54,197,2120,7840,25274372057,1,1⟩] = true := by decide +kernel
theorem run17 : coverI normal false 17 197 6 [⟨6,53,957,2080,16043011370,1,1⟩,⟨54,197,2120,7840,27136629544,1,1⟩] = true := by decide +kernel
theorem run18 : coverI normal false 18 197 6 [⟨6,53,1023,2080,17074656717,1,1⟩,⟨54,197,2120,7840,29041232670,1,1⟩] = true := by decide +kernel
theorem run19 : coverI normal false 19 197 7 [⟨7,102,1089,4040,25492965432,1,1⟩,⟨103,197,4080,7840,30990027312,1,1⟩] = true := by decide +kernel
theorem run20 : coverI normal false 20 197 7 [⟨7,102,1155,4040,27022958605,1,1⟩,⟨103,197,4080,7840,32984753297,1,1⟩] = true := by decide +kernel
theorem run21 : coverI normal false 21 197 7 [⟨7,102,1221,4040,28575373011,1,1⟩,⟨103,197,4080,7840,35027046910,1,1⟩] = true := by decide +kernel
theorem run22 : coverI normal false 22 197 8 [⟨8,102,1287,4040,30150928596,1,1⟩,⟨103,197,4080,7840,37118443714,1,1⟩] = true := by decide +kernel
theorem run23 : coverI normal false 23 197 8 [⟨8,102,1353,4040,31750304809,1,1⟩,⟨103,197,4080,7840,39260381668,1,1⟩] = true := by decide +kernel
theorem run24 : coverI normal false 24 197 8 [⟨8,102,1419,4040,33374141299,1,1⟩,⟨103,197,4080,7840,41454204475,1,1⟩] = true := by decide +kernel
theorem run25 : coverI normal false 25 197 9 [⟨9,103,1485,4080,35217612899,1,1⟩,⟨104,197,4120,7840,43701165126,1,1⟩] = true := by decide +kernel
theorem run26 : coverI normal false 26 197 9 [⟨9,103,1551,4080,36903405612,1,1⟩,⟨104,197,4120,7840,46002429588,1,1⟩] = true := by decide +kernel
theorem run27 : coverI normal false 27 197 9 [⟨9,103,1617,4080,38615718856,1,1⟩,⟨104,197,4120,7840,48359080570,1,1⟩] = true := by decide +kernel
theorem run28 : coverI normal false 28 197 10 [⟨10,103,1683,4080,40355049662,1,1⟩,⟨104,197,4120,7840,50772121353,1,1⟩] = true := by decide +kernel
theorem run29 : coverI normal false 29 197 10 [⟨10,103,1749,4080,42121858944,1,1⟩,⟨104,197,4120,7840,53242479620,1,1⟩] = true := by decide +kernel
theorem run30 : coverI normal false 30 197 10 [⟨10,103,1815,4080,43916572446,1,1⟩,⟨104,197,4120,7840,55771011264,1,1⟩] = true := by decide +kernel
theorem run31 : coverI normal false 31 197 11 [⟨11,104,1881,4120,46006987184,1,1⟩,⟨105,197,4160,7840,58358504138,1,1⟩] = true := by decide +kernel
theorem run32 : coverI normal false 32 197 11 [⟨11,104,1947,4120,47872279916,1,1⟩,⟨105,197,4160,7840,61005681732,1,1⟩] = true := by decide +kernel
theorem run33 : coverI normal false 33 197 11 [⟨11,57,2013,2240,35073625222,1,1⟩,⟨58,197,2280,7840,71093970532,1,1⟩] = true := by decide +kernel
theorem run34 : coverI normal false 34 197 12 [⟨12,58,2079,2280,36672309750,1,1⟩,⟨59,197,2320,7840,74736732972,1,1⟩] = true := by decide +kernel
theorem run35 : coverI normal false 35 197 12 [⟨12,58,2145,2280,37945577851,1,1⟩,⟨59,197,2320,7840,79145246924,1,1⟩] = true := by decide +kernel
theorem run36 : coverI normal false 36 197 12 [⟨12,58,2211,2280,39230510275,1,1⟩,⟨59,197,2320,7840,83706347412,1,1⟩] = true := by decide +kernel
theorem run37 : coverI normal false 37 197 13 [⟨13,59,2277,2320,40922342611,1,1⟩,⟨60,197,2360,7840,87669823464,1,1⟩] = true := by decide +kernel
theorem run38 : coverI normal false 38 197 13 [⟨13,59,2343,2343,42399173070,1,1⟩,⟨60,197,2360,7840,92501576435,1,1⟩] = true := by decide +kernel
theorem run39 : coverI normal false 39 197 13 [⟨13,59,2409,2409,44194115383,1,1⟩,⟨60,197,2409,7840,96494820157,1,1⟩] = true := by decide +kernel
theorem run40 : coverI normal false 40 197 14 [⟨14,59,2475,2475,46031718683,1,1⟩,⟨60,197,2475,7840,100228567990,1,1⟩] = true := by decide +kernel
theorem run41 : coverI normal false 41 197 14 [⟨14,59,2541,2541,47912944861,1,1⟩,⟨60,197,2541,7840,104038136821,1,1⟩] = true := by decide +kernel
theorem run42 : coverI normal false 42 197 14 [⟨14,59,2607,2607,49838773099,1,1⟩,⟨60,197,2607,7840,107923829088,1,1⟩] = true := by decide +kernel
theorem run43 : coverI normal false 43 197 15 [⟨15,60,2673,2673,51986371439,1,1⟩,⟨61,197,2673,7840,111885908639,1,1⟩] = true := by decide +kernel
theorem run44 : coverI normal false 44 197 15 [⟨15,60,2739,2739,54011549512,1,1⟩,⟨61,197,2739,7840,115924603169,1,1⟩] = true := by decide +kernel
theorem run45 : coverI normal false 45 197 15 [⟨15,60,2805,2805,56084603854,1,1⟩,⟨61,197,2805,7840,120040106508,1,1⟩] = true := by decide +kernel
theorem run46 : coverI normal false 46 197 16 [⟨16,61,2871,2871,58404875103,1,1⟩,⟨62,197,2871,7840,124232580769,1,1⟩] = true := by decide +kernel
theorem run47 : coverI normal false 47 197 16 [⟨16,106,2937,4200,80573055029,1,1⟩,⟨107,197,4240,7840,108208550714,1,1⟩] = true := by decide +kernel
theorem run48 : coverI normal false 48 197 16 [⟨16,106,3003,4200,82971402995,1,1⟩,⟨107,197,4240,7840,111868873305,1,1⟩] = true := by decide +kernel
theorem run49 : coverI normal false 49 197 17 [⟨17,107,3069,4240,85981753933,1,1⟩,⟨108,197,4280,7840,116241641424,1,1⟩] = true := by decide +kernel
theorem run50 : coverI normal false 50 197 17 [⟨17,107,3135,4240,88466094156,1,1⟩,⟨108,197,4280,7840,121337429639,1,1⟩] = true := by decide +kernel
theorem run51 : coverI normal false 51 197 17 [⟨17,107,3201,4240,90982824095,1,1⟩,⟨108,197,4280,7840,126567793300,1,1⟩] = true := by decide +kernel
theorem run52 : coverI normal false 52 197 18 [⟨18,107,3267,4240,93531839749,1,1⟩,⟨108,197,4280,7840,131933958877,1,1⟩] = true := by decide +kernel
theorem run53 : coverI normal false 53 197 18 [⟨18,107,3333,4240,96113020939,1,1⟩,⟨108,197,4280,7840,137437123729,1,1⟩] = true := by decide +kernel
theorem run54 : coverI normal false 54 197 18 [⟨18,107,3399,4240,98726231874,1,1⟩,⟨108,197,4280,7840,143078456665,1,1⟩] = true := by decide +kernel
theorem run55 : coverI normal false 55 197 19 [⟨19,108,3465,4280,102090193903,1,1⟩,⟨109,197,4320,7840,148168333298,1,1⟩] = true := by decide +kernel
theorem run56 : coverI normal false 56 197 19 [⟨19,108,3531,4280,104791974267,1,1⟩,⟨109,197,4320,7840,154061921323,1,1⟩] = true := by decide +kernel
theorem run57 : coverI normal false 57 197 19 [⟨19,108,3597,4280,107525799246,1,1⟩,⟨109,197,4320,7840,160096361418,1,1⟩] = true := by decide +kernel
theorem run58 : coverI normal false 58 197 20 [⟨20,108,3663,4280,110291478137,1,1⟩,⟨109,197,4320,7840,166272708729,1,1⟩] = true := by decide +kernel
theorem run59 : coverI normal false 59 197 20 [⟨20,108,3729,4280,113088807035,1,1⟩,⟨109,197,4320,7840,172591992642,1,1⟩] = true := by decide +kernel
theorem run60 : coverI normal false 60 197 20 [⟨20,108,3795,4280,115917569239,1,1⟩,⟨109,197,4320,7840,179055217276,1,1⟩] = true := by decide +kernel
theorem run61 : coverI normal false 61 197 21 [⟨21,109,3861,4320,119653818291,1,1⟩,⟨110,197,4360,7840,184809732785,1,1⟩] = true := by decide +kernel
theorem run62 : coverI normal false 62 197 21 [⟨21,109,3927,4320,122572839879,1,1⟩,⟨110,197,4360,7840,191532699390,1,1⟩] = true := by decide +kernel
theorem run63 : coverI normal false 63 197 21 [⟨21,109,3993,4320,125523096598,1,1⟩,⟨110,197,4360,7840,198401797192,1,1⟩] = true := by decide +kernel
theorem run64 : coverI normal false 64 197 22 [⟨22,109,4059,4320,128504326656,1,1⟩,⟨110,197,4360,7840,205417929692,1,1⟩] = true := by decide +kernel
theorem run65 : coverI normal false 65 197 22 [⟨22,109,4125,4320,131516257217,1,1⟩,⟨110,197,4360,7840,212581977466,1,1⟩] = true := by decide +kernel
theorem run66 : coverI normal false 66 197 22 [⟨22,109,4191,4320,134558604690,1,1⟩,⟨110,197,4360,7840,219894798562,1,1⟩] = true := by decide +kernel
theorem run67 : coverI normal false 67 197 23 [⟨23,110,4257,4360,138683755122,1,1⟩,⟨111,197,4400,7840,226321427471,1,1⟩] = true := by decide +kernel
theorem run68 : coverI normal false 68 197 23 [⟨23,110,4323,4360,141817333630,1,1⟩,⟨111,197,4400,7840,233899598280,1,1⟩] = true := by decide +kernel
theorem run69 : coverI normal false 69 197 23 [⟨23,110,4389,4389,145465129307,1,1⟩,⟨111,197,4400,7840,241628296258,1,1⟩] = true := by decide +kernel
theorem run70 : coverI normal false 70 197 24 [⟨24,110,4455,4455,149803823177,1,1⟩,⟨111,197,4455,7840,247963331707,1,1⟩] = true := by decide +kernel
theorem run71 : coverI normal false 71 197 24 [⟨24,110,4521,4521,154233469143,1,1⟩,⟨111,197,4521,7840,254070548463,1,1⟩] = true := by decide +kernel
theorem run72 : coverI normal false 72 197 24 [⟨24,110,4587,4587,158755214750,1,1⟩,⟨111,197,4587,7840,260252313497,1,1⟩] = true := by decide +kernel
theorem run73 : coverI normal false 73 197 25 [⟨25,111,4653,4653,163876029214,1,1⟩,⟨112,197,4653,7840,266508384100,1,1⟩] = true := by decide +kernel
theorem run74 : coverI normal false 74 197 25 [⟨25,111,4719,4719,168600544011,1,1⟩,⟨112,197,4719,7840,272838511036,1,1⟩] = true := by decide +kernel
theorem run75 : coverI normal false 75 197 25 [⟨25,111,4785,4785,173420844031,1,1⟩,⟨112,197,4785,7840,279242438811,1,1⟩] = true := by decide +kernel
theorem run76 : coverI normal false 76 197 26 [⟨26,111,4851,4851,178338060762,1,1⟩,⟨112,197,4851,7840,285719905917,1,1⟩] = true := by decide +kernel
theorem run77 : coverI normal false 77 197 26 [⟨26,111,4917,4917,183353321794,1,1⟩,⟨112,197,4917,7840,292270645061,1,1⟩] = true := by decide +kernel
theorem run78 : coverI normal false 78 197 26 [⟨26,111,4983,4983,188467750895,1,1⟩,⟨112,197,4983,7840,298894383383,1,1⟩] = true := by decide +kernel
theorem run79 : coverI normal false 79 197 27 [⟨27,112,5049,5049,194283081065,1,1⟩,⟨113,197,5049,7840,305590842649,1,1⟩] = true := by decide +kernel
theorem run80 : coverI normal false 80 197 27 [⟨27,112,5115,5115,199615942156,1,1⟩,⟨113,197,5115,7840,312359739440,1,1⟩] = true := by decide +kernel
theorem run81 : coverI normal false 81 197 27 [⟨27,112,5181,5181,205051587367,1,1⟩,⟨113,197,5181,7840,319200785324,1,1⟩] = true := by decide +kernel
theorem run82 : coverI normal false 82 197 28 [⟨28,112,5247,5247,210591125874,1,1⟩,⟨113,197,5247,7840,326113687014,1,1⟩] = true := by decide +kernel
theorem run83 : coverI normal false 83 197 28 [⟨28,70,5313,5313,188009088792,1,1⟩,⟨71,197,5313,7840,333098146521,1,1⟩] = true := by decide +kernel
theorem run84 : coverI normal false 84 196 28 [⟨28,70,5379,5379,193001665820,1,1⟩,⟨71,196,5379,7800,338494944176,1,1⟩] = true := by decide +kernel
theorem peak : coverI tall false 3 197 185 [⟨185,197,7360,7840,4346895316,1,1⟩] = true := by decide +kernel
theorem full_width :
    Afford 197 84 0 0 0 245600000000000000 := by
  let w : Window := ⟨197,197,7840,7840,286474339119,1,1⟩
  have hl : light 197 84 0 0 0 := by decide +kernel
  have hw : windowI w 84 0 0 0 245600000000000000 7756600000 := by decide +kernel
  exact Or.inr ⟨hl.sound le_rfl,hw.sound (by decide) (by decide) (by decide)⟩

theorem along {b u : ℕ} (hl : 3≤u) (hu : u≤84) (hb : b≤197)
    (last : u=84 → b≤196) (hd : u≤3*b) (gap : u≤12 → broad.limit u < b) (he : u≤3 → b≤184) :
    Afford b u 0 0 0 (292*u*10000000000000) := by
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
  · exact covered (b:=b) run84 (by decide) (by omega) (last rfl)
end Aster71.Tests.Opening
end
