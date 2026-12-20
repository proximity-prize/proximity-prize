import ProximityPrize.SubmissionLower.Rated7039

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.EarlyExceptional7045.D10R2

/-- Retargeted from `Route7044ATblock2600R2.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨191,71,32,2350000,2262⟩
  | 1 => ⟨191,71,32,2350000,2770⟩
  | 2 => ⟨191,71,32,2350000,6885⟩
  | 3 => ⟨191,71,32,2350000,6429⟩
  | _ => ⟨191,71,32,2350000,2262⟩

def bonds : List AQInterval := [
  ⟨0,199,8,1312468,1374510,0,0,0⟩,
  ⟨0,195,7,1374511,1506721,29604992129,28960122374,0⟩,
  ⟨1,202,7,1506722,1705502,10623226789,9951631645,0⟩,
  ⟨1,199,6,1705503,1970203,1165576214,605785156,0⟩,
  ⟨2,172,3,1970204,2535971,122017072599,121724056028,0⟩,
  ⟨3,173,2,2535972,6000000,0,0,0⟩]

theorem tested : Rated.checkProfileCanon 4 book 122 1760 6000000 (383,122,58,2350000) 10 2 1 bonds = true := by
  decide +kernel

theorem valid : ∀ i : Fin 4, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.EarlyExceptional7045.D10R2

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.EarlyExceptional7045.D10R3

/-- Retargeted from `Route7044ATblock2340R3.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨360,118,57,2350000,2078⟩
  | 1 => ⟨336,122,55,2350000,2458⟩
  | 2 => ⟨275,118,57,2350000,2423⟩
  | 3 => ⟨275,118,57,2350000,2474⟩
  | 4 => ⟨275,118,57,2350000,2424⟩
  | 5 => ⟨191,71,32,2350000,13078⟩
  | _ => ⟨360,118,57,2350000,2078⟩

def bonds : List AQInterval := [
  ⟨0,357,12,1310707,1428774,12953487808,2765532486,0⟩,
  ⟨1,335,11,1428775,1523663,0,0,0⟩,
  ⟨2,281,9,1523664,1675194,54956155342,52185477161,0⟩,
  ⟨3,292,9,1675195,1913510,0,0,0⟩,
  ⟨4,281,7,1913511,2259618,95126996948,92368882907,0⟩,
  ⟨5,149,1,2259619,6000000,139363226753,139326560243,0⟩]

theorem tested : Rated.checkProfileCanon 6 book 122 1760 6000000 (383,122,58,2350000) 10 3 1 bonds = true := by
  decide +kernel

theorem valid : ∀ i : Fin 6, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.EarlyExceptional7045.D10R3

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.EarlyExceptional7045.D11R2

/-- Retargeted from `Route7044ATblock2600R2.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨191,71,32,2350000,2756⟩
  | 1 => ⟨191,71,32,2350000,2770⟩
  | 2 => ⟨191,71,32,2350000,2771⟩
  | 3 => ⟨191,71,32,2350000,4159⟩
  | 4 => ⟨191,71,32,2350000,2262⟩
  | _ => ⟨191,71,32,2350000,2756⟩

def bonds : List AQInterval := [
  ⟨0,199,7,1443539,1631194,3293041337,2623043302,0⟩,
  ⟨1,196,6,1631195,1850475,19818722850,19248160782,0⟩,
  ⟨2,206,6,1850476,2143579,11893241671,11313934013,0⟩,
  ⟨3,177,3,2143580,2829037,118622552123,118319691284,0⟩,
  ⟨4,175,2,2829038,6000000,0,0,0⟩]

theorem tested : Rated.checkProfileCanon 5 book 122 1760 6000000 (383,122,58,2350000) 11 2 1 bonds = true := by
  decide +kernel

theorem valid : ∀ i : Fin 5, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.EarlyExceptional7045.D11R2

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.EarlyExceptional7045.D11R3

/-- Retargeted from `Route7044ATblock2340R3.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨336,122,55,2350000,2458⟩
  | 1 => ⟨275,118,57,2350000,2423⟩
  | 2 => ⟨275,118,57,2350000,2424⟩
  | 3 => ⟨191,71,32,2350000,11706⟩
  | _ => ⟨336,122,55,2350000,2458⟩

def bonds : List AQInterval := [
  ⟨0,339,11,1441778,1586319,7770363213,2690916129,0⟩,
  ⟨1,286,9,1586320,1761595,51352206814,49750619471,0⟩,
  ⟨2,285,8,1761596,2033363,16109421725,13400522471,0⟩,
  ⟨2,287,7,2033364,2420465,50529539047,47036239774,0⟩,
  ⟨3,151,1,2420466,6000000,131758767478,131692816408,0⟩]

theorem tested : Rated.checkProfileCanon 4 book 122 1760 6000000 (383,122,58,2350000) 11 3 1 bonds = true := by
  decide +kernel

theorem valid : ∀ i : Fin 4, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.EarlyExceptional7045.D11R3

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.EarlyExceptional7045.D1R2

/-- Retargeted from `Route7044ATblock2600R2.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨269,73,36,2350000,2342⟩
  | 1 => ⟨259,70,34,2350000,2329⟩
  | 2 => ⟨259,74,36,2350000,2333⟩
  | 3 => ⟨274,79,36,2350000,2353⟩
  | 4 => ⟨284,88,43,2350000,1875⟩
  | _ => ⟨269,73,36,2350000,2342⟩

def bonds : List AQInterval := [
  ⟨0,216,17,132829,215879,39190423662,36576900402,0⟩,
  ⟨0,221,17,215880,287115,0,0,0⟩,
  ⟨1,217,16,287116,335099,8823956695,6769080412,0⟩,
  ⟨0,229,17,335100,356291,283446890,152104002,0⟩,
  ⟨0,228,16,356292,362497,9733558119,9767416229,0⟩,
  ⟨0,226,15,362498,373596,0,0,1⟩,
  ⟨0,228,15,373597,407133,0,0,1⟩,
  ⟨2,224,15,407134,448264,0,0,1⟩,
  ⟨3,225,10,448265,528227,0,0,1⟩,
  ⟨4,218,1,528228,6000000,0,0,1⟩]

theorem tested : Rated.checkProfileCanon 5 book 122 1760 6000000 (383,122,58,2350000) 1 2 1 bonds = true := by
  decide +kernel

theorem valid : ∀ i : Fin 5, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.EarlyExceptional7045.D1R2

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.EarlyExceptional7045.D2R2

/-- Retargeted from `Route7044ATblock2030R2.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨269,73,36,2350000,2342⟩
  | 1 => ⟨269,73,36,2350000,3043⟩
  | 2 => ⟨269,73,36,2350000,2932⟩
  | 3 => ⟨274,79,36,2350000,2882⟩
  | 4 => ⟨191,55,25,2350000,2895⟩
  | 5 => ⟨191,55,25,2350000,3170⟩
  | 6 => ⟨191,55,25,2350000,3241⟩
  | 7 => ⟨191,60,27,2350000,3348⟩
  | 8 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨269,73,36,2350000,2342⟩

def bonds : List AQInterval := [
  ⟨0,229,16,263900,371456,27812046537,25287648541,0⟩,
  ⟨1,228,15,371457,409563,0,0,1⟩,
  ⟨2,233,15,409564,471662,0,0,1⟩,
  ⟨3,242,15,471663,533270,0,0,1⟩,
  ⟨4,170,10,533271,579913,0,0,1⟩,
  ⟨5,172,10,579914,629519,727277904,129049594,0⟩,
  ⟨6,175,10,629520,679530,2266143180,1686940044,0⟩,
  ⟨7,178,10,679531,723137,17822116877,17098318259,0⟩,
  ⟨8,213,2,723138,6000000,0,0,0⟩]

theorem tested : Rated.checkProfileCanon 9 book 122 1760 6000000 (383,122,58,2350000) 2 2 1 bonds = true := by
  decide +kernel

theorem valid : ∀ i : Fin 9, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.EarlyExceptional7045.D2R2

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.EarlyExceptional7045.D3R2

/-- Retargeted from `Route7044ATblock2030R2.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨336,97,44,2350000,2433⟩
  | 1 => ⟨355,103,47,2350000,3081⟩
  | 2 => ⟨336,97,44,2350000,3147⟩
  | 3 => ⟨355,103,47,2350000,3128⟩
  | 4 => ⟨300,92,43,2350000,3790⟩
  | 5 => ⟨300,92,43,2350000,3597⟩
  | 6 => ⟨269,87,43,2350000,3089⟩
  | 7 => ⟨223,77,35,2350000,2928⟩
  | 8 => ⟨223,83,38,2350000,2818⟩
  | 9 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨336,97,44,2350000,2433⟩

def bonds : List AQInterval := [
  ⟨0,302,20,394971,521526,0,0,1⟩,
  ⟨1,319,19,521527,581555,0,0,1⟩,
  ⟨2,305,18,581556,620690,0,0,0⟩,
  ⟨3,327,19,620691,664478,15333556956,7697553310,0⟩,
  ⟨4,279,16,664479,700822,50999512555,46521115963,0⟩,
  ⟨5,278,15,700823,729692,102268996700,97878746040,0⟩,
  ⟨6,254,14,729693,774102,0,0,0⟩,
  ⟨7,216,12,774103,842214,2133536132,607703431,0⟩,
  ⟨8,221,12,842215,910645,30108282376,28305347304,0⟩,
  ⟨9,213,2,910646,6000000,0,0,0⟩]

theorem tested : Rated.checkProfileCanon 10 book 122 1760 6000000 (383,122,58,2350000) 3 2 1 bonds = true := by
  decide +kernel

theorem valid : ∀ i : Fin 10, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.EarlyExceptional7045.D3R2

end BundlePiece6

section BundlePiece7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.EarlyExceptional7045.D4R2

/-- Retargeted from `Route7044ATblock1760R2.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨379,113,56,2350000,3173⟩
  | 1 => ⟨355,103,47,2350000,3141⟩
  | 2 => ⟨300,92,43,2350000,5018⟩
  | 3 => ⟨306,99,47,2350000,4381⟩
  | 4 => ⟨223,77,35,2350000,4315⟩
  | 5 => ⟨239,88,40,2350000,4306⟩
  | 6 => ⟨223,83,38,2350000,2894⟩
  | 7 => ⟨275,118,57,2350000,3891⟩
  | 8 => ⟨284,88,43,2350000,14013⟩
  | _ => ⟨379,113,56,2350000,3173⟩

def bonds : List AQInterval := [
  ⟨0,345,21,526042,588395,0,0,1⟩,
  ⟨1,326,19,588396,655782,0,0,2⟩,
  ⟨2,276,15,655783,731917,0,0,2⟩,
  ⟨3,290,16,731918,775309,0,0,2⟩,
  ⟨4,215,12,775310,837732,960909670,0,0⟩,
  ⟨5,236,13,837733,896966,26148108619,23765196477,0⟩,
  ⟨6,219,11,896967,981165,4412791437,2896415889,0⟩,
  ⟨7,287,15,981166,1093721,23432859953,18428235906,0⟩,
  ⟨8,214,2,1093722,6000000,0,0,0⟩]

theorem tested : Rated.checkProfileCanon 9 book 122 1760 6000000 (383,122,58,2350000) 4 2 1 bonds = true := by
  decide +kernel

theorem valid : ∀ i : Fin 9, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.EarlyExceptional7045.D4R2

end BundlePiece7

section BundlePiece8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.EarlyExceptional7045.D5R2

/-- Retargeted from `Route7044ATblock1760R2.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨305,100,47,2350000,2203⟩
  | 1 => ⟨305,100,47,2350000,3344⟩
  | 2 => ⟨305,100,47,2350000,2088⟩
  | 3 => ⟨305,100,47,2350000,3352⟩
  | 4 => ⟨305,100,47,2350000,3381⟩
  | 5 => ⟨223,83,38,2350000,3039⟩
  | 6 => ⟨223,83,38,2350000,3148⟩
  | 7 => ⟨223,83,38,2350000,4322⟩
  | 8 => ⟨223,83,38,2350000,4303⟩
  | 9 => ⟨191,71,32,2350000,6587⟩
  | 10 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨305,100,47,2350000,2203⟩

def bonds : List AQInterval := [
  ⟨0,290,16,657113,754148,0,0,2⟩,
  ⟨1,290,16,754149,781223,1079938172,0,0⟩,
  ⟨2,294,16,781224,817866,8455228833,3394580778,0⟩,
  ⟨3,297,16,817867,859144,17489102734,12269849757,0⟩,
  ⟨4,300,16,859145,884428,24296283472,18558677413,0⟩,
  ⟨5,217,11,884429,911240,58580916420,56807614359,0⟩,
  ⟨6,219,11,911241,972707,3002130767,1465555294,0⟩,
  ⟨7,224,11,972708,1072477,15048557744,14615591590,0⟩,
  ⟨8,224,10,1072478,1203029,4681359532,3427502271,0⟩,
  ⟨9,152,2,1203030,2344370,220293538795,220136813438,0⟩,
  ⟨10,253,3,2344371,6000000,0,0,0⟩]

theorem tested : Rated.checkProfileCanon 11 book 122 1760 6000000 (383,122,58,2350000) 5 2 1 bonds = true := by
  decide +kernel

theorem valid : ∀ i : Fin 11, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.EarlyExceptional7045.D5R2

end BundlePiece8

section BundlePiece9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.EarlyExceptional7045.D5R3

/-- Retargeted from `Route7044ATblock2030R3.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨269,77,38,2350000,2346⟩
  | 1 => ⟨259,70,34,2350000,2962⟩
  | 2 => ⟨274,79,36,2350000,3308⟩
  | 3 => ⟨259,74,36,2350000,3168⟩
  | 4 => ⟨269,77,38,2350000,3070⟩
  | 5 => ⟨269,77,38,2350000,2914⟩
  | 6 => ⟨267,84,38,2350000,4313⟩
  | 7 => ⟨267,84,38,2350000,2877⟩
  | 8 => ⟨191,60,27,2350000,4209⟩
  | 9 => ⟨191,71,32,2350000,7501⟩
  | 10 => ⟨284,88,43,2350000,5567⟩
  | _ => ⟨269,77,38,2350000,2346⟩

def bonds : List AQInterval := [
  ⟨0,238,10,655352,763107,21328234035,19591059072,0⟩,
  ⟨1,229,9,763108,840908,4788959881,3612814253,0⟩,
  ⟨2,248,10,840909,894098,17963167180,17681239135,0⟩,
  ⟨3,234,9,894099,935654,0,0,0⟩,
  ⟨4,244,9,935655,1001773,11502339368,9984682458,0⟩,
  ⟨5,248,9,1001774,1072403,14846123172,14510546851,0⟩,
  ⟨6,249,9,1072404,1139004,11002222363,9259895414,0⟩,
  ⟨7,254,9,1139005,1241270,19404380570,17649795298,0⟩,
  ⟨8,182,6,1241271,1377631,0,0,0⟩,
  ⟨9,162,3,1377632,1880794,148701754323,148451551172,0⟩,
  ⟨10,258,3,1880795,6000000,0,0,0⟩]

theorem tested : Rated.checkProfileCanon 11 book 122 1760 6000000 (383,122,58,2350000) 5 3 1 bonds = true := by
  decide +kernel

theorem valid : ∀ i : Fin 11, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.EarlyExceptional7045.D5R3

end BundlePiece9

section BundlePiece10

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.EarlyExceptional7045.D6R2

/-- Retargeted from `Route7044ATblock1760R2.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨346,118,57,2350000,4227⟩
  | 1 => ⟨355,122,55,2350000,4473⟩
  | 2 => ⟨320,118,54,2350000,3094⟩
  | 3 => ⟨336,122,55,2350000,4463⟩
  | 4 => ⟨275,118,57,2350000,3852⟩
  | 5 => ⟨275,118,57,2350000,3891⟩
  | 6 => ⟨275,118,57,2350000,4455⟩
  | 7 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨346,118,57,2350000,4227⟩

def bonds : List AQInterval := [
  ⟨0,346,19,788184,892188,2002892568,0,0⟩,
  ⟨1,348,18,892189,905144,88849934644,73108360443,0⟩,
  ⟨2,315,16,905145,946690,0,0,0⟩,
  ⟨3,339,17,946691,1038550,0,0,0⟩,
  ⟨4,279,13,1038551,1142275,150797681387,140005257251,0⟩,
  ⟨5,289,13,1142276,1301014,46450985547,42048642554,0⟩,
  ⟨6,245,6,1301015,1588581,546728814947,544875025490,0⟩,
  ⟨7,255,3,1588582,6000000,0,0,0⟩]

theorem tested : Rated.checkProfileCanon 8 book 122 1760 6000000 (383,122,58,2350000) 6 2 1 bonds = true := by
  decide +kernel

theorem valid : ∀ i : Fin 8, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.EarlyExceptional7045.D6R2

end BundlePiece10

section BundlePiece11

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.EarlyExceptional7045.D6R3

/-- Retargeted from `Route7044ATblock2030R3.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨377,112,54,2350000,2089⟩
  | 1 => ⟨377,118,57,2350000,2644⟩
  | 2 => ⟨300,92,43,2350000,3842⟩
  | 3 => ⟨300,92,43,2350000,3772⟩
  | 4 => ⟨259,84,41,2350000,3106⟩
  | 5 => ⟨306,99,47,2350000,3003⟩
  | 6 => ⟨191,71,32,2350000,3915⟩
  | 7 => ⟨275,118,57,2350000,5634⟩
  | 8 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨377,112,54,2350000,2089⟩

def bonds : List AQInterval := [
  ⟨0,348,14,786423,934495,67255797515,59971959158,0⟩,
  ⟨1,352,14,934496,1017698,7246922393,0,0⟩,
  ⟨2,283,11,1017699,1085215,0,0,0⟩,
  ⟨3,280,10,1085216,1161360,14314684503,11665213395,0⟩,
  ⟨4,249,9,1161361,1249678,6039008619,4407204348,0⟩,
  ⟨5,295,10,1249679,1357155,3302088903,210145300,0⟩,
  ⟨6,186,6,1357156,1511961,13593007151,12616127221,0⟩,
  ⟨7,244,5,1511962,1880361,503062614327,501684772994,0⟩,
  ⟨8,260,3,1880362,6000000,0,0,0⟩]

theorem tested : Rated.checkProfileCanon 9 book 122 1760 6000000 (383,122,58,2350000) 6 3 1 bonds = true := by
  decide +kernel

theorem valid : ∀ i : Fin 9, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.EarlyExceptional7045.D6R3

end BundlePiece11

section BundlePiece12

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.EarlyExceptional7045.D7R2

/-- Retargeted from `Route7044ATblock1760R2.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨336,122,55,2350000,458⟩
  | 1 => ⟨336,122,55,2350000,4320⟩
  | 2 => ⟨275,118,57,2350000,3925⟩
  | 3 => ⟨275,118,57,2350000,3882⟩
  | 4 => ⟨275,118,57,2350000,3892⟩
  | 5 => ⟨275,118,57,2350000,5321⟩
  | 6 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨336,122,55,2350000,458⟩

def bonds : List AQInterval := [
  ⟨0,338,17,919255,974834,0,0,0⟩,
  ⟨1,340,17,974835,1030414,0,0,0⟩,
  ⟨2,292,15,1030415,1124541,0,0,0⟩,
  ⟨3,288,13,1124542,1282920,32770460262,28326366535,0⟩,
  ⟨4,293,12,1282921,1485688,5294480928,1165307215,0⟩,
  ⟨5,226,3,1485689,2481602,793853018109,793044832070,0⟩,
  ⟨6,257,3,2481603,6000000,0,0,0⟩]

theorem tested : Rated.checkProfileCanon 7 book 122 1760 6000000 (383,122,58,2350000) 7 2 1 bonds = true := by
  decide +kernel

theorem valid : ∀ i : Fin 7, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.EarlyExceptional7045.D7R2

end BundlePiece12

section BundlePiece13

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.EarlyExceptional7045.D7R3

/-- Retargeted from `Route7044ATblock2030R3.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨378,116,56,2350000,1594⟩
  | 1 => ⟨377,118,57,2350000,2722⟩
  | 2 => ⟨373,118,58,2350000,1968⟩
  | 3 => ⟨355,122,55,2350000,3007⟩
  | 4 => ⟨269,93,45,2350000,2989⟩
  | 5 => ⟨191,71,32,2350000,2777⟩
  | 6 => ⟨275,118,57,2350000,2423⟩
  | 7 => ⟨191,71,32,2350000,7513⟩
  | 8 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨378,116,56,2350000,1594⟩

def bonds : List AQInterval := [
  ⟨0,359,14,917494,1071573,0,0,0⟩,
  ⟨1,354,13,1071574,1120935,0,0,0⟩,
  ⟨2,357,13,1120936,1199274,3662970425,0,0⟩,
  ⟨3,349,13,1199275,1274542,28709893099,21285944190,0⟩,
  ⟨4,262,9,1274543,1381620,6759361643,4720441308,0⟩,
  ⟨5,187,6,1381621,1520591,23073805011,21898026793,0⟩,
  ⟨6,282,9,1520592,1723517,63793627530,60959469713,0⟩,
  ⟨7,149,1,1723518,4570233,225409879958,225321080027,0⟩,
  ⟨8,348,5,4570234,6000000,0,0,0⟩]

theorem tested : Rated.checkProfileCanon 9 book 122 1760 6000000 (383,122,58,2350000) 7 3 1 bonds = true := by
  decide +kernel

theorem valid : ∀ i : Fin 9, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.EarlyExceptional7045.D7R3

end BundlePiece13

section BundlePiece14

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.EarlyExceptional7045.D8R2

/-- Retargeted from `Route7044ATblock2030R2.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨303,118,57,2350000,2021⟩
  | 1 => ⟨275,118,57,2350000,2424⟩
  | 2 => ⟨275,118,57,2350000,2445⟩
  | 3 => ⟨275,118,57,2350000,2425⟩
  | 4 => ⟨305,100,47,2350000,9587⟩
  | _ => ⟨303,118,57,2350000,2021⟩

def bonds : List AQInterval := [
  ⟨0,316,15,1050326,1135416,57908016519,51954852934,0⟩,
  ⟨1,291,13,1135417,1301065,22072958830,17609329438,0⟩,
  ⟨2,296,12,1301066,1507404,0,0,0⟩,
  ⟨3,293,10,1507405,1781156,106822003310,103083587298,0⟩,
  ⟨4,241,2,1781157,6000000,189197132820,187867143361,0⟩]

theorem tested : Rated.checkProfileCanon 5 book 122 1760 6000000 (383,122,58,2350000) 8 2 1 bonds = true := by
  decide +kernel

theorem valid : ∀ i : Fin 5, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.EarlyExceptional7045.D8R2

end BundlePiece14

section BundlePiece15

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.EarlyExceptional7045.D8R3

/-- Retargeted from `Route7044ATblock2030R3.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨378,118,58,2350000,1596⟩
  | 1 => ⟨373,118,58,2350000,1591⟩
  | 2 => ⟨355,122,55,2350000,3007⟩
  | 3 => ⟨360,118,57,2350000,2625⟩
  | 4 => ⟨259,101,48,2350000,2879⟩
  | 5 => ⟨272,101,46,2350000,3048⟩
  | 6 => ⟨275,118,57,2350000,2429⟩
  | 7 => ⟨275,118,57,2350000,5557⟩
  | 8 => ⟨284,88,43,2350000,20084⟩
  | _ => ⟨378,118,58,2350000,1596⟩

def bonds : List AQInterval := [
  ⟨0,356,13,1048565,1101521,110242828708,101999321092,0⟩,
  ⟨1,357,13,1101522,1194309,496282316,0,0⟩,
  ⟨2,349,13,1194310,1265921,34584825346,27183076286,0⟩,
  ⟨3,350,12,1265922,1348862,0,0,0⟩,
  ⟨4,259,9,1348863,1458116,30264831449,28032103578,0⟩,
  ⟨5,275,9,1458117,1613932,0,0,0⟩,
  ⟨6,288,9,1613933,1855160,0,0,0⟩,
  ⟨7,223,2,1855161,3785973,792731077437,792290098055,0⟩,
  ⟨8,306,4,3785974,6000000,0,0,0⟩]

theorem tested : Rated.checkProfileCanon 9 book 122 1760 6000000 (383,122,58,2350000) 8 3 1 bonds = true := by
  decide +kernel

theorem valid : ∀ i : Fin 9, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.EarlyExceptional7045.D8R3

end BundlePiece15

section BundlePiece16

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.EarlyExceptional7045.D9R2

/-- Retargeted from `Route7044ATblock2600R2.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨223,83,38,2350000,2306⟩
  | 1 => ⟨191,71,32,2350000,2769⟩
  | 2 => ⟨223,83,38,2350000,2819⟩
  | 3 => ⟨191,71,32,2350000,2771⟩
  | 4 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨223,83,38,2350000,2306⟩

def bonds : List AQInterval := [
  ⟨0,232,10,1181397,1273273,6627058969,5103049243,0⟩,
  ⟨0,228,9,1273274,1379590,6067827384,4912636035,0⟩,
  ⟨1,195,7,1379591,1525879,22951385835,21873223794,0⟩,
  ⟨2,235,8,1525880,1722990,36626607790,35393752365,0⟩,
  ⟨3,200,6,1722991,2006556,699303644,128363154,0⟩,
  ⟨4,223,2,2006557,6000000,0,0,0⟩]

theorem tested : Rated.checkProfileCanon 5 book 122 1760 6000000 (383,122,58,2350000) 9 2 1 bonds = true := by
  decide +kernel

theorem valid : ∀ i : Fin 5, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.EarlyExceptional7045.D9R2

end BundlePiece16

section BundlePiece17

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.EarlyExceptional7045.D9R3

/-- Retargeted from `Route7044ATblock2030R3.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨368,122,58,2350000,1590⟩
  | 1 => ⟨360,118,57,2350000,2692⟩
  | 2 => ⟨336,122,55,2350000,2988⟩
  | 3 => ⟨275,112,54,2350000,2415⟩
  | 4 => ⟨275,118,57,2350000,2423⟩
  | 5 => ⟨275,118,57,2350000,2606⟩
  | 6 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨368,122,58,2350000,1590⟩

def bonds : List AQInterval := [
  ⟨0,362,13,1179636,1281229,39546320632,31689157662,0⟩,
  ⟨1,352,12,1281230,1374686,0,0,0⟩,
  ⟨2,342,12,1374687,1483319,2319005777,0,0⟩,
  ⟨3,279,9,1483320,1642753,40602896293,37755101029,0⟩,
  ⟨4,279,8,1642754,1887523,115467944581,111742624315,0⟩,
  ⟨5,267,6,1887524,2237831,219791150090,217773726489,0⟩,
  ⟨6,225,2,2237832,6000000,0,0,0⟩]

theorem tested : Rated.checkProfileCanon 7 book 122 1760 6000000 (383,122,58,2350000) 9 3 1 bonds = true := by
  decide +kernel

theorem valid : ∀ i : Fin 7, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.EarlyExceptional7045.D9R3

end BundlePiece17

section BundlePiece18

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

def ClosingRegularBook7045 (d r h : Nat) : Prop :=
  ∃ (count : Nat) (book : Nat → BankSpec) (ivs : List AQInterval),
    (∀ i : Fin count, (book i).D ≤ (book i).A) ∧
      Rated.checkProfileCanon count book 3201 3439 6950000 (tierBankHi d r h) d r h ivs = true

end Koala7000.Anchor25QCert

end BundlePiece18

section BundlePiece19

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

def HighRegularBook7045 (d r h : Nat) : Prop :=
  ∃ (count : Nat) (book : Nat → BankSpec) (ivs : List AQInterval),
    (∀ i : Fin count, (book i).D ≤ (book i).A) ∧
      Rated.checkProfileCanon count book 2601 2900 6950000 (tierBankHi d r h) d r h ivs = true

end Koala7000.Anchor25QCert

end BundlePiece19

section BundlePiece20

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

def RegularBook7045 (d r h : Nat) : Prop :=
  ∃ (count : Nat) (book : Nat → BankSpec) (ivs : List AQInterval),
    (∀ i : Fin count, (book i).D ≤ (book i).A) ∧
      Rated.checkProfileCanon count book 122 2600 6000000 (383, 122, 58, 2350000) d r h ivs = true

end Koala7000.Anchor25QCert

end BundlePiece20

section BundlePiece21

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

def UpperRegularBook7045 (d r h : Nat) : Prop :=
  ∃ (count : Nat) (book : Nat → BankSpec) (ivs : List AQInterval),
    (∀ i : Fin count, (book i).D ≤ (book i).A) ∧
      Rated.checkProfileCanon count book 2901 3200 6950000 (tierBankHi d r h) d r h ivs = true

end Koala7000.Anchor25QCert

end BundlePiece21

section BundlePiece22

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.PencilQuotes7045.D10R2H1761To2030

/-- Retargeted from `Route7044ATblock2600R2.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨191,71,32,2350000,2262⟩
  | _ => ⟨191,71,32,2350000,2262⟩

def bonds : List AQInterval := [
  ⟨0,199,8,1312738,1374510,0,0,0⟩,
  ⟨0,195,7,1374511,1506721,29604992129,28960122374,0⟩,
  ⟨0,202,7,1506722,1705502,10623226789,9951631645,0⟩,
  ⟨0,199,6,1705503,1970203,1165576214,605785156,0⟩,
  ⟨0,172,3,1970204,2535971,122017072599,121724056028,0⟩,
  ⟨0,173,2,2535972,6000000,0,0,0⟩]

private def data_71_32 : BTree Nat × BTree Nat :=
  ((.node (.node (.node (.node (.node (.node (.node (.node (.node (quadraticTree 1 0 1319 0) (quadraticTree 1 2669 1387 0)) (.node (quadraticTree 1 6752 2761 0) (quadraticTree 1 12340 4128 0))) (.node (.node (quadraticTree 1 20688 4316 0) (quadraticTree 1 30607 5722 0)) (.node (quadraticTree 1 42172 7115 0) (quadraticTree 1 56544 7401 0)))) (.node (.node (.node (quadraticTree 1 72600 8817 0) (quadraticTree 1 90398 10214 0)) (.node (quadraticTree 1 111005 10574 0) (quadraticTree 1 133362 11976 0))) (.node (.node (quadraticTree 1 157509 13353 0) (quadraticTree 1 184419 13763 0)) (.node (quadraticTree 1 213097 15127 0) (quadraticTree 1 243565 16460 0))))) (.node (.node (.node (.node (quadraticTree 1 276702 16896 0) (quadraticTree 1 311578 18200 0)) (.node (quadraticTree 1 348202 19471 0) (quadraticTree 1 387368 19921 0))) (.node (.node (quadraticTree 1 428222 21157 0) (quadraticTree 1 470767 22360 0)) (.node (quadraticTree 1 515715 22818 0) (quadraticTree 1 562288 23980 0)))) (.node (.node (.node (quadraticTree 1 610483 25110 0) (quadraticTree 1 660932 25572 0)) (.node (quadraticTree 1 712936 26658 0) (quadraticTree 1 766490 27714 0))) (.node (.node (quadraticTree 1 822148 28180 0) (quadraticTree 1 879291 29190 0)) (.node (quadraticTree 1 937912 30172 0) (quadraticTree 1 998487 30642 0)))))) (.node (.node (.node (.node (.node (quadraticTree 1 1060477 31576 0) (quadraticTree 1 1123873 32484 0)) (.node (quadraticTree 1 1189073 32958 0) (quadraticTree 1 1255618 33816 0))) (.node (.node (quadraticTree 1 1323497 34650 0) (quadraticTree 1 1393030 35128 0)) (.node (quadraticTree 1 1463838 35910 0) (quadraticTree 1 1535908 36670 0)))) (.node (.node (.node (quadraticTree 1 1609482 37152 0) (quadraticTree 1 1684261 37858 0)) (.node (quadraticTree 1 1760230 38544 0) (quadraticTree 1 1837553 39030 0))) (.node (.node (quadraticTree 1 1916011 39660 0) (quadraticTree 1 1995587 40272 0)) (.node (quadraticTree 1 2076367 40762 0) (quadraticTree 1 2158212 41316 0))))) (.node (.node (.node (.node (quadraticTree 1 2241103 41854 0) (quadraticTree 1 2325048 42348 0)) (.node (quadraticTree 1 2409988 42827 0) (quadraticTree 1 2495864 43292 0))) (.node (.node (quadraticTree 1 2582648 43713 0) (quadraticTree 1 2670283 44121 0)) (.node (quadraticTree 1 2758712 44517 0) (quadraticTree 1 2847911 44869 0)))) (.node (.node (.node (quadraticTree 1 2937825 45210 0) (quadraticTree 1 3028400 45510 0)) (.node (quadraticTree 1 3119555 45771 0) (quadraticTree 1 3211214 45996 0))) (.node (.node (quadraticTree 1 3303306 46188 0) (quadraticTree 1 3395766 46349 0)) (.node (quadraticTree 1 3488534 46482 0) (quadraticTree 1 3581555 46590 0))))))) (.node (.node (.node (.node (.node (.node (quadraticTree 1 3674780 46675 0) (quadraticTree 1 3768165 46740 0)) (.node (quadraticTree 1 3861671 46788 0) (quadraticTree 1 3955265 46821 0))) (.node (.node (quadraticTree 1 4048919 46842 0) (quadraticTree 1 4142610 46854 0)) (.node (quadraticTree 1 4236321 46859 0) (quadraticTree 1 4330040 46860 0)))) (quadraticTree 4 4423760 46860 0)) (quadraticTree 5 5173520 46860 0)) (quadraticTree 6 6673040 46860 0))) (quadraticTree 8 9672080 46860 0)) (quadraticTree 9 21668240 46860 0)), (.node (.node (.node (.node (.node (.node (.node (.node (.node (quadraticTree 1 0 1 0) (quadraticTree 1 4 6 0)) (.node (quadraticTree 1 21 18 0) (quadraticTree 1 66 39 0))) (.node (.node (quadraticTree 1 159 72 0) (quadraticTree 1 325 120 0)) (.node (quadraticTree 1 595 185 0) (quadraticTree 1 1005 270 0)))) (.node (.node (.node (quadraticTree 1 1596 378 0) (quadraticTree 1 2415 511 0)) (.node (quadraticTree 1 3514 672 0) (quadraticTree 1 4950 864 0))) (.node (.node (quadraticTree 1 6786 1089 0) (quadraticTree 1 9090 1350 0)) (.node (quadraticTree 1 11935 1650 0) (quadraticTree 1 15400 1991 0))))) (.node (.node (.node (.node (quadraticTree 1 19569 2376 0) (quadraticTree 1 24530 2806 0)) (.node (quadraticTree 1 30373 3281 0) (quadraticTree 1 37189 3802 0))) (.node (.node (quadraticTree 1 45070 4370 0) (quadraticTree 1 54110 4985 0)) (.node (quadraticTree 1 64404 5648 0) (quadraticTree 1 76048 6360 0)))) (.node (.node (.node (quadraticTree 1 89140 7120 0) (quadraticTree 1 103777 7929 0)) (.node (quadraticTree 1 120056 8787 0) (quadraticTree 1 138075 9693 0))) (.node (.node (quadraticTree 1 157931 10648 0) (quadraticTree 1 179721 11652 0)) (.node (quadraticTree 1 203543 12704 0) (quadraticTree 1 229494 13805 0)))))) (.node (.node (.node (.node (.node (quadraticTree 1 257671 14955 0) (quadraticTree 1 288172 16153 0)) (.node (quadraticTree 1 321094 17400 0) (quadraticTree 1 356534 18696 0))) (.node (.node (quadraticTree 1 394590 20040 0) (quadraticTree 1 435359 21433 0)) (.node (quadraticTree 1 478938 22875 0) (quadraticTree 1 525425 24365 0)))) (.node (.node (.node (quadraticTree 1 574917 25904 0) (quadraticTree 1 627511 27492 0)) (.node (quadraticTree 1 683305 29128 0) (quadraticTree 1 742396 30813 0))) (.node (.node (quadraticTree 1 804881 32547 0) (quadraticTree 1 870858 34329 0)) (.node (quadraticTree 1 940424 36160 0) (quadraticTree 1 1013676 38040 0))))) (.node (.node (.node (.node (quadraticTree 1 1090712 39968 0) (quadraticTree 1 1171629 41945 0)) (.node (quadraticTree 1 1256524 43970 0) (quadraticTree 1 1345493 46042 0))) (.node (.node (quadraticTree 1 1438630 48161 0) (quadraticTree 1 1536028 50326 0)) (.node (quadraticTree 1 1637779 52536 0) (quadraticTree 1 1743973 54791 0)))) (.node (.node (.node (quadraticTree 1 1854699 57090 0) (quadraticTree 1 1970044 59430 0)) (.node (quadraticTree 1 2090089 61809 0) (quadraticTree 1 2214910 64224 0))) (.node (.node (quadraticTree 1 2344578 66672 0) (quadraticTree 1 2479158 69151 0)) (.node (quadraticTree 1 2618710 71658 0) (quadraticTree 1 2763289 74190 0))))))) (.node (.node (.node (.node (.node (.node (quadraticTree 1 2912944 76745 0) (quadraticTree 1 3067719 79320 0)) (.node (quadraticTree 1 3227653 81912 0) (quadraticTree 1 3392779 84519 0))) (.node (.node (quadraticTree 1 3563125 87138 0) (quadraticTree 1 3738714 89766 0)) (.node (quadraticTree 1 3919563 92401 0) (quadraticTree 1 4105684 95040 0)))) (quadraticTree 4 4297084 97680 1320)) (quadraticTree 5 6018364 118800 1320)) (quadraticTree 6 10474684 161040 1320))) (quadraticTree 8 23442364 245520 1320)) (quadraticTree 9 129380284 583440 1320)))
private theorem data_71_32_same : buildWUTables 71 32 = data_71_32 := by decide +kernel

private theorem stats_191_71_32 : statsWU 191 71 32 = (206580, 23247400, 9406804, 3060776620) := by decide +kernel
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => data_71_32
  | _ => data_71_32

private theorem yT_same : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => data_71_32_same.symm
  | k + 1, hk => by omega

private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)

private theorem yS_same : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => stats_191_71_32.symm
  | k + 1, hk => by omega

private def data_69_31 : BTree Nat × BTree Nat :=
  ((.node (.node (.node (.node (.node (.node (.node (.node (.node (quadraticTree 1 0 1247 0) (quadraticTree 1 2524 1313 0)) (.node (quadraticTree 1 6387 2613 0) (quadraticTree 1 11677 3906 0))) (.node (.node (quadraticTree 1 19578 4088 0) (quadraticTree 1 28969 5418 0)) (.node (quadraticTree 1 39922 6735 0) (quadraticTree 1 53529 7011 0)))) (.node (.node (.node (quadraticTree 1 68733 8349 0) (quadraticTree 1 85589 9668 0)) (.node (quadraticTree 1 105097 10014 0) (quadraticTree 1 126262 11336 0))) (.node (.node (quadraticTree 1 149121 12633 0) (quadraticTree 1 174582 13025 0)) (.node (quadraticTree 1 201712 14307 0) (quadraticTree 1 230530 15558 0))))) (.node (.node (.node (.node (quadraticTree 1 261852 15973 0) (quadraticTree 1 294810 17195 0)) (.node (quadraticTree 1 329412 18385 0) (quadraticTree 1 366393 18813 0))) (.node (.node (quadraticTree 1 404959 19968 0) (quadraticTree 1 445112 21091 0)) (.node (quadraticTree 1 487507 21526 0) (quadraticTree 1 531424 22608 0)))) (.node (.node (.node (quadraticTree 1 576860 23659 0) (quadraticTree 1 624392 24098 0)) (.node (quadraticTree 1 673378 25106 0) (quadraticTree 1 723813 26085 0))) (.node (.node (quadraticTree 1 776198 26528 0) (quadraticTree 1 829969 27462 0)) (.node (quadraticTree 1 885119 28369 0) (quadraticTree 1 942073 28816 0)))))) (.node (.node (.node (.node (.node (quadraticTree 1 1000345 29676 0) (quadraticTree 1 1059926 30511 0)) (.node (quadraticTree 1 1121165 30962 0) (quadraticTree 1 1183654 31748 0))) (.node (.node (quadraticTree 1 1247382 32511 0) (quadraticTree 1 1312622 32966 0)) (.node (quadraticTree 1 1379044 33678 0) (quadraticTree 1 1446635 34369 0)))) (.node (.node (.node (quadraticTree 1 1515592 34828 0) (quadraticTree 1 1585663 35466 0)) (.node (quadraticTree 1 1656833 36085 0) (quadraticTree 1 1729223 36548 0))) (.node (.node (quadraticTree 1 1802659 37112 0) (quadraticTree 1 1877124 37659 0)) (.node (quadraticTree 1 1952663 38126 0) (quadraticTree 1 2029180 38616 0))))) (.node (.node (.node (.node (quadraticTree 1 2106656 39091 0) (quadraticTree 1 2185061 39524 0)) (.node (quadraticTree 1 2264339 39943 0) (quadraticTree 1 2344434 40349 0))) (.node (.node (quadraticTree 1 2425320 40713 0) (quadraticTree 1 2506943 41065 0)) (.node (quadraticTree 1 2589249 41406 0) (quadraticTree 1 2672216 41706 0)))) (.node (.node (.node (quadraticTree 1 2755763 41967 0) (quadraticTree 1 2839814 42192 0)) (.node (quadraticTree 1 2924298 42384 0) (quadraticTree 1 3009150 42545 0))) (.node (.node (quadraticTree 1 3094310 42678 0) (quadraticTree 1 3179723 42786 0)) (.node (quadraticTree 1 3265340 42871 0) (quadraticTree 1 3351117 42936 0))))))) (.node (.node (.node (.node (.node (.node (quadraticTree 1 3437015 42984 0) (quadraticTree 1 3523001 43017 0)) (.node (quadraticTree 1 3609047 43038 0) (quadraticTree 1 3695130 43050 0))) (.node (.node (quadraticTree 1 3781233 43055 0) (quadraticTree 1 3867344 43056 0)) (quadraticTree 2 3953456 43056 0))) (quadraticTree 4 4125680 43056 0)) (quadraticTree 5 4814576 43056 0)) (quadraticTree 6 6192368 43056 0))) (quadraticTree 8 8947952 43056 0)) (quadraticTree 9 19970288 43056 0)), (.node (.node (.node (.node (.node (.node (.node (.node (.node (quadraticTree 1 0 1 0) (quadraticTree 1 4 6 0)) (.node (quadraticTree 1 21 18 0) (quadraticTree 1 66 39 0))) (.node (.node (quadraticTree 1 159 72 0) (quadraticTree 1 325 120 0)) (.node (quadraticTree 1 595 185 0) (quadraticTree 1 1005 270 0)))) (.node (.node (.node (quadraticTree 1 1596 378 0) (quadraticTree 1 2415 511 0)) (.node (quadraticTree 1 3514 672 0) (quadraticTree 1 4950 864 0))) (.node (.node (quadraticTree 1 6786 1089 0) (quadraticTree 1 9090 1350 0)) (.node (quadraticTree 1 11935 1650 0) (quadraticTree 1 15400 1991 0))))) (.node (.node (.node (.node (quadraticTree 1 19569 2375 0) (quadraticTree 1 24528 2803 0)) (.node (quadraticTree 1 30365 3275 0) (quadraticTree 1 37169 3792 0))) (.node (.node (quadraticTree 1 45030 4355 0) (quadraticTree 1 54040 4964 0)) (.node (quadraticTree 1 64292 5620 0) (quadraticTree 1 75880 6324 0)))) (.node (.node (.node (quadraticTree 1 88899 7075 0) (quadraticTree 1 103444 7873 0)) (.node (quadraticTree 1 119609 8719 0) (quadraticTree 1 137489 9612 0))) (.node (.node (quadraticTree 1 157179 10552 0) (quadraticTree 1 178773 11540 0)) (.node (quadraticTree 1 202366 12575 0) (quadraticTree 1 228053 13657 0)))))) (.node (.node (.node (.node (.node (quadraticTree 1 255928 14787 0) (quadraticTree 1 286086 15964 0)) (.node (quadraticTree 1 318622 17188 0) (quadraticTree 1 353630 18460 0))) (.node (.node (quadraticTree 1 391205 19779 0) (quadraticTree 1 431442 21145 0)) (.node (quadraticTree 1 474435 22559 0) (quadraticTree 1 520279 24020 0)))) (.node (.node (.node (quadraticTree 1 569069 25528 0) (quadraticTree 1 620899 27084 0)) (.node (quadraticTree 1 675864 28687 0) (quadraticTree 1 734059 30337 0))) (.node (.node (quadraticTree 1 795578 32035 0) (quadraticTree 1 860516 33780 0)) (.node (quadraticTree 1 928968 35572 0) (quadraticTree 1 1001028 37412 0))))) (.node (.node (.node (.node (quadraticTree 1 1076791 39299 0) (quadraticTree 1 1156351 41232 0)) (.node (quadraticTree 1 1239800 43211 0) (quadraticTree 1 1327229 45235 0))) (.node (.node (quadraticTree 1 1418728 47303 0) (quadraticTree 1 1514385 49415 0)) (.node (quadraticTree 1 1614287 51570 0) (quadraticTree 1 1718520 53766 0)))) (.node (.node (.node (quadraticTree 1 1827165 56001 0) (quadraticTree 1 1940298 58272 0)) (.node (quadraticTree 1 2057990 60576 0) (quadraticTree 1 2180306 62911 0))) (.node (.node (quadraticTree 1 2307306 65274 0) (quadraticTree 1 2439045 67662 0)) (.node (quadraticTree 1 2575572 70073 0) (quadraticTree 1 2716931 72504 0))))))) (.node (.node (.node (.node (.node (.node (quadraticTree 1 2863161 74952 0) (quadraticTree 1 3014295 77415 0)) (.node (quadraticTree 1 3170361 79890 0) (quadraticTree 1 3331382 82374 0))) (.node (.node (quadraticTree 1 3497375 84865 0) (quadraticTree 1 3668352 87360 0)) (quadraticTree 2 3844320 89856 1248))) (quadraticTree 4 4211232 94848 1248)) (quadraticTree 5 5878560 114816 1248)) (quadraticTree 6 10171680 154752 1248))) (quadraticTree 8 22591776 234624 1248)) (quadraticTree 9 123390240 554112 1248)))
private theorem data_69_31_same : buildWUTables 69 31 = data_69_31 := by decide +kernel

private theorem stats_181_69_31 : statsWU 181 69 31 = (184080, 19702384, 8134768, 2461913792) := by decide +kernel
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => data_69_31
  | _ => data_69_31

private theorem pT_same : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => data_69_31_same.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega

private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (184080, 19702384, 8134768, 2461913792)
  | _ => (184080, 19702384, 8134768, 2461913792)

private theorem pS_same : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 2) (b.u - 1)
  | 0, _ => stats_181_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega

theorem tested : Rated.checkProfileCanon 1 book 1761 2030 6000000 (383,122,58,2350000) 10 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) yT_same yS_same (by decide +kernel)
    pT_same pS_same (by decide +kernel)

theorem valid : ∀ i : Fin 1, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.PencilQuotes7045.D10R2H1761To2030

end BundlePiece22

section BundlePiece23

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.PencilQuotes7045.D11R2H1761To2030

/-- Retargeted from `Route7044ATblock2600R2.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
def book : Nat → BankSpec
  | 0 => ⟨191,71,32,2350000,2262⟩
  | _ => ⟨191,71,32,2350000,2262⟩

def bonds : List AQInterval := [
  ⟨0,199,7,1443809,1631194,3293041337,2623043302,0⟩,
  ⟨0,196,6,1631195,1850475,19818722850,19248160782,0⟩,
  ⟨0,206,6,1850476,2143579,11893241671,11313934013,0⟩,
  ⟨0,177,3,2143580,2829037,118622552123,118319691284,0⟩,
  ⟨0,175,2,2829038,6000000,0,0,0⟩]

private def data_71_32 : BTree Nat × BTree Nat :=
  ((.node (.node (.node (.node (.node (.node (.node (.node (.node (quadraticTree 1 0 1319 0) (quadraticTree 1 2669 1387 0)) (.node (quadraticTree 1 6752 2761 0) (quadraticTree 1 12340 4128 0))) (.node (.node (quadraticTree 1 20688 4316 0) (quadraticTree 1 30607 5722 0)) (.node (quadraticTree 1 42172 7115 0) (quadraticTree 1 56544 7401 0)))) (.node (.node (.node (quadraticTree 1 72600 8817 0) (quadraticTree 1 90398 10214 0)) (.node (quadraticTree 1 111005 10574 0) (quadraticTree 1 133362 11976 0))) (.node (.node (quadraticTree 1 157509 13353 0) (quadraticTree 1 184419 13763 0)) (.node (quadraticTree 1 213097 15127 0) (quadraticTree 1 243565 16460 0))))) (.node (.node (.node (.node (quadraticTree 1 276702 16896 0) (quadraticTree 1 311578 18200 0)) (.node (quadraticTree 1 348202 19471 0) (quadraticTree 1 387368 19921 0))) (.node (.node (quadraticTree 1 428222 21157 0) (quadraticTree 1 470767 22360 0)) (.node (quadraticTree 1 515715 22818 0) (quadraticTree 1 562288 23980 0)))) (.node (.node (.node (quadraticTree 1 610483 25110 0) (quadraticTree 1 660932 25572 0)) (.node (quadraticTree 1 712936 26658 0) (quadraticTree 1 766490 27714 0))) (.node (.node (quadraticTree 1 822148 28180 0) (quadraticTree 1 879291 29190 0)) (.node (quadraticTree 1 937912 30172 0) (quadraticTree 1 998487 30642 0)))))) (.node (.node (.node (.node (.node (quadraticTree 1 1060477 31576 0) (quadraticTree 1 1123873 32484 0)) (.node (quadraticTree 1 1189073 32958 0) (quadraticTree 1 1255618 33816 0))) (.node (.node (quadraticTree 1 1323497 34650 0) (quadraticTree 1 1393030 35128 0)) (.node (quadraticTree 1 1463838 35910 0) (quadraticTree 1 1535908 36670 0)))) (.node (.node (.node (quadraticTree 1 1609482 37152 0) (quadraticTree 1 1684261 37858 0)) (.node (quadraticTree 1 1760230 38544 0) (quadraticTree 1 1837553 39030 0))) (.node (.node (quadraticTree 1 1916011 39660 0) (quadraticTree 1 1995587 40272 0)) (.node (quadraticTree 1 2076367 40762 0) (quadraticTree 1 2158212 41316 0))))) (.node (.node (.node (.node (quadraticTree 1 2241103 41854 0) (quadraticTree 1 2325048 42348 0)) (.node (quadraticTree 1 2409988 42827 0) (quadraticTree 1 2495864 43292 0))) (.node (.node (quadraticTree 1 2582648 43713 0) (quadraticTree 1 2670283 44121 0)) (.node (quadraticTree 1 2758712 44517 0) (quadraticTree 1 2847911 44869 0)))) (.node (.node (.node (quadraticTree 1 2937825 45210 0) (quadraticTree 1 3028400 45510 0)) (.node (quadraticTree 1 3119555 45771 0) (quadraticTree 1 3211214 45996 0))) (.node (.node (quadraticTree 1 3303306 46188 0) (quadraticTree 1 3395766 46349 0)) (.node (quadraticTree 1 3488534 46482 0) (quadraticTree 1 3581555 46590 0))))))) (.node (.node (.node (.node (.node (.node (quadraticTree 1 3674780 46675 0) (quadraticTree 1 3768165 46740 0)) (.node (quadraticTree 1 3861671 46788 0) (quadraticTree 1 3955265 46821 0))) (.node (.node (quadraticTree 1 4048919 46842 0) (quadraticTree 1 4142610 46854 0)) (.node (quadraticTree 1 4236321 46859 0) (quadraticTree 1 4330040 46860 0)))) (quadraticTree 4 4423760 46860 0)) (quadraticTree 5 5173520 46860 0)) (quadraticTree 6 6673040 46860 0))) (quadraticTree 8 9672080 46860 0)) (quadraticTree 9 21668240 46860 0)), (.node (.node (.node (.node (.node (.node (.node (.node (.node (quadraticTree 1 0 1 0) (quadraticTree 1 4 6 0)) (.node (quadraticTree 1 21 18 0) (quadraticTree 1 66 39 0))) (.node (.node (quadraticTree 1 159 72 0) (quadraticTree 1 325 120 0)) (.node (quadraticTree 1 595 185 0) (quadraticTree 1 1005 270 0)))) (.node (.node (.node (quadraticTree 1 1596 378 0) (quadraticTree 1 2415 511 0)) (.node (quadraticTree 1 3514 672 0) (quadraticTree 1 4950 864 0))) (.node (.node (quadraticTree 1 6786 1089 0) (quadraticTree 1 9090 1350 0)) (.node (quadraticTree 1 11935 1650 0) (quadraticTree 1 15400 1991 0))))) (.node (.node (.node (.node (quadraticTree 1 19569 2376 0) (quadraticTree 1 24530 2806 0)) (.node (quadraticTree 1 30373 3281 0) (quadraticTree 1 37189 3802 0))) (.node (.node (quadraticTree 1 45070 4370 0) (quadraticTree 1 54110 4985 0)) (.node (quadraticTree 1 64404 5648 0) (quadraticTree 1 76048 6360 0)))) (.node (.node (.node (quadraticTree 1 89140 7120 0) (quadraticTree 1 103777 7929 0)) (.node (quadraticTree 1 120056 8787 0) (quadraticTree 1 138075 9693 0))) (.node (.node (quadraticTree 1 157931 10648 0) (quadraticTree 1 179721 11652 0)) (.node (quadraticTree 1 203543 12704 0) (quadraticTree 1 229494 13805 0)))))) (.node (.node (.node (.node (.node (quadraticTree 1 257671 14955 0) (quadraticTree 1 288172 16153 0)) (.node (quadraticTree 1 321094 17400 0) (quadraticTree 1 356534 18696 0))) (.node (.node (quadraticTree 1 394590 20040 0) (quadraticTree 1 435359 21433 0)) (.node (quadraticTree 1 478938 22875 0) (quadraticTree 1 525425 24365 0)))) (.node (.node (.node (quadraticTree 1 574917 25904 0) (quadraticTree 1 627511 27492 0)) (.node (quadraticTree 1 683305 29128 0) (quadraticTree 1 742396 30813 0))) (.node (.node (quadraticTree 1 804881 32547 0) (quadraticTree 1 870858 34329 0)) (.node (quadraticTree 1 940424 36160 0) (quadraticTree 1 1013676 38040 0))))) (.node (.node (.node (.node (quadraticTree 1 1090712 39968 0) (quadraticTree 1 1171629 41945 0)) (.node (quadraticTree 1 1256524 43970 0) (quadraticTree 1 1345493 46042 0))) (.node (.node (quadraticTree 1 1438630 48161 0) (quadraticTree 1 1536028 50326 0)) (.node (quadraticTree 1 1637779 52536 0) (quadraticTree 1 1743973 54791 0)))) (.node (.node (.node (quadraticTree 1 1854699 57090 0) (quadraticTree 1 1970044 59430 0)) (.node (quadraticTree 1 2090089 61809 0) (quadraticTree 1 2214910 64224 0))) (.node (.node (quadraticTree 1 2344578 66672 0) (quadraticTree 1 2479158 69151 0)) (.node (quadraticTree 1 2618710 71658 0) (quadraticTree 1 2763289 74190 0))))))) (.node (.node (.node (.node (.node (.node (quadraticTree 1 2912944 76745 0) (quadraticTree 1 3067719 79320 0)) (.node (quadraticTree 1 3227653 81912 0) (quadraticTree 1 3392779 84519 0))) (.node (.node (quadraticTree 1 3563125 87138 0) (quadraticTree 1 3738714 89766 0)) (.node (quadraticTree 1 3919563 92401 0) (quadraticTree 1 4105684 95040 0)))) (quadraticTree 4 4297084 97680 1320)) (quadraticTree 5 6018364 118800 1320)) (quadraticTree 6 10474684 161040 1320))) (quadraticTree 8 23442364 245520 1320)) (quadraticTree 9 129380284 583440 1320)))
private theorem data_71_32_same : buildWUTables 71 32 = data_71_32 := by decide +kernel

private theorem stats_191_71_32 : statsWU 191 71 32 = (206580, 23247400, 9406804, 3060776620) := by decide +kernel
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => data_71_32
  | _ => data_71_32

private theorem yT_same : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => data_71_32_same.symm
  | k + 1, hk => by omega

private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)

private theorem yS_same : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => stats_191_71_32.symm
  | k + 1, hk => by omega

private def data_69_31 : BTree Nat × BTree Nat :=
  ((.node (.node (.node (.node (.node (.node (.node (.node (.node (quadraticTree 1 0 1247 0) (quadraticTree 1 2524 1313 0)) (.node (quadraticTree 1 6387 2613 0) (quadraticTree 1 11677 3906 0))) (.node (.node (quadraticTree 1 19578 4088 0) (quadraticTree 1 28969 5418 0)) (.node (quadraticTree 1 39922 6735 0) (quadraticTree 1 53529 7011 0)))) (.node (.node (.node (quadraticTree 1 68733 8349 0) (quadraticTree 1 85589 9668 0)) (.node (quadraticTree 1 105097 10014 0) (quadraticTree 1 126262 11336 0))) (.node (.node (quadraticTree 1 149121 12633 0) (quadraticTree 1 174582 13025 0)) (.node (quadraticTree 1 201712 14307 0) (quadraticTree 1 230530 15558 0))))) (.node (.node (.node (.node (quadraticTree 1 261852 15973 0) (quadraticTree 1 294810 17195 0)) (.node (quadraticTree 1 329412 18385 0) (quadraticTree 1 366393 18813 0))) (.node (.node (quadraticTree 1 404959 19968 0) (quadraticTree 1 445112 21091 0)) (.node (quadraticTree 1 487507 21526 0) (quadraticTree 1 531424 22608 0)))) (.node (.node (.node (quadraticTree 1 576860 23659 0) (quadraticTree 1 624392 24098 0)) (.node (quadraticTree 1 673378 25106 0) (quadraticTree 1 723813 26085 0))) (.node (.node (quadraticTree 1 776198 26528 0) (quadraticTree 1 829969 27462 0)) (.node (quadraticTree 1 885119 28369 0) (quadraticTree 1 942073 28816 0)))))) (.node (.node (.node (.node (.node (quadraticTree 1 1000345 29676 0) (quadraticTree 1 1059926 30511 0)) (.node (quadraticTree 1 1121165 30962 0) (quadraticTree 1 1183654 31748 0))) (.node (.node (quadraticTree 1 1247382 32511 0) (quadraticTree 1 1312622 32966 0)) (.node (quadraticTree 1 1379044 33678 0) (quadraticTree 1 1446635 34369 0)))) (.node (.node (.node (quadraticTree 1 1515592 34828 0) (quadraticTree 1 1585663 35466 0)) (.node (quadraticTree 1 1656833 36085 0) (quadraticTree 1 1729223 36548 0))) (.node (.node (quadraticTree 1 1802659 37112 0) (quadraticTree 1 1877124 37659 0)) (.node (quadraticTree 1 1952663 38126 0) (quadraticTree 1 2029180 38616 0))))) (.node (.node (.node (.node (quadraticTree 1 2106656 39091 0) (quadraticTree 1 2185061 39524 0)) (.node (quadraticTree 1 2264339 39943 0) (quadraticTree 1 2344434 40349 0))) (.node (.node (quadraticTree 1 2425320 40713 0) (quadraticTree 1 2506943 41065 0)) (.node (quadraticTree 1 2589249 41406 0) (quadraticTree 1 2672216 41706 0)))) (.node (.node (.node (quadraticTree 1 2755763 41967 0) (quadraticTree 1 2839814 42192 0)) (.node (quadraticTree 1 2924298 42384 0) (quadraticTree 1 3009150 42545 0))) (.node (.node (quadraticTree 1 3094310 42678 0) (quadraticTree 1 3179723 42786 0)) (.node (quadraticTree 1 3265340 42871 0) (quadraticTree 1 3351117 42936 0))))))) (.node (.node (.node (.node (.node (.node (quadraticTree 1 3437015 42984 0) (quadraticTree 1 3523001 43017 0)) (.node (quadraticTree 1 3609047 43038 0) (quadraticTree 1 3695130 43050 0))) (.node (.node (quadraticTree 1 3781233 43055 0) (quadraticTree 1 3867344 43056 0)) (quadraticTree 2 3953456 43056 0))) (quadraticTree 4 4125680 43056 0)) (quadraticTree 5 4814576 43056 0)) (quadraticTree 6 6192368 43056 0))) (quadraticTree 8 8947952 43056 0)) (quadraticTree 9 19970288 43056 0)), (.node (.node (.node (.node (.node (.node (.node (.node (.node (quadraticTree 1 0 1 0) (quadraticTree 1 4 6 0)) (.node (quadraticTree 1 21 18 0) (quadraticTree 1 66 39 0))) (.node (.node (quadraticTree 1 159 72 0) (quadraticTree 1 325 120 0)) (.node (quadraticTree 1 595 185 0) (quadraticTree 1 1005 270 0)))) (.node (.node (.node (quadraticTree 1 1596 378 0) (quadraticTree 1 2415 511 0)) (.node (quadraticTree 1 3514 672 0) (quadraticTree 1 4950 864 0))) (.node (.node (quadraticTree 1 6786 1089 0) (quadraticTree 1 9090 1350 0)) (.node (quadraticTree 1 11935 1650 0) (quadraticTree 1 15400 1991 0))))) (.node (.node (.node (.node (quadraticTree 1 19569 2375 0) (quadraticTree 1 24528 2803 0)) (.node (quadraticTree 1 30365 3275 0) (quadraticTree 1 37169 3792 0))) (.node (.node (quadraticTree 1 45030 4355 0) (quadraticTree 1 54040 4964 0)) (.node (quadraticTree 1 64292 5620 0) (quadraticTree 1 75880 6324 0)))) (.node (.node (.node (quadraticTree 1 88899 7075 0) (quadraticTree 1 103444 7873 0)) (.node (quadraticTree 1 119609 8719 0) (quadraticTree 1 137489 9612 0))) (.node (.node (quadraticTree 1 157179 10552 0) (quadraticTree 1 178773 11540 0)) (.node (quadraticTree 1 202366 12575 0) (quadraticTree 1 228053 13657 0)))))) (.node (.node (.node (.node (.node (quadraticTree 1 255928 14787 0) (quadraticTree 1 286086 15964 0)) (.node (quadraticTree 1 318622 17188 0) (quadraticTree 1 353630 18460 0))) (.node (.node (quadraticTree 1 391205 19779 0) (quadraticTree 1 431442 21145 0)) (.node (quadraticTree 1 474435 22559 0) (quadraticTree 1 520279 24020 0)))) (.node (.node (.node (quadraticTree 1 569069 25528 0) (quadraticTree 1 620899 27084 0)) (.node (quadraticTree 1 675864 28687 0) (quadraticTree 1 734059 30337 0))) (.node (.node (quadraticTree 1 795578 32035 0) (quadraticTree 1 860516 33780 0)) (.node (quadraticTree 1 928968 35572 0) (quadraticTree 1 1001028 37412 0))))) (.node (.node (.node (.node (quadraticTree 1 1076791 39299 0) (quadraticTree 1 1156351 41232 0)) (.node (quadraticTree 1 1239800 43211 0) (quadraticTree 1 1327229 45235 0))) (.node (.node (quadraticTree 1 1418728 47303 0) (quadraticTree 1 1514385 49415 0)) (.node (quadraticTree 1 1614287 51570 0) (quadraticTree 1 1718520 53766 0)))) (.node (.node (.node (quadraticTree 1 1827165 56001 0) (quadraticTree 1 1940298 58272 0)) (.node (quadraticTree 1 2057990 60576 0) (quadraticTree 1 2180306 62911 0))) (.node (.node (quadraticTree 1 2307306 65274 0) (quadraticTree 1 2439045 67662 0)) (.node (quadraticTree 1 2575572 70073 0) (quadraticTree 1 2716931 72504 0))))))) (.node (.node (.node (.node (.node (.node (quadraticTree 1 2863161 74952 0) (quadraticTree 1 3014295 77415 0)) (.node (quadraticTree 1 3170361 79890 0) (quadraticTree 1 3331382 82374 0))) (.node (.node (quadraticTree 1 3497375 84865 0) (quadraticTree 1 3668352 87360 0)) (quadraticTree 2 3844320 89856 1248))) (quadraticTree 4 4211232 94848 1248)) (quadraticTree 5 5878560 114816 1248)) (quadraticTree 6 10171680 154752 1248))) (quadraticTree 8 22591776 234624 1248)) (quadraticTree 9 123390240 554112 1248)))
private theorem data_69_31_same : buildWUTables 69 31 = data_69_31 := by decide +kernel

private theorem stats_180_69_31 : statsWU 180 69 31 = (182832, 19476496, 8077824, 2421028064) := by decide +kernel
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => data_69_31
  | _ => data_69_31

private theorem pT_same : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => data_69_31_same.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega

private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (182832, 19476496, 8077824, 2421028064)
  | _ => (182832, 19476496, 8077824, 2421028064)

private theorem pS_same : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 2) (b.u - 1)
  | 0, _ => stats_180_69_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega

theorem tested : Rated.checkProfileCanon 1 book 1761 2030 6000000 (383,122,58,2350000) 11 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) yT_same yS_same (by decide +kernel)
    pT_same pS_same (by decide +kernel)

theorem valid : ∀ i : Fin 1, (book i).D ≤ (book i).A := by decide +kernel

end Koala7000.Anchor25QCert.PencilQuotes7045.D11R2H1761To2030

end BundlePiece23
