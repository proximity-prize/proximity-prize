import ProximityPrize.SubmissionLower.Arc018
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterPoleHigh71 -/
section
/-! Extra two-dimensional rate for a short regular scalar hypersurface
of derivative index six through ten. The rank bound only needs a
strict upper estimate for the leading coefficient. We take eleven
tenths of that coefficient to keep the ambient bound uniform. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
namespace Rate
def freshSteps (b s : ℕ) :=
  (b*((37236*37236+2*37236)*s)+82999)/83000

def freshExtra (r : Rate) (b s : ℕ) :=
  (r.wt r.lo+freshSteps b s+(r.x-18788-1))/(r.x-18788)-r.surface

def FreshFit (r : Rate) (b s price : ℕ) : Prop :=
  (r.c+1)*(r.surface+r.freshExtra b s) ≤ price^2 ∧
  r.wt r.lo+freshSteps b s ≤ (r.x-18788)*(r.surface+r.freshExtra b s)

def FreshEnvelope (r : Rate) : Prop :=
  r.FreshFit 2 15 87745 ∧
  r.FreshFit 3 15 87754 ∧
  r.FreshFit 4 15 87763 ∧
  r.FreshFit 5 15 87772 ∧
  r.FreshFit 6 15 87781 ∧
  r.FreshFit 7 15 87790 ∧
  r.FreshFit 8 15 87799 ∧
  r.FreshFit 9 16 87813 ∧
  r.FreshFit 10 18 87835 ∧
  r.FreshFit 11 20 87859 ∧
  r.FreshFit 12 22 87886 ∧
  r.FreshFit 13 24 87915 ∧
  r.FreshFit 14 26 87946 ∧
  r.FreshFit 15 28 87980 ∧
  r.FreshFit 16 30 88017 ∧
  r.FreshFit 17 32 88055 ∧
  r.FreshFit 18 34 88096 ∧
  r.FreshFit 25 48 88520 ∧
  r.FreshFit 28 54 88759 ∧
  r.FreshFit 29 56 88835 ∧
  r.FreshFit 30 58 88939 ∧
  r.FreshFit 31 60 89048 ∧
  r.FreshFit 32 62 89160 ∧
  r.FreshFit 33 64 89274 ∧
  r.FreshFit 34 66 89393 ∧
  r.FreshFit 35 68 89515 ∧
  r.FreshFit 36 70 89641 ∧
  r.FreshFit 37 72 89769 ∧
  r.FreshFit 38 74 89902 ∧
  r.FreshFit 39 76 90037

instance (r : Rate) : Decidable r.FreshEnvelope := by
  unfold FreshEnvelope FreshFit
  infer_instance

private theorem from_chain_fresh {d l : ℕ} {rs : List Rate}
    (h : chain l rs = true) (hm : rs.all (fun r => decide r.FreshEnvelope) = true)
    (h₁ : l ≤ d) (h₂ : d ≤ 18788) :
    ∃ r : Rate, r.Good ∧ r.lo ≤ d ∧ d ≤ r.hi ∧ r.FreshEnvelope := by
  induction rs generalizing l with
  | nil =>
    simp [chain] at h
    omega
  | cons r rs ih =>
    rw [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases h with ⟨⟨hl,hr⟩,ht⟩
    by_cases h' : d ≤ r.hi
    · exact ⟨r,hr,hl.symm ▸ h₁,h',hm.1⟩
    · exact ih ht hm.2 (by omega)

private def table : List Rate := [
  ⟨0,299,37236,96464,75163,75250,25563,70899,243653⟩,
  ⟨300,471,37236,96751,75158,75245,25518,71231,243825⟩,
  ⟨472,708,37236,97150,75151,75237,25457,71691,244062⟩,
  ⟨709,1215,37236,98009,75136,75222,25330,72677,244569⟩,
  ⟨1216,2458,37236,100132,75083,75169,25031,75099,245812⟩,
  ⟨2459,2960,37236,100795,74835,74922,24860,75933,246314⟩,
  ⟨2961,3258,37236,101194,74688,74774,24761,76431,246612⟩,
  ⟨3259,3460,37236,101465,74587,74674,24694,76769,246814⟩,
  ⟨3461,3609,37236,101666,74513,74600,24645,77019,246963⟩,
  ⟨3610,3723,37226,101821,74456,74543,24608,77211,247077⟩,
  ⟨3724,3815,37204,101945,74411,74498,24578,77365,247169⟩,
  ⟨3816,3890,37185,102048,74373,74460,24554,77492,247244⟩,
  ⟨3891,3952,37169,102132,74342,74429,24534,77596,247306⟩,
  ⟨3953,4005,37156,102205,74315,74403,24517,77686,247359⟩,
  ⟨4006,4052,37144,102269,74292,74380,24502,77765,247406⟩,
  ⟨4053,4093,37134,102326,74272,74359,24489,77835,247447⟩,
  ⟨4094,4130,37125,102376,74254,74341,24477,77897,247484⟩,
  ⟨4131,4163,37117,102423,74237,74324,24467,77954,247517⟩,
  ⟨4164,4194,37109,102465,74222,74309,24457,78006,247548⟩,
  ⟨4195,4222,37102,102503,74208,74295,24448,78053,247576⟩,
  ⟨4223,4247,37096,102537,74195,74282,24440,78095,247601⟩,
  ⟨4248,4269,37090,102567,74183,74271,24433,78132,247623⟩,
  ⟨4270,4289,37085,102596,74173,74261,24427,78167,247643⟩,
  ⟨4290,4310,37080,102625,74164,74251,24420,78203,247664⟩,
  ⟨4311,4330,37075,102652,74154,74241,24414,78236,247684⟩,
  ⟨4331,4348,37071,102677,74145,74232,24408,78267,247702⟩,
  ⟨4349,4364,37066,102698,74136,74224,24403,78293,247718⟩,
  ⟨4365,4380,37062,102720,74128,74216,24398,78320,247734⟩,
  ⟨4381,4396,37059,102743,74121,74208,24393,78348,247750⟩,
  ⟨4397,4410,37055,102763,74113,74201,24389,78372,247764⟩,
  ⟨4411,4423,37051,102782,74106,74194,24385,78395,247777⟩,
  ⟨4424,4435,37048,102797,74100,74188,24381,78414,247789⟩,
  ⟨4436,4448,37045,102816,74094,74182,24377,78437,247802⟩,
  ⟨4449,4461,37042,102834,74088,74175,24373,78459,247815⟩,
  ⟨4462,4474,37039,102852,74081,74169,24369,78481,247828⟩,
  ⟨4475,4486,37036,102868,74075,74163,24365,78501,247840⟩,
  ⟨4487,4498,37033,102885,74069,74157,24361,78522,247852⟩,
  ⟨4499,4509,37030,102900,74063,74151,24358,78540,247863⟩,
  ⟨4510,4521,37027,102916,74058,74146,24354,78560,247875⟩,
  ⟨4522,4531,37024,102930,74052,74140,24351,78577,247885⟩,
  ⟨4532,4541,37022,102945,74047,74135,24348,78595,247895⟩,
  ⟨4542,4551,37019,102959,74042,74130,24345,78612,247905⟩,
  ⟨4552,4562,37017,102974,74037,74125,24341,78631,247916⟩,
  ⟨4563,4573,37014,102989,74032,74119,24338,78649,247927⟩,
  ⟨4574,4583,37011,103003,74026,74114,24335,78666,247937⟩,
  ⟨4584,4593,37009,103018,74021,74109,24332,78684,247947⟩,
  ⟨4594,4604,37006,103032,74016,74104,24328,78702,247958⟩,
  ⟨4605,4615,37003,103048,74010,74098,24325,78721,247969⟩,
  ⟨4616,4625,37001,103062,74005,74093,24322,78738,247979⟩,
  ⟨4626,4636,36998,103077,74000,74088,24318,78757,247990⟩,
  ⟨4637,4647,36995,103092,73994,74082,24315,78775,248001⟩,
  ⟨4648,4660,36993,103110,73989,74076,24311,78797,248014⟩,
  ⟨4661,4672,36989,103127,73982,74070,24307,78818,248026⟩,
  ⟨4673,4683,36986,103143,73976,74064,24304,78837,248037⟩,
  ⟨4684,4695,36983,103158,73970,74058,24300,78856,248049⟩,
  ⟨4696,4708,36980,103176,73964,74052,24296,78878,248062⟩,
  ⟨4709,4722,36977,103197,73957,74045,24292,78903,248076⟩,
  ⟨4723,4735,36973,103215,73950,74038,24288,78925,248089⟩,
  ⟨4736,4749,36970,103236,73943,74031,24284,78950,248103⟩,
  ⟨4750,4763,36966,103253,73936,74024,24279,78972,248117⟩,
  ⟨4764,4777,36963,103274,73929,74017,24275,78997,248131⟩,
  ⟨4778,4793,36959,103296,73921,74009,24270,79024,248147⟩,
  ⟨4794,4809,36955,103318,73913,74001,24265,79051,248163⟩,
  ⟨4810,4826,36950,103343,73904,73992,24260,79081,248180⟩,
  ⟨4827,4845,36946,103369,73895,73983,24254,79113,248199⟩,
  ⟨4846,4865,36941,103397,73885,73973,24248,79147,248219⟩,
  ⟨4866,4885,36935,103425,73874,73963,24242,79181,248239⟩,
  ⟨4886,4907,36930,103455,73864,73952,24235,79218,248261⟩,
  ⟨4908,4931,36924,103490,73852,73940,24228,79260,248285⟩,
  ⟨4932,4957,36918,103526,73839,73927,24220,79304,248311⟩,
  ⟨4958,4984,36911,103565,73825,73913,24212,79351,248338⟩,
  ⟨4985,5014,36903,103608,73810,73898,24203,79403,248368⟩,
  ⟨5015,5046,36895,103652,73793,73882,24193,79457,248400⟩,
  ⟨5047,5082,36886,103702,73775,73864,24182,79518,248436⟩,
  ⟨5083,5122,36876,103759,73755,73844,24170,79587,248476⟩,
  ⟨5123,5168,36865,103823,73733,73821,24156,79665,248522⟩,
  ⟨5169,5219,36851,103897,73706,73795,24141,79754,248573⟩,
  ⟨5220,5278,36837,103979,73677,73766,24123,79854,248632⟩,
  ⟨5279,5345,36820,104074,73643,73732,24103,79969,248699⟩,
  ⟨5346,5424,36800,104188,73603,73692,24080,80106,248778⟩,
  ⟨5425,5517,36776,104319,73556,73645,24052,80265,248871⟩,
  ⟨5518,5629,36748,104479,73499,73589,24019,80458,248983⟩,
  ⟨5630,5767,36713,104678,73430,73519,23979,80697,249121⟩,
  ⟨5768,5942,36669,104929,73342,73431,23928,80999,249296⟩,
  ⟨5943,6081,36612,105094,73227,73317,23878,81214,249435⟩,
  ⟨6082,6195,36565,105230,73133,73223,23837,81391,249549⟩,
  ⟨6196,6291,36525,105344,73054,73145,23802,81540,249645⟩,
  ⟨6292,6372,36492,105440,72987,73077,23773,81665,249726⟩,
  ⟨6373,6441,36463,105523,72929,73019,23749,81772,249795⟩,
  ⟨6442,6502,36438,105595,72879,72969,23727,81866,249856⟩,
  ⟨6503,6556,36415,105660,72834,72925,23708,81950,249910⟩,
  ⟨6557,6604,36395,105718,72794,72885,23691,82025,249958⟩,
  ⟨6605,6647,36377,105771,72758,72849,23676,82093,250001⟩,
  ⟨6648,6687,36361,105819,72726,72817,23662,82155,250041⟩,
  ⟨6688,6724,36346,105864,72695,72786,23649,82213,250078⟩,
  ⟨6725,6758,36332,105905,72667,72758,23637,82266,250112⟩,
  ⟨6759,6789,36319,105943,72641,72732,23626,82315,250143⟩,
  ⟨6790,6818,36307,105978,72617,72708,23616,82360,250172⟩,
  ⟨6819,6844,36295,106009,72594,72686,23607,82400,250198⟩,
  ⟨6845,6868,36285,106040,72574,72666,23599,82439,250222⟩,
  ⟨6869,6891,36276,106068,72555,72647,23591,82475,250245⟩,
  ⟨6892,6913,36267,106093,72537,72629,23583,82508,250267⟩,
  ⟨6914,6933,36258,106118,72520,72611,23576,82540,250287⟩,
  ⟨6934,6953,36250,106142,72504,72596,23569,82571,250307⟩,
  ⟨6954,6971,36242,106165,72488,72580,23563,82600,250325⟩,
  ⟨6972,6989,36235,106187,72474,72565,23557,82628,250343⟩,
  ⟨6990,7006,36228,106208,72459,72551,23551,82655,250360⟩,
  ⟨7007,7023,36221,106228,72446,72537,23545,82681,250377⟩,
  ⟨7024,7038,36214,106247,72432,72524,23540,82705,250392⟩,
  ⟨7039,7053,36208,106266,72420,72512,23535,82729,250407⟩,
  ⟨7054,7067,36202,106283,72408,72500,23530,82751,250421⟩,
  ⟨7068,7081,36196,106299,72396,72488,23525,82772,250435⟩,
  ⟨7082,7095,36191,106316,72385,72477,23520,82794,250449⟩,
  ⟨7096,7108,36185,106333,72374,72465,23516,82815,250462⟩,
  ⟨7109,7122,36180,106350,72363,72455,23511,82837,250476⟩,
  ⟨7123,7134,36174,106365,72351,72443,23507,82856,250488⟩,
  ⟨7135,7146,36169,106380,72342,72434,23503,82875,250500⟩,
  ⟨7147,7157,36164,106393,72332,72424,23499,82892,250511⟩,
  ⟨7158,7169,36160,106408,72323,72415,23495,82911,250523⟩,
  ⟨7170,7181,36155,106423,72313,72405,23491,82930,250535⟩,
  ⟨7182,7192,36150,106436,72303,72395,23487,82947,250546⟩,
  ⟨7193,7204,36145,106451,72294,72386,23483,82966,250558⟩,
  ⟨7205,7215,36140,106464,72284,72376,23479,82983,250569⟩,
  ⟨7216,7227,36136,106479,72275,72367,23475,83002,250581⟩,
  ⟨7228,7239,36131,106494,72265,72357,23471,83021,250593⟩,
  ⟨7240,7250,36126,106507,72255,72347,23467,83038,250604⟩,
  ⟨7251,7262,36121,106522,72245,72338,23463,83057,250616⟩,
  ⟨7263,7274,36116,106538,72235,72328,23459,83077,250628⟩,
  ⟨7275,7286,36111,106553,72225,72318,23455,83096,250640⟩,
  ⟨7287,7298,36106,106568,72215,72308,23451,83115,250652⟩,
  ⟨7299,7309,36101,106581,72205,72298,23447,83132,250663⟩,
  ⟨7310,7321,36096,106596,72196,72288,23443,83151,250675⟩,
  ⟨7322,7332,36091,106608,72186,72278,23439,83167,250686⟩,
  ⟨7333,7344,36086,106624,72176,72269,23435,83187,250698⟩,
  ⟨7345,7356,36081,106639,72166,72259,23431,83206,250710⟩,
  ⟨7357,7368,36076,106654,72156,72249,23427,83225,250722⟩,
  ⟨7369,7380,36071,106669,72146,72238,23423,83244,250734⟩,
  ⟨7381,7392,36066,106684,72136,72228,23419,83263,250746⟩,
  ⟨7393,7404,36061,106699,72125,72218,23415,83282,250758⟩,
  ⟨7405,7416,36056,106714,72115,72208,23411,83301,250770⟩,
  ⟨7417,7429,36051,106730,72105,72197,23406,83322,250783⟩,
  ⟨7430,7442,36045,106746,72094,72186,23402,83342,250796⟩,
  ⟨7443,7456,36039,106763,72082,72175,23397,83364,250810⟩,
  ⟨7457,7470,36033,106782,72070,72163,23393,83387,250824⟩,
  ⟨7471,7484,36027,106799,72058,72151,23388,83409,250838⟩,
  ⟨7485,7499,36021,106818,72046,72139,23383,83433,250853⟩,
  ⟨7500,7514,36015,106837,72033,72126,23378,83457,250868⟩,
  ⟨7515,7530,36008,106855,72020,72113,23372,83481,250884⟩,
  ⟨7531,7546,36001,106876,72006,72099,23367,83507,250900⟩,
  ⟨7547,7564,35994,106898,71992,72085,23361,83535,250918⟩,
  ⟨7565,7582,35986,106921,71976,72069,23355,83564,250936⟩,
  ⟨7583,7600,35978,106944,71960,72053,23349,83593,250954⟩,
  ⟨7601,7620,35970,106968,71944,72037,23342,83624,250974⟩,
  ⟨7621,7641,35962,106994,71927,72020,23335,83657,250995⟩,
  ⟨7642,7663,35952,107023,71908,72001,23328,83693,251017⟩,
  ⟨7664,7686,35942,107051,71888,71982,23320,83729,251040⟩,
  ⟨7687,7710,35932,107081,71868,71961,23312,83767,251064⟩,
  ⟨7711,7737,35921,107115,71846,71939,23303,83810,251091⟩,
  ⟨7738,7765,35909,107151,71822,71915,23294,83855,251119⟩,
  ⟨7766,7795,35896,107188,71796,71890,23284,83902,251149⟩,
  ⟨7796,7828,35883,107230,71769,71863,23273,83955,251182⟩,
  ⟨7829,7864,35868,107275,71739,71833,23261,84012,251218⟩,
  ⟨7865,7903,35851,107324,71706,71800,23248,84074,251257⟩,
  ⟨7904,7945,35833,107376,71670,71764,23234,84140,251299⟩,
  ⟨7946,7991,35814,107435,71631,71725,23219,84214,251345⟩,
  ⟨7992,8043,35792,107501,71588,71682,23202,84297,251397⟩,
  ⟨8044,8101,35768,107575,71539,71633,23183,84390,251455⟩,
  ⟨8102,8166,35740,107658,71483,71578,23162,84494,251520⟩,
  ⟨8167,8239,35709,107751,71422,71515,23138,84611,251593⟩,
  ⟨8240,8319,35673,107853,71354,71445,23112,84739,251673⟩,
  ⟨8320,8410,35634,107967,71278,71366,23082,84883,251764⟩,
  ⟨8411,8513,35589,108100,71191,71276,23049,85049,251867⟩,
  ⟨8514,8633,35537,108252,71091,71173,23010,85240,251987⟩,
  ⟨8634,8774,35475,108434,70972,71050,22965,85467,252128⟩,
  ⟨8775,8942,35402,108649,70831,70903,22911,85736,252296⟩,
  ⟨8943,9147,35312,108916,70658,70724,22847,86067,252501⟩,
  ⟨9148,9404,35199,109251,70441,70499,22767,86482,252758⟩,
  ⟨9405,9734,35053,109686,70161,70208,22666,87018,253088⟩,
  ⟨9735,10176,34858,110277,69786,69819,22534,87741,253530⟩,
  ⟨10177,10799,34582,111121,69256,69268,22353,88766,254153⟩,
  ⟨10800,11737,34162,112422,68454,68432,22093,90327,255091⟩,
  ⟨11738,13307,33459,114670,67112,67030,21690,92978,256661⟩,
  ⟨13308,14688,32051,117537,64449,64226,21053,96482,262144⟩,
  ⟨14689,15611,31008,117538,61509,64000,20544,96992,262144⟩,
  ⟨15612,16271,31008,117538,59221,64000,20180,97356,262144⟩,
  ⟨16272,16764,31008,117538,57499,64000,19908,97628,262144⟩,
  ⟨16765,17143,31008,117538,56166,64000,19699,97837,262144⟩,
  ⟨17144,17440,31008,117538,55114,64000,19535,98001,262144⟩,
  ⟨17441,17677,31008,117537,54274,64000,19404,98131,262144⟩,
  ⟨17678,17870,31008,117538,53592,64000,19298,98238,262144⟩,
  ⟨17871,18025,31008,117537,53031,64000,19212,98323,262144⟩,
  ⟨18026,18154,31008,117537,52576,64000,19141,98394,262144⟩,
  ⟨18155,18259,31008,117537,52194,64000,19083,98452,262144⟩,
  ⟨18260,18348,31008,117537,51881,64000,19034,98501,262144⟩,
  ⟨18349,18422,31008,117537,51614,64000,18993,98542,262144⟩,
  ⟨18423,18484,31008,117537,51392,64000,18959,98576,262144⟩,
  ⟨18485,18537,31008,117538,51204,64000,18930,98606,262144⟩,
  ⟨18538,18580,31008,117537,51044,64000,18906,98629,262144⟩,
  ⟨18581,18616,31008,117537,50913,64000,18886,98649,262144⟩,
  ⟨18617,18647,31008,117537,50803,64000,18869,98666,262144⟩,
  ⟨18648,18673,31008,117538,50709,64000,18855,98681,262144⟩,
  ⟨18674,18696,31008,117537,50630,64000,18842,98693,262144⟩,
  ⟨18697,18714,31008,117537,50559,64000,18832,98703,262144⟩,
  ⟨18715,18731,31008,117538,50504,64000,18823,98713,262144⟩,
  ⟨18732,18745,31008,117537,50452,64000,18815,98720,262144⟩,
  ⟨18746,18756,31008,117538,50409,64000,18809,98727,262144⟩,
  ⟨18757,18765,31008,117537,50375,64000,18804,98731,262144⟩,
  ⟨18766,18774,31008,117537,50348,64000,18799,98736,262144⟩,
  ⟨18775,18781,31008,117537,50320,64000,18795,98740,262144⟩,
  ⟨18782,18787,31008,117538,50299,64000,18792,98744,262144⟩,
  ⟨18788,18788,31008,117530,50280,64000,18789,98739,262144⟩]

set_option maxHeartbeats 16000000 in
private theorem table_ok : chain 0 table = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem table_fresh : table.all (fun r => decide r.FreshEnvelope) = true := by decide +kernel


theorem valid_fresh {d : ℕ} (hd : d ≤ 18788) : ∃ r : Rate, r.Valid d ∧ r.FreshEnvelope := by
  obtain ⟨r,hr,h₁,h₂,hf⟩ := from_chain_fresh table_ok table_fresh (Nat.zero_le d) hd
  exact ⟨r,⟨hr,h₁,h₂⟩,hf⟩

end Rate

open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

open MvPolynomial
variable {b₀ w₀ : ℕ}

/-- A surface rate is valid if the tangent test fits in the reserve assigned to it. -/
structure ReserveFresh (r : Rate) (d b s price extra steps : ℕ) : Prop where
  upper : (r.c+1)*(r.surface+extra) ≤ price^2
  room : r.wt d + steps ≤ (r.x-18788)*(r.surface+extra)
  size : steps < 2130706433
  positive : 0 < steps
  tangent : b*((37236*37236+2*37236)*s) ≤ steps*83000

def freshRate (b s : ℕ) := if b ≤ 2 ∧ s ≤ 15 then 87745 else if b ≤ 3 ∧ s ≤ 15 then 87754 else if b ≤ 4 ∧ s ≤ 15 then 87763 else if b ≤ 5 ∧ s ≤ 15 then 87772 else if b ≤ 6 ∧ s ≤ 15 then 87781 else if b ≤ 7 ∧ s ≤ 15 then 87790 else if b ≤ 8 ∧ s ≤ 15 then 87799 else if b ≤ 9 ∧ s ≤ 16 then 87813 else if b ≤ 10 ∧ s ≤ 18 then 87835 else if b ≤ 11 ∧ s ≤ 20 then 87859 else if b ≤ 12 ∧ s ≤ 22 then 87886 else if b ≤ 13 ∧ s ≤ 24 then 87915 else if b ≤ 14 ∧ s ≤ 26 then 87946 else if b ≤ 15 ∧ s ≤ 28 then 87980 else if b ≤ 16 ∧ s ≤ 30 then 88017 else if b ≤ 17 ∧ s ≤ 32 then 88055 else if b ≤ 18 ∧ s ≤ 34 then 88096 else if b ≤ 25 ∧ s ≤ 48 then 88520 else if b ≤ 28 ∧ s ≤ 54 then 88759 else if b ≤ 29 ∧ s ≤ 56 then 88835 else if b ≤ 30 ∧ s ≤ 58 then 88939 else if b ≤ 31 ∧ s ≤ 60 then 89048 else if b ≤ 32 ∧ s ≤ 62 then 89160 else if b ≤ 33 ∧ s ≤ 64 then 89274 else if b ≤ 34 ∧ s ≤ 66 then 89393 else if b ≤ 35 ∧ s ≤ 68 then 89515 else if b ≤ 36 ∧ s ≤ 70 then 89641 else if b ≤ 37 ∧ s ≤ 72 then 89769 else if b ≤ 38 ∧ s ≤ 74 then 89902 else 90037

theorem freshRate_floor (b s : ℕ) : 87745 ≤ freshRate b s := by
  unfold freshRate
  by_cases h : b ≤ 2 ∧ s ≤ 15
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 3 ∧ s ≤ 15
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 4 ∧ s ≤ 15
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 5 ∧ s ≤ 15
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 6 ∧ s ≤ 15
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 7 ∧ s ≤ 15
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 8 ∧ s ≤ 15
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 9 ∧ s ≤ 16
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 10 ∧ s ≤ 18
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 11 ∧ s ≤ 20
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 12 ∧ s ≤ 22
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 13 ∧ s ≤ 24
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 14 ∧ s ≤ 26
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 15 ∧ s ≤ 28
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 16 ∧ s ≤ 30
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 17 ∧ s ≤ 32
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 18 ∧ s ≤ 34
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 25 ∧ s ≤ 48
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 28 ∧ s ≤ 54
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 29 ∧ s ≤ 56
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 30 ∧ s ≤ 58
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 31 ∧ s ≤ 60
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 32 ∧ s ≤ 62
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 33 ∧ s ≤ 64
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 34 ∧ s ≤ 66
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 35 ∧ s ≤ 68
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 36 ∧ s ≤ 70
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 37 ∧ s ≤ 72
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 38 ∧ s ≤ 74
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  decide

private theorem reserve_fresh_tier {B S P : ℕ}
    (hr : r.Valid b.d) (hf : r.FreshFit B S P) (hb : b₀ ≤ B) (hs : s ≤ S)
    (hk : Rate.freshSteps B S < 2130706433 ∧ 0 < Rate.freshSteps B S ∧
      B*((37236*37236+2*37236)*S) ≤ Rate.freshSteps B S*83000) :
    ReserveFresh r b.d b₀ s P (r.freshExtra B S) (Rate.freshSteps B S) := by
  refine ⟨hf.1,?_,hk.1,hk.2.1,?_⟩
  · have hw : r.wt b.d ≤ r.wt r.lo :=
      Nat.sub_le_sub_left (Nat.mul_le_mul hr.left hr.left) _
    exact (Nat.add_le_add_right hw _).trans hf.2
  · exact (Nat.mul_le_mul hb (Nat.mul_le_mul_left _ hs)).trans hk.2.2

theorem reserve_fresh_wide (hr : r.Valid b.d) (env : r.FreshEnvelope) (hb : b₀ ≤ 39) (hs : s ≤ 76) :
    ∃ extra steps, ReserveFresh r b.d b₀ s (freshRate b₀ s) extra steps := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29⟩ := env
  unfold freshRate
  by_cases h : b₀ ≤ 2 ∧ s ≤ 15
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h0 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 3 ∧ s ≤ 15
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h1 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 4 ∧ s ≤ 15
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h2 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 5 ∧ s ≤ 15
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h3 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 6 ∧ s ≤ 15
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h4 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 7 ∧ s ≤ 15
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h5 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 8 ∧ s ≤ 15
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h6 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 9 ∧ s ≤ 16
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h7 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 10 ∧ s ≤ 18
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h8 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 11 ∧ s ≤ 20
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h9 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 12 ∧ s ≤ 22
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h10 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 13 ∧ s ≤ 24
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h11 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 14 ∧ s ≤ 26
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h12 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 15 ∧ s ≤ 28
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h13 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 16 ∧ s ≤ 30
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h14 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 17 ∧ s ≤ 32
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h15 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 18 ∧ s ≤ 34
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h16 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 25 ∧ s ≤ 48
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h17 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 28 ∧ s ≤ 54
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h18 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 29 ∧ s ≤ 56
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h19 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 30 ∧ s ≤ 58
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h20 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 31 ∧ s ≤ 60
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h21 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 32 ∧ s ≤ 62
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h22 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 33 ∧ s ≤ 64
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h23 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 34 ∧ s ≤ 66
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h24 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 35 ∧ s ≤ 68
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h25 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 36 ∧ s ≤ 70
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h26 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 37 ∧ s ≤ 72
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h27 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  by_cases h : b₀ ≤ 38 ∧ s ≤ 74
  · rw [if_pos h]
    exact ⟨_,_,reserve_fresh_tier hr h28 h.1 h.2 (by decide)⟩
  rw [if_neg h]
  exact ⟨_,_,reserve_fresh_tier hr h29 hb hs (by decide)⟩

theorem reserve_fresh (hr : r.Valid b.d) (env : r.FreshEnvelope) (hb : b₀ ≤ 28) (hs : s ≤ 54) :
    ∃ extra steps, ReserveFresh r b.d b₀ s (freshRate b₀ s) extra steps :=
  reserve_fresh_wide hr env (hb.trans (by decide)) (hs.trans (by decide))

variable {steps extra price : ℕ}

theorem ReserveFresh.money (h : ReserveFresh r b.d b₀ s price extra steps) :
    ((r.c+1:ℚ)/l)*((↑(r.surface+extra:ℕ):ℚ)/l) ≤ (price:ℚ)^2/(l:ℚ)^2 := by
  rw [div_mul_div_comm,pow_two (l:ℚ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h.upper

theorem Heavy.weakerFresh {c : ℚ} (h : Heavy B₀ D T j₀ s v₀ l c (r.surface+extra)) :
    Heavy B₀ D T j₀ s v₀ l c r.surface := by
  refine ⟨h.prime,h.dim_eq,h.sites,h.scale,h.left,h.right,h.pos,h.curves,?_⟩
  intro h'
  apply h.excess
  exact cap_mono h' (fun _ => le_rfl) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Nat.le_add_right _ _)) (by positivity)) h.pos) (coeff_nonneg h.dim_eq.le))

theorem Heavy.poleFresh [CharP E 2130706433]
    (spec : ReserveFresh r b.d b₀ s price extra steps)
    (h : Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra))
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n)
    (hJ : JetData f ι u d j₀ T 3 n)
    (hm : ∀ z ∈ T,(scalarMotion d R).Regular d (j₀ z))
    (hs : Speeds B₀ l s v₀) (h₁ : (scalarMotion d R).Small B₀.S s)
    (h₂ : (scalarMotion d R).Small B₀.T v₀)
    (hv : 7 ≤ v₀) (hs' : v₀ ≤ s)
    (hR : R ∈ D) (hq : Prime R) (hdeg : R.totalDegree ≤ b₀) (hbnd : b₀ ≤ 39)
    (hsep : pderiv 3 R ∉ D)
    (hf : (scalarMotion d R).check d b ι u n r.x ∉ Ideal.span {R}) :
    Invariant D T b ι u d j₀ n r B₀ l s v₀ R := by
  let M₀ := scalarMotion d R
  let Q := M₀.check d b ι u n r.x
  obtain ⟨hb,hx,_,_,_,ht,_⟩ := hr.bounds
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ Q (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hw : 18788 < r.x := by omega
  have he := spec.room
  generalize hδ : (18788:ℕ) = δ₁ at hw he
  have hc := Motion.controlled h₁ h₂ hm
  have hQ : Still (M₀.differential d) D steps Q := h.still hfee
    (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
    (fun z hz => Tangent.thickened (hm z hz).velocity _) hc.deriv
  refine ⟨h.weakerFresh,hJ,hR,hsep,hm,h₁,h₂,?_,hQ 0 spec.positive⟩
  have hzero : Tangent (M₀.differential d) (Ideal.span {R}) :=
    Tangent.principal (by unfold M₀;rw [scalar_fixed];exact Ideal.zero_mem _)
  have hT := hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
    (Ideal.mem_span_singleton_self R)
  by_cases hl : affineDegree D ≤ 83000
  · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
      (p:=2130706433) (by decide) (by omega) ?_
    intro F hF hF'
    have hh : F.totalDegree ≤ 83000 := by exact_mod_cast hF'.trans hl
    have ht' : Tariff B₀ s v₀ F 41500 := by
      constructor
      · rw [hs.first]
        exact (WeightCap.of_total hh).mono (by omega)
      rw [hs.second]
      exact (weight_ordinary (k:=3) (fun i => by omega) _).mono (by omega)
    exact h.still ht' (t:=1) (by decide) (by omega)
      (fun z hz => thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
  apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.size
  have hd : Q.totalDegree ≤ (37236*37236+2*37236)*s := by
    have ht' := hfee.first
    rw [hs.first] at ht'
    have ha := hr.bounds.2.2.1
    have hw' : r.wt b.d ≤ 37236*37236+2*37236 :=
      (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left _ ha))
    exact (total_of_cap ht').trans (Nat.mul_le_mul_right _ hw')
  have hq' : (R.totalDegree:ℚ)*Q.totalDegree ≤ steps*83000 := by
    exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.tangent
  change (R.totalDegree:ℚ)*Q.totalDegree < _
  exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.positive))

end Aster71
end
end

/- AsterPoleAmbient71 -/
section
/-! The shifted determinant does not vanish identically on a small
hypersurface carrying a large regular sample. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

open MvPolynomial
variable {b₀ w₀ : ℕ}

theorem JetData.ambientFreshWide
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht₀ : 1 < T.card) (ht : 13700000000000*v₀^2*R.totalDegree < T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hW : (scalarMotion d R).Small Fin.val v₀) (hv₀ : 0 < v₀) :
    (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ Ideal.span {R} := by
  intro hc
  have hp := Ideal.isPrime_span_singleton_of_prime hq
  have hd : dim (Ideal.span {R}) = 3 := by
    have hh := natDegree_affineHilbertPolynomial_span_singleton_add_one hq.ne_zero hp.ne_top
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hh
    exact Nat.succ.inj hh
  have hs (z : K) (hz : z ∈ T) : j₀ z ∈ zeroLocus E (Ideal.span {R}) := by
    intro F hF
    rw [aeval_eq_eval]
    exact (Ideal.span_singleton_le_iff_mem (RingHom.ker (eval (j₀ z)))).mpr (hv z hz) hF
  have hm (z : K) (hz : z ∈ T) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z hz).full_regular (hv z hz) (ha z hz)
  have ht' : Tangent ((scalarMotion d R).differential d) (Ideal.span {R}) :=
    Tangent.principal (by rw [scalar_fixed];exact Ideal.zero_mem _)
  have hn := hb.length
  have hx := hr.bounds.2.2.1
  obtain ⟨F,inst,φ,he,⟨g⟩⟩ := h.assemble rfl hm hr (by omega) hp ht₀ hs ht'
    (by rw [scalar_rate,sub_self];exact Ideal.zero_mem _) hc
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hseen : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ e
    exact point_le fun i => e i (g.orbit.lower i)
  have hG : R ∈ RingHom.ker φ := he ▸ Ideal.mem_span_singleton_self R
  have hd' : dim (RingHom.ker φ) = 3 := he ▸ hd
  have hg := g.covered (lifted E) hbase h rfl hm hseen (by rwa [←he]) hx (by omega)
  let L := (affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hl : 0 < L := leadingCoeff_affineHilbertPolynomial_pos (RingHom.ker_isPrime φ).ne_top
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hu := g.scalar_rank (m:=2) hbase hι hb.deriv h.fresh hb.char hr (by omega) hb.upper
    hW (fun i hi => by omega) hv₀ hG hR (chart_three hG hR hq.ne_zero) hd'
    (e:=11*L/10) (by change L<11*L/10;linarith)
    (a:=7700000000*(v₀:ℚ)^2*L) (by
      push_cast
      norm_num
      linarith only [show 0 < (v₀:ℚ)^2*L by positivity])
  have hu' := hg.mass (RingHom.ker_isPrime φ) hd' (by decide)
    (fun z hz => ⟨0,regular_three (by rw [←he];exact hs z hz) hG (ha z hz)⟩) hu
    (b:=13700000000000*(v₀:ℚ)^2*L) (by
      norm_num [Nat.factorial]
      linarith only [show 0 < (v₀:ℚ)^2*L by positivity])
  rw [←he] at hu'
  have hh := cap_points (by simp) hs hu'
  have he' : (6:ℚ)*L = R.totalDegree := by
    have hh' := affineDegree_span_singleton hq.ne_zero
    rw [he,affineDegree,show (affineHilbertPolynomial (RingHom.ker φ)).natDegree = 3 from hd'] at hh'
    simpa [Nat.factorial,L] using hh'
  norm_num [Nat.factorial] at hh
  have hh' : (T.card:ℚ) ≤ 13700000000000*(v₀:ℚ)^2*R.totalDegree := by
    rw [←he']
    convert hh using 1 <;> ring
  exact (not_lt_of_ge hh') (by exact_mod_cast ht)

theorem JetData.ambientFresh
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 60000000000000000 ≤ T.card ∧ (v₀ ≤ 7 ∨ 90000000000000000 ≤ T.card))
    (hq : Prime R) (hdeg : R.totalDegree ≤ 28) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hW : (scalarMotion d R).Small Fin.val v₀) (hv₀ : 0 < v₀)
    (hmax : v₀ ≤ 15 ∨ v₀ ≤ 17 ∧ R.totalDegree ≤ 21 ∨ v₀ ≤ 19 ∧ R.totalDegree ≤ 15) :
    (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ Ideal.span {R} := by
  refine h.ambientFreshWide hb hr (by have := ht.1;omega) ?_ hq hR hv ha hW hv₀
  rcases ht with ⟨ht,hv₇|ht'⟩
  · rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hv₇ 2) hdeg)).trans_lt
      (lt_of_lt_of_le (by decide : 13700000000000*(7^2*28) < 60000000000000000) ht)
  have hbnd : v₀^2*R.totalDegree ≤ 6300 := by
    rcases hmax with hmax|⟨hv,hb⟩|⟨hv,hb⟩
    · exact (Nat.mul_le_mul (Nat.pow_le_pow_left hmax 2) hdeg).trans (by decide)
    · exact (Nat.mul_le_mul (Nat.pow_le_pow_left hv 2) hb).trans (by decide)
    · exact (Nat.mul_le_mul (Nat.pow_le_pow_left hv 2) hb).trans (by decide)
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ hbnd).trans_lt
    (lt_of_lt_of_le (by decide : 13700000000000*6300 < 90000000000000000) ht')

end Aster71
end
end

/- AsterPoleSurface71 -/
section
/-! Regular samples on a sufficiently populated hypersurface enjoy the
smaller square rate without a second physical equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

open MvPolynomial
variable {b₀ w₀ : ℕ}

theorem JetData.pole_surfaceFresh [CharP E 2130706433]
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht₀ : 1 < T.card) (ht : 13700000000000*v₀^2*b₀ < T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hs : Speeds B₀ l s v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l)
    (hdeg : Law R 3 b₀ w₀) (hi : 3 ∈ R.vars) (hmax : b₀ ≤ 39)
    (hb₀ : 2*(b₀-1) ≤ s) (hw₀ : 2*(w₀-3)+1 ≤ v₀)
    (hv₀ : 7 ≤ v₀) (hs' : v₀ ≤ s) (hmax' : s ≤ 76) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 ((freshRate b₀ s:ℚ)^2/(l:ℚ)^2) := by
  obtain ⟨r,hr,env⟩ := Rate.valid_fresh b.range
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have ht' := (Nat.mul_le_mul_left (13700000000000*v₀^2) hdeg.ordinary).trans_lt ht
  have hf := h.ambientFreshWide hb hr ht₀ ht' hq hR hv ha (hdeg.second (d:=d) hw₀) hs.index
  have h₁ : (scalarMotion d R).Small B₀.S s :=
    by rw [hs.first];exact hdeg.first hs.ordinary hb₀
  have h₂ : (scalarMotion d R).Small B₀.T v₀ :=
    by rw [hs.second];exact hdeg.second hw₀
  have hn := hb.length
  have hc := hr.bounds.2.2.2.1
  have hx := hr.bounds.2.2.1
  have ht' := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hcurve := h.curve hdeg hi (p:=2130706433) (by omega) hs hb₀ hw₀ hr (by omega) (by omega)
  obtain ⟨extra,steps,spec⟩ := reserve_fresh_wide hr env hmax hmax'
  refine RateCap.mono ?_ spec.money
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hsites (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  have hreg (z : K) (hz : z ∈ U) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
  by_contra hh
  have hH : Heavy B₀ D U j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra) :=
    ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
      (hcurve.restrict hD).sub hu,hh⟩
  have hD' := hD (Ideal.mem_span_singleton_self R)
  have hsep : pderiv 3 R ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => ha z (hu hz) (by rw [←aeval_eq_eval];exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he,Nat.cast_zero];positivity))
  have hI := hH.poleFresh spec hr (by omega) (h.sub hu (le_refl 3)) hreg hs h₁ h₂ hv₀ hs'
    hD' hq hdeg.ordinary hmax hsep hf
  exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper hs.index hl h3 hs.second
    (fun i => by rw [hs.first,mul_one];exact (Nat.mul_le_mul_left _ hs').trans hs.horizontal)
    hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))

end Aster71
end
end

/- AsterBandRate71 -/
section
/-! The three scalar surface bounds with a common
scale. All are used with the same curve estimate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

namespace Census
open MvPolynomial
variable {b₀ u₀ : ℕ} {w₀ : K → ℕ} {a₀ : ℚ}
  [CharP E 2130706433]

namespace Band
variable (h : Band B₀ R b₀ u₀ s v₀ l)
include h

theorem poleFresh (hr : r.Valid b.d)
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (ht₀ : 1 < T.card) (ht : 13700000000000*v₀^2*b₀ < T.card) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hb : b₀ ≤ 39) (hv₀ : 7 ≤ v₀) (hs : v₀ ≤ s) (hs' : s ≤ 76) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 ((freshRate b₀ s:ℚ)^2/(l:ℚ)^2) := by
  exact hj.pole_surfaceFresh hp hr ht₀ ht h.prime hR hv ha h.speed
    h.scale h.multiple h.law h.active hb h.deg h.indexSpeed hv₀ hs hs'

end Band
end Census
end Aster71
end
end
