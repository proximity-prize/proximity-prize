import ProximityPrize.SubmissionLower.P16HingeGross

set_option linter.all false
set_option Elab.async false

section UnitScripG1
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG181 : List Step := [
  ⟨7416,3035,6574,60,3149985,139982966114846⟩,
  ⟨7424,3006,6577,59,3205598,138509550932920⟩,
  ⟨7464,3017,6629,59,3261211,142229295440661⟩,
  ⟨7420,3021,6608,59,3316824,141471633292880⟩,
  ⟨7341,2974,6540,58,3344630,134710118976078⟩,⟨7307,2996,6520,58,3358533,135613698959806⟩,⟨7332,3007,6543,58,3372437,137779572060806⟩,
  ⟨7362,3019,6572,58,3400244,140378003679254⟩,
  ⟨7408,3017,6615,58,3428050,142481238663561⟩,
  ⟨7408,3017,6624,58,3455857,142959787232024⟩,
  ⟨7408,3037,6631,58,3469760,145197622729293⟩,⟨7408,3037,6634,58,3483663,145359526427463⟩,
  ⟨7408,3037,6642,58,3497566,145791705251638⟩,⟨7408,3037,6643,58,3511470,145845772130282⟩,
  ⟨7408,3037,6651,58,3525373,146278663053893⟩,⟨7408,3037,6652,58,3539276,146332818883186⟩,
  ⟨7408,3037,6660,58,3553179,146766420914105⟩,⟨7408,3037,6661,58,3567083,146820665569390⟩,
  ⟨7408,3037,6669,58,3580986,147254977707469⟩,⟨7408,3037,6671,58,3594889,147363654267018⟩,
  ⟨7408,3037,6677,58,3608792,147689920205800⟩,⟨7408,3037,6679,58,3615744,147798754230287⟩,⟨7406,3037,6680,58,3622696,147852493449140⟩,
  ⟨7408,3037,6664,57,3636599,148102054082500⟩,⟨7408,3037,6667,57,3650502,148266068314702⟩,
  ⟨7408,3037,6675,57,3678309,148703872215674⟩,
  ⟨7408,3037,6684,57,3706115,149197152921965⟩,
  ⟨7389,3045,6682,57,3733921,149855712670019⟩,⟨7413,3036,6705,57,3761728,150255502975086⟩,
  ⟨7358,3052,6680,57,3817341,150412739789618⟩,
  ⟨7135,3139,6529,57,3845147,150228694552893⟩,⟨7135,3139,6532,57,3872954,150398837607705⟩,
  ⟨7403,3038,6723,56,3900760,152651693199392⟩,⟨7410,3036,6732,56,3928567,152955751414403⟩,
  ⟨7408,3037,6746,56,3956373,153836029810650⟩,⟨7408,3037,6747,56,3984180,153891891649874⟩,
  ⟨7408,3037,6763,56,4011986,154789609693956⟩,⟨7408,3037,6765,56,4039793,154902070776512⟩,
  ⟨7135,3139,6590,56,4095406,155021217459814⟩,⟨7135,3139,6591,56,4151019,155079000087144⟩,
  ⟨7135,3139,6626,56,4262245,157108685873627⟩,
  ⟨7135,3139,6635,55,4373471,159049049170608⟩,
  ⟨7135,3139,6670,55,4484697,161119230129512⟩,
  ⟨7135,3139,6677,54,4595923,163048698693138⟩,
  ⟨6880,3234,6546,54,4818374,164803224225828⟩,
  ⟨6880,3234,6584,53,5040826,168871788877497⟩,
  ⟨7133,3139,6807,52,5263278,174362416871612⟩,
  ⟨6352,3430,6310,51,5708181,174676942029226⟩,
  ⟨6721,3293,6637,49,6153085,186844401354188⟩,
  ⟨6879,3234,6839,48,6597988,196204128736967⟩]
theorem phaseG181_ok : walk 132102 23 14 3038346 phaseG181 = true := by decide +kernel
theorem owed8_3_46000_6_20_12359 : Contact.JointCertificate 132102 3 8 46000000000000000 20 6 74154000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_19_12774 : Contact.JointCertificate 132102 4 8 46000000000000000 19 6 76644000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_19_5261 : Contact.JointCertificate 132102 4 9 63500000000000000 19 5 26305000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_18_13344 : Contact.JointCertificate 132102 5 8 46000000000000000 18 6 80064000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_18_4820 : Contact.JointCertificate 132102 5 9 63500000000000000 18 5 24100000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_17_14132 : Contact.JointCertificate 132102 6 8 46000000000000000 17 6 84792000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_5_17_4404 : Contact.JointCertificate 132102 6 9 63500000000000000 17 5 22020000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_16_15255 : Contact.JointCertificate 132102 7 8 46000000000000000 16 6 91530000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_5_16_4012 : Contact.JointCertificate 132102 7 9 63500000000000000 16 5 20060000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_15_16984 : Contact.JointCertificate 132102 8 8 46000000000000000 15 6 101904000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_5_15_3056 : Contact.JointCertificate 132102 8 9 55000000000000000 15 5 15280000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_14_8166 : Contact.JointCertificate 132102 9 8 46000000000000000 14 6 48996000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_5_14_2767 : Contact.JointCertificate 132102 9 9 55000000000000000 14 5 13835000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_6_13_8391 : Contact.JointCertificate 132102 10 8 46000000000000000 13 6 50346000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_5_13_2494 : Contact.JointCertificate 132102 10 9 55000000000000000 13 5 12470000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_7_12_4741 : Contact.JointCertificate 132102 11 7 151000000000000000 12 7 33187000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_6_12_9650 : Contact.JointCertificate 132102 11 8 46000000000000000 12 6 57900000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_55000_5_12_2234 : Contact.JointCertificate 132102 11 9 55000000000000000 12 5 11170000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_7_11_4258 : Contact.JointCertificate 132102 12 7 171800000000000000 11 7 29806000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_126000_7_11_6556 : Contact.JointCertificate 132102 12 7 126000000000000000 11 7 45892000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_46000_7_11_8881 : Contact.JointCertificate 132102 12 7 46000000000000000 11 7 62167000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_6_11_14096 : Contact.JointCertificate 132102 12 8 46000000000000000 11 6 84576000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_12_63500_5_11_2252 : Contact.JointCertificate 132102 12 9 63500000000000000 11 5 11260000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_171800_8_10_4448 : Contact.JointCertificate 132102 13 6 171800000000000000 10 8 35584000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_183000_7_10_3836 : Contact.JointCertificate 132102 13 7 183000000000000000 10 7 26852000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_78000_7_10_5207 : Contact.JointCertificate 132102 13 7 78000000000000000 10 7 36449000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_7_10_5743 : Contact.JointCertificate 132102 13 7 146000000000000000 10 7 40201000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_46000_7_10_9366 : Contact.JointCertificate 132102 13 7 46000000000000000 10 7 65562000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed9_13_63500_5_10_1867 : Contact.JointCertificate 132102 13 9 63500000000000000 10 5 9335000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_160000_7_9_3580 : Contact.JointCertificate 132102 14 7 160000000000000000 9 7 25060000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_99000_7_9_4256 : Contact.JointCertificate 132102 14 7 99000000000000000 9 7 29792000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_46000_7_9_10219 : Contact.JointCertificate 132102 14 7 46000000000000000 9 7 71533000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_193000_7_8_3198 : Contact.JointCertificate 132102 15 7 193000000000000000 8 7 22386000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_160000_7_8_4820 : Contact.JointCertificate 132102 15 7 160000000000000000 8 7 33740000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_99000_7_8_6566 : Contact.JointCertificate 132102 15 7 99000000000000000 8 7 45962000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_46000_7_8_12239 : Contact.JointCertificate 132102 15 7 46000000000000000 8 7 85673000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed6_16_151000_8_7_5077 : Contact.JointCertificate 132102 16 6 151000000000000000 7 8 40616000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_171800_7_7_4607 : Contact.JointCertificate 132102 16 7 171800000000000000 7 7 32249000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_126000_7_7_5483 : Contact.JointCertificate 132102 16 7 126000000000000000 7 7 38381000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_46000_7_7_6763 : Contact.JointCertificate 132102 16 7 46000000000000000 7 7 47341000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_171800_7_6_4536 : Contact.JointCertificate 132102 17 7 171800000000000000 6 7 31752000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_126000_7_6_5522 : Contact.JointCertificate 132102 17 7 126000000000000000 6 7 38654000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_46000_7_6_7983 : Contact.JointCertificate 132102 17 7 46000000000000000 6 7 55881000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_17_74500_6_6_7189 : Contact.JointCertificate 132102 17 8 74500000000000000 6 6 43134000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_18_74500_7_5_5723 : Contact.JointCertificate 132102 18 7 74500000000000000 5 7 40061000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed7_18_46000_7_5_10074 : Contact.JointCertificate 132102 18 7 46000000000000000 5 7 70518000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_18_74500_6_5_8266 : Contact.JointCertificate 132102 18 8 74500000000000000 5 6 49596000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed8_19_74500_6_4_8466 : Contact.JointCertificate 132102 19 8 74500000000000000 4 6 50796000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)
theorem owed5_20_46000_9_3_11070 : Contact.JointCertificate 132102 20 5 46000000000000000 3 9 99630000000000000 :=
  walked phaseG181_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG1

section UnitScripG2
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG134 : List Step := [
  ⟨5898,2241,5078,46,2721180,45816651687238⟩,
  ⟨5532,2268,4837,46,2826631,41524873767610⟩,
  ⟨5864,2244,5110,46,2932081,46645878911403⟩,
  ⟨5532,2268,4859,45,2984807,42346966022271⟩,
  ⟨5532,2268,4873,45,3037532,42648741668212⟩,
  ⟨5532,2268,4886,45,3090257,42929918836446⟩,
  ⟨5532,2268,4900,45,3142982,43233752269216⟩,
  ⟨5532,2266,4893,44,3195708,43397786406357⟩,
  ⟨5532,2268,4906,44,3248433,43757778154800⟩,
  ⟨5532,2268,4920,44,3301158,44066360123388⟩,
  ⟨5532,2268,4933,44,3353883,44353848301902⟩,
  ⟨5532,2268,4946,44,3406609,44642245914190⟩,
  ⟨5532,2268,4959,44,3432971,44931549747964⟩,⟨5532,2268,4960,44,3459334,44953841331608⟩,
  ⟨5532,2268,4951,43,3512059,45189890419326⟩,
  ⟨5532,2268,4964,43,3564784,45481872805049⟩,
  ⟨5532,2268,4977,43,3617510,45774755650609⟩,
  ⟨5532,2268,4990,43,3670235,46068535487387⟩,
  ⟨5532,2268,5003,43,3722960,46363243089644⟩,
  ⟨5532,2268,5016,43,3775685,46659848918654⟩,
  ⟨5210,2290,4775,42,3881136,42510256656239⟩,
  ⟨5210,2292,4800,42,3986586,43134942223458⟩,
  ⟨5210,2292,4801,41,4092036,43655104658024⟩,
  ⟨5210,2292,4825,41,4197486,44192294302418⟩,
  ⟨5210,2292,4824,40,4302937,44711129825161⟩,
  ⟨5210,2292,4848,40,4408387,45259226376423⟩,
  ⟨4924,2314,4649,39,4619288,42075397526248⟩,
  ⟨5207,2291,4904,39,4830189,47112469056247⟩,
  ⟨5210,2292,4923,38,5041089,48260031838241⟩,
  ⟨4363,2356,4313,36,5462891,37629635389185⟩,
  ⟨4749,2327,4647,35,5884692,45089900835458⟩]
theorem phaseG134_ok : walk 132102 19 14 2509938 phaseG134 = true := by decide +kernel
theorem owed8_3_46000_6_16_13720 : Contact.JointCertificate 132102 3 8 46000000000000000 16 6 82320000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_15_14795 : Contact.JointCertificate 132102 4 8 46000000000000000 15 6 88770000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_15_3945 : Contact.JointCertificate 132102 4 9 63500000000000000 15 5 19725000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_14_12748 : Contact.JointCertificate 132102 5 8 46000000000000000 14 6 76488000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_14_3563 : Contact.JointCertificate 132102 5 9 63500000000000000 14 5 17815000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_13_13885 : Contact.JointCertificate 132102 6 8 46000000000000000 13 6 83310000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_5_13_3201 : Contact.JointCertificate 132102 6 9 63500000000000000 13 5 16005000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_7_151000_8_12_5323 : Contact.JointCertificate 132102 7 6 151000000000000000 12 8 42584000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_12_15627 : Contact.JointCertificate 132102 7 8 46000000000000000 12 6 93762000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_5_12_2860 : Contact.JointCertificate 132102 7 9 63500000000000000 12 5 14300000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_8_171800_8_11_4460 : Contact.JointCertificate 132102 8 6 171800000000000000 11 8 35680000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_11_8355 : Contact.JointCertificate 132102 8 8 46000000000000000 11 6 50130000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_5_11_2255 : Contact.JointCertificate 132102 8 9 55000000000000000 11 5 11275000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_9_151000_8_10_4728 : Contact.JointCertificate 132102 9 6 151000000000000000 10 8 37824000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_10_8817 : Contact.JointCertificate 132102 9 8 46000000000000000 10 6 52902000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_5_10_1976 : Contact.JointCertificate 132102 9 9 55000000000000000 10 5 9880000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_10_151000_8_9_4537 : Contact.JointCertificate 132102 10 6 151000000000000000 9 8 36296000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_7_9_4999 : Contact.JointCertificate 132102 10 7 151000000000000000 9 7 34993000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_46000_7_9_7084 : Contact.JointCertificate 132102 10 7 46000000000000000 9 7 49588000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_6_9_9570 : Contact.JointCertificate 132102 10 8 46000000000000000 9 6 57420000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_5_9_1712 : Contact.JointCertificate 132102 10 9 55000000000000000 9 5 8560000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_11_151000_8_8_4465 : Contact.JointCertificate 132102 11 6 151000000000000000 8 8 35720000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_7_8_5086 : Contact.JointCertificate 132102 11 7 151000000000000000 8 7 35602000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_46000_7_8_6484 : Contact.JointCertificate 132102 11 7 46000000000000000 8 7 45388000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_6_8_13295 : Contact.JointCertificate 132102 11 8 46000000000000000 8 6 79770000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_12_171800_8_7_3470 : Contact.JointCertificate 132102 12 6 171800000000000000 7 8 27760000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_7_7_4460 : Contact.JointCertificate 132102 12 7 171800000000000000 7 7 31220000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_126000_7_7_5444 : Contact.JointCertificate 132102 12 7 126000000000000000 7 7 38108000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_46000_7_7_8650 : Contact.JointCertificate 132102 12 7 46000000000000000 7 7 60550000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_6_7_10683 : Contact.JointCertificate 132102 12 8 46000000000000000 7 6 64098000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_171800_8_6_4165 : Contact.JointCertificate 132102 13 6 171800000000000000 6 8 33320000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_183000_7_6_3260 : Contact.JointCertificate 132102 13 7 183000000000000000 6 7 22820000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_7_6_5048 : Contact.JointCertificate 132102 13 7 146000000000000000 6 7 35336000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_78000_7_6_7354 : Contact.JointCertificate 132102 13 7 78000000000000000 6 7 51478000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_46000_7_6_10388 : Contact.JointCertificate 132102 13 7 46000000000000000 6 7 72716000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_13_46000_6_6_12653 : Contact.JointCertificate 132102 13 8 46000000000000000 6 6 75918000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_14_151000_8_5_3631 : Contact.JointCertificate 132102 14 6 151000000000000000 5 8 29048000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_160000_7_5_4418 : Contact.JointCertificate 132102 14 7 160000000000000000 5 7 30926000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_99000_7_5_5974 : Contact.JointCertificate 132102 14 7 99000000000000000 5 7 41818000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_46000_7_5_13618 : Contact.JointCertificate 132102 14 7 46000000000000000 5 7 95326000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_14_46000_6_5_10005 : Contact.JointCertificate 132102 14 8 46000000000000000 5 6 60030000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_15_151000_8_4_3873 : Contact.JointCertificate 132102 15 6 151000000000000000 4 8 30984000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_193000_7_4_3032 : Contact.JointCertificate 132102 15 7 193000000000000000 4 7 21224000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_160000_7_4_4735 : Contact.JointCertificate 132102 15 7 160000000000000000 4 7 33145000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_99000_7_4_6163 : Contact.JointCertificate 132102 15 7 99000000000000000 4 7 43141000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_46000_7_4_13328 : Contact.JointCertificate 132102 15 7 46000000000000000 4 7 93296000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_15_46000_6_4_6427 : Contact.JointCertificate 132102 15 8 46000000000000000 4 6 38562000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed5_16_10425_9_3_3899 : Contact.JointCertificate 132102 16 5 10425000000000000 3 9 35091000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed5_16_46000_9_3_11552 : Contact.JointCertificate 132102 16 5 46000000000000000 3 9 103968000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed6_16_151000_8_3_4774 : Contact.JointCertificate 132102 16 6 151000000000000000 3 8 38192000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_171800_7_3_4504 : Contact.JointCertificate 132102 16 7 171800000000000000 3 7 31528000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_126000_7_3_5577 : Contact.JointCertificate 132102 16 7 126000000000000000 3 7 39039000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_46000_7_3_10622 : Contact.JointCertificate 132102 16 7 46000000000000000 3 7 74354000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_16_46000_6_3_8346 : Contact.JointCertificate 132102 16 8 46000000000000000 3 6 50076000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)
theorem owed8_17_74500_6_2_7163 : Contact.JointCertificate 132102 17 8 74500000000000000 2 6 42978000000000000 :=
  walked phaseG134_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG2

section UnitScripG3
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG170 : List Step := [
  ⟨7435,3028,6573,61,3016422,138420483597535⟩,
  ⟨7409,3036,6553,60,3126204,138958719752129⟩,
  ⟨7409,3038,6573,60,3181095,140186859416559⟩,
  ⟨7425,3007,6585,59,3235986,139006834347335⟩,
  ⟨7409,3018,6589,59,3290877,140191497804496⟩,
  ⟨7413,3018,6611,59,3345768,141348196377516⟩,
  ⟨7369,3048,6589,59,3373213,142893604865829⟩,⟨7417,3035,6633,59,3400659,144073879993987⟩,
  ⟨7409,3038,6635,59,3414382,144454900354136⟩,⟨7409,3038,6637,59,3428105,144562202999270⟩,
  ⟨7409,3038,6625,58,3455550,144960516457955⟩,
  ⟨7387,3046,6619,58,3482995,145376119509251⟩,⟨7409,3038,6641,58,3510441,145824195414287⟩,
  ⟨7399,3041,6648,58,3537886,146481837016461⟩,⟨7409,3038,6659,58,3565332,146798839976645⟩,
  ⟨7387,3046,6656,58,3592777,147384157658186⟩,⟨7411,3037,6679,58,3620223,147791094514639⟩,
  ⟨7409,3038,6666,57,3647669,148300626890017⟩,
  ⟨7409,3038,6675,57,3675114,148793183173582⟩,
  ⟨7409,3038,6687,57,3702559,149451153598646⟩,⟨7409,3038,6690,57,3730005,149615865293946⟩,
  ⟨7409,3038,6706,57,3757450,150495804883932⟩,⟨7409,3038,6708,57,3784896,150605972035420⟩,
  ⟨7409,3038,6724,57,3812341,151488703857898⟩,⟨7409,3038,6725,57,3839787,151543956817504⟩,
  ⟨7409,3038,6717,56,3867232,152312406383669⟩,⟨7409,3038,6720,56,3894678,152479200189992⟩,
  ⟨7409,3038,6736,56,3949569,153370234032848⟩,
  ⟨7409,3038,6754,56,4004460,154378773892711⟩,
  ⟨7135,3139,6603,57,4059351,154435155611120⟩,⟨7135,3139,6604,57,4114242,154492554446596⟩,
  ⟨7135,3139,6614,56,4224024,156395592984980⟩,
  ⟨7135,3139,6622,55,4333806,158270988555619⟩,
  ⟨7135,3139,6657,55,4443588,160335243036917⟩,
  ⟨7135,3139,6691,55,4553370,162351930291089⟩,
  ⟨7135,3139,6698,54,4663152,164294870562035⟩,
  ⟨6881,3234,6566,54,4882716,166022555786734⟩,
  ⟨6881,3234,6603,53,5102280,170047148380248⟩,
  ⟨7135,3139,6826,52,5321844,175539923442686⟩,
  ⟨7135,3139,6858,51,5541408,179440810562983⟩,
  ⟨6352,3430,6352,50,5980536,179633340126238⟩,
  ⟨6721,3293,6673,48,6419664,191699448773281⟩]
theorem phaseG170_ok : walk 132102 22 14 2906244 phaseG170 = true := by decide +kernel
theorem owed8_3_46000_6_19_9708 : Contact.JointCertificate 132102 3 8 46000000000000000 19 6 58248000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_18_9847 : Contact.JointCertificate 132102 4 8 46000000000000000 18 6 59082000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_18_4776 : Contact.JointCertificate 132102 4 9 63500000000000000 18 5 23880000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_17_10050 : Contact.JointCertificate 132102 5 8 46000000000000000 17 6 60300000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_17_4370 : Contact.JointCertificate 132102 5 9 63500000000000000 17 5 21850000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_16_10338 : Contact.JointCertificate 132102 6 8 46000000000000000 16 6 62028000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_5_16_3987 : Contact.JointCertificate 132102 6 9 63500000000000000 16 5 19935000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_15_10749 : Contact.JointCertificate 132102 7 8 46000000000000000 15 6 64494000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_5_15_3624 : Contact.JointCertificate 132102 7 9 63500000000000000 15 5 18120000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_14_11339 : Contact.JointCertificate 132102 8 8 46000000000000000 14 6 68034000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_5_14_2841 : Contact.JointCertificate 132102 8 9 55000000000000000 14 5 14205000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_13_12225 : Contact.JointCertificate 132102 9 8 46000000000000000 13 6 73350000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_5_13_2559 : Contact.JointCertificate 132102 9 9 55000000000000000 13 5 12795000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_6_12_13618 : Contact.JointCertificate 132102 10 8 46000000000000000 12 6 81708000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_5_12_2290 : Contact.JointCertificate 132102 10 9 55000000000000000 12 5 11450000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_7_11_3909 : Contact.JointCertificate 132102 11 7 151000000000000000 11 7 27363000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_46000_7_11_6583 : Contact.JointCertificate 132102 11 7 46000000000000000 11 7 46081000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_6_11_6986 : Contact.JointCertificate 132102 11 8 46000000000000000 11 6 41916000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_55000_5_11_2035 : Contact.JointCertificate 132102 11 9 55000000000000000 11 5 10175000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_7_10_4697 : Contact.JointCertificate 132102 12 7 171800000000000000 10 7 32879000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_126000_7_10_5136 : Contact.JointCertificate 132102 12 7 126000000000000000 10 7 35952000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_46000_7_10_6611 : Contact.JointCertificate 132102 12 7 46000000000000000 10 7 46277000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_6_10_9027 : Contact.JointCertificate 132102 12 8 46000000000000000 10 6 54162000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed9_12_63500_5_10_2032 : Contact.JointCertificate 132102 12 9 63500000000000000 10 5 10160000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_171800_8_9_4906 : Contact.JointCertificate 132102 13 6 171800000000000000 9 8 39248000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_183000_7_9_4198 : Contact.JointCertificate 132102 13 7 183000000000000000 9 7 29386000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_7_9_4479 : Contact.JointCertificate 132102 13 7 146000000000000000 9 7 31353000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_78000_7_9_6325 : Contact.JointCertificate 132102 13 7 78000000000000000 9 7 44275000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_46000_7_9_15754 : Contact.JointCertificate 132102 13 7 46000000000000000 9 7 110278000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_160000_7_8_4098 : Contact.JointCertificate 132102 14 7 160000000000000000 8 7 28686000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_99000_7_8_5160 : Contact.JointCertificate 132102 14 7 99000000000000000 8 7 36120000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_46000_7_8_7218 : Contact.JointCertificate 132102 14 7 46000000000000000 8 7 50526000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_193000_7_7_3784 : Contact.JointCertificate 132102 15 7 193000000000000000 7 7 26488000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_160000_7_7_4019 : Contact.JointCertificate 132102 15 7 160000000000000000 7 7 28133000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_99000_7_7_5229 : Contact.JointCertificate 132102 15 7 99000000000000000 7 7 36603000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_46000_7_7_8426 : Contact.JointCertificate 132102 15 7 46000000000000000 7 7 58982000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed6_16_151000_8_6_4404 : Contact.JointCertificate 132102 16 6 151000000000000000 6 8 35232000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_171800_7_6_3838 : Contact.JointCertificate 132102 16 7 171800000000000000 6 7 26866000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_126000_7_6_4446 : Contact.JointCertificate 132102 16 7 126000000000000000 6 7 31122000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_46000_7_6_10402 : Contact.JointCertificate 132102 16 7 46000000000000000 6 7 72814000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_126000_7_5_4438 : Contact.JointCertificate 132102 17 7 126000000000000000 5 7 31066000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_46000_7_5_6193 : Contact.JointCertificate 132102 17 7 46000000000000000 5 7 43351000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_171800_7_5_6330 : Contact.JointCertificate 132102 17 7 171800000000000000 5 7 44310000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_17_74500_6_5_4821 : Contact.JointCertificate 132102 17 8 74500000000000000 5 6 28926000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_18_74500_7_4_4485 : Contact.JointCertificate 132102 18 7 74500000000000000 4 7 31395000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed7_18_46000_7_4_7359 : Contact.JointCertificate 132102 18 7 46000000000000000 4 7 51513000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_18_74500_6_4_6525 : Contact.JointCertificate 132102 18 8 74500000000000000 4 6 39150000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed5_19_46000_9_3_11070 : Contact.JointCertificate 132102 19 5 46000000000000000 3 9 99630000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)
theorem owed8_19_74500_6_3_7746 : Contact.JointCertificate 132102 19 8 74500000000000000 3 6 46476000000000000 :=
  walked phaseG170_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG3

section UnitScripG5
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG147 : List Step := [
  ⟨7410,3038,6500,62,2856188,134649672303260⟩,
  ⟨7410,3038,6515,61,2963083,136249304179914⟩,
  ⟨7410,3030,6539,61,3016530,136804493800435⟩,⟨7412,3037,6555,61,3069977,138240914491288⟩,
  ⟨7410,3038,6552,60,3123425,139067982552980⟩,
  ⟨7410,3038,6570,60,3176872,140013304088321⟩,
  ⟨7410,3038,6588,60,3230319,140961804205979⟩,
  ⟨7410,3038,6585,59,3283766,141771136744389⟩,
  ⟨7410,3038,6603,59,3337213,142728429444965⟩,
  ⟨7410,3038,6621,59,3390660,143688880521591⟩,
  ⟨7410,3038,6639,59,3444107,144652479402674⟩,
  ⟨7410,3038,6636,58,3497554,145539438509032⟩,
  ⟨7410,3038,6653,58,3551002,146458085064102⟩,
  ⟨7410,3038,6671,58,3604449,147433809549630⟩,
  ⟨7410,3038,6689,58,3657896,148412649505542⟩,
  ⟨7410,3038,6683,57,3711343,149216627700671⟩,
  ⟨7410,3038,6701,57,3764790,150204497183619⟩,
  ⟨7410,3038,6718,57,3818237,151140326672585⟩,
  ⟨7410,3038,6736,57,3871684,152134201900981⟩,
  ⟨7410,3038,6729,56,3925131,152965617749714⟩,
  ⟨7136,3140,6577,57,4032026,153012546156397⟩,
  ⟨7136,3140,6587,56,4138920,154903915256726⟩,
  ⟨7136,3140,6621,56,4245814,156877805384223⟩,
  ⟨7136,3140,6629,55,4352708,158761117508101⟩,
  ⟨7136,3140,6662,55,4459603,160707853298031⟩,
  ⟨7136,3140,6696,55,4566497,162724420578307⟩,
  ⟨6881,3234,6534,54,4780285,163999450718481⟩,
  ⟨7136,3140,6757,53,4887179,169583208183595⟩,⟨7136,3140,6760,53,4994074,169767585748039⟩,
  ⟨7136,3140,6792,52,5207862,173501121542159⟩,
  ⟨6353,3431,6288,51,5635439,173141575758152⟩,
  ⟨6722,3294,6649,50,6063016,185435836738310⟩]
theorem phaseG147_ok : walk 132102 20 14 2642040 phaseG147 = true := by decide +kernel
theorem owed8_3_46000_6_17_10498 : Contact.JointCertificate 132102 3 8 46000000000000000 17 6 62988000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_16_10810 : Contact.JointCertificate 132102 4 8 46000000000000000 16 6 64860000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_16_4387 : Contact.JointCertificate 132102 4 9 63500000000000000 16 5 21935000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_15_11256 : Contact.JointCertificate 132102 5 8 46000000000000000 15 6 67536000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_15_3971 : Contact.JointCertificate 132102 5 9 63500000000000000 15 5 19855000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_14_11889 : Contact.JointCertificate 132102 6 8 46000000000000000 14 6 71334000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_5_14_3463 : Contact.JointCertificate 132102 6 9 63500000000000000 14 5 17315000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_13_12873 : Contact.JointCertificate 132102 7 8 46000000000000000 13 6 77238000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_5_13_3114 : Contact.JointCertificate 132102 7 9 63500000000000000 13 5 15570000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_12_14384 : Contact.JointCertificate 132102 8 8 46000000000000000 12 6 86304000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_5_12_2411 : Contact.JointCertificate 132102 8 9 55000000000000000 12 5 12055000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_11_16874 : Contact.JointCertificate 132102 9 8 46000000000000000 11 6 101244000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_5_11_2140 : Contact.JointCertificate 132102 9 9 55000000000000000 11 5 10700000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed6_10_151000_8_10_4417 : Contact.JointCertificate 132102 10 6 151000000000000000 10 8 35336000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_7_10_4933 : Contact.JointCertificate 132102 10 7 151000000000000000 10 7 34531000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_46000_7_10_6263 : Contact.JointCertificate 132102 10 7 46000000000000000 10 7 43841000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_6_10_6308 : Contact.JointCertificate 132102 10 8 46000000000000000 10 6 37848000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_5_10_1882 : Contact.JointCertificate 132102 10 9 55000000000000000 10 5 9410000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_7_9_4496 : Contact.JointCertificate 132102 11 7 151000000000000000 9 7 31472000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_46000_7_9_6244 : Contact.JointCertificate 132102 11 7 46000000000000000 9 7 43708000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_6_9_7157 : Contact.JointCertificate 132102 11 8 46000000000000000 9 6 42942000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_55000_5_9_1637 : Contact.JointCertificate 132102 11 9 55000000000000000 9 5 8185000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_7_8_4091 : Contact.JointCertificate 132102 12 7 171800000000000000 8 7 28637000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_126000_7_8_7426 : Contact.JointCertificate 132102 12 7 126000000000000000 8 7 51982000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_46000_7_8_11028 : Contact.JointCertificate 132102 12 7 46000000000000000 8 7 77196000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_6_8_10475 : Contact.JointCertificate 132102 12 8 46000000000000000 8 6 62850000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_171800_8_7_4910 : Contact.JointCertificate 132102 13 6 171800000000000000 7 8 39280000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_183000_7_7_3933 : Contact.JointCertificate 132102 13 7 183000000000000000 7 7 27531000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_7_7_4211 : Contact.JointCertificate 132102 13 7 146000000000000000 7 7 29477000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_78000_7_7_6169 : Contact.JointCertificate 132102 13 7 78000000000000000 7 7 43183000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_46000_7_7_13993 : Contact.JointCertificate 132102 13 7 46000000000000000 7 7 97951000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_160000_7_6_4003 : Contact.JointCertificate 132102 14 7 160000000000000000 6 7 28021000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_99000_7_6_5166 : Contact.JointCertificate 132102 14 7 99000000000000000 6 7 36162000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_46000_7_6_8652 : Contact.JointCertificate 132102 14 7 46000000000000000 6 7 60564000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_193000_7_5_3679 : Contact.JointCertificate 132102 15 7 193000000000000000 5 7 25753000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_160000_7_5_3928 : Contact.JointCertificate 132102 15 7 160000000000000000 5 7 27496000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_99000_7_5_5255 : Contact.JointCertificate 132102 15 7 99000000000000000 5 7 36785000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_46000_7_5_10822 : Contact.JointCertificate 132102 15 7 46000000000000000 5 7 75754000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed6_16_151000_8_4_4388 : Contact.JointCertificate 132102 16 6 151000000000000000 4 8 35104000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_171800_7_4_3743 : Contact.JointCertificate 132102 16 7 171800000000000000 4 7 26201000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_46000_7_4_5593 : Contact.JointCertificate 132102 16 7 46000000000000000 4 7 39151000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_126000_7_4_7489 : Contact.JointCertificate 132102 16 7 126000000000000000 4 7 52423000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed5_17_46000_9_3_12117 : Contact.JointCertificate 132102 17 5 46000000000000000 3 9 109053000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_126000_7_3_4404 : Contact.JointCertificate 132102 17 7 126000000000000000 3 7 30828000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_171800_7_3_6236 : Contact.JointCertificate 132102 17 7 171800000000000000 3 7 43652000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_46000_7_3_6500 : Contact.JointCertificate 132102 17 7 46000000000000000 3 7 45500000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_17_74500_6_3_6550 : Contact.JointCertificate 132102 17 8 74500000000000000 3 6 39300000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)
theorem owed8_18_74500_6_2_3525 : Contact.JointCertificate 132102 18 8 74500000000000000 2 6 21150000000000000 :=
  walked phaseG147_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG5

section UnitScripG6
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG159 : List Step := [
  ⟨7409,3038,6529,61,2991196,136982392523123⟩,
  ⟨7463,3018,6588,60,3099534,139210418063680⟩,
  ⟨7409,3038,6562,60,3153703,139600123583908⟩,
  ⟨7409,3038,6581,60,3207872,140600447910167⟩,
  ⟨7409,3037,6576,59,3234957,141210011852255⟩,⟨7409,3038,6579,59,3262042,141459419235722⟩,
  ⟨7409,3038,6596,59,3316211,142362886662135⟩,
  ⟨7409,3038,6614,59,3370380,143322596676324⟩,
  ⟨7399,3041,6623,59,3397464,144075576422223⟩,⟨7409,3038,6633,59,3424549,144339069729668⟩,
  ⟨7409,3037,6627,58,3451633,144967699888505⟩,⟨7409,3038,6630,58,3478718,145222807132081⟩,
  ⟨7409,3038,6646,58,3505802,146086832050907⟩,⟨7409,3038,6647,58,3532887,146140916467198⟩,
  ⟨7408,3038,6664,58,3587056,147061449075103⟩,
  ⟨7409,3038,6681,58,3614140,147985568393442⟩,⟨7409,3038,6683,58,3641225,148094426336614⟩,
  ⟨7409,3038,6677,57,3668310,148895163520133⟩,⟨7409,3038,6678,57,3695395,148949932635607⟩,
  ⟨7409,3038,6695,57,3749564,149882485915187⟩,
  ⟨7409,3038,6713,57,3803733,150872931462341⟩,
  ⟨7409,3038,6731,57,3857902,151866488608403⟩,
  ⟨7409,3038,6724,56,3912071,152693834841791⟩,
  ⟨7409,3038,6742,56,3966240,153698902625688⟩,
  ⟨7135,3139,6591,57,4074578,153730868397994⟩,
  ⟨7135,3139,6600,56,4182916,155569374029744⟩,
  ⟨7135,3139,6635,56,4291254,157606414655866⟩,
  ⟨7135,3139,6643,55,4399592,159495081284794⟩,
  ⟨7135,3139,6677,55,4507930,161505684516009⟩,
  ⟨6881,3234,6546,55,4724607,163156924632310⟩,
  ⟨6881,3234,6584,54,4941283,167117789459214⟩,
  ⟨7134,3139,6776,52,5157959,172401985657698⟩,
  ⟨7135,3139,6841,52,5374635,176465934145662⟩,
  ⟨6353,3431,6338,51,5807988,176577715304251⟩,
  ⟨6721,3293,6662,49,6241340,188511022549606⟩]
theorem phaseG159_ok : walk 132102 21 14 2774142 phaseG159 = true := by decide +kernel
theorem owed8_3_46000_6_18_14488 : Contact.JointCertificate 132102 3 8 46000000000000000 18 6 86928000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_17_15469 : Contact.JointCertificate 132102 4 8 46000000000000000 17 6 92814000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_17_4500 : Contact.JointCertificate 132102 4 9 63500000000000000 17 5 22500000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_16_7836 : Contact.JointCertificate 132102 5 8 46000000000000000 16 6 47016000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_16_4101 : Contact.JointCertificate 132102 5 9 63500000000000000 16 5 20505000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_15_7895 : Contact.JointCertificate 132102 6 8 46000000000000000 15 6 47370000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_5_15_3725 : Contact.JointCertificate 132102 6 9 63500000000000000 15 5 18625000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_14_8000 : Contact.JointCertificate 132102 7 8 46000000000000000 14 6 48000000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_5_14_3369 : Contact.JointCertificate 132102 7 9 63500000000000000 14 5 16845000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_13_8170 : Contact.JointCertificate 132102 8 8 46000000000000000 13 6 49020000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_5_13_2626 : Contact.JointCertificate 132102 8 9 55000000000000000 13 5 13130000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_12_8434 : Contact.JointCertificate 132102 9 8 46000000000000000 12 6 50604000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_5_12_2349 : Contact.JointCertificate 132102 9 9 55000000000000000 12 5 11745000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_7_11_4708 : Contact.JointCertificate 132102 10 7 151000000000000000 11 7 32956000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_6_11_8831 : Contact.JointCertificate 132102 10 8 46000000000000000 11 6 52986000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_5_11_2086 : Contact.JointCertificate 132102 10 9 55000000000000000 11 5 10430000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_7_10_4312 : Contact.JointCertificate 132102 11 7 151000000000000000 10 7 30184000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_46000_7_10_5131 : Contact.JointCertificate 132102 11 7 46000000000000000 10 7 35917000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_6_10_10912 : Contact.JointCertificate 132102 11 8 46000000000000000 10 6 65472000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_55000_5_10_1836 : Contact.JointCertificate 132102 11 9 55000000000000000 10 5 9180000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_7_9_3802 : Contact.JointCertificate 132102 12 7 171800000000000000 9 7 26614000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_126000_7_9_5889 : Contact.JointCertificate 132102 12 7 126000000000000000 9 7 41223000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_46000_7_9_9314 : Contact.JointCertificate 132102 12 7 46000000000000000 9 7 65198000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_6_9_6363 : Contact.JointCertificate 132102 12 8 46000000000000000 9 6 38178000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_171800_8_8_4317 : Contact.JointCertificate 132102 13 6 171800000000000000 8 8 34536000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_183000_7_8_3506 : Contact.JointCertificate 132102 13 7 183000000000000000 8 7 24542000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_7_8_5263 : Contact.JointCertificate 132102 13 7 146000000000000000 8 7 36841000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_78000_7_8_7916 : Contact.JointCertificate 132102 13 7 78000000000000000 8 7 55412000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_46000_7_8_10591 : Contact.JointCertificate 132102 13 7 46000000000000000 8 7 74137000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_160000_7_7_3542 : Contact.JointCertificate 132102 14 7 160000000000000000 7 7 24794000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_99000_7_7_4334 : Contact.JointCertificate 132102 14 7 99000000000000000 7 7 30338000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_46000_7_7_13547 : Contact.JointCertificate 132102 14 7 46000000000000000 7 7 94829000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed6_15_151000_8_6_4028 : Contact.JointCertificate 132102 15 6 151000000000000000 6 8 32224000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_193000_7_6_3278 : Contact.JointCertificate 132102 15 7 193000000000000000 6 7 22946000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_99000_7_6_4353 : Contact.JointCertificate 132102 15 7 99000000000000000 6 7 30471000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_160000_7_6_4950 : Contact.JointCertificate 132102 15 7 160000000000000000 6 7 34650000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_46000_7_6_6290 : Contact.JointCertificate 132102 15 7 46000000000000000 6 7 44030000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed6_16_151000_8_5_5180 : Contact.JointCertificate 132102 16 6 151000000000000000 5 8 41440000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_171800_7_5_4528 : Contact.JointCertificate 132102 16 7 171800000000000000 5 7 31696000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_126000_7_5_5767 : Contact.JointCertificate 132102 16 7 126000000000000000 5 7 40369000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_46000_7_5_7306 : Contact.JointCertificate 132102 16 7 46000000000000000 5 7 51142000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_171800_7_4_4664 : Contact.JointCertificate 132102 17 7 171800000000000000 4 7 32648000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_126000_7_4_5849 : Contact.JointCertificate 132102 17 7 126000000000000000 4 7 40943000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_46000_7_4_8971 : Contact.JointCertificate 132102 17 7 46000000000000000 4 7 62797000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_17_74500_6_4_3699 : Contact.JointCertificate 132102 17 8 74500000000000000 4 6 22194000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed5_18_46000_9_3_12657 : Contact.JointCertificate 132102 18 5 46000000000000000 3 9 113913000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed7_18_74500_7_3_6872 : Contact.JointCertificate 132102 18 7 74500000000000000 3 7 48104000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_18_74500_6_3_4637 : Contact.JointCertificate 132102 18 8 74500000000000000 3 6 27822000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)
theorem owed8_19_74500_6_2_6560 : Contact.JointCertificate 132102 19 8 74500000000000000 2 6 39360000000000000 :=
  walked phaseG159_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG6

section UnitScripG10
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG99 : List Step := [
  ⟨2382,905,2027,18,2540685,1241981231090⟩,
  ⟨2295,941,1979,18,2754068,1256419110656⟩,
  ⟨2381,904,2044,17,2967451,1287985679379⟩,
  ⟨2382,905,2059,17,3074143,1314105645147⟩,
  ⟨2295,941,2003,17,3180834,1321621628429⟩,
  ⟨2295,941,2014,17,3287526,1339600419287⟩,
  ⟨2295,941,2025,17,3394217,1357697085448⟩,
  ⟨2295,941,2035,17,3500909,1374250041277⟩,
  ⟨2295,941,2046,17,3607600,1392568916055⟩,
  ⟨2214,974,1996,17,3714291,1398946824895⟩,
  ⟨2214,974,2006,17,3820982,1416258594677⟩,
  ⟨2295,941,2052,16,3927674,1438498044330⟩,
  ⟨2295,941,2062,16,4034365,1455742081291⟩,
  ⟨2214,974,2015,16,4141056,1471727965442⟩,⟨2214,974,2017,16,4247748,1475311956280⟩,
  ⟨2214,974,2036,16,4461131,1509628970264⟩,
  ⟨2214,974,2057,16,4674513,1548046670777⟩,
  ⟨2214,974,2045,15,4887896,1575670347824⟩,
  ⟨2295,941,2124,15,4994587,1612696651973⟩,⟨2295,941,2126,15,5101279,1616391263844⟩,
  ⟨2137,1004,2035,15,5528044,1653977588047⟩]
theorem phaseG99_ok : walk 132102 16 15 2113632 phaseG99 = true := by decide +kernel
theorem owed8_3_46000_7_13_13159 : Contact.JointCertificate 132102 3 8 46000000000000000 13 7 92113000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_7_12_13382 : Contact.JointCertificate 132102 4 8 46000000000000000 12 7 93674000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_34000_6_12_2592 : Contact.JointCertificate 132102 4 9 34000000000000000 12 6 15552000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_15425_6_12_2807 : Contact.JointCertificate 132102 4 9 15425000000000000 12 6 16842000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_12_4348 : Contact.JointCertificate 132102 4 9 63500000000000000 12 6 26088000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_83500_5_12_2672 : Contact.JointCertificate 132102 4 10 83500000000000000 12 5 13360000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_7_11_13734 : Contact.JointCertificate 132102 5 8 46000000000000000 11 7 96138000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_27500_6_11_2592 : Contact.JointCertificate 132102 5 9 27500000000000000 11 6 15552000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_15625_6_11_2891 : Contact.JointCertificate 132102 5 9 15625000000000000 11 6 17346000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_6_11_3867 : Contact.JointCertificate 132102 5 9 63500000000000000 11 6 23202000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_83500_5_11_2380 : Contact.JointCertificate 132102 5 10 83500000000000000 11 5 11900000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_7_10_9434 : Contact.JointCertificate 132102 6 8 46000000000000000 10 7 66038000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_34000_6_10_2592 : Contact.JointCertificate 132102 6 9 34000000000000000 10 6 15552000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_15825_6_10_2807 : Contact.JointCertificate 132102 6 9 15825000000000000 10 6 16842000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_6_10_3412 : Contact.JointCertificate 132102 6 9 63500000000000000 10 6 20472000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed10_6_83500_5_10_2102 : Contact.JointCertificate 132102 6 10 83500000000000000 10 5 10510000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_7_9_9404 : Contact.JointCertificate 132102 7 8 46000000000000000 9 7 65828000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_34000_6_9_2592 : Contact.JointCertificate 132102 7 9 34000000000000000 9 6 15552000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_16025_6_9_2807 : Contact.JointCertificate 132102 7 9 16025000000000000 9 6 16842000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_6_9_2980 : Contact.JointCertificate 132102 7 9 63500000000000000 9 6 17880000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed10_7_83500_5_9_1807 : Contact.JointCertificate 132102 7 10 83500000000000000 9 5 9035000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_7_8_9836 : Contact.JointCertificate 132102 8 8 46000000000000000 8 7 68852000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_6_8_2211 : Contact.JointCertificate 132102 8 9 55000000000000000 8 6 13266000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_16225_6_8_2534 : Contact.JointCertificate 132102 8 9 16225000000000000 8 6 15204000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed10_8_83500_5_8_1583 : Contact.JointCertificate 132102 8 10 83500000000000000 8 5 7915000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_7_7_10924 : Contact.JointCertificate 132102 9 8 46000000000000000 7 7 76468000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_6_7_1883 : Contact.JointCertificate 132102 9 9 55000000000000000 7 6 11298000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_16425_6_7_2534 : Contact.JointCertificate 132102 9 9 16425000000000000 7 6 15204000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed10_9_83500_5_7_1341 : Contact.JointCertificate 132102 9 10 83500000000000000 7 5 6705000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_8_6_4094 : Contact.JointCertificate 132102 10 7 151000000000000000 6 8 32752000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_7_6_12478 : Contact.JointCertificate 132102 10 8 46000000000000000 6 7 87346000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_6_6_1733 : Contact.JointCertificate 132102 10 9 55000000000000000 6 6 10398000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_8_5_4390 : Contact.JointCertificate 132102 11 7 151000000000000000 5 8 35120000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_7_5_10383 : Contact.JointCertificate 132102 11 8 46000000000000000 5 7 72681000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_55000_6_5_1638 : Contact.JointCertificate 132102 11 9 55000000000000000 5 6 9828000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_8_4_3758 : Contact.JointCertificate 132102 12 7 171800000000000000 4 8 30064000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_7_4_10395 : Contact.JointCertificate 132102 12 8 46000000000000000 4 7 72765000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_12_63500_6_4_1763 : Contact.JointCertificate 132102 12 9 63500000000000000 4 6 10578000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_193000_9_3_2623 : Contact.JointCertificate 132102 13 6 193000000000000000 3 9 23607000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_12350_9_3_3120 : Contact.JointCertificate 132102 13 6 12350000000000000 3 9 28080000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_171800_9_3_4365 : Contact.JointCertificate 132102 13 6 171800000000000000 3 9 39285000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_126000_9_3_6053 : Contact.JointCertificate 132102 13 6 126000000000000000 3 9 54477000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_46000_9_3_7633 : Contact.JointCertificate 132102 13 6 46000000000000000 3 9 68697000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_183000_8_3_3585 : Contact.JointCertificate 132102 13 7 183000000000000000 3 8 28680000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_8_3_5257 : Contact.JointCertificate 132102 13 7 146000000000000000 3 8 42056000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed8_13_46000_7_3_11118 : Contact.JointCertificate 132102 13 8 46000000000000000 3 7 77826000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)
theorem owed9_13_63500_6_3_1763 : Contact.JointCertificate 132102 13 9 63500000000000000 3 6 10578000000000000 :=
  walked phaseG99_ok (by decide +kernel) (by decide +kernel)

def phaseG137 : List Step := [
  ⟨1357,516,1154,9,2976662,140406801916⟩,
  ⟨1357,516,1169,9,3093258,144938486150⟩,⟨1357,516,1170,9,3209854,145243543683⟩,
  ⟨1305,535,1136,9,3326450,144512970558⟩,
  ⟨1305,535,1142,9,3443045,146400806581⟩,
  ⟨1305,535,1148,9,3501343,148304222286⟩,⟨1299,538,1145,9,3559641,148917237232⟩,
  ⟨1087,427,949,7,3588790,65748822435⟩,
  ⟨1078,431,943,7,3617939,65898381475⟩,
  ⟨1078,431,945,7,3647088,66241890370⟩,
  ⟨1078,431,946,7,3676237,66413971728⟩,
  ⟨1078,431,947,7,3705386,66586270581⟩,
  ⟨1078,431,948,7,3734535,66758786621⟩,
  ⟨1073,432,946,7,3763684,66704827095⟩,
  ⟨1064,436,940,7,3792833,66844863235⟩,
  ⟨1064,436,941,7,3821982,67019667212⟩,
  ⟨1064,436,943,7,3851131,67369933169⟩,
  ⟨1054,439,935,7,3880280,66844466079⟩,
  ⟨1051,441,935,7,3909428,67432445302⟩,
  ⟨1275,508,1123,8,3938577,132879604145⟩,
  ⟨1275,510,1124,8,3967726,134207420813⟩,
  ⟨1275,510,1126,8,3996875,134794586365⟩,
  ⟨1275,510,1127,8,4026024,135088629030⟩,
  ⟨1275,510,1128,8,4055173,135382977735⟩,
  ⟨1275,510,1130,8,4084322,135972591511⟩,
  ⟨1275,510,1131,8,4113471,136267855718⟩,
  ⟨1275,510,1133,8,4142619,136859296612⟩,
  ⟨1275,510,1134,8,4171768,137155472420⟩,
  ⟨1275,510,1135,8,4200917,137451951197⟩,
  ⟨1275,510,1137,8,4230066,138045815913⟩,
  ⟨1275,510,1138,8,4259215,138343200952⟩,
  ⟨1275,510,1140,8,4288364,138938874099⟩,
  ⟨1275,510,1141,8,4317513,139237161291⟩,
  ⟨1275,510,1143,8,4346662,139834634624⟩,
  ⟨1270,511,1140,8,4375810,139466731616⟩,
  ⟨1270,511,1141,8,4404959,139765918560⟩,
  ⟨1259,516,1135,8,4434108,140634766828⟩,
  ⟨1259,516,1136,8,4463257,140938515790⟩,
  ⟨1305,533,1170,8,4492406,161795730460⟩,
  ⟨1304,534,1172,8,4609002,163088128219⟩,
  ⟨1257,553,1145,8,4842193,165167769636⟩,
  ⟨1305,535,1192,8,4958788,170616891550⟩,⟨1305,535,1194,8,5075384,171317076917⟩,
  ⟨1257,553,1168,8,5308575,173406448947⟩,
  ⟨1213,570,1153,8,5774958,178377768930⟩,
  ⟨1213,570,1132,7,6241340,183080130642⟩]
theorem phaseG137_ok : walk 132102 19 16 2509938 phaseG137 = true := by decide +kernel
theorem owed11_11_20075_5_8_1043 : Contact.JointCertificate 132102 11 11 20075000000000000 8 5 5215000000000000 :=
  walked phaseG137_ok (by decide +kernel) (by decide +kernel)
theorem owed11_12_20275_5_7_1043 : Contact.JointCertificate 132102 12 11 20275000000000000 7 5 5215000000000000 :=
  walked phaseG137_ok (by decide +kernel) (by decide +kernel)
theorem owed11_13_20475_5_6_1043 : Contact.JointCertificate 132102 13 11 20475000000000000 6 5 5215000000000000 :=
  walked phaseG137_ok (by decide +kernel) (by decide +kernel)

def phaseG15 : List Step := [
  ⟨8257,3385,6819,74,1674412,183614138771684⟩,
  ⟨8548,3248,7123,69,2049198,193917271711174⟩,
  ⟨8257,3385,6981,69,2236591,198240152067273⟩,
  ⟨8257,3385,7037,68,2330287,203128604485797⟩,⟨8257,3385,7039,68,2423984,203271399396364⟩,
  ⟨8548,3248,7280,65,2611377,208035288223658⟩,
  ⟨8548,3248,7331,64,2705073,212690312616523⟩,⟨8548,3248,7332,64,2798770,212761624670056⟩,
  ⟨8257,3385,7174,65,2892467,216375235695888⟩,
  ⟨8257,3385,7209,65,2986163,218987651170289⟩,
  ⟨8257,3385,7225,64,3079860,221472455408652⟩,
  ⟨8257,3385,7259,64,3173556,224048494109565⟩,
  ⟨8257,3385,7273,63,3267253,226502294198181⟩,
  ⟨8257,3385,7307,63,3360949,229114590485594⟩,
  ⟨8257,3385,7320,62,3454646,231615105549751⟩,
  ⟨8257,3385,7353,62,3548342,234185938441529⟩,
  ⟨8257,3385,7386,62,3642039,236769448349137⟩,
  ⟨8257,3385,7397,61,3735735,239262536110231⟩,
  ⟨8257,3385,7429,61,3829432,241801555222243⟩,
  ⟨8257,3385,7415,59,3923128,244183957072208⟩]
theorem phaseG15_ok : walk 132102 7 15 924714 phaseG15 = true := by decide +kernel
theorem owed8_3_46000_7_4_9822 : Contact.JointCertificate 132102 3 8 46000000000000000 4 7 68754000000000000 :=
  walked phaseG15_ok (by decide +kernel) (by decide +kernel)
theorem owed6_4_10550_9_3_5639 : Contact.JointCertificate 132102 4 6 10550000000000000 3 9 50751000000000000 :=
  walked phaseG15_ok (by decide +kernel) (by decide +kernel)
theorem owed6_4_46000_9_3_7572 : Contact.JointCertificate 132102 4 6 46000000000000000 3 9 68148000000000000 :=
  walked phaseG15_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_7_3_11015 : Contact.JointCertificate 132102 4 8 46000000000000000 3 7 77105000000000000 :=
  walked phaseG15_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_3_2072 : Contact.JointCertificate 132102 4 9 63500000000000000 3 6 12432000000000000 :=
  walked phaseG15_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_6_2_1948 : Contact.JointCertificate 132102 5 9 63500000000000000 2 6 11688000000000000 :=
  walked phaseG15_ok (by decide +kernel) (by decide +kernel)

def phaseG32 : List Step := [
  ⟨1432,544,1180,10,2050916,165825407329⟩,
  ⟨1383,567,1152,10,2266375,167701518642⟩,
  ⟨1383,567,1165,10,2481834,172436573414⟩,
  ⟨1432,544,1194,9,2697293,175292896518⟩,
  ⟨1432,544,1206,9,2912752,179671927060⟩,
  ⟨1383,567,1179,9,3128211,183529516526⟩,
  ⟨1383,567,1191,9,3343670,188169862712⟩,
  ⟨1383,567,1203,9,3559129,192874097060⟩,
  ⟨1383,567,1215,9,3774588,197638259268⟩,
  ⟨1383,567,1227,9,3990047,202455933772⟩,
  ⟨1338,589,1204,9,4205506,207602155118⟩,
  ⟨1338,589,1216,9,4420965,212691249311⟩,
  ⟨1383,567,1228,8,4636424,212725286032⟩]
theorem phaseG32_ok : walk 132102 9 17 1188918 phaseG32 = true := by decide +kernel
theorem owed11_4_18675_6_5_1121 : Contact.JointCertificate 132102 4 11 18675000000000000 5 6 6726000000000000 :=
  walked phaseG32_ok (by decide +kernel) (by decide +kernel)
theorem owed11_5_18875_6_4_1121 : Contact.JointCertificate 132102 5 11 18875000000000000 4 6 6726000000000000 :=
  walked phaseG32_ok (by decide +kernel) (by decide +kernel)
theorem owed11_6_19075_6_3_1121 : Contact.JointCertificate 132102 6 11 19075000000000000 3 6 6726000000000000 :=
  walked phaseG32_ok (by decide +kernel) (by decide +kernel)
theorem owed11_7_19275_6_2_1121 : Contact.JointCertificate 132102 7 11 19275000000000000 2 6 6726000000000000 :=
  walked phaseG32_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG10

section UnitScripG19
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG57 : List Step := [
  ⟨2405,986,2006,20,1989103,1370443223837⟩,
  ⟨2488,945,2097,19,2392767,1439320034643⟩,
  ⟨2405,985,2056,19,2594599,1477045541497⟩,
  ⟨2488,945,2122,18,2796431,1506499197121⟩,
  ⟨2405,986,2094,19,2897347,1548379374562⟩,
  ⟨2405,986,2084,18,2998263,1560262940306⟩,
  ⟨2405,986,2095,18,3099179,1580644023030⟩,
  ⟨2405,986,2106,18,3200094,1601152105814⟩,
  ⟨2405,986,2116,18,3301010,1619904995806⟩,
  ⟨2405,986,2127,18,3401926,1640671281375⟩,
  ⟨2405,986,2138,18,3502842,1661611915016⟩,
  ⟨2405,986,2148,18,3603758,1680755793591⟩,
  ⟨2405,986,2134,17,3704674,1693237360048⟩,
  ⟨2405,986,2144,17,3805590,1712759729296⟩,
  ⟨2405,986,2159,17,3906505,1742234777331⟩,⟨2405,986,2160,17,4007421,1744208954695⟩,
  ⟨2405,986,2179,17,4108337,1782036433278⟩,⟨2405,986,2181,17,4209253,1786039324161⟩,
  ⟨2328,1024,2142,17,4411085,1839557227128⟩,
  ⟨2328,1024,2162,17,4612917,1881762139513⟩,
  ⟨2405,986,2209,16,4814748,1894265339236⟩]
theorem phaseG57_ok : walk 132102 12 15 1585224 phaseG57 = true := by decide +kernel
theorem owed8_3_46000_7_9_11093 : Contact.JointCertificate 132102 3 8 46000000000000000 9 7 77651000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_7_8_11763 : Contact.JointCertificate 132102 4 8 46000000000000000 8 7 82341000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_34000_6_8_2592 : Contact.JointCertificate 132102 4 9 34000000000000000 8 6 15552000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_15425_6_8_2807 : Contact.JointCertificate 132102 4 9 15425000000000000 8 6 16842000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_8_2824 : Contact.JointCertificate 132102 4 9 63500000000000000 8 6 16944000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_83500_5_8_1742 : Contact.JointCertificate 132102 4 10 83500000000000000 8 5 8710000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_7_7_13308 : Contact.JointCertificate 132102 5 8 46000000000000000 7 7 93156000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_6_7_2399 : Contact.JointCertificate 132102 5 9 63500000000000000 7 6 14394000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_27500_6_7_2592 : Contact.JointCertificate 132102 5 9 27500000000000000 7 6 15552000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_15625_6_7_2891 : Contact.JointCertificate 132102 5 9 15625000000000000 7 6 17346000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_83500_5_7_1454 : Contact.JointCertificate 132102 5 10 83500000000000000 7 5 7270000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_7_6_8148 : Contact.JointCertificate 132102 6 8 46000000000000000 6 7 57036000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_6_6_2206 : Contact.JointCertificate 132102 6 9 63500000000000000 6 6 13236000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_7_5_8841 : Contact.JointCertificate 132102 7 8 46000000000000000 5 7 61887000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_6_5_2072 : Contact.JointCertificate 132102 7 9 63500000000000000 5 6 12432000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_7_4_9786 : Contact.JointCertificate 132102 8 8 46000000000000000 4 7 68502000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_6_4_1693 : Contact.JointCertificate 132102 8 9 55000000000000000 4 6 10158000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed6_9_151000_9_3_4139 : Contact.JointCertificate 132102 9 6 151000000000000000 3 9 37251000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed6_9_11550_9_3_4280 : Contact.JointCertificate 132102 9 6 11550000000000000 3 9 38520000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed6_9_46000_9_3_7420 : Contact.JointCertificate 132102 9 6 46000000000000000 3 9 66780000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_7_3_11142 : Contact.JointCertificate 132102 9 8 46000000000000000 3 7 77994000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_6_3_1598 : Contact.JointCertificate 132102 9 9 55000000000000000 3 6 9588000000000000 :=
  walked phaseG57_ok (by decide +kernel) (by decide +kernel)

def phaseG124 : List Step := [
  ⟨1368,519,1142,9,2608463,138333196160⟩,
  ⟨1368,520,1155,9,2838767,142769139506⟩,
  ⟨1368,520,1167,9,3069071,146450592161⟩,
  ⟨1317,540,1136,9,3184223,147126761386⟩,
  ⟨1317,540,1143,9,3299374,149374643065⟩,
  ⟨1317,540,1149,9,3414526,151314827363⟩,
  ⟨1317,540,1155,9,3529678,153267314126⟩,
  ⟨1317,540,1162,9,3644830,155560642587⟩,
  ⟨1317,540,1166,9,3702406,156878521148⟩,
  ⟨1269,557,1132,9,3731193,154656880371⟩,⟨1269,557,1134,9,3759981,155331334876⟩,
  ⟨1269,556,1135,9,3788769,155126767323⟩,⟨1269,558,1136,9,3795966,156551628688⟩,⟨1269,558,1137,9,3803163,156891175955⟩,⟨1269,558,1137,9,3817557,156891175955⟩,
  ⟨1277,556,1145,9,3875133,158551902508⟩,
  ⟨1156,508,1036,8,3903921,108706530420⟩,
  ⟨1074,440,953,7,3932709,70390828436⟩,
  ⟨1074,440,954,7,3961497,70572288913⟩,
  ⟨1074,440,956,7,3990285,70935873268⟩,
  ⟨1074,440,957,7,4019073,71117996346⟩,
  ⟨1069,441,954,7,4047861,70877857204⟩,
  ⟨1283,513,1135,8,4076649,139074220218⟩,
  ⟨1285,514,1138,8,4105437,140522087538⟩,
  ⟨1286,514,1140,8,4134225,141129492295⟩,
  ⟨1286,514,1141,8,4163013,141432593659⟩,
  ⟨1286,514,1143,8,4191801,142039716388⟩,
  ⟨1286,514,1144,8,4220588,142343736818⟩,
  ⟨1286,514,1146,8,4249376,142952693453⟩,
  ⟨1286,514,1147,8,4278164,143257628706⟩,
  ⟨1286,514,1148,8,4306952,143563575885⟩,
  ⟨1286,514,1150,8,4335740,144176929703⟩,
  ⟨1286,514,1151,8,4364528,144484064040⟩,
  ⟨1286,514,1152,8,4393316,144791502664⟩,
  ⟨1286,514,1154,8,4422104,145407290847⟩,
  ⟨1286,514,1155,8,4450892,145715639414⟩,
  ⟨1286,514,1157,8,4479680,146333242976⟩,
  ⟨1281,515,1153,8,4508468,145649829687⟩,
  ⟨1281,515,1155,8,4537256,146268064458⟩,
  ⟨1270,521,1149,8,4566044,147759175076⟩,
  ⟨1270,521,1150,8,4594832,148073251770⟩,
  ⟨1316,540,1184,8,4623620,171060504495⟩,
  ⟨1317,540,1186,8,4681195,171772084640⟩,
  ⟨1269,558,1157,8,4911499,172628993729⟩,
  ⟨1316,540,1204,8,5141802,178206058855⟩,
  ⟨1225,576,1152,8,5602409,181953208841⟩,
  ⟨1225,576,1175,8,6063016,190935257601⟩]
theorem phaseG124_ok : walk 132102 18 16 2377836 phaseG124 = true := by decide +kernel
theorem owed11_6_19075_5_12_1121 : Contact.JointCertificate 132102 6 11 19075000000000000 12 5 5605000000000000 :=
  walked phaseG124_ok (by decide +kernel) (by decide +kernel)
theorem owed11_7_19275_5_11_1121 : Contact.JointCertificate 132102 7 11 19275000000000000 11 5 5605000000000000 :=
  walked phaseG124_ok (by decide +kernel) (by decide +kernel)
theorem owed11_8_19475_5_10_1121 : Contact.JointCertificate 132102 8 11 19475000000000000 10 5 5605000000000000 :=
  walked phaseG124_ok (by decide +kernel) (by decide +kernel)
theorem owed11_9_19675_5_9_1121 : Contact.JointCertificate 132102 9 11 19675000000000000 9 5 5605000000000000 :=
  walked phaseG124_ok (by decide +kernel) (by decide +kernel)
theorem owed11_10_19875_5_8_1121 : Contact.JointCertificate 132102 10 11 19875000000000000 8 5 5605000000000000 :=
  walked phaseG124_ok (by decide +kernel) (by decide +kernel)
theorem owed11_11_20075_5_7_1043 : Contact.JointCertificate 132102 11 11 20075000000000000 7 5 5215000000000000 :=
  walked phaseG124_ok (by decide +kernel) (by decide +kernel)
theorem owed11_12_20275_5_6_1043 : Contact.JointCertificate 132102 12 11 20275000000000000 6 5 5215000000000000 :=
  walked phaseG124_ok (by decide +kernel) (by decide +kernel)

def phaseG39 : List Step := [
  ⟨7140,2713,5991,58,2105425,95840672700787⟩,
  ⟨6918,2836,5877,58,2301482,98704987228917⟩,
  ⟨6918,2836,5923,57,2497538,101166089602680⟩,
  ⟨7140,2713,6103,54,2693594,102278403260044⟩,
  ⟨7140,2713,6143,53,2791622,104568475850411⟩,⟨7140,2713,6144,53,2889650,104610368496934⟩,
  ⟨6918,2836,6032,54,2987679,107820212333634⟩,
  ⟨6918,2836,6062,54,3085707,109146685404593⟩,
  ⟨6918,2836,6073,53,3183735,110419282038697⟩,
  ⟨6918,2836,6103,53,3281763,111765124814789⟩,
  ⟨6918,2836,6132,53,3379791,113073305574102⟩,
  ⟨6918,2836,6141,52,3477819,114348916244966⟩,
  ⟨6918,2836,6170,52,3575847,115680393457011⟩,
  ⟨6918,2836,6177,51,3673875,116946830875621⟩,
  ⟨6918,2836,6205,51,3771904,118250366007219⟩,
  ⟨6918,2836,6234,51,3869932,119607282440198⟩,
  ⟨6918,2836,6238,50,3967960,120826386475990⟩,
  ⟨6918,2836,6266,50,4065988,122159618227177⟩,
  ⟨6710,2952,6180,51,4262044,126478873804438⟩,
  ⟨6710,2952,6211,50,4458100,129241200971069⟩]
theorem phaseG39_ok : walk 132102 10 15 1321020 phaseG39 = true := by decide +kernel
theorem owed8_3_46000_7_7_4960 : Contact.JointCertificate 132102 3 8 46000000000000000 7 7 34720000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_7_6_5076 : Contact.JointCertificate 132102 4 8 46000000000000000 6 7 35532000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_6_2318 : Contact.JointCertificate 132102 4 9 63500000000000000 6 6 13908000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_7_5_5227 : Contact.JointCertificate 132102 5 8 46000000000000000 5 7 36589000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_6_5_2179 : Contact.JointCertificate 132102 5 9 63500000000000000 5 6 13074000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_7_4_5420 : Contact.JointCertificate 132102 6 8 46000000000000000 4 7 37940000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_6_4_2046 : Contact.JointCertificate 132102 6 9 63500000000000000 4 6 12276000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed6_7_151000_9_3_4714 : Contact.JointCertificate 132102 7 6 151000000000000000 3 9 42426000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed6_7_11150_9_3_5264 : Contact.JointCertificate 132102 7 6 11150000000000000 3 9 47376000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed6_7_46000_9_3_7359 : Contact.JointCertificate 132102 7 6 46000000000000000 3 9 66231000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_7_3_5662 : Contact.JointCertificate 132102 7 8 46000000000000000 3 7 39634000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_6_3_1929 : Contact.JointCertificate 132102 7 9 63500000000000000 3 6 11574000000000000 :=
  walked phaseG39_ok (by decide +kernel) (by decide +kernel)

def phaseG23 : List Step := [
  ⟨8115,3327,6754,72,1818083,175066183259577⟩,
  ⟨8414,3197,7056,67,2198645,185533220288499⟩,
  ⟨8115,3327,6907,67,2388926,188776137376800⟩,
  ⟨8414,3197,7155,64,2579206,194531051819320⟩,
  ⟨8414,3197,7206,63,2769487,198958930792995⟩,
  ⟨8115,3327,7043,64,2864628,201220940900027⟩,
  ⟨8115,3327,7078,64,2959768,203692055024112⟩,
  ⟨8115,3327,7094,63,3054909,206035780520561⟩,
  ⟨8115,3327,7128,63,3150049,208473276340663⟩,
  ⟨8115,3327,7142,62,3245189,210790109270626⟩,
  ⟨8115,3327,7176,62,3340329,213268407393326⟩,
  ⟨8115,3327,7209,62,3435470,215686487670512⟩,
  ⟨8115,3327,7222,61,3530610,218070564626407⟩,
  ⟨8115,3327,7255,61,3625751,220522347858053⟩,
  ⟨8115,3327,7265,60,3720891,222804617993708⟩,
  ⟨8115,3327,7298,60,3816032,225289711878985⟩,
  ⟨8115,3327,7307,59,3911172,227619795268075⟩,
  ⟨7837,3448,7174,60,4006312,231278029460777⟩,⟨7837,3448,7176,60,4101452,231435987751815⟩]
theorem phaseG23_ok : walk 132102 8 15 1056816 phaseG23 = true := by decide +kernel
theorem owed8_3_46000_7_5_8374 : Contact.JointCertificate 132102 3 8 46000000000000000 5 7 58618000000000000 :=
  walked phaseG23_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_7_4_9106 : Contact.JointCertificate 132102 4 8 46000000000000000 4 7 63742000000000000 :=
  walked phaseG23_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_4_2151 : Contact.JointCertificate 132102 4 9 63500000000000000 4 6 12906000000000000 :=
  walked phaseG23_ok (by decide +kernel) (by decide +kernel)
theorem owed6_5_10750_9_3_5551 : Contact.JointCertificate 132102 5 6 10750000000000000 3 9 49959000000000000 :=
  walked phaseG23_ok (by decide +kernel) (by decide +kernel)
theorem owed6_5_46000_9_3_7997 : Contact.JointCertificate 132102 5 6 46000000000000000 3 9 71973000000000000 :=
  walked phaseG23_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_7_3_10115 : Contact.JointCertificate 132102 5 8 46000000000000000 3 7 70805000000000000 :=
  walked phaseG23_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_6_3_2022 : Contact.JointCertificate 132102 5 9 63500000000000000 3 6 12132000000000000 :=
  walked phaseG23_ok (by decide +kernel) (by decide +kernel)

def phaseG9 : List Step := [
  ⟨1430,586,1159,11,1619903,176574682605⟩,
  ⟨1476,561,1202,10,2033495,183183657282⟩,
  ⟨1476,561,1228,10,2447086,193151035599⟩,
  ⟨1430,586,1208,10,2653882,200291306602⟩,
  ⟨1430,586,1220,10,2860678,205246827787⟩,
  ⟨1430,586,1233,10,3067474,210682784958⟩,
  ⟨1476,561,1256,9,3274269,210470419959⟩,
  ⟨1476,561,1268,9,3481065,215440127979⟩,
  ⟨1430,586,1243,9,3687861,222903126927⟩,
  ⟨1430,586,1254,9,3894657,227778446661⟩,
  ⟨1430,586,1266,9,4101452,233155616806⟩]
theorem phaseG9_ok : walk 132102 6 17 792612 phaseG9 = true := by decide +kernel
theorem owed11_4_18675_6_2_1121 : Contact.JointCertificate 132102 4 11 18675000000000000 2 6 6726000000000000 :=
  walked phaseG9_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG19

section UnitScripG9
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG111 : List Step := [
  ⟨2406,914,2059,18,2678581,1314554368266⟩,
  ⟨2319,950,2011,18,2894852,1330973805124⟩,
  ⟨2320,951,2025,18,3002987,1356685288820⟩,
  ⟨2406,914,2080,17,3111122,1372953480693⟩,
  ⟨2406,914,2091,17,3219258,1390866464015⟩,
  ⟨2320,951,2036,17,3327393,1404611844186⟩,
  ⟨2320,951,2047,17,3435528,1423385165697⟩,
  ⟨2320,951,2057,17,3543663,1440575066463⟩,
  ⟨2320,951,2068,17,3651799,1459598203330⟩,
  ⟨2320,951,2079,17,3705866,1478740016641⟩,⟨2320,951,2080,17,3759934,1480486029424⟩,
  ⟨2239,985,2029,17,3868069,1489644898868⟩,
  ⟨2239,985,2040,17,3976204,1509539897150⟩,
  ⟨2320,951,2084,16,4084340,1526327764182⟩,
  ⟨2320,951,2095,16,4192475,1546149086655⟩,
  ⟨2239,985,2049,16,4408745,1569165554298⟩,
  ⟨2239,985,2070,16,4625016,1608817475302⟩,
  ⟨2239,985,2090,16,4841286,1647149441709⟩,
  ⟨2239,985,2078,15,5057557,1677717977478⟩,
  ⟨2239,985,2097,15,5273827,1715521771873⟩,
  ⟨2164,1017,2070,15,5706368,1772237533098⟩]
theorem phaseG111_ok : walk 132102 17 15 2245734 phaseG111 = true := by decide +kernel
theorem owed8_3_46000_7_14_13524 : Contact.JointCertificate 132102 3 8 46000000000000000 14 7 94668000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_7_13_13740 : Contact.JointCertificate 132102 4 8 46000000000000000 13 7 96180000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_34000_6_13_2634 : Contact.JointCertificate 132102 4 9 34000000000000000 13 6 15804000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_15425_6_13_2807 : Contact.JointCertificate 132102 4 9 15425000000000000 13 6 16842000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_13_5066 : Contact.JointCertificate 132102 4 9 63500000000000000 13 6 30396000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_83500_5_13_3161 : Contact.JointCertificate 132102 4 10 83500000000000000 13 5 15805000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_7_12_11178 : Contact.JointCertificate 132102 5 8 46000000000000000 12 7 78246000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_27500_6_12_2592 : Contact.JointCertificate 132102 5 9 27500000000000000 12 6 15552000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_15625_6_12_2891 : Contact.JointCertificate 132102 5 9 15625000000000000 12 6 17346000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_6_12_4504 : Contact.JointCertificate 132102 5 9 63500000000000000 12 6 27024000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_83500_5_12_2819 : Contact.JointCertificate 132102 5 10 83500000000000000 12 5 14095000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_7_11_11255 : Contact.JointCertificate 132102 6 8 46000000000000000 11 7 78785000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_34000_6_11_2592 : Contact.JointCertificate 132102 6 9 34000000000000000 11 6 15552000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_15825_6_11_2807 : Contact.JointCertificate 132102 6 9 15825000000000000 11 6 16842000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_6_11_3975 : Contact.JointCertificate 132102 6 9 63500000000000000 11 6 23850000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed10_6_83500_5_11_2494 : Contact.JointCertificate 132102 6 10 83500000000000000 11 5 12470000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_7_10_11413 : Contact.JointCertificate 132102 7 8 46000000000000000 10 7 79891000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_34000_6_10_2592 : Contact.JointCertificate 132102 7 9 34000000000000000 10 6 15552000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_16025_6_10_2807 : Contact.JointCertificate 132102 7 9 16025000000000000 10 6 16842000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_6_10_3475 : Contact.JointCertificate 132102 7 9 63500000000000000 10 6 20850000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed10_7_83500_5_10_2129 : Contact.JointCertificate 132102 7 10 83500000000000000 10 5 10645000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_7_9_11688 : Contact.JointCertificate 132102 8 8 46000000000000000 9 7 81816000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_16225_6_9_2534 : Contact.JointCertificate 132102 8 9 16225000000000000 9 6 15204000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_6_9_2566 : Contact.JointCertificate 132102 8 9 55000000000000000 9 6 15396000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed10_8_83500_5_9_1852 : Contact.JointCertificate 132102 8 10 83500000000000000 9 5 9260000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_7_8_12668 : Contact.JointCertificate 132102 9 8 46000000000000000 8 7 88676000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_6_8_2196 : Contact.JointCertificate 132102 9 9 55000000000000000 8 6 13176000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed10_9_83500_5_8_1588 : Contact.JointCertificate 132102 9 10 83500000000000000 8 5 7940000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_8_7_4363 : Contact.JointCertificate 132102 10 7 151000000000000000 7 8 34904000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_7_7_11708 : Contact.JointCertificate 132102 10 8 46000000000000000 7 7 81956000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_6_7_1846 : Contact.JointCertificate 132102 10 9 55000000000000000 7 6 11076000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed10_10_63500_5_7_1121 : Contact.JointCertificate 132102 10 10 63500000000000000 7 5 5605000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_8_6_4484 : Contact.JointCertificate 132102 11 7 151000000000000000 6 8 35872000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_7_6_12134 : Contact.JointCertificate 132102 11 8 46000000000000000 6 7 84938000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_55000_6_6_1695 : Contact.JointCertificate 132102 11 9 55000000000000000 6 6 10170000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_171800_8_5_4004 : Contact.JointCertificate 132102 12 7 171800000000000000 5 8 32032000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_7_5_9906 : Contact.JointCertificate 132102 12 8 46000000000000000 5 7 69342000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_12_63500_6_5_1821 : Contact.JointCertificate 132102 12 9 63500000000000000 5 6 10926000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_183000_8_4_3708 : Contact.JointCertificate 132102 13 7 183000000000000000 4 8 29664000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_8_4_4932 : Contact.JointCertificate 132102 13 7 146000000000000000 4 8 39456000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_13_46000_7_4_11859 : Contact.JointCertificate 132102 13 8 46000000000000000 4 7 83013000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_13_63500_6_4_1763 : Contact.JointCertificate 132102 13 9 63500000000000000 4 6 10578000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed6_14_12510_9_3_3012 : Contact.JointCertificate 132102 14 6 12510000000000000 3 9 27108000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed6_14_151000_9_3_3328 : Contact.JointCertificate 132102 14 6 151000000000000000 3 9 29952000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed6_14_46000_9_3_7420 : Contact.JointCertificate 132102 14 6 46000000000000000 3 9 66780000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_160000_8_3_3797 : Contact.JointCertificate 132102 14 7 160000000000000000 3 8 30376000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_99000_8_3_5038 : Contact.JointCertificate 132102 14 7 99000000000000000 3 8 40304000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed8_14_46000_7_3_12852 : Contact.JointCertificate 132102 14 8 46000000000000000 3 7 89964000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)
theorem owed9_14_63500_6_3_1763 : Contact.JointCertificate 132102 14 9 63500000000000000 3 6 10578000000000000 :=
  walked phaseG111_ok (by decide +kernel) (by decide +kernel)

def phaseG58 : List Step := [
  ⟨1412,579,1175,11,2011394,171029283580⟩,
  ⟨1459,554,1212,10,2437348,175199449292⟩,
  ⟨1459,554,1229,10,2650325,181328493528⟩,
  ⟨1412,578,1204,10,2863302,186312573300⟩,
  ⟨1412,579,1217,10,3076279,191944680122⟩,
  ⟨1412,579,1230,10,3289256,197035463142⟩,
  ⟨1412,579,1240,10,3395745,200994846199⟩,
  ⟨1368,602,1212,10,3502233,204320494210⟩,
  ⟨1368,602,1218,10,3608722,206814204726⟩,
  ⟨1368,602,1225,10,3715210,209744384055⟩,
  ⟨1368,602,1230,10,3768455,211854282619⟩,
  ⟨1362,605,1227,10,3795077,212556064158⟩,
  ⟨1443,562,1264,9,3821699,207046818265⟩,
  ⟨1443,563,1265,9,3848321,208175114253⟩,
  ⟨1443,563,1266,9,3874943,208578124860⟩,
  ⟨1443,563,1268,9,3901565,209385249228⟩,
  ⟨1412,577,1246,9,3928187,210480281422⟩,
  ⟨1411,579,1248,9,4034676,212760096771⟩,
  ⟨1412,579,1255,9,4141164,215701287617⟩,
  ⟨1412,579,1263,9,4354141,219089462354⟩,
  ⟨1412,579,1275,9,4567118,224216260952⟩,
  ⟨1412,579,1287,9,4780095,229395386957⟩,
  ⟨1368,602,1265,9,4993072,237468791630⟩]
theorem phaseG58_ok : walk 132102 12 16 1585224 phaseG58 = true := by decide +kernel
theorem owed10_4_17050_6_8_2314 : Contact.JointCertificate 132102 4 10 17050000000000000 8 6 13884000000000000 :=
  walked phaseG58_ok (by decide +kernel) (by decide +kernel)
theorem owed11_4_18675_5_8_1121 : Contact.JointCertificate 132102 4 11 18675000000000000 8 5 5605000000000000 :=
  walked phaseG58_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_17250_6_7_2314 : Contact.JointCertificate 132102 5 10 17250000000000000 7 6 13884000000000000 :=
  walked phaseG58_ok (by decide +kernel) (by decide +kernel)
theorem owed11_5_18875_5_7_1121 : Contact.JointCertificate 132102 5 11 18875000000000000 7 5 5605000000000000 :=
  walked phaseG58_ok (by decide +kernel) (by decide +kernel)
theorem owed10_6_17450_6_6_2450 : Contact.JointCertificate 132102 6 10 17450000000000000 6 6 14700000000000000 :=
  walked phaseG58_ok (by decide +kernel) (by decide +kernel)
theorem owed10_8_17850_6_4_2314 : Contact.JointCertificate 132102 8 10 17850000000000000 4 6 13884000000000000 :=
  walked phaseG58_ok (by decide +kernel) (by decide +kernel)
theorem owed10_9_18050_6_3_2164 : Contact.JointCertificate 132102 9 10 18050000000000000 3 6 12984000000000000 :=
  walked phaseG58_ok (by decide +kernel) (by decide +kernel)

def phaseG7 : List Step := [
  ⟨8408,3447,6913,77,1530741,194395300833456⟩,
  ⟨8692,3303,7194,71,1899752,203336704942509⟩,
  ⟨8408,3447,7072,72,2084257,208956061146987⟩,
  ⟨8408,3447,7132,71,2268762,214230264476385⟩,
  ⟨8692,3303,7358,67,2453268,218259005555398⟩,
  ⟨8692,3303,7411,66,2637773,223171946367043⟩,
  ⟨8692,3303,7460,65,2730025,227933819191862⟩,⟨8692,3303,7462,65,2822278,228083922721309⟩,
  ⟨8408,3447,7311,66,2914531,233369924717211⟩,
  ⟨8408,3447,7345,66,3006783,236053834798764⟩,
  ⟨8408,3447,7361,65,3099036,238698516253557⟩,
  ⟨8408,3447,7395,65,3191289,241420262906030⟩,
  ⟨8408,3447,7429,65,3283542,244156073343166⟩,
  ⟨8408,3447,7443,64,3375794,246789999516718⟩,
  ⟨8408,3447,7477,64,3468047,249563515258165⟩,
  ⟨8408,3447,7489,63,3560299,252163043923016⟩,
  ⟨8408,3447,7522,63,3652552,254891376035290⟩,
  ⟨8408,3447,7488,60,3744804,257288677367512⟩]
theorem phaseG7_ok : walk 132102 6 15 792612 phaseG7 = true := by decide +kernel
theorem owed6_3_10350_9_3_5734 : Contact.JointCertificate 132102 3 6 10350000000000000 3 9 51606000000000000 :=
  walked phaseG7_ok (by decide +kernel) (by decide +kernel)
theorem owed6_3_46000_9_3_8021 : Contact.JointCertificate 132102 3 6 46000000000000000 3 9 72189000000000000 :=
  walked phaseG7_ok (by decide +kernel) (by decide +kernel)
theorem owed8_3_46000_7_3_11442 : Contact.JointCertificate 132102 3 8 46000000000000000 3 7 80094000000000000 :=
  walked phaseG7_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_6_2_1996 : Contact.JointCertificate 132102 4 9 63500000000000000 2 6 11976000000000000 :=
  walked phaseG7_ok (by decide +kernel) (by decide +kernel)

def phaseG89 : List Step := [
  ⟨2320,951,1982,19,2402790,1264342446401⟩,
  ⟨2407,915,2050,18,2613285,1302955900350⟩,
  ⟨2320,951,1994,18,2718533,1305744852295⟩,
  ⟨2320,951,2005,18,2823780,1323650988529⟩,
  ⟨2320,951,2017,18,2929028,1343323385039⟩,
  ⟨2320,951,2028,18,3034275,1361482308374⟩,
  ⟨2407,915,2083,17,3139523,1380653787370⟩,
  ⟨2319,951,2027,17,3244770,1389249809961⟩,
  ⟨2320,951,2038,17,3350018,1407899507825⟩,
  ⟨2320,951,2049,17,3455265,1426700413596⟩,
  ⟨2320,951,2059,17,3560513,1443895322996⟩,
  ⟨2320,951,2070,17,3665760,1462922176865⟩,
  ⟨2320,951,2080,17,3771008,1480320601920⟩,
  ⟨2240,986,2030,17,3876255,1494162682941⟩,
  ⟨2320,951,2073,16,3928879,1506540353606⟩,⟨2320,951,2076,16,3981503,1511898688454⟩,
  ⟨2320,951,2085,16,4086750,1528026136190⟩,
  ⟨2320,951,2095,16,4191998,1546037114415⟩,
  ⟨2320,951,2105,16,4297245,1564143553190⟩,
  ⟨2240,986,2059,16,4507740,1591033509498⟩,
  ⟨2240,986,2079,16,4718235,1629145783496⟩,
  ⟨2240,986,2099,16,4928730,1667684205926⟩,
  ⟨2117,1037,2004,15,5349720,1701402850475⟩]
theorem phaseG89_ok : walk 132102 15 15 1981530 phaseG89 = true := by decide +kernel
theorem owed9_8_16225_6_7_2534 : Contact.JointCertificate 132102 8 9 16225000000000000 7 6 15204000000000000 :=
  walked phaseG89_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG9

section UnitScripG0
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Tests Contact Bevel Bevel.Flat
variable {a b c d e h i j k l m n p q r s t u v w y L δ : ℕ}

def jointInterval (b u d r i l a w y m e δ : ℕ) :=
  decide ((d≤178305 ∧ e*(l+178305-d)+l≤m*178305) ∧ d*a≤Contact.limitAt d l m e) &&
  meter b u a w y r m e δ &&
  entryFee d i b u a w y r m e δ && entryFee d l b u a w y r m e δ

theorem jointInterval_sound (h : jointInterval b u d r i l a w y m e δ=true)
    (hi : i≤j) (hl : j≤l) :
    meter b u a w y r m e δ=true ∧ advantage b u a w y r d (limitAt d j m e) j δ := by
  simp only [jointInterval,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₃,hd⟩,hm⟩,h₁⟩,h₂⟩ := h
  change allowed d l m e at h₃
  refine ⟨hm,?_⟩
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hj := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q d) ha hj h₃
  have he := hx.sub hg ha.limit hj.limit h₃.limit
  have ht {k : ℕ} (hk : k≤l) : d*a≤Contact.limitAt d k m e :=
    hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hk _) _)) _)
  have hr := (OnLine.fixed p q (262144*δ)).below.add
    (he.volume_hi (a-b) (w-u) (a+w-y-r) d)
  exact hr.strict (hx.volume_eq (w:=w) (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
    (volume_sound h₁) (volume_sound h₂)

private theorem jointPrefix (hi : 3170448≤L) (hl : L≤3537057) (hr : 24≤r) (ht : r≤38) :
    ∃ a w m e δ y,
    (meter 24 14 a w y r m e δ=true ∧
      advantage 24 14 a w y r 132102 (limitAt 132102 L m e) L δ) ∧
    (a=7079 ∧ w=2865 ∨ a=7090 ∧ w=2917) := by
  by_cases h₁ : L≤3396219
  · interval_cases r
    · exact ⟨7079,2865,6328,56,117077851407675,762,jointInterval_sound (i:=3170448) (l:=3396219)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7079,2865,6328,56,117079569261294,772,jointInterval_sound (i:=3170448) (l:=3396219)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7079,2865,6328,56,117080387349363,786,jointInterval_sound (i:=3170448) (l:=3396219)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7079,2865,6328,56,117081122331578,802,jointInterval_sound (i:=3170448) (l:=3396219)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7079,2865,6328,56,117081277270617,822,jointInterval_sound (i:=3170448) (l:=3396219)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7079,2865,6328,56,117080448246112,848,jointInterval_sound (i:=3170448) (l:=3396219)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7079,2865,6328,56,117077705821193,884,jointInterval_sound (i:=3170448) (l:=3396219)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7079,2865,6328,56,117071565809991,936,jointInterval_sound (i:=3170448) (l:=3396219)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7079,2865,6328,56,117058441622035,1016,jointInterval_sound (i:=3170448) (l:=3396219)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7079,2865,6328,56,117052102352314,1072,jointInterval_sound (i:=3170448) (l:=3396219)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7079,2865,6328,56,117045149605911,1136,jointInterval_sound (i:=3170448) (l:=3396219)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7079,2865,6328,56,117035292882305,1220,jointInterval_sound (i:=3170448) (l:=3396219)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7079,2865,6328,56,117014536380220,1352,jointInterval_sound (i:=3170448) (l:=3396219)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7079,2865,6328,56,117027064052426,1426,jointInterval_sound (i:=3170448) (l:=3396219)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7079,2865,6328,56,117070956633312,1425,jointInterval_sound (i:=3170448) (l:=3396219)
        (by decide +kernel) (by omega) (by omega),by decide⟩
  by_cases h₂ : L≤3466638
  · interval_cases r
    · exact ⟨7090,2917,6358,56,122636074286357,851,jointInterval_sound (i:=3396219) (l:=3466638)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6358,56,122638704749109,859,jointInterval_sound (i:=3396219) (l:=3466638)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6358,56,122640912161274,869,jointInterval_sound (i:=3396219) (l:=3466638)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6358,56,122642815292063,881,jointInterval_sound (i:=3396219) (l:=3466638)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6358,56,122643778028667,897,jointInterval_sound (i:=3396219) (l:=3466638)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6358,56,122644754595030,915,jointInterval_sound (i:=3396219) (l:=3466638)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6358,56,122643740794401,941,jointInterval_sound (i:=3396219) (l:=3466638)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6358,56,122640353912236,977,jointInterval_sound (i:=3396219) (l:=3466638)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6358,56,122633488828641,1027,jointInterval_sound (i:=3396219) (l:=3466638)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6358,56,122622782359970,1093,jointInterval_sound (i:=3396219) (l:=3466638)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6358,56,122610550632177,1171,jointInterval_sound (i:=3396219) (l:=3466638)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6358,56,122592654758849,1275,jointInterval_sound (i:=3396219) (l:=3466638)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6358,56,122586071522785,1373,jointInterval_sound (i:=3396219) (l:=3466638)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6358,56,122592965755892,1452,jointInterval_sound (i:=3396219) (l:=3466638)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6358,56,122640092511838,1451,jointInterval_sound (i:=3396219) (l:=3466638)
        (by decide +kernel) (by omega) (by omega),by decide⟩
  · interval_cases r
    · exact ⟨7090,2917,6381,56,123725763386504,850,jointInterval_sound (i:=3466638) (l:=3537057)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6381,56,123728275535635,858,jointInterval_sound (i:=3466638) (l:=3537057)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6381,56,123731592066705,865,jointInterval_sound (i:=3466638) (l:=3537057)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6381,56,123734477527456,874,jointInterval_sound (i:=3466638) (l:=3537057)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6381,56,123736675661955,886,jointInterval_sound (i:=3466638) (l:=3537057)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6381,56,123737993897653,902,jointInterval_sound (i:=3466638) (l:=3537057)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6381,56,123738659009010,922,jointInterval_sound (i:=3466638) (l:=3537057)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6381,56,123737503687886,950,jointInterval_sound (i:=3466638) (l:=3537057)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6381,56,123734193934676,988,jointInterval_sound (i:=3466638) (l:=3537057)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6381,56,123724056592413,1050,jointInterval_sound (i:=3466638) (l:=3537057)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6381,56,123711046264280,1126,jointInterval_sound (i:=3466638) (l:=3537057)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6381,56,123699562706556,1208,jointInterval_sound (i:=3466638) (l:=3537057)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6381,56,123678822366524,1328,jointInterval_sound (i:=3466638) (l:=3537057)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6381,56,123692868044846,1380,jointInterval_sound (i:=3466638) (l:=3537057)
        (by decide +kernel) (by omega) (by omega),by decide⟩
    · exact ⟨7090,2917,6381,56,123707582334443,1451,jointInterval_sound (i:=3466638) (l:=3537057)
        (by decide +kernel) (by omega) (by omega),by decide⟩

private theorem joinedWalk {xs : List Step} (hs : b+c=24 ∧ u+v=14)
    (h : walk 132102 (b+c) (u+v) 3537057 xs=true)
    (hf : xs.all (pairFits b u n c v p)=true)
    (hc : (Below b u (275+b) (120+u) n ∧ Below c v (275+c) (120+v) p) ∧
      (Below b u (7079+c+b) (2865+v+u) n ∧ Below c v (7079+b+c) (2865+u+v) p) ∧
      (Below b u (7090+c+b) (2917+v+u) n ∧ Below c v (7090+b+c) (2917+u+v) p)) :
    JointCertificate 132102 b u n c v p := by
  refine ⟨hc.1.1,hc.1.2,fun L hi hl r hr ht => ?_⟩
  by_cases hx : L≤3537057
  · rw [hs.1] at hi hr ht
    rw [hs.2] at ht
    obtain ⟨a,w,m,e,δ,y,hp,hbox⟩ := jointPrefix hi hx hr ht
    refine ⟨a,w,m,e,δ,Or.inr ⟨y,by rw [hs.1,hs.2];exact hp⟩,?_⟩
    rcases hbox with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hc.2.1
    · exact hc.2.2
  obtain ⟨a,w,m,e,δ,hm,hg,hb⟩ := traverse h hf (by omega) hl (by omega)
  exact ⟨a,w,m,e,δ,Or.inl ⟨hm,hg⟩,hb⟩

def phaseG193 : List Step := [
  ⟨7040,2917,6322,55,3540578,121969896043536⟩,⟨7040,2917,6324,55,3544099,122065156848779⟩,⟨7040,2917,6325,55,3551141,122112800984092⟩,
  ⟨7116,2906,6383,55,3558182,123985329371950⟩,⟨7116,2902,6385,55,3565224,123746301031121⟩,
  ⟨6838,2803,6142,53,3579308,106704183907721⟩,⟨6580,2697,5914,51,3593392,91594862761735⟩,
  ⟨7104,2906,6388,55,3607475,124221922948972⟩,⟨7124,2902,6408,55,3621559,124847927412588⟩,
  ⟨7105,2909,6398,55,3635643,124955905837092⟩,⟨7118,2905,6412,55,3649727,125293460838648⟩,
  ⟨7105,2921,6407,55,3663810,126411276329769⟩,⟨7116,2918,6418,55,3670852,126692286055947⟩,⟨7120,2917,6423,55,3677894,126850699079739⟩,
  ⟨7105,2921,6416,55,3691978,126848814230479⟩,⟨7116,2918,6427,55,3699020,127129951425268⟩,⟨7120,2917,6432,55,3706062,127288518008203⟩,
  ⟨7098,2923,6419,55,3720145,127164286166731⟩,⟨7116,2918,6436,55,3727187,127568355571679⟩,⟨7116,2918,6438,55,3730708,127665878934742⟩,⟨7104,2921,6429,55,3734229,127481824531500⟩,
  ⟨6979,2886,6321,54,3762397,120343900334866⟩,
  ⟨6879,2833,6234,53,3790564,113039187581168⟩,
  ⟨7098,2899,6423,54,3804648,126325830397212⟩,⟨7108,2904,6434,54,3811690,127296102805030⟩,⟨7112,2919,6439,54,3818732,128852112872930⟩,
  ⟨7111,2919,6441,54,3832815,128950168570436⟩,⟨7120,2917,6452,54,3846899,129318331444371⟩,
  ⟨6785,3007,6234,55,3875066,125015383710013⟩,⟨6815,2999,6263,55,3903234,125802732317083⟩,
  ⟨6815,2999,6255,54,3959569,126501964050807⟩,
  ⟨6815,2999,6272,54,4015904,127352084903983⟩,
  ⟨6815,2999,6290,54,4072238,128255135206052⟩,
  ⟨6815,2999,6307,54,4128573,129110765815662⟩,
  ⟨7111,2919,6517,53,4156740,133863155867558⟩,⟨7116,2918,6524,53,4184908,134125586552499⟩,
  ⟨6815,2999,6327,53,4297578,131311615724273⟩,
  ⟨6815,2999,6361,53,4410248,133051566942136⟩,
  ⟨6815,2999,6368,52,4522917,134688560554664⟩,
  ⟨6815,2999,6401,52,4635587,136404184500877⟩,
  ⟨6815,2999,6406,51,4748257,138042496545943⟩,
  ⟨6538,3073,6257,51,4973596,136746018712988⟩,
  ⟨6538,3073,6290,50,5198936,140023065970283⟩,
  ⟨6815,2999,6527,49,5424275,147634257559193⟩,
  ⟨5972,3225,5944,47,5874954,138799857304645⟩,
  ⟨6366,3119,6316,46,6325633,152898712794569⟩,
  ⟨6538,3073,6521,45,6776312,162585910824031⟩]
theorem phaseG193_ok : walk 132102 24 14 3537057 phaseG193 = true := by decide +kernel
theorem owed8_3_46000_6_21_17099 : Contact.JointCertificate 132102 3 8 46000000000000000 21 6 102594000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_6_20_9473 : Contact.JointCertificate 132102 4 8 46000000000000000 20 6 56838000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_5_20_5331 : Contact.JointCertificate 132102 4 9 63500000000000000 20 5 26655000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_5_46000_6_19_9573 : Contact.JointCertificate 132102 5 8 46000000000000000 19 6 57438000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_63500_5_19_4908 : Contact.JointCertificate 132102 5 9 63500000000000000 19 5 24540000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_6_46000_6_18_9726 : Contact.JointCertificate 132102 6 8 46000000000000000 18 6 58356000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_63500_5_18_4511 : Contact.JointCertificate 132102 6 9 63500000000000000 18 5 22555000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_7_46000_6_17_9948 : Contact.JointCertificate 132102 7 8 46000000000000000 17 6 59688000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_63500_5_17_4132 : Contact.JointCertificate 132102 7 9 63500000000000000 17 5 20660000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_8_46000_6_16_10261 : Contact.JointCertificate 132102 8 8 46000000000000000 16 6 61566000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_55000_5_16_3271 : Contact.JointCertificate 132102 8 9 55000000000000000 16 5 16355000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_9_46000_6_15_10707 : Contact.JointCertificate 132102 9 8 46000000000000000 15 6 64242000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_55000_5_15_2977 : Contact.JointCertificate 132102 9 9 55000000000000000 15 5 14885000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_10_151000_7_14_4740 : Contact.JointCertificate 132102 10 7 151000000000000000 14 7 33180000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_10_46000_6_14_11339 : Contact.JointCertificate 132102 10 8 46000000000000000 14 6 68034000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_55000_5_14_2698 : Contact.JointCertificate 132102 10 9 55000000000000000 14 5 13490000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_11_151000_7_13_4408 : Contact.JointCertificate 132102 11 7 151000000000000000 13 7 30856000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_11_46000_6_13_14025 : Contact.JointCertificate 132102 11 8 46000000000000000 13 6 84150000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_55000_5_13_2433 : Contact.JointCertificate 132102 11 9 55000000000000000 13 5 12165000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_126000_7_12_5778 : Contact.JointCertificate 132102 12 7 126000000000000000 12 7 40446000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_12_46000_7_12_7050 : Contact.JointCertificate 132102 12 7 46000000000000000 12 7 49350000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_12_46000_6_12_14035 : Contact.JointCertificate 132102 12 8 46000000000000000 12 6 84210000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_12_63500_5_12_2473 : Contact.JointCertificate 132102 12 9 63500000000000000 12 5 12365000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed6_13_171800_8_11_4913 : Contact.JointCertificate 132102 13 6 171800000000000000 11 8 39304000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_146000_7_11_5135 : Contact.JointCertificate 132102 13 7 146000000000000000 11 7 35945000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_78000_7_11_6948 : Contact.JointCertificate 132102 13 7 78000000000000000 11 7 48636000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_13_46000_7_11_14705 : Contact.JointCertificate 132102 13 7 46000000000000000 11 7 102935000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_13_46000_6_11_14333 : Contact.JointCertificate 132102 13 8 46000000000000000 11 6 85998000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_13_63500_5_11_2069 : Contact.JointCertificate 132102 13 9 63500000000000000 11 5 10345000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_160000_7_10_3380 : Contact.JointCertificate 132102 14 7 160000000000000000 10 7 23660000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_99000_7_10_5617 : Contact.JointCertificate 132102 14 7 99000000000000000 10 7 39319000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_14_46000_7_10_7314 : Contact.JointCertificate 132102 14 7 46000000000000000 10 7 51198000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed9_14_63500_5_10_1763 : Contact.JointCertificate 132102 14 9 63500000000000000 10 5 8815000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed6_15_151000_8_9_4468 : Contact.JointCertificate 132102 15 6 151000000000000000 9 8 35744000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_160000_7_9_4185 : Contact.JointCertificate 132102 15 7 160000000000000000 9 7 29295000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_99000_7_9_5264 : Contact.JointCertificate 132102 15 7 99000000000000000 9 7 36848000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_15_46000_7_9_7649 : Contact.JointCertificate 132102 15 7 46000000000000000 9 7 53543000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed6_16_151000_8_8_4484 : Contact.JointCertificate 132102 16 6 151000000000000000 8 8 35872000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_171800_7_8_3842 : Contact.JointCertificate 132102 16 7 171800000000000000 8 7 26894000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_16_46000_7_8_8578 : Contact.JointCertificate 132102 16 7 46000000000000000 8 7 60046000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_17_46000_7_7_10601 : Contact.JointCertificate 132102 17 7 46000000000000000 7 7 74207000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_17_74500_6_7_7947 : Contact.JointCertificate 132102 17 8 74500000000000000 7 6 47682000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_18_74500_7_6_8059 : Contact.JointCertificate 132102 18 7 74500000000000000 6 7 56413000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_18_46000_7_6_14505 : Contact.JointCertificate 132102 18 7 46000000000000000 6 7 101535000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_18_74500_6_6_8379 : Contact.JointCertificate 132102 18 8 74500000000000000 6 6 50274000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed7_19_46000_7_5_9098 : Contact.JointCertificate 132102 19 7 46000000000000000 5 7 63686000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_19_74500_6_5_8226 : Contact.JointCertificate 132102 19 8 74500000000000000 5 6 49356000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)
theorem owed8_21_74500_6_3_15708 : Contact.JointCertificate 132102 21 8 74500000000000000 3 6 94248000000000000 :=
  joinedWalk (by decide) phaseG193_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG0

section UnitScripG16
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def phaseG150 : List Step := [
  ⟨1831,696,1567,13,2867333,446778338687⟩,
  ⟨1831,696,1583,13,2979800,458083318901⟩,⟨1829,696,1584,13,3092267,458789792252⟩,
  ⟨1768,725,1541,13,3148501,463105607976⟩,
  ⟨1768,725,1546,13,3204734,466818544582⟩,
  ⟨1768,725,1552,13,3260967,471304753380⟩,⟨1768,725,1553,13,3317201,472054719558⟩,
  ⟨1768,725,1559,13,3373435,476566914073⟩,
  ⟨1768,725,1563,13,3429668,479586817123⟩,
  ⟨1768,725,1566,13,3457785,481857904231⟩,
  ⟨1753,732,1557,13,3485902,483846651320⟩,
  ⟨1748,734,1555,13,3499960,484825049681⟩,⟨1748,734,1556,13,3514019,485592735047⟩,
  ⟨1735,684,1527,12,3542135,417279664582⟩,
  ⟨1724,689,1520,12,3570252,418476252176⟩,
  ⟨1725,690,1523,12,3598369,421708838792⟩,
  ⟨1725,690,1525,12,3626486,423070553745⟩,
  ⟨1725,690,1527,12,3654602,424434404530⟩,
  ⟨1725,690,1529,12,3682719,425800387403⟩,
  ⟨1725,690,1531,12,3710836,427168498588⟩,
  ⟨1725,690,1533,12,3738953,428538734277⟩,
  ⟨1725,690,1535,12,3753011,429911090630⟩,⟨1724,690,1535,12,3767069,429906273348⟩,
  ⟨1720,691,1533,12,3795186,429730081517⟩,
  ⟨1715,693,1530,12,3823303,430070206275⟩,
  ⟨1706,699,1526,12,3851420,434557305396⟩,
  ⟨1706,699,1528,12,3879536,435958004181⟩,
  ⟨1706,699,1530,12,3907653,437360849259⟩,
  ⟨1706,699,1532,12,3935770,438765836338⟩,
  ⟨1706,699,1534,12,3963887,440172961091⟩,
  ⟨1706,699,1536,12,3992003,441582219158⟩,
  ⟨1705,699,1538,12,4020120,442987230374⟩,
  ⟨1696,702,1532,12,4048237,442420015948⟩,
  ⟨1768,717,1588,12,4104470,504266615468⟩,
  ⟨1768,725,1592,12,4160703,518760839236⟩,⟨1768,725,1594,12,4216937,520357879525⟩,
  ⟨1768,725,1601,12,4329404,525965495635⟩,
  ⟨1768,725,1609,12,4441870,532418361764⟩,
  ⟨1709,752,1577,12,4666804,544996487045⟩,
  ⟨1709,752,1593,12,4891738,558634848899⟩,
  ⟨1709,752,1609,12,5116672,572418573777⟩,
  ⟨1709,752,1590,11,5341605,581167881505⟩,
  ⟨1654,777,1571,11,5791473,603263324560⟩,
  ⟨1709,752,1642,11,6241340,628637943811⟩]
theorem phaseG150_ok : walk 132102 20 15 2642040 phaseG150 = true := by decide +kernel
theorem owed9_4_15425_6_16_2807 : Contact.JointCertificate 132102 4 9 15425000000000000 16 6 16842000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_15625_6_15_2891 : Contact.JointCertificate 132102 5 9 15625000000000000 15 6 17346000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_15825_6_14_2807 : Contact.JointCertificate 132102 6 9 15825000000000000 14 6 16842000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed10_6_17450_5_14_2450 : Contact.JointCertificate 132102 6 10 17450000000000000 14 5 12250000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_16025_6_13_2807 : Contact.JointCertificate 132102 7 9 16025000000000000 13 6 16842000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed10_7_17650_5_13_2314 : Contact.JointCertificate 132102 7 10 17650000000000000 13 5 11570000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_16225_6_12_2534 : Contact.JointCertificate 132102 8 9 16225000000000000 12 6 15204000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_16425_6_11_2534 : Contact.JointCertificate 132102 9 9 16425000000000000 11 6 15204000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_16625_6_10_2534 : Contact.JointCertificate 132102 10 9 16625000000000000 10 6 15204000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_16825_6_9_2534 : Contact.JointCertificate 132102 11 9 16825000000000000 9 6 15204000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed9_12_17025_6_8_2635 : Contact.JointCertificate 132102 12 9 17025000000000000 8 6 15810000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)
theorem owed9_13_17225_6_7_2635 : Contact.JointCertificate 132102 13 9 17225000000000000 7 6 15810000000000000 :=
  walked phaseG150_ok (by decide +kernel) (by decide +kernel)

def phaseG136 : List Step := [
  ⟨1808,741,1559,14,2732326,483769728664⟩,
  ⟨1705,699,1476,13,2843349,388176073288⟩,
  ⟨1869,710,1597,13,2898861,486231549412⟩,
  ⟨1869,710,1601,13,2954372,489235092567⟩,
  ⟨1869,709,1608,13,3065395,493184345822⟩,
  ⟨1869,710,1616,13,3120906,500581785370⟩,⟨1869,710,1618,13,3176418,502104583989⟩,
  ⟨1869,710,1623,13,3231930,505921729295⟩,
  ⟨1864,711,1622,13,3259686,506498535443⟩,
  ⟨1848,721,1612,13,3287441,512342057740⟩,
  ⟨1848,721,1614,13,3315197,513906028279⟩,
  ⟨1808,739,1586,13,3342953,516082141778⟩,
  ⟨1807,741,1588,13,3398464,520407657981⟩,
  ⟨1808,741,1594,13,3453975,525268100916⟩,⟨1808,741,1596,13,3509487,526891259931⟩,
  ⟨1808,741,1604,13,3620510,533408224111⟩,
  ⟨1807,741,1612,13,3731533,539956544257⟩,
  ⟨1808,741,1619,13,3787045,545731667122⟩,
  ⟨1798,744,1615,13,3842556,546645743803⟩,
  ⟨1751,770,1586,13,3953579,558808564244⟩,
  ⟨1751,770,1595,13,4064602,566634709311⟩,
  ⟨1751,770,1604,13,4175625,574510813493⟩,
  ⟨1751,770,1612,13,4231136,581553303365⟩,⟨1751,770,1613,13,4286648,582436341247⟩,
  ⟨1697,798,1580,13,4397671,593317681621⟩,
  ⟨1806,741,1641,12,4508694,584088626638⟩,
  ⟨1751,770,1611,12,4730740,602981879380⟩,
  ⟨1751,770,1627,12,4952786,617742934886⟩,
  ⟨1751,770,1643,12,5174832,632710903094⟩,
  ⟨1697,798,1626,12,5618924,662486158021⟩,
  ⟨1751,770,1660,11,6063016,679038992807⟩]
theorem phaseG136_ok : walk 132102 19 15 2509938 phaseG136 = true := by decide +kernel
theorem owed9_4_15425_6_15_2807 : Contact.JointCertificate 132102 4 9 15425000000000000 15 6 16842000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed9_5_15625_6_14_2891 : Contact.JointCertificate 132102 5 9 15625000000000000 14 6 17346000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_17250_5_14_2314 : Contact.JointCertificate 132102 5 10 17250000000000000 14 5 11570000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed9_6_15825_6_13_2807 : Contact.JointCertificate 132102 6 9 15825000000000000 13 6 16842000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed9_7_16025_6_12_2807 : Contact.JointCertificate 132102 7 9 16025000000000000 12 6 16842000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed9_8_16225_6_11_2534 : Contact.JointCertificate 132102 8 9 16225000000000000 11 6 15204000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed9_9_16425_6_10_2534 : Contact.JointCertificate 132102 9 9 16425000000000000 10 6 15204000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed9_10_16625_6_9_2534 : Contact.JointCertificate 132102 10 9 16625000000000000 9 6 15204000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed9_11_16825_6_8_2534 : Contact.JointCertificate 132102 11 9 16825000000000000 8 6 15204000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed9_12_17025_6_7_2635 : Contact.JointCertificate 132102 12 9 17025000000000000 7 6 15810000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)
theorem owed6_16_12510_9_3_2643 : Contact.JointCertificate 132102 16 6 12510000000000000 3 9 23787000000000000 :=
  walked phaseG136_ok (by decide +kernel) (by decide +kernel)

def phaseG68 : List Step := [
  ⟨1444,549,1186,10,2149289,163306629988⟩,
  ⟨1444,549,1212,10,2581019,172303445242⟩,
  ⟨1396,572,1189,10,2796884,177098255243⟩,
  ⟨1396,572,1202,10,3012749,181921389740⟩,
  ⟨1396,572,1212,10,3120682,185674820248⟩,
  ⟨1396,572,1218,10,3228614,187944726230⟩,
  ⟨1396,572,1222,10,3255597,189465362800⟩,
  ⟨1386,575,1214,10,3269089,188213935729⟩,
  ⟨1356,593,1194,10,3282580,191297555929⟩,
  ⟨1356,593,1195,10,3309563,191692317095⟩,
  ⟨1356,593,1196,10,3336546,192087461572⟩,
  ⟨1366,588,1207,10,3390512,193407868711⟩,
  ⟨1274,548,1121,9,3444478,146285055641⟩,
  ⟨1244,548,1102,9,3471462,140113668053⟩,
  ⟨1444,541,1248,9,3498445,186316633744⟩,
  ⟨1441,548,1248,9,3552411,191017051367⟩,
  ⟨1444,549,1253,9,3606377,193584724412⟩,⟨1444,549,1255,9,3660343,194341853851⟩,
  ⟨1444,549,1259,9,3714309,195863125929⟩,⟨1443,549,1261,9,3768276,196623799784⟩,
  ⟨1396,572,1229,9,3876208,199966723243⟩,
  ⟨1395,572,1237,9,4092073,203174503324⟩,
  ⟨1396,572,1250,9,4307937,208454231881⟩,
  ⟨1396,572,1262,9,4523802,213378767962⟩,
  ⟨1352,595,1240,9,4739667,220802448181⟩,
  ⟨1310,616,1226,9,5171396,229803954638⟩]
theorem phaseG68_ok : walk 132102 13 16 1717326 phaseG68 = true := by decide +kernel
theorem owed10_4_17050_6_9_2314 : Contact.JointCertificate 132102 4 10 17050000000000000 9 6 13884000000000000 :=
  walked phaseG68_ok (by decide +kernel) (by decide +kernel)
theorem owed11_4_18675_5_9_1121 : Contact.JointCertificate 132102 4 11 18675000000000000 9 5 5605000000000000 :=
  walked phaseG68_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_17250_6_8_2314 : Contact.JointCertificate 132102 5 10 17250000000000000 8 6 13884000000000000 :=
  walked phaseG68_ok (by decide +kernel) (by decide +kernel)
theorem owed11_5_18875_5_8_1121 : Contact.JointCertificate 132102 5 11 18875000000000000 8 5 5605000000000000 :=
  walked phaseG68_ok (by decide +kernel) (by decide +kernel)
theorem owed10_6_17450_6_7_2450 : Contact.JointCertificate 132102 6 10 17450000000000000 7 6 14700000000000000 :=
  walked phaseG68_ok (by decide +kernel) (by decide +kernel)
theorem owed11_6_19075_5_7_1121 : Contact.JointCertificate 132102 6 11 19075000000000000 7 5 5605000000000000 :=
  walked phaseG68_ok (by decide +kernel) (by decide +kernel)
theorem owed10_7_17650_6_6_2314 : Contact.JointCertificate 132102 7 10 17650000000000000 6 6 13884000000000000 :=
  walked phaseG68_ok (by decide +kernel) (by decide +kernel)
theorem owed10_9_18050_6_4_2164 : Contact.JointCertificate 132102 9 10 18050000000000000 4 6 12984000000000000 :=
  walked phaseG68_ok (by decide +kernel) (by decide +kernel)

def phaseG16 : List Step := [
  ⟨1835,752,1504,15,1718993,466075398541⟩,
  ⟨1895,720,1568,14,2116070,487420739633⟩,
  ⟨1835,752,1540,14,2314608,502843936867⟩,
  ⟨1835,752,1556,14,2513146,515889141315⟩,
  ⟨1895,720,1599,13,2711685,521656270361⟩,
  ⟨1835,752,1568,13,2910223,538646479912⟩,
  ⟨1835,752,1583,13,3108761,551459192823⟩,
  ⟨1835,752,1599,13,3307299,565283422817⟩,
  ⟨1835,752,1614,13,3505838,578387970747⟩,
  ⟨1835,752,1629,13,3605107,591647789641⟩,⟨1835,752,1631,13,3704376,593429455544⟩,
  ⟨1834,751,1617,12,3902914,598201348824⟩,
  ⟨1835,752,1632,12,4101452,613477358958⟩]
theorem phaseG16_ok : walk 132102 7 16 924714 phaseG16 = true := by decide +kernel
theorem owed7_4_12175_9_3_3443 : Contact.JointCertificate 132102 4 7 12175000000000000 3 9 30987000000000000 :=
  walked phaseG16_ok (by decide +kernel) (by decide +kernel)
theorem owed7_4_46000_9_3_7263 : Contact.JointCertificate 132102 4 7 46000000000000000 3 9 65367000000000000 :=
  walked phaseG16_ok (by decide +kernel) (by decide +kernel)
theorem owed8_4_46000_8_3_10858 : Contact.JointCertificate 132102 4 8 46000000000000000 3 8 86864000000000000 :=
  walked phaseG16_ok (by decide +kernel) (by decide +kernel)
theorem owed9_4_63500_7_3_3370 : Contact.JointCertificate 132102 4 9 63500000000000000 3 7 23590000000000000 :=
  walked phaseG16_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_83500_6_3_1863 : Contact.JointCertificate 132102 4 10 83500000000000000 3 6 11178000000000000 :=
  walked phaseG16_ok (by decide +kernel) (by decide +kernel)
theorem owed10_4_17050_6_3_2314 : Contact.JointCertificate 132102 4 10 17050000000000000 3 6 13884000000000000 :=
  walked phaseG16_ok (by decide +kernel) (by decide +kernel)
theorem owed10_5_83500_6_2_1753 : Contact.JointCertificate 132102 5 10 83500000000000000 2 6 10518000000000000 :=
  walked phaseG16_ok (by decide +kernel) (by decide +kernel)

def phaseG50 : List Step := [
  ⟨1178,448,981,8,2338258,78169651490⟩,
  ⟨1142,468,962,8,2559493,80376225687⟩,
  ⟨1141,468,972,8,2780727,82456118634⟩,
  ⟨1142,468,977,8,2808382,83509869859⟩,
  ⟨1217,426,1015,7,2836036,80239707697⟩,
  ⟨1217,426,1016,7,2863691,80433417847⟩,
  ⟨1217,426,1017,7,2891345,80627365401⟩,
  ⟨1217,426,1018,7,2919000,80821550065⟩,
  ⟨1217,426,1019,7,2946654,81015971567⟩,
  ⟨1178,447,991,7,3001962,82832281743⟩,
  ⟨1178,447,996,7,3223196,83864741074⟩,
  ⟨1178,448,1006,7,3444431,86316990960⟩,
  ⟨1178,448,1015,7,3665665,88221945124⟩,
  ⟨1142,468,996,7,3886900,91594219653⟩,
  ⟨1142,468,1006,7,4108134,93869327046⟩,
  ⟨1142,468,1016,7,4329369,96170180233⟩,
  ⟨1142,468,1026,7,4550603,98500417647⟩,
  ⟨1107,487,1008,7,4771838,101881983353⟩,
  ⟨1107,487,1018,7,4993072,104368703313⟩]
theorem phaseG50_ok : walk 132102 11 17 1453122 phaseG50 = true := by decide +kernel
theorem owed12_4_20300_5_7_1121 : Contact.JointCertificate 132102 4 12 20300000000000000 7 5 5605000000000000 :=
  walked phaseG50_ok (by decide +kernel) (by decide +kernel)
theorem owed11_9_19675_6_2_1121 : Contact.JointCertificate 132102 9 11 19675000000000000 2 6 6726000000000000 :=
  walked phaseG50_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitScripG16

section UnitLarchNotesG0
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
def larchCellG123 : List Step := [
  ⟨12551,4769,10887,100,2794186,952884086395362⟩,
  ⟨12161,4986,10667,101,2898193,981056082079498⟩,
  ⟨12161,4986,10725,101,2950196,994272836547818⟩,⟨12161,4986,10726,101,3002199,994501485141906⟩,
  ⟨12161,4986,10722,99,3054203,1001378371828444⟩,
  ⟨12161,4986,10751,99,3106206,1008082332736788⟩,
  ⟨12161,4986,10780,99,3158209,1014808293492227⟩,
  ⟨12161,4986,10790,98,3210212,1021323127340449⟩,
  ⟨12161,4986,10819,98,3262216,1028092103555106⟩,
  ⟨12161,4986,10847,98,3314219,1034648322535459⟩,
  ⟨12161,4986,10876,98,3366222,1041460007272650⟩,
  ⟨12161,4986,10884,97,3418225,1047834331968404⟩,
  ⟨12161,4986,10892,96,3470229,1054344446384533⟩,
  ⟨12161,4986,10920,96,3522232,1061025112343059⟩,
  ⟨12161,4986,10927,95,3574235,1067486229359334⟩,
  ⟨12161,4986,10955,95,3626238,1074226543605299⟩,
  ⟨12161,4986,10983,95,3678242,1080991046099167⟩,
  ⟨12161,4986,11011,95,3730245,1087775533901938⟩,
  ⟨12161,4986,11017,94,3782248,1094336566479240⟩,
  ⟨12161,4986,11044,94,3834251,1100916025996622⟩,
  ⟨11794,5189,10864,96,3938258,1132005317757566⟩,
  ⟨11794,5189,10896,95,4042264,1145888731982678⟩,
  ⟨11794,5189,10903,93,4146271,1159563528185853⟩,
  ⟨11794,5189,10958,93,4250277,1173991477293118⟩,
  ⟨11794,5189,10987,92,4354284,1187968577894166⟩,
  ⟨11794,5189,11041,92,4458290,1202311149711889⟩,
  ⟨11230,5503,10742,93,4666303,1255116787414261⟩,
  ⟨11449,5381,10957,91,4874316,1275385266229968⟩,
  ⟨11449,5381,10974,88,5082329,1303971760626939⟩,
  ⟨11793,5189,11272,86,5290342,1310194466432830⟩,
  ⟨10718,5788,10685,87,5706368,1421064305167513⟩]
theorem larchCellG123_ok : walk 132102 18 14 2377836 larchCellG123 = true := by decide +kernel
theorem owed5_15_132000_9_3_8277 : Contact.JointCertificate 132102 15 5 132000000000000000 3 9 74493000000000000 :=
  walked larchCellG123_ok (by decide +kernel) (by decide +kernel)

def larchCellG125 : List Step := [
  ⟨11583,4749,10162,97,2856188,805287466787155⟩,
  ⟨11583,4749,10197,96,2963083,815324957984532⟩,
  ⟨11583,4748,10231,95,3016530,825084684998178⟩,⟨11583,4749,10234,95,3069977,826013543120860⟩,
  ⟨11583,4749,10245,94,3123425,831684238540531⟩,
  ⟨11583,4749,10274,94,3176872,837509074661543⟩,
  ⟨11583,4749,10282,93,3230319,842748495686303⟩,
  ⟨11583,4749,10310,93,3283766,848417723012911⟩,
  ⟨11583,4749,10338,93,3337213,854114451936069⟩,
  ⟨11583,4749,10346,92,3390660,859625421759110⟩,
  ⟨11583,4749,10374,92,3444107,865358791991539⟩,
  ⟨11583,4749,10401,92,3497554,870904977666284⟩,
  ⟨11583,4749,10408,91,3551002,876445020291727⟩,
  ⟨11583,4749,10435,91,3604449,882043645469317⟩,
  ⟨11583,4749,10441,90,3657896,887555251665509⟩,
  ⟨11583,4749,10468,90,3711343,893207230998210⟩,
  ⟨11583,4749,10473,89,3764790,898694791370432⟩,
  ⟨11583,4749,10500,89,3818237,904401011420947⟩,
  ⟨11583,4749,10526,89,3871684,909911994586492⟩,
  ⟨11583,4749,10530,88,3925131,915438717404797⟩,
  ⟨11211,4933,10346,90,4032026,934744076357168⟩,
  ⟨11211,4933,10376,89,4138920,946520574575901⟩,
  ⟨11211,4933,10404,88,4245814,958094514707909⟩,
  ⟨11211,4933,10431,87,4352708,969693544041817⟩,
  ⟨11211,4933,10484,87,4459603,981837715700750⟩,
  ⟨11211,4933,10510,86,4566497,993591382305077⟩,
  ⟨10862,5105,10340,86,4780285,1022067521391262⟩,
  ⟨10862,5105,10415,85,4994074,1046936256685941⟩,
  ⟨10862,5105,10456,83,5207862,1071075940651402⟩,
  ⟨9572,5743,9646,82,5635439,1114597800320700⟩,
  ⟨10127,5469,10183,80,6063016,1176469086985251⟩]
theorem larchCellG125_ok : walk 132102 20 14 2642040 larchCellG125 = true := by decide +kernel
theorem owed5_15_132000_9_5_8299 : Contact.JointCertificate 132102 15 5 132000000000000000 5 9 74691000000000000 :=
  walked larchCellG125_ok (by decide +kernel) (by decide +kernel)

def larchCellG129 : List Step := [
  ⟨10615,4339,9485,85,3283333,601270500065450⟩,⟨10607,4344,9477,85,3339776,601346427832196⟩,⟨10635,4328,9476,84,3346831,599880809230860⟩,⟨10635,4328,9479,84,3353886,600349080117287⟩,⟨10635,4328,9483,84,3360941,600973727223228⟩,⟨10635,4328,9486,84,3367997,601442426933638⟩,⟨10635,4328,9489,84,3375052,601911310345694⟩,⟨10635,4328,9493,84,3382108,602536773903650⟩,⟨10635,4328,9496,84,3389163,603006085766060⟩,⟨10635,4328,9501,84,3396219,603788680048523⟩,
  ⟨10540,4373,9441,84,3424386,606412358882898⟩,⟨10608,4346,9505,84,3452554,609279928596081⟩,
  ⟨10539,4369,9468,84,3480721,609608111326532⟩,⟨10568,4362,9502,84,3508889,613127386348337⟩,
  ⟨10503,4347,9440,83,3522972,602323292270917⟩,⟨10563,4357,9494,83,3537056,613653902977477⟩,⟨10583,4356,9518,83,3565224,617220903512874⟩,
  ⟨10603,4347,9545,83,3579308,619047579830254⟩,⟨10603,4347,9546,83,3593392,619207169737797⟩,
  ⟨10603,4347,9558,83,3607475,621123835645370⟩,⟨10603,4347,9560,83,3621559,621443564669517⟩,
  ⟨10603,4345,9548,82,3635643,622255689740845⟩,⟨10603,4347,9551,82,3649727,623302197753265⟩,
  ⟨10603,4347,9562,82,3663810,625070267905908⟩,⟨10603,4347,9564,82,3677894,625391999071467⟩,
  ⟨10603,4347,9577,82,3706062,627485228796422⟩,
  ⟨10603,4347,9590,82,3734229,629581882124740⟩,
  ⟨10603,4347,9603,82,3762397,631681954214159⟩,
  ⟨10603,4347,9615,82,3776480,633623512478761⟩,⟨10603,4347,9616,82,3790564,633785440182743⟩,
  ⟨10603,4347,9606,81,3818732,635645333035016⟩,
  ⟨10603,4347,9619,81,3846899,637762222547989⟩,
  ⟨10227,4456,9384,82,3903234,626290764526395⟩,
  ⟨10227,4500,9410,82,3959569,643009623179924⟩,
  ⟨10227,4500,9412,81,4015904,647146270973008⟩,
  ⟨10227,4500,9438,81,4072238,651559836321819⟩,
  ⟨10208,4508,9465,81,4128573,658458525739752⟩,⟨10227,4500,9484,81,4184908,659402903035921⟩,
  ⟨10227,4500,9509,80,4297578,667730310889454⟩,
  ⟨10227,4500,9533,79,4410248,676098423118495⟩,
  ⟨10227,4500,9557,78,4522917,684688192899246⟩,
  ⟨10227,4500,9606,78,4635587,693348542052872⟩,
  ⟨10227,4500,9628,77,4748257,701902661890740⟩,
  ⟨9877,4642,9454,77,4973596,714297141317232⟩,
  ⟨9877,4642,9521,76,5198936,731995957581559⟩,
  ⟨9877,4642,9554,74,5424275,749356109954820⟩,
  ⟨9145,4938,9146,73,5874954,767570552715352⟩,
  ⟨9656,4731,9595,70,6100293,813099055815898⟩,⟨9656,4731,9598,70,6325633,813717910977259⟩,
  ⟨9656,4731,9696,68,6776312,849181681182455⟩]
theorem larchCellG129_ok : walk 132102 24 14 3170448 larchCellG129 = true := by decide +kernel
theorem owed5_15_132000_9_9_8358 : Contact.JointCertificate 132102 15 5 132000000000000000 9 9 75222000000000000 :=
  walked larchCellG129_ok (by decide +kernel) (by decide +kernel)

def larchCellG124 : List Step := [
  ⟨11852,4859,10419,100,2721009,884608047686280⟩,⟨11610,4723,10220,97,2932081,808269826491206⟩,
  ⟨11876,4869,10482,98,2984806,908273717511057⟩,⟨11876,4869,10484,98,3037532,908701977698036⟩,
  ⟨11776,4869,10433,97,3090257,901283437496545⟩,⟨11876,4869,10523,97,3142982,920734054196800⟩,
  ⟨11876,4869,10555,97,3195708,927644775502032⟩,
  ⟨11876,4869,10564,96,3248433,933509234547457⟩,
  ⟨11876,4869,10573,95,3301158,939502310318936⟩,
  ⟨11876,4869,10601,95,3353883,945645221748682⟩,
  ⟨11876,4869,10609,94,3406609,951592326243164⟩,
  ⟨11876,4869,10637,94,3459334,957794217190717⟩,
  ⟨11876,4869,10665,94,3512059,964015521654217⟩,
  ⟨11876,4869,10671,93,3564784,969809766963701⟩,
  ⟨11876,4869,10699,93,3617510,976068306256532⟩,
  ⟨11876,4869,10727,93,3670235,982346043720600⟩,
  ⟨11876,4869,10755,93,3722960,988642903559765⟩,
  ⟨11876,4869,10760,92,3775685,994522013682361⟩,
  ⟨11876,4869,10787,92,3828411,1000650563168274⟩,
  ⟨11876,4869,10792,91,3881136,1006721823738236⟩,
  ⟨11506,5063,10585,92,3986586,1031152754568496⟩,
  ⟨11506,5063,10640,92,4092036,1044388566114316⟩,
  ⟨11506,5063,10670,91,4197486,1057214693222707⟩,
  ⟨11506,5063,10724,91,4302937,1070378432866194⟩,
  ⟨11506,5063,10726,89,4408387,1082826131852315⟩,
  ⟨11506,5063,10780,89,4513838,1096230952293329⟩,
  ⟨11506,5063,10805,88,4619288,1108830733723865⟩,
  ⟨11158,5244,10637,88,4830189,1144452002211014⟩,
  ⟨11158,5244,10712,87,5041089,1171555085961758⟩,
  ⟨11158,5244,10785,86,5251990,1198771296679712⟩,
  ⟨11506,5063,11050,83,5462891,1208373166951953⟩,
  ⟨10424,5629,10456,84,5884692,1296466928347431⟩]
theorem larchCellG124_ok : walk 132102 19 14 2509938 larchCellG124 = true := by decide +kernel
theorem owed5_15_132000_9_4_8296 : Contact.JointCertificate 132102 15 5 132000000000000000 4 9 74664000000000000 :=
  walked larchCellG124_ok (by decide +kernel) (by decide +kernel)

def larchCellG126 : List Step := [
  ⟨11328,4644,9995,94,2991196,749555728166251⟩,
  ⟨11328,4644,10029,93,3099534,758998278581135⟩,
  ⟨11353,4617,10083,92,3207872,763825341589943⟩,
  ⟨11328,4644,10074,91,3262042,774108988676675⟩,
  ⟨11328,4644,10102,91,3316211,779417171184177⟩,
  ⟨11328,4644,10130,91,3370380,784755147534376⟩,
  ⟨11328,4644,10136,90,3424549,789540009537793⟩,
  ⟨11328,4644,10164,90,3478718,794916011538568⟩,
  ⟨11328,4644,10170,89,3532887,799878420798428⟩,
  ⟨11328,4644,10197,89,3587056,805111684083077⟩,
  ⟨11328,4644,10202,88,3641225,810052042688480⟩,
  ⟨11328,4644,10229,88,3695395,815335137712826⟩,
  ⟨11328,4644,10234,87,3749564,820454789115839⟩,
  ⟨11328,4644,10261,87,3803733,825789177511224⟩,
  ⟨11328,4644,10287,87,3857902,830941529815942⟩,
  ⟨11328,4644,10314,87,3912071,836308121024749⟩,
  ⟨11328,4644,10317,86,3966240,841291733413156⟩,
  ⟨10953,4819,10130,88,4020409,855724714233124⟩,⟨10953,4819,10132,88,4074578,856139458326958⟩,
  ⟨10953,4819,10160,87,4182916,866724362038724⟩,
  ⟨10953,4819,10188,86,4291254,877544930715373⟩,
  ⟨10953,4819,10214,85,4399592,888185657610874⟩,
  ⟨10953,4819,10240,84,4507930,899114445535032⟩,
  ⟨10953,4819,10291,84,4616269,910117935241219⟩,
  ⟨10953,4819,10315,83,4724607,920998533873941⟩,
  ⟨10603,4983,10143,83,4941283,944973060664251⟩,
  ⟨10603,4983,10183,81,5157959,967049578173569⟩,
  ⟨10953,4819,10509,80,5266297,982938032823702⟩,⟨10953,4819,10512,80,5374635,983620972759685⟩,
  ⟨9867,5328,9845,79,5807988,1031845553833104⟩,
  ⟨9867,5328,9929,76,6241340,1079041479103972⟩]
theorem larchCellG126_ok : walk 132102 21 14 2774142 larchCellG126 = true := by decide +kernel
theorem owed5_15_132000_9_6_8319 : Contact.JointCertificate 132102 15 5 132000000000000000 6 9 74871000000000000 :=
  walked larchCellG126_ok (by decide +kernel) (by decide +kernel)

def larchCellG127 : List Step := [
  ⟨11079,4534,9803,90,3126204,693998000130786⟩,
  ⟨11003,4530,9792,90,3181095,690830473983906⟩,⟨11079,4542,9862,90,3235986,706758247387441⟩,
  ⟨11079,4542,9869,89,3290877,711189131046398⟩,
  ⟨11079,4542,9896,89,3345768,715990043994175⟩,
  ⟨11079,4542,9902,88,3400659,720455974964647⟩,
  ⟨11079,4542,9930,88,3455550,725481546854580⟩,
  ⟨11079,4542,9933,87,3482995,729566647807744⟩,⟨11079,4542,9936,87,3510441,730109295737122⟩,
  ⟨11079,4542,9961,87,3537886,734639046398339⟩,⟨11079,4542,9962,87,3565332,734820521537741⟩,
  ⟨11079,4542,9987,87,3592777,739364513911183⟩,⟨11079,4542,9990,87,3620223,739910711297011⟩,
  ⟨11079,4542,9992,86,3647668,744006364643727⟩,⟨11079,4542,9994,86,3675114,744372785722522⟩,
  ⟨11079,4542,10019,86,3702559,748960408411942⟩,⟨11079,4542,10021,86,3730005,749328006259415⟩,
  ⟨11079,4541,10024,85,3784896,753448946396697⟩,
  ⟨11079,4542,10051,85,3839787,758780859073099⟩,
  ⟨11079,4542,10077,85,3894678,763613088509338⟩,
  ⟨11079,4542,10080,84,3949569,768274029213957⟩,
  ⟨11079,4542,10106,84,4004460,773152583814417⟩,
  ⟨10703,4709,9894,85,4059351,783674564116402⟩,⟨10703,4709,9896,85,4114242,784064277320126⟩,
  ⟨10703,4709,9923,84,4224024,793898521678748⟩,
  ⟨10703,4709,9949,83,4333806,803769030813548⟩,
  ⟨10703,4709,10001,83,4443588,814139273540260⟩,
  ⟨10703,4709,10025,82,4553370,823966060217902⟩,
  ⟨10703,4709,10048,81,4663152,833879718452060⟩,
  ⟨10353,4866,9905,82,4882716,853953570437726⟩,
  ⟨10353,4866,9946,80,5102280,874333398927900⟩,
  ⟨10353,4866,9982,78,5321844,894664392781643⟩,
  ⟨10703,4709,10307,77,5541408,911804261785604⟩,
  ⟨9617,5193,9636,76,5980536,948529006690454⟩,
  ⟨10131,4964,10092,73,6419664,995016556360941⟩]
theorem larchCellG127_ok : walk 132102 22 14 2906244 larchCellG127 = true := by decide +kernel
theorem owed5_15_132000_9_7_8335 : Contact.JointCertificate 132102 15 5 132000000000000000 7 9 75015000000000000 :=
  walked larchCellG127_ok (by decide +kernel) (by decide +kernel)

def larchCellG128 : List Step := [
  ⟨10817,4435,9618,88,3149778,640185752546901⟩,⟨10858,4414,9659,87,3261211,644060413303839⟩,
  ⟨10847,4443,9674,87,3316824,654713101916324⟩,⟨10842,4445,9695,87,3344630,658789616632810⟩,⟨10866,4435,9717,87,3372437,659630505400267⟩,
  ⟨10832,4448,9692,86,3400243,662333292081379⟩,⟨10842,4445,9703,86,3428050,663326981482027⟩,
  ⟨10823,4453,9713,86,3455856,667315608254771⟩,⟨10842,4445,9731,86,3483663,668048775488733⟩,
  ⟨10802,4455,9698,85,3511469,668697050147594⟩,⟨10844,4444,9737,85,3539276,672122768539548⟩,
  ⟨10802,4455,9725,85,3567082,673289537345120⟩,⟨10844,4444,9764,85,3594889,676718304084334⟩,
  ⟨10802,4455,9752,85,3622695,677897470889259⟩,⟨10847,4443,9794,85,3650502,681545956311672⟩,
  ⟨10802,4455,9756,84,3678308,682118692848272⟩,⟨10842,4445,9793,84,3706115,685501820025683⟩,
  ⟨10823,4453,9801,84,3733921,689295878338238⟩,⟨10845,4444,9822,84,3761728,690200508244237⟩,
  ⟨10823,4453,9803,83,3789534,693348904715528⟩,⟨10845,4444,9825,83,3817341,694411973289435⟩,
  ⟨10823,4453,9831,83,3845147,698227846359559⟩,⟨10842,4445,9849,83,3872954,698897444992610⟩,
  ⟨10823,4453,9857,83,3900760,702772989731983⟩,⟨10842,4445,9875,83,3928567,703437846781905⟩,
  ⟨10837,4446,9870,82,3956373,706759801293483⟩,⟨10842,4445,9877,82,3984180,707679671666422⟩,
  ⟨10842,4445,9900,82,4011986,711733857882774⟩,⟨10842,4445,9903,82,4039793,712263474301590⟩,
  ⟨10465,4605,9688,83,4095406,719503013048211⟩,⟨10465,4605,9691,83,4151019,720051099113063⟩,
  ⟨10465,4605,9717,82,4262245,729113425298147⟩,
  ⟨10465,4605,9742,81,4373471,738214196284275⟩,
  ⟨10465,4605,9793,81,4484697,747750760783141⟩,
  ⟨10465,4605,9817,80,4595923,756992268369418⟩,
  ⟨9893,4848,9478,80,4707148,769143732404660⟩,⟨9893,4848,9480,80,4818374,769541530046837⟩,
  ⟨10114,4754,9715,79,5040826,791511693628602⟩,
  ⟨10114,4754,9752,77,5263278,810322105540442⟩,
  ⟨8831,5299,8909,75,5708181,815262581708910⟩,
  ⟨9380,5065,9430,73,6153085,873858827629740⟩,
  ⟨9893,4848,9916,71,6597988,920990841174791⟩]
theorem larchCellG128_ok : walk 132102 23 14 3038346 larchCellG128 = true := by decide +kernel
theorem owed5_15_132000_9_8_8351 : Contact.JointCertificate 132102 15 5 132000000000000000 8 9 75159000000000000 :=
  walked larchCellG128_ok (by decide +kernel) (by decide +kernel)

end Pine71.Biv
end
end UnitLarchNotesG0
