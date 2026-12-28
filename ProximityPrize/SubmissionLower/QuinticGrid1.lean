import ProximityPrize.SubmissionLower.Iris7112
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 39000000
set_option maxRecDepth 54000
namespace Iris71.Geo.Radial.Quintic.Grid
def plan14 : Page := ⟨88021,28892,380000,15,15,37737396,1038,46438,2910,53,12,752,617,17605⟩
private theorem pq14_0 : plan14.DiagAudit 0 18040 146386458448083188109432060 :=
  Page.packT101_ok 820 [
    [(820,0x3b6c882006a2f9ecf3b78)],
    [(1450,0x76c500402eaeaecbfb6f),(1640,0x1db640114e57f94e2e4ecb7b6e)],
    [(1450,0x3b6c4221fc10e2d9ec8bb65),(2460,0x3b6408f2e4ff94aad3ec7fb64)],
    [(1450,0xed892000dac6ec4fb5a),(3280,0xed9119bc02e2c0ec43b59)],
    [(1450,0x1db120025ab2ec0fb4e),(4100,0x76d90a5e012953aacebffb4d)],
    [(1450,0x1db620945e0cabc7b41),(4920,0xed907ae343846295ebb7b40)],
    [(1450,0x76c80003ab7bb33),(5740,0x3b6097c009a7deb6bb31)],
    [(1450,0x1db023df935fd26beb27b22),(6560,0x3b602fc021a62eb13b20)],
    [(1450,0x76c48255c28ac7b10),(7380,0x3b6083d12ebda45eab3b0e)],
    [(1450,0xed901fdc08a5fafc),(8200,0x3b1241aa47afa)],
    [(1450,0x1db004df869ebae5),(9020,0x3b660969cfae3)],
    [(1450,0xed9020fcbb7496bacc),(9840,0x3b643aba494bac9)],
    [(1450,0x1db01a3ca3728dbaaf),(10660,0xec8148b7aab)],
    [(1450,0x1d9096e44798ee837a8e),(11480,0x76c87c74813a8a)],
    [(1450,0x3b60357959e783a69),(12300,0xed05cf2757a64)],
    [(1450,0xec411ee6b3a3e),(13120,0x3b00683a39)],
    [(1450,0x1d88dae5c7a0d),(13940,0x722593a07)],
    [(1450,0x3b08be4bb9d4),(14760,0x76447b9cd)],
    [(1450,0x3b02ee37f992),(14133,0xe833398a)],
    [(1450,0xec203943),(13313,0x1c1a793a)],
    [(1450,0x1c0378e4),(12493,0x3b0d9)],
    [(1450,0x3b000),(11673,0x705f)]] (by decide +kernel)
private theorem pq14_1 : plan14.DiagAudit 18040 22622 0 :=
  Page.packT101_ok 4582 [
    [(10853,0x7000)]] (by decide +kernel)
theorem audit14 : plan14.Audit 0 plan14.stop 146386458448083188109432060 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq14_0 pq14_1) (by decide +kernel)

def plan17 : Page := ⟨88021,28892,350000,18,18,37728696,1038,46438,2910,59,8,889,730,17605⟩
private theorem pq17_0 : plan17.DiagAudit 0 18000 140457159795429859901688576 :=
  Page.packT101_ok 1800 [
    [(1800,0x1db6d91088211a4e884936cf3b64)],
    [(1800,0xedb6c492100484536c7bb4b),(3600,0x1db6c4874e492484938c73b4a)],
    [(1800,0x76db141004824b6be7b2c),(5400,0x76db00be4a0492536bdbb2b)],
    [(1800,0x1db6c4920820a6b2fb05),(7200,0x76d9141024b6b1fb03)],
    [(1800,0xedb64082022a43ad3),(9000,0x1db64820496a33ad1)],
    [(1800,0x1db6c4825939091ba93),(10800,0xed922094907a90)],
    [(1800,0xedb020190e79ba3e),(12600,0x3b6449077fa3b)],
    [(1800,0x3b6c4104e59f9cc),(14400,0xed9105779c8)],
    [(1800,0x1db622db92d),(14493,0x7662a3927)],
    [(1800,0x1db03f),(12693,0x3b035)]] (by decide +kernel)
private theorem pq17_1 : plan17.DiagAudit 18000 22622 0 :=
  Page.packT101_ok 4622 [
    [(10893,0x800)]] (by decide +kernel)
theorem audit17 : plan17.Audit 0 plan17.stop 140457159795429859901688576 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq17_0 pq17_1) (by decide +kernel)

def plan22 : Page := ⟨88021,28892,320000,29,32,37688096,1038,46438,2910,78,24,1121,1468,11035⟩
private theorem pq22_0 : plan22.DiagAudit 0 15840 188297835803178595000750080 :=
  Page.packT101_ok 1440 [
    [(1440,0x1db1167c8f7317d26deb7bb48)],
    [(1600,0xed8347053f9aae7b2f),(2880,0xec059f257d22ceabfb2b)],
    [(1600,0xec446f213cc47aa3fb10),(4320,0x1d82f71c1c9f4ea0fb0c)],
    [(1600,0x3b0171ca074973aeb),(5760,0x3b6111c8c7a93bae6)],
    [(1600,0x3b058e3b3983e87fabd),(7200,0xec0778483bab7)],
    [(1600,0xec21f92ce75ba85),(8640,0x3b10707a7d)],
    [(1600,0xec0238c1e5f3a3e),(10080,0x76058ba34)],
    [(1600,0x3b039e42f9e4),(11520,0xec3ab9d7)],
    [(2086,0xec17395e),(12960,0x1c13395e)],
    [(14400,0x70b7)],
    [(14493,0x800)]] (by decide +kernel)
private theorem pq22_1 : plan22.DiagAudit 15840 20160 0 :=
  Page.packT101_ok 4320 [
    [(13053,0x1)]] (by decide +kernel)
private theorem pq22_2 : plan22.DiagAudit 20160 21600 0 :=
  Page.packT101_ok 1440 [
    []] (by decide +kernel)
private theorem pq22_3 : plan22.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit22 : plan22.Audit 0 plan22.stop 188297835803178595000750080 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq22_0 pq22_1) (Page.DiagAudit.append pq22_2 pq22_3)) (by decide +kernel)

def plan23 : Page := ⟨88021,28892,322500,33,36,37676496,1038,46438,2910,84,24,947,1400,9773⟩
private theorem pq23_0 : plan23.DiagAudit 0 14400 209032048592536568782089600 :=
  Page.packT101_ok 1800 [
    [(1800,0x1db0191c97732dda6deb63b3e)],
    [(1800,0x1db069e363949e6f3a31eaa7b1c),(3600,0xec455723fca1dea7bb18)],
    [(1800,0xed838f1d9cb4f69bbaf0),(5400,0x3b038e2e78a983aeb)],
    [(1800,0x1db07ae417992e893ab8),(7200,0xec0eb9284fab2)],
    [(1800,0x76c21b924e71fa6f),(9000,0x1d88fde6c7a67)],
    [(1800,0x3b096e53ba0e),(10800,0x7604c7a02)],
    [(12600,0xec207978)],
    [(14400,0x70ae)]] (by decide +kernel)
private theorem pq23_1 : plan23.DiagAudit 14400 19800 0 :=
  Page.packT101_ok 5400 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq23_2 : plan23.DiagAudit 19800 21600 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq23_3 : plan23.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit23 : plan23.Audit 0 plan23.stop 209032048592536568782089600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq23_0 pq23_1) (Page.DiagAudit.append pq23_2 pq23_3)) (by decide +kernel)

def plan25 : Page := ⟨88021,28892,329167,41,44,37653296,1038,46438,2910,94,24,972,1749,8029⟩
private theorem pq25_0 : plan25.DiagAudit 0 14400 234138061050243908630522400 :=
  Page.packT101_ok 1800 [
    [(1800,0x1db1129c14ee0a72eb57b33)],
    [(1800,0x1db1129c7cf2c1ce578a93b0f),(3600,0xed80cbe4dbbaa63b0a)],
    [(1800,0xec049f209cbbf499fae0),(5400,0x1db05ae3478a967ada)],
    [(1800,0x1d8892e447993e86baa3),(7200,0xec14782823a9c)],
    [(1800,0x76c243922e6e3a54),(9000,0x3b20687a4a)],
    [(10800,0x3b05ee4679dd)],
    [(12600,0x1c167943)],
    [(14400,0x85d)]] (by decide +kernel)
private theorem pq25_1 : plan25.DiagAudit 14400 19800 0 :=
  Page.packT101_ok 5400 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq25_2 : plan25.DiagAudit 19800 21600 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq25_3 : plan25.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit25 : plan25.Audit 0 plan25.stop 234138061050243908630522400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq25_0 pq25_1) (Page.DiagAudit.append pq25_2 pq25_3)) (by decide +kernel)

def plan27 : Page := ⟨88021,28892,378125,49,52,37630096,1038,46438,2910,108,24,890,1664,7717⟩
private theorem pq27_0 : plan27.DiagAudit 0 14400 256249628714477136181917600 :=
  Page.packT101_ok 1800 [
    [(1800,0xed81169c84706db96b17b1e)],
    [(1800,0x3b60085f2d3ce576a4baf5),(3600,0x3b601f38dde503b6a1baf1)],
    [(1800,0x76c053721bcbbf494fac2),(5400,0x1d806ee36f94913abd)],
    [(1800,0xed809ce443988e80fa81),(7200,0x76c173827c7a7a)],
    [(1800,0x76223f914e67ba2c),(9000,0x3b0261ba22)],
    [(10800,0x7643e39ad)],
    [(12600,0x1c0c390a)],
    [(14400,0x810)]] (by decide +kernel)
private theorem pq27_1 : plan27.DiagAudit 14400 19800 0 :=
  Page.packT101_ok 5400 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq27_2 : plan27.DiagAudit 19800 21600 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq27_3 : plan27.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit27 : plan27.Audit 0 plan27.stop 256249628714477136181917600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq27_0 pq27_1) (Page.DiagAudit.append pq27_2 pq27_3)) (by decide +kernel)

def plan32 : Page := ⟨88021,28892,421250,67,68,37583696,1038,46438,2910,123,24,704,1617,6288⟩
private theorem pq32_0 : plan32.DiagAudit 0 12600 335908301153874800895302400 :=
  Page.packT101_ok 1800 [
    [(1800,0xed8003eb8321c16b33b1a)],
    [(1800,0xedb113dc140e0f4f6a67af0),(3600,0x1db002ff914e5afa6a37aec)],
    [(1800,0x1db02de06ff275ccbf0967abc),(5400,0xed80a9e4238692bab5)],
    [(1800,0x3b6019b8cbe4cb99be823a78),(7200,0x1db021e233807d7a70)],
    [(9000,0x1db014e233906e623a14)],
    [(10800,0x7623d7998)],
    [(12600,0x208f8e9)]] (by decide +kernel)
private theorem pq32_1 : plan32.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq32_2 : plan32.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq32_3 : plan32.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit32 : plan32.Audit 0 plan32.stop 335908301153874800895302400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq32_0 pq32_1) (Page.DiagAudit.append pq32_2 pq32_3)) (by decide +kernel)

def plan43 : Page := ⟨88021,28892,461538,80,80,37548896,1038,46438,2910,138,24,518,1295,5770⟩
private theorem pq43_0 : plan43.DiagAudit 0 14400 344682486278160265218654720 :=
  Page.packT101_ok 1440 [
    [(1440,0x76c080453833dc22b07b0a)],
    [(1600,0x76d8119bc8af2bfc04a63ae7),(2880,0xed8103bb93ae627b6a33ae2)],
    [(1600,0x76d80191c8bf2d1c210e99babe),(4320,0x1db602678ebe4ffa2963ab8)],
    [(1600,0xed886ce307918e5c79cde8afa8b),(5760,0xed888ee3a38286ba84)],
    [(1600,0x76d80bae46b97de78fa4d),(7200,0xed80df0ffc73f273fa44)],
    [(8640,0x3b6005c39f25cb9f4)],
    [(10080,0x7623f398f)],
    [(11520,0x1c18390a)],
    [(12960,0x852)],
    [(14400,0x1)]] (by decide +kernel)
private theorem pq43_1 : plan43.DiagAudit 14400 18720 0 :=
  Page.packT101_ok 4320 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq43_2 : plan43.DiagAudit 18720 21600 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq43_3 : plan43.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit43 : plan43.Audit 0 plan43.stop 344682486278160265218654720 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq43_0 pq43_1) (Page.DiagAudit.append pq43_2 pq43_3)) (by decide +kernel)

def plan46 : Page := ⟨75000,24618,494200,1,1,39420644,1038,46438,2910,21,3,317,260,15001⟩
private theorem pq46_0 : plan46.DiagAudit 0 19220 136015487046049081962391080 :=
  Page.packT101_ok 620 [
    [(620,0xedb6c8224224921041028141128a48b2d34f1bbd3)],
    [(1240,0x1db6d8941040a08124924224a25149249a6f13bd1)],
    [(1200,0x3b6db224924924221040a0824122ca65b4f0bbd0),(1860,0x76db628208220a04221044944a4924d26f0bbd0)],
    [(1200,0x76db625041041024924924944a48b4936f03bce),(2480,0x76db0449249444ba2102492504894994da4effbce)],
    [(1200,0xedb6c8924924908840a08225149249b4ef7bcc),(2400,0x1db6c4a08208204221041128a45349a6ef7bcc),(3100,0x3b6d8a08224844221041128a45349a6ef7bcc)],
    [(1200,0x1db6c4a05105040924844928a2926624eebbca),(2400,0x3b6d9044924920924924a0912d185b4eebbca),(3720,0x76db224925024924924a0912d185b4eebbca)],
    [(1200,0x3b6d9108924921040a04a0912996936ee3bc8),(2400,0x76db125040a04205028225148b6624edfbc8),(4340,0xedb124a21044205028225148b6624edfbc8)],
    [(1200,0x76db125028140921108848245969b4ed3bc5),(2400,0xedb60822484092110892522924d44ed3bc5),(4960,0x1db62822492492110892522924d44ed3bc5)],
    [(1200,0xedb641044841040924925148b49b4ec7bc3),(2400,0x1db6c4924924124924a0894932da8ec7bc2),(5580,0x3b6c1125028124924a0894932da8ec7bc2)],
    [(1200,0x1db6c112492492102814114916d34eb7bc0),(2400,0x3b6d892820420814094496524db4eb7bc0),(6200,0x76d892510820814094496524db4eb7bc0)],
    [(1200,0x3b6d892502812484104494916d36ea7bbc),(2400,0x76db141104921041044a2924db6ea7bbc),(6820,0xedb141108921041044a2924db6ea7bbc)],
    [(1200,0x76db141041040924224948b49b6e97bb9),(2400,0xedb608904924908844a2924da8e97bb9),(7440,0x3b628908924908844a2924da8e97bb9)],
    [(1200,0xedb628844841024909045969b6e83bb5),(2400,0x1db6c8920924921109048b4da8e83bb5),(8060,0x76c5124924921109048b4da8e83bb5)],
    [(1200,0x1db6c112422414092494526946e6fbb1),(2400,0x76d9120924924908a0cb49c4e6bbb1),(8680,0xed8a24924924908a0cb49c4e6bbb1)],
    [(1200,0x76d9108924205008a0924a28e57bac),(9300,0xedb040924924224309269b6e53bac)],
    [(1200,0xedb044908840924928a69b6e3bba7),(9920,0x1db62484492420822916a28e3bba7)],
    [(1200,0x1db64110884090884896d38e1fba1),(10540,0x1db600fd841108204a0c98636e1bba1)],
    [(1200,0x3b6c4941024908144a4d46dfbb9a),(11160,0x76db12494092486126638dfbb9a)],
    [(1200,0x76db124924204924a6628dd7b93),(11780,0x1db628221041028a6638dd3b92)],
    [(1200,0x1db641040924128265b8dabb8a),(12400,0x3b6c5124921044a4a2ada7b89)],
    [(1200,0x3b6c822420482824948d77b7f),(12219,0x76d990c12110896948d73b7f)],
    [(1200,0x76d9044840840a29aad3bb73),(11599,0x1db241121041069b8d33b72)],
    [(1200,0x1db62504020424546cefb64),(10979,0x3b6c582492424628cebb64)],
    [(1200,0x3b6c8948020908b6c6fb49),(10359,0xed8a2492422946c8fb51)],
    [(1200,0x3b6db624024f7936bd02abbaed),(9739,0x3b645040925aac23b3a)],
    [(1825,0x3b6db10400002a37ad0),(9119,0xec912104136b93b1d)],
    [(2600,0xec0539000071fa0a37ad0),(8499,0xb2490836ad7af5)],
    [(2600,0xedb6c13f8ace42f96f),(7879,0x28a01149d3abe)],
    [(7259,0xb2102857a6c)],
    [(6639,0x5125e39e1)],
    [(6019,0x20938b7)]] (by decide +kernel)
private theorem pq46_1 : plan46.DiagAudit 19220 19275 0 :=
  Page.packT101_ok 55 [
    [(5399,0x1)]] (by decide +kernel)
theorem audit46 : plan46.Audit 0 plan46.stop 136015487046049081962391080 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq46_0 pq46_1) (by decide +kernel)

def plan51 : Page := ⟨75000,24618,438816,6,6,39406144,1038,46438,2910,32,3,420,345,15001⟩
private theorem pq51_0 : plan51.DiagAudit 0 18040 93576368333220295315186656 :=
  Page.packT101_ok 820 [
    [(820,0x3b6db6c8221124221040a0492494114514922e5fba8)],
    [(1450,0xedb6db044940924844840a04a0894514924e47ba2),(1640,0x1db6db640a08121108205028221848a2cb4e47ba2)],
    [(1450,0x1db6db624928140924924208208a0914924e2bb9c),(2460,0x3b6db6c82210afe8921108208844a2522cb4e2bb9c)],
    [(1450,0x76db6d8941041028124844224944a48b4e0fb96),(3280,0x1db6db208824924908844224a0c96532e0bb96)],
    [(1450,0x1db6db641044208204924224928a4596defb8f),(4100,0x76db6c8204924908921121844b2924debb8f)],
    [(1450,0x76db6c820884420492492114122932dc7b87),(4920,0xedb6c503be8924924844224928a48b4dc7b87)],
    [(1450,0x1db6db041108208124844861145a4d9fb7e),(5740,0x76db62104492422420886122926d9fb7e)],
    [(1450,0x76db62504104092484420906526d73b74),(6560,0xedb6d8a08221108205045068b4d6fb74)],
    [(1450,0xedb6d8a04a0492482814114596d3fb69),(7380,0x3b6db224a08140924a0514924d3bb69)],
    [(1450,0x3b6db608924908204844a28b4d03b5c),(8200,0xedb6c5124921121044a2924cffb5c)],
    [(1450,0xedb6cc14102810820512596cc3b4e),(9020,0x3b6db225028140924a28b6cbfb4d)],
    [(1450,0x3b6db044224204908228a6c77b3d),(9840,0xedb624a08840a04a2596c73b3d)],
    [(1450,0xedb6c112490812104834c1fb2a),(10660,0x3b6d8928841024a0c34c1bb2a)],
    [(1450,0x3b6db04490812104186bbbb14),(11480,0xedb644a0502424124bb3b13)],
    [(1450,0xedb625028105008a4b43af9),(12300,0x3b6c4944840a0524b3baf8)],
    [(1450,0x3b6d894412420122ab3ad9),(12319,0xedb22884102514aabad8)],
    [(1450,0xedb62492480820a07ab3),(11499,0x3b6c5124908229ffab2)],
    [(1450,0x3b6d912482412937a83),(10679,0x1db2411049492ba81)],
    [(1450,0xedb6c10a7e40273fa0c),(9859,0x76c51248481fa44)],
    [(2175,0xedb604005eb9bd),(9039,0x7244826bf9f4)],
    [(2600,0x1db621838b4),(8219,0x39104d7984)],
    [(7399,0x141ef8d9)]] (by decide +kernel)
private theorem pq51_1 : plan51.DiagAudit 18040 19275 0 :=
  Page.packT101_ok 1235 [
    [(6579,0x1)]] (by decide +kernel)
theorem audit51 : plan51.Audit 0 plan51.stop 93576368333220295315186656 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq51_0 pq51_1) (by decide +kernel)

def plan76 : Page := ⟨75000,24618,390969,79,79,39194444,1038,46438,2910,117,24,474,1181,4949⟩
private theorem pq76_0 : plan76.DiagAudit 0 12100 143060177706753234759110400 :=
  Page.packT101_ok 1100 [
    [(1100,0xed81153c14ce68394aa3b00)],
    [(1750,0xed8863e2e390fe5a380a07ae1),(2200,0x3b602078dce4e7a69cfadb)],
    [(1750,0x3b60065f253cc570953abb),(3300,0x76c0bb88fe3cf9290fab5)],
    [(1750,0x3b601ef8e0e51f9b1e87fa8f),(4400,0x1db035e28384833a87)],
    [(1750,0x76c07788ae3e796be787a5b),(5500,0x76c0fb8272ba51)],
    [(2302,0x3b007e20f901e60fa0f),(6600,0x3b205efa0f)],
    [(7700,0x3b6446f9be)],
    [(8800,0xec28b95a)],
    [(9900,0x200f8d8)],
    [(11000,0x827)],
    [(12100,0x1)]] (by decide +kernel)
private theorem pq76_1 : plan76.DiagAudit 12100 15400 0 :=
  Page.packT101_ok 3300 [
    [(12519,0x1)]] (by decide +kernel)
private theorem pq76_2 : plan76.DiagAudit 15400 18700 0 :=
  Page.packT101_ok 1100 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq76_3 : plan76.DiagAudit 18700 19275 0 :=
  Page.packT101_ok 575 [
    []] (by decide +kernel)
theorem audit76 : plan76.Audit 0 plan76.stop 143060177706753234759110400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq76_0 pq76_1) (Page.DiagAudit.append pq76_2 pq76_3)) (by decide +kernel)

def plan77 : Page := ⟨75000,24618,393262,80,80,39191544,1038,46438,2910,118,24,454,1138,4916⟩
private theorem pq77_0 : plan77.DiagAudit 0 12100 144023569277686727380012800 :=
  Page.packT101_ok 1100 [
    [(1100,0x76c40abe3ef94de68792a9faff)],
    [(1750,0x76c0479177c88f2d3ce272a03adf),(2200,0x3b6055c0dee4eb889cbad9)],
    [(1750,0x1db00e1c667255cc57094faba),(3300,0x76c0c3891e3d38490bab3)],
    [(1750,0x3b621f78e1e51f9b1e87ba8e),(4400,0xed81bf143c8af682fa85)],
    [(1750,0x76c07f88be3e796be783a59),(5500,0x3b607fc943e723a4f)],
    [(2335,0x3b007e20b8ffe603a0d),(6600,0x1d90e7e5e7a0d)],
    [(7700,0x3b624679bc)],
    [(8800,0xec283957)],
    [(9900,0x70d4)],
    [(11000,0x822)],
    [(12100,0x1)]] (by decide +kernel)
private theorem pq77_1 : plan77.DiagAudit 12100 15400 0 :=
  Page.packT101_ok 3300 [
    [(12519,0x1)]] (by decide +kernel)
private theorem pq77_2 : plan77.DiagAudit 15400 18700 0 :=
  Page.packT101_ok 1100 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq77_3 : plan77.DiagAudit 18700 19275 0 :=
  Page.packT101_ok 575 [
    []] (by decide +kernel)
theorem audit77 : plan77.Audit 0 plan77.stop 144023569277686727380012800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq77_0 pq77_1) (Page.DiagAudit.append pq77_2 pq77_3)) (by decide +kernel)

def plan81 : Page := ⟨52000,17068,327876,2,2,41717451,1038,46438,2910,17,3,281,230,10401⟩
private theorem pq81_0 : plan81.DiagAudit 0 12880 17889166408861231985691960 :=
  Page.packT101_ok 460 [
    [(460,0xedb608924840924a0cb514aea3bbe)],
    [(920,0x1db624928108204a25a4e38e93bbc)],
    [(1250,0x3b6c4941024220a28b4dd6e83bb9),(1380,0x76d8944208204a25a6a48e83bb9)],
    [(1250,0x3b6d8a0882492112596e38e73bb6),(1840,0xed8941121040a25a4e48e73bb6)],
    [(1250,0x76d9044840924848a6dc8e63bb3),(2300,0xedb14422482822534e46e5fbb3)],
    [(1250,0xedb20890812492526a48e4fbaf),(2760,0x1db62892110820ca6dcae4fbaf)],
    [(1250,0x1db64484420112524dd8e3bbab),(3220,0x3b62512110814524e4ae3bbab)],
    [(1250,0x3b628908824844b4a4ae27ba7),(3680,0x76c504420814196dd8e23ba7)],
    [(1250,0x3b6c5044201108a4e3ae0fba3),(4140,0x76d9208204928a4e4ae0bba2)],
    [(1250,0x76d9040a0102896a48df3b9e),(4600,0xed8a2502484516a58defb9d)],
    [(1250,0xed8924924124a4dcadd7b98),(5060,0x1db308921028a31d8dd3b98)],
    [(1250,0x1db22422090894dcadb7b92),(5520,0x1db225028c2f4506dd8db3b92)],
    [(1250,0x3b625024824a2dcad93b8b),(5980,0x76cc22420514abad8fb8b)],
    [(1250,0x3b6c884410506648d6bb84),(6440,0xecc24022114a4ad67b83)],
    [(1250,0x76d892412422a3ad3fb7b),(6900,0x1d992492112e3ad3bb7b)],
    [(1250,0x76c114397a01049bad0fb72),(7360,0x1d8a2490826a30eed0bb71)],
    [(1250,0x1db224824209bacd7b67),(7820,0x3b628840945d8ccfb66)],
    [(1250,0x3b62820090ccac97b5a),(8280,0x76c8921045cac8fb59)],
    [(1250,0x76c8904809aac4bb4b),(8740,0xed91248454ac43b4a)],
    [(1250,0xed910482146bf3b3a),(8329,0x3b14102548bebb39)],
    [(1250,0x1db304104aab8fb25),(7869,0x7644204c8b83b24)],
    [(1250,0x3b64480118b13b0c),(7409,0xec8920b8b07b0b)],
    [(1250,0x3b62412bbca4a7baed),(6949,0x1d984034a6baec)],
    [(1475,0xec49209c149abac4),(6489,0x7140949abac4)],
    [(6029,0x7664128b3a90)],
    [(5569,0x1cc82763a48)],
    [(5109,0xa057b9df)],
    [(2600,0x1),(4649,0x225b933)]] (by decide +kernel)
private theorem pq81_1 : plan81.DiagAudit 12880 13364 0 :=
  Page.packT101_ok 484 [
    [(4189,0x1)]] (by decide +kernel)
theorem audit81 : plan81.Audit 0 plan81.stop 17889166408861231985691960 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq81_0 pq81_1) (by decide +kernel)

def plan87 : Page := ⟨52000,17068,299815,8,8,41700051,1038,46438,2910,24,3,395,325,10401⟩
private theorem pq87_0 : plan87.DiagAudit 0 12300 14485051373986851452701524 :=
  Page.packT101_ok 820 [
    [(820,0x1db6d912422482804492524938e03b98)],
    [(1450,0x76db64814092420494122d36dd3b8f),(1640,0x1db6c504492492110c96946dcfb8e)],
    [(1450,0x1db6d904104090812894cc6d9bb83),(2460,0x76db22492492484514d36d97b83)],
    [(1450,0x76db14110500820512d36d5bb76),(3280,0x1db661124924221865c4d57b76)],
    [(1450,0x1db6c5028121024945b6d13b67),(4100,0x76d8928908128245b6d0fb67)],
    [(1450,0x76db224220908148b8cbfb55),(4920,0x1db64112492106544cb7b55)],
    [(1450,0x1db6c892412414526c57b40),(5740,0x76c9124841048b8c53b3f)],
    [(1450,0x76d8a08124124b6bdfb26),(6560,0x1db22502492598bd7b25)],
    [(1450,0xedb2088211c0e8a4b4bb07),(7380,0x3b6449450ba24a6b43b06)],
    [(1450,0x76d892410496a97adf),(8200,0x1db22492434a8bade)],
    [(1450,0x1db628024129b3aae),(8869,0x7649008229a7aad)],
    [(1450,0x76d890410893a6e),(8049,0x1d994084883a6c)],
    [(1450,0xedb12490f2717a18),(7229,0xe64826ffa16)],
    [(6409,0xed9a04db99b)],
    [(5589,0x1c17f8db)]] (by decide +kernel)
private theorem pq87_1 : plan87.DiagAudit 12300 13364 0 :=
  Page.packT101_ok 1064 [
    [(4769,0x1)]] (by decide +kernel)
theorem audit87 : plan87.Audit 0 plan87.stop 14485051373986851452701524 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq87_0 pq87_1) (by decide +kernel)

def plan91 : Page := ⟨52000,17068,277661,12,12,41688451,1038,46438,2910,25,6,535,439,10401⟩
private theorem pq91_0 : plan91.DiagAudit 0 12300 15839261807672250432631344 :=
  Page.packT101_ok 820 [
    [(820,0x76c112097ae8336b34edafb9b)],
    [(1450,0xed8a20104b6b83b20ed6fb90),(1640,0x1db328108b6b6bb1ded6bb90)],
    [(1450,0x3b64412014eb09ed2bb84),(2460,0x76cca01072b05ed23b83)],
    [(1450,0x3b62810094a93aefecd7b75),(3280,0xed8a0806eaeaeccfb74)],
    [(1450,0x76c5020c6f4a2d0ec77b64),(4100,0x1d9204949dfacbec6bb63)],
    [(1450,0x1d8920a9f262adec07b4f),(4920,0x764812a2a6ebf7b4e)],
    [(1450,0x7640801a83eb7fb36),(5740,0x7628956ed27beb6fb35)],
    [(1450,0x1db0001aadbb17),(6560,0xec822ebda49eacbb16)],
    [(1450,0x1db01a3c14a17af2),(7380,0x3b2449ba89ffaef)],
    [(1450,0x3b6038b82927ac2),(8200,0xec81490bac0)],
    [(1450,0x1db072e3d3978e7fba86),(8869,0x39807d7a83)],
    [(1450,0xec1d7909e67fa38),(8049,0x71064fa33)],
    [(1450,0x3b076e4879cf),(7229,0xe24479c9)],
    [(6409,0xec15f931)],
    [(5589,0x841)]] (by decide +kernel)
private theorem pq91_1 : plan91.DiagAudit 12300 13364 0 :=
  Page.packT101_ok 1064 [
    [(4769,0x1)]] (by decide +kernel)
theorem audit91 : plan91.Audit 0 plan91.stop 15839261807672250432631344 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq91_0 pq91_1) (by decide +kernel)

def plan100 : Page := ⟨52000,17068,194461,41,48,41584051,1038,46438,2910,56,12,528,947,4743⟩
private theorem pq100_0 : plan100.DiagAudit 0 7700 16326320709646955890053600 :=
  Page.packT101_ok 1100 [
    [(1100,0xedb103878307c2ab5bb27)],
    [(1750,0x3b6046b7062786a8baff),(2200,0x1db220a8a63afb)],
    [(1750,0x3b620647257cc872987acb),(3300,0x768016957ac6)],
    [(1750,0xed80b6e49b998e83ba87),(4400,0xed8047ffa80)],
    [(1750,0x1db01de27791fe68fa2d),(5500,0x3b2063fa24)],
    [(6600,0x7623df9a6)],
    [(7700,0x1c06b8f0)]] (by decide +kernel)
private theorem pq100_1 : plan100.DiagAudit 7700 11000 0 :=
  Page.packT101_ok 3300 [
    [(9369,0x1)]] (by decide +kernel)
private theorem pq100_2 : plan100.DiagAudit 11000 13200 0 :=
  Page.packT101_ok 1100 [
    [],
    []] (by decide +kernel)
private theorem pq100_3 : plan100.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    []] (by decide +kernel)
theorem audit100 : plan100.Audit 0 plan100.stop 16326320709646955890053600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq100_0 pq100_1) (Page.DiagAudit.append pq100_2 pq100_3)) (by decide +kernel)

def plan104 : Page := ⟨52000,17068,253292,69,72,41514451,1038,46438,2910,74,12,439,1023,3671⟩
private theorem pq104_0 : plan104.DiagAudit 0 7700 21939424557099091606819200 :=
  Page.packT101_ok 1100 [
    [(1100,0x3b6c48a8e49470016b07b05)],
    [(1750,0xedb100897069392a27ad6),(2200,0x76d9204969ffad2)],
    [(1750,0x3b64053f051f80913a9b),(3300,0xedb208bcf68dfa95)],
    [(1750,0x3b6c00d3e4bb98ce7b3a4e),(4400,0x76c88276fa47)],
    [(2480,0x3b6003c377258f9df),(5500,0x3b1258f9df)],
    [(6600,0x7642fb950)],
    [(7700,0x707f)]] (by decide +kernel)
private theorem pq104_1 : plan104.DiagAudit 7700 11000 0 :=
  Page.packT101_ok 3300 [
    [(9369,0x1)]] (by decide +kernel)
private theorem pq104_2 : plan104.DiagAudit 11000 13200 0 :=
  Page.packT101_ok 1100 [
    [],
    []] (by decide +kernel)
private theorem pq104_3 : plan104.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    []] (by decide +kernel)
theorem audit104 : plan104.Audit 0 plan104.stop 21939424557099091606819200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq104_0 pq104_1) (Page.DiagAudit.append pq104_2 pq104_3)) (by decide +kernel)

def plan105 : Page := ⟨52000,17068,261528,73,76,41502851,1038,46438,2910,76,12,365,867,3583⟩
private theorem pq105_0 : plan105.DiagAudit 0 7700 23423686838419202987097600 :=
  Page.packT101_ok 1100 [
    [(1100,0x76db10000016b0bb04)],
    [(1750,0x3b6c080477963e4faf4a2fad6),(2200,0x76d8a2096a03ad1)],
    [(1750,0xedb102cf829fccff0917a9a),(3300,0x1db321048e3a94)],
    [(1750,0x1db605dc0dce4d7990e7b7a4d),(4400,0x76c502773a45)],
    [(5500,0x76c00f925939dd)],
    [(6600,0x7662ff94d)],
    [(7700,0x707b)]] (by decide +kernel)
private theorem pq105_1 : plan105.DiagAudit 7700 11000 0 :=
  Page.packT101_ok 3300 [
    [(9369,0x1)]] (by decide +kernel)
private theorem pq105_2 : plan105.DiagAudit 11000 13200 0 :=
  Page.packT101_ok 1100 [
    [],
    []] (by decide +kernel)
private theorem pq105_3 : plan105.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    []] (by decide +kernel)
theorem audit105 : plan105.Audit 0 plan105.stop 23423686838419202987097600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq105_0 pq105_1) (Page.DiagAudit.append pq105_2 pq105_3)) (by decide +kernel)

def plan111 : Page := ⟨37000,12145,222788,3,4,45513207,1038,46438,2910,13,3,281,231,7401⟩
private theorem pq111_0 : plan111.DiagAudit 0 8990 2800364589258816656440500 :=
  Page.packT101_ok 290 [
    [(290,0x1db240920925292b61ee2fbaf)],
    [(580,0x1db625008109276b5bee1bbac)],
    [(870,0x3b644920909192b55ee0bba9)],
    [(850,0x3b644840908a7634eedf7ba5),(1160,0x3b628924845b8c67b4dedf3ba5)],
    [(850,0x3b62884513a05192b47eddfba1),(1450,0x764884412946c43b46eddbba1)],
    [(850,0x1db140a261c92538c2bb40edc7b9d),(1740,0x76c4a04925aac1fb3eedc3b9d)],
    [(850,0x76c9020908b8c03b38edafb99),(2030,0xec51242092abf7b36edabb98)],
    [(850,0x76c822020528bd7b2fed93b94),(2320,0xed894092538bcbb2ded8fb94)],
    [(850,0xed8a04108a8babb26ed77b8f),(2610,0x3b244905172b23ed73b8e)],
    [(850,0xed8a08024a8b7bb1ced57b89),(2900,0x3b624924272b19ed53b89)],
    [(850,0x3b644824152b11ed37b83),(3190,0x764502495630eed33b83)],
    [(850,0x3b624904152305ed13b7d),(3480,0x3b62820134afbb03ed0fb7c)],
    [(850,0x76c500414eaf9ecebb75),(3770,0xec904024eaf6ece7b75)],
    [(850,0xec492014aaebecbfb6e),(4060,0x1d892486aae8ecbbb6d)],
    [(850,0xed890412dadcec93b65),(4350,0x1d992414aad9ec8bb64)],
    [(850,0xec821f5c90daccec5fb5b),(4640,0x3b24084dac8ec57b5b)],
    [(850,0x1db22494724dac23b51),(4930,0x3b24412a2b6ec1bb50)],
    [(850,0x3b124025aa7ebe7b45),(5220,0x7628129aa2ebdbb44)],
    [(850,0xecc0044ab9fb38),(5510,0xe65124e85ab93b37)],
    [(850,0xecc800b8b4fb29),(5800,0xec8125a74eb43b27)],
    [(850,0x1d882028af7b18),(6090,0x1c9021a59eaebb16)],
    [(850,0x1db02018a93b04),(6056,0x3b220a8a83b03)],
    [(850,0x1d911d9c16a23aee),(5766,0x764418a13aed)],
    [(850,0x3b0248b849a3ad5),(5476,0xe801698fad3)],
    [(850,0x3b123af8290fab7),(5186,0x1c4868f7ab4)],
    [(850,0x7620917085ba92),(4896,0x1cc9083fa90)],
    [(1025,0x3b044e31f94ee763a5b),(4606,0x3900763a63)],
    [(4316,0x3b02653a2a)],
    [(4026,0xe24f39e1)],
    [(3736,0x1630f97d)],
    [(3446,0x203b8ea)]] (by decide +kernel)
private theorem pq111_1 : plan111.DiagAudit 8990 9509 0 :=
  Page.packT101_ok 519 [
    [(3156,0x1)]] (by decide +kernel)
theorem audit111 : plan111.Audit 0 plan111.stop 2800364589258816656440500 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq111_0 pq111_1) (by decide +kernel)

def plan117 : Page := ⟨37000,12145,151328,17,20,45466807,1038,46438,2910,24,3,409,336,7401⟩
private theorem pq117_0 : plan117.DiagAudit 0 6820 1599317050314898216828800 :=
  Page.packT101_ok 620 [
    [(620,0x1db6d912490804092934cbfb56)],
    [(1240,0x76db64812100812534c57b40)],
    [(1200,0x1db6d9044120908a6bdbb25),(1860,0x76db14812492528bd3b24)],
    [(1200,0x76db624204120b2b47b06),(2480,0x3b6c892484132b3bb05)],
    [(1200,0x1db6d902410424a97adf),(3100,0xedb12492116a8bade)],
    [(1200,0x76db624100929c3ab1),(3720,0x3b665024869b3aaf)],
    [(1200,0x1db6c482567928bfa77),(4340,0xed9124908a7a75)],
    [(1200,0x76d9104a07077ba2f),(4960,0x3b62812763a2c)],
    [(1200,0x3b6c4805e79d3),(5580,0xed9025c79d0)],
    [(1200,0x76d9091e3db95d),(6200,0x3b403af958)],
    [(1200,0x3b6c11f8bf),(5946,0x1c0e38b9)]] (by decide +kernel)
private theorem pq117_1 : plan117.DiagAudit 6820 8060 0 :=
  Page.packT101_ok 1240 [
    [(5326,0x1db000)]] (by decide +kernel)
private theorem pq117_2 : plan117.DiagAudit 8060 9509 0 :=
  Page.packT101_ok 1449 [
    [(4086,0x1)]] (by decide +kernel)
theorem audit117 : plan117.Audit 0 plan117.stop 1599317050314898216828800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq117_0 (Page.DiagAudit.append pq117_1 pq117_2)) (by decide +kernel)

def plan135 : Page := ⟨88021,28892,507500,8,8,36819041,1038,46614,2847,40,12,1211,994,17605⟩
private theorem pq135_0 : plan135.DiagAudit 0 21600 265262642600173688411114400 :=
  Page.packT101_ok 1440 [
    [(1440,0x1d91249872138bbfb35edd3baa)],
    [(1600,0x1db140133bd2ab63b22ed9fba1),(2880,0x3b604138e528b47b1fed97ba1)],
    [(1600,0x3b6286872036af7b0ded5fb98),(4320,0x3b242d3906e128adbb09ed57b97)],
    [(1600,0xed8820cc752af5ed1bb8c),(5760,0xec48cfe436a5faf0ed0fb8b)],
    [(1600,0x1db020129f7adaecc7b7e),(7200,0x1d8090e4169d3ad4ecbbb7e)],
    [(1600,0x1d986fe497f26ab9ec63b6e),(8640,0x3b048e806933ab3ec57b6d)],
    [(1600,0x762477f02a94ebefb5b),(10080,0x1d980aa8cebdfb59)],
    [(1600,0xec40307da67eb63b43),(11520,0x39205a5eeb53b41)],
    [(1600,0x1d80279ca32eabbb25),(12960,0x399247da27eaa3b23)],
    [(1600,0x3b063e0b5fa9ebaff),(14400,0xe6323aa9cbafc)],
    [(1600,0xec087748e3ace),(14493,0x38868bbaca)],
    [(1600,0xec25f93be78ba8c),(13053,0x710757a87)],
    [(1600,0x3b060e4879eb),(11613,0x7090e573a2a)],
    [(2600,0x3b0f9),(10173,0x1c2a399d)],
    [(8733,0x8a7)]] (by decide +kernel)
private theorem pq135_1 : plan135.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    [(7293,0x1)]] (by decide +kernel)
theorem audit135 : plan135.Audit 0 plan135.stop 265262642600173688411114400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq135_0 pq135_1) (by decide +kernel)

def plan143 : Page := ⟨88021,28892,370000,16,16,36795841,1038,46614,2847,55,24,1335,1095,17605⟩
private theorem pq143_0 : plan143.DiagAudit 0 17600 179976293474500853863645440 :=
  Page.packT101_ok 1100 [
    [(1100,0x1d88d6e1271ebefb76)],
    [(1750,0x1c0537267d254eb97b69),(2200,0x1d8407223da44eb7bb67)],
    [(1750,0x1d839f20dca34eb37b5b),(3300,0x1d82471c3ca22eb17b58)],
    [(1750,0x1d80d4e5c3a10eacbb4b),(4400,0x38057157c9fdeaa7b48)],
    [(1750,0x3b09de5079e9ea53b38),(5500,0x760dfc1d3ea27b35)],
    [(1750,0x3b05fe4339bde9cbb22),(6600,0x702be39b9a5e99bb1e)],
    [(1750,0xe033c68f8933b09),(7700,0xec29b971e8fbb05)],
    [(1750,0x1d847f2883aec),(8800,0x708843ae7)],
    [(1750,0x1c10b916e7bbaca),(9900,0x734773ac4)],
    [(1750,0x3b0cde6d3aa2),(11000,0x70a5e67fa9b)],
    [(1750,0x7079e5cba73),(12100,0xe0567a6a)],
    [(1750,0x7014e48fa3a),(13200,0x1c41ba30)],
    [(1750,0x1c31b9f6),(14300,0x1c28b9e9)],
    [(1750,0x1c14f9a2),(14593,0x209b992)],
    [(1750,0x713a),(13493,0x7126)],
    [(1750,0x70b4),(12393,0x89a)]] (by decide +kernel)
private theorem pq143_1 : plan143.DiagAudit 17600 22622 0 :=
  Page.packT101_ok 5022 [
    [(11293,0x800)]] (by decide +kernel)
theorem audit143 : plan143.Audit 0 plan143.stop 179976293474500853863645440 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq143_0 pq143_1) (by decide +kernel)

def plan147 : Page := ⟨88021,28892,320000,21,22,36778441,1038,46614,2847,65,24,1176,1114,15239⟩
private theorem pq147_0 : plan147.DiagAudit 0 17280 165127621518634080365641728 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b60ddc7472c9da65eb97b5b)],
    [(1600,0xec052f253ca39eb0fb45),(2880,0x1d83f720fda27eaebb42)],
    [(1600,0xec1638e5e5d3a07ea73b2c),(4320,0x3b017dd1f2ea47b28)],
    [(1600,0x7612fc98789bbb0c),(5760,0x3b068e4279b4e987b08)],
    [(1600,0x76077c70f08e3ae7),(7200,0x1c00f868a3ae1)],
    [(1600,0xec20f93ae7dfab8),(8640,0x720793ab1)],
    [(1600,0x1c0438dbe6a7a7e),(10080,0x3b0b0e64ba76)],
    [(1600,0x7065e527a36),(11520,0xe24b7a2b)],
    [(1600,0xec3479da),(12960,0x1c2b79cc)],
    [(1600,0x1c0cf962),(14400,0x1c007950)],
    [(1600,0x70c0),(14493,0x70a6)],
    [(13053,0x800)]] (by decide +kernel)
private theorem pq147_1 : plan147.DiagAudit 17280 22622 0 :=
  Page.packT101_ok 5342 [
    [(11613,0x1)]] (by decide +kernel)
theorem audit147 : plan147.Audit 0 plan147.stop 165127621518634080365641728 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq147_0 pq147_1) (by decide +kernel)

def plan150 : Page := ⟨88021,28892,320000,29,32,36749441,1038,46614,2847,78,24,1175,1537,11035⟩
private theorem pq150_0 : plan150.DiagAudit 0 16200 208356322663672998987340800 :=
  Page.packT101_ok 1800 [
    [(1800,0x1db1185c95f32fd275eb93b4c)],
    [(1800,0x76c06bf297c23ceadfb2c),(3600,0xec054f245d228eab3b29)],
    [(1800,0xed838f1e1cb9789ffb04),(5400,0x1d81cf17fc1dee9c7aff)],
    [(1800,0x3b6105c88728e7ad0),(7200,0xec10f868a3aca)],
    [(1800,0x76c25b939e783a8d),(9000,0x3b0072fa85)],
    [(1800,0x3b0b1e5bba33),(10800,0x3b07ee54ba28)],
    [(1800,0xec3579b8),(12600,0xec2bf9a9)],
    [(14400,0x3b0f3)],
    [(14493,0x800)]] (by decide +kernel)
private theorem pq150_1 : plan150.DiagAudit 16200 21600 0 :=
  Page.packT101_ok 5400 [
    [(12693,0x1)]] (by decide +kernel)
private theorem pq150_2 : plan150.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit150 : plan150.Audit 0 plan150.stop 208356322663672998987340800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq150_0 (Page.DiagAudit.append pq150_1 pq150_2)) (by decide +kernel)

def plan151 : Page := ⟨88021,28892,322500,33,36,36737841,1038,46614,2847,84,24,1183,1749,9773⟩
private theorem pq151_0 : plan151.DiagAudit 0 14400 217231942068247991220345600 :=
  Page.packT101_ok 1800 [
    [(1800,0x1d8873e09df343d275eb7fb43)],
    [(1800,0x7601e78e6e5578aac3b21),(3600,0x76c05cf259ca26ea97b1d)],
    [(1800,0xec440f1f5cbaf69dbaf6),(5400,0x3b049e3238a9a3af1)],
    [(1800,0x3b0115c89708bbabf),(7200,0xec12f92873ab9)],
    [(1800,0x76c25b931e74ba77),(9000,0x3b106f3a6f)],
    [(1800,0x1db0a5e56ba17),(10800,0x7604f7a0b)],
    [(12600,0xec23f983)],
    [(14400,0x70bc)]] (by decide +kernel)
private theorem pq151_1 : plan151.DiagAudit 14400 19800 0 :=
  Page.packT101_ok 5400 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq151_2 : plan151.DiagAudit 19800 21600 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq151_3 : plan151.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit151 : plan151.Audit 0 plan151.stop 217231942068247991220345600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq151_0 pq151_1) (Page.DiagAudit.append pq151_2 pq151_3)) (by decide +kernel)

def plan152 : Page := ⟨88021,28892,325833,37,40,36726241,1038,46614,2847,89,24,1170,1918,8807⟩
private theorem pq152_0 : plan152.DiagAudit 0 15000 262219148200556146464823200 :=
  Page.packT101_ok 2500 [
    [(2100,0x1db003b394ce6bbaab77b3e),(2500,0x3b602ef91fe9a67eb53b3a)],
    [(2100,0x76c19f8d3e50784a63b0b),(5000,0xec09f89ae0a0dea33b06)],
    [(2100,0x3b0165c98f08efac3),(7500,0xed8868ababc)],
    [(2100,0x76c20f91be6e3a5b),(10000,0x1d90f1e683a51)],
    [(12500,0xec3539af)],
    [(15000,0x70a2)]] (by decide +kernel)
private theorem pq152_1 : plan152.DiagAudit 15000 20000 0 :=
  Page.packT101_ok 5000 [
    [(13893,0x1)]] (by decide +kernel)
private theorem pq152_2 : plan152.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq152_3 : plan152.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit152 : plan152.Audit 0 plan152.stop 262219148200556146464823200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq152_0 pq152_1) (Page.DiagAudit.append pq152_2 pq152_3)) (by decide +kernel)

def plan186 : Page := ⟨75000,24618,374911,13,13,38916516,1038,46614,2847,39,12,1157,950,15001⟩
private theorem pq186_0 : plan186.DiagAudit 0 18000 106879447901115453854160000 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b628109e418acbb05ed4bb95)],
    [(1800,0x1d980006a0badeecd7b83),(3600,0x1d816f21089dfad7eccbb81)],
    [(1800,0x1db0246790923aafec47b6b),(5400,0xecc12aaa6ec37b69)],
    [(1800,0x7622d7922e1a74eb93b4c),(7200,0x1d9109a69eb7bb4a)],
    [(1800,0xec059f25dca2aeaa7b23),(9000,0x399223da1dea8bb21)],
    [(1800,0x3b0161c9e76973aeb),(10800,0x1d80a94fae8)],
    [(1800,0xe22af94ee7d3a9d),(12600,0x7027a3a99)],
    [(1800,0x3b0a0e58fa2c),(12019,0x707fe547a25)],
    [(1800,0x1c21f97e),(10219,0x1c1af973)],
    [(2600,0x800),(8419,0x833)]] (by decide +kernel)
private theorem pq186_1 : plan186.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    [(6619,0x1)]] (by decide +kernel)
theorem audit186 : plan186.Audit 0 plan186.stop 106879447901115453854160000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq186_0 pq186_1) (by decide +kernel)

def plan193 : Page := ⟨75000,24618,272662,29,32,38861416,1038,46614,2847,66,24,1249,1636,9403⟩
private theorem pq193_0 : plan193.DiagAudit 0 12600 97459915257589197948652800 :=
  Page.packT101_ok 1800 [
    [(1800,0x7606fc5af26bc23eeb17b45)],
    [(1800,0x1d82271a3cb07aa2fb1e),(3600,0x1c01789ae4df9d9e9f7b19)],
    [(1800,0x3b055e3d7998e903aea),(5400,0xe01dc60788bbae3)],
    [(1800,0xec1af922e783aa4),(7200,0x712727a9b)],
    [(1800,0x3b087e587a43),(9000,0xe0507a37)],
    [(1800,0xec2c39bb),(10800,0x1c20b9a9)],
    [(12600,0x70d2)]] (by decide +kernel)
private theorem pq193_1 : plan193.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(12019,0x1)]] (by decide +kernel)
private theorem pq193_2 : plan193.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit193 : plan193.Audit 0 plan193.stop 97459915257589197948652800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq193_0 (Page.DiagAudit.append pq193_1 pq193_2)) (by decide +kernel)

def plan194 : Page := ⟨75000,24618,274792,33,40,38838216,1038,46614,2847,72,24,834,1234,8328⟩
private theorem pq194_0 : plan194.DiagAudit 0 13200 102391848807909571979481600 :=
  Page.packT101_ok 1100 [
    [(1100,0x76007872c9c256eb47b45)],
    [(1750,0x7602c392be6a7a2beabfb2e),(2200,0xed83d71f7d213ea8bb29)],
    [(1750,0x1d833f1d5cb876a1fb12),(3300,0x1d8147167c9dee9e3b0d)],
    [(1750,0x1d809713fc9772967af1),(4400,0x760bfc7e7a923aeb)],
    [(1750,0x3b048e38b980e88fac9),(5500,0x3b0483bac1)],
    [(1750,0xec223932e78ba98),(6600,0x3b1272ba8f)],
    [(1750,0xec06f8d6e657a5d),(7700,0x3b09fe5dfa51)],
    [(1750,0x3b064e4dfa13),(8800,0xe244ba05)],
    [(2223,0xec2979a3),(9900,0x1c24b9a3)],
    [(11000,0x3b125)],
    [(12100,0x7077)],
    [(12519,0x1)]] (by decide +kernel)
private theorem pq194_1 : plan194.DiagAudit 13200 16500 0 :=
  Page.packT101_ok 3300 [
    [(11419,0x1)]] (by decide +kernel)
private theorem pq194_2 : plan194.DiagAudit 16500 18700 0 :=
  Page.packT101_ok 1100 [
    [],
    []] (by decide +kernel)
private theorem pq194_3 : plan194.DiagAudit 18700 19275 0 :=
  Page.packT101_ok 575 [
    []] (by decide +kernel)
theorem audit194 : plan194.Audit 0 plan194.stop 102391848807909571979481600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq194_0 pq194_1) (Page.DiagAudit.append pq194_2 pq194_3)) (by decide +kernel)

def plan195 : Page := ⟨75000,24618,280473,41,48,38815016,1038,46614,2847,80,24,696,1251,6841⟩
private theorem pq195_0 : plan195.DiagAudit 0 11520 121174729605566189706424320 :=
  Page.packT101_ok 1440 [
    [(1440,0x1db0155c89f2fdca5eeb3fb3b)],
    [(1600,0x3b609bc5ff267cd578a83b19),(2880,0x7602bc46720bca0aea4bb15)],
    [(1600,0xed82df1b3cacf499faef),(4320,0x1d80e7145c957a95bae9)],
    [(1600,0x3b06be3e398ae883ab9),(5760,0x7604dc5ef682fab1)],
    [(1600,0xec1ff920e71fa74),(7200,0x3b206b3a69)],
    [(1960,0x3b087e517a0b),(8640,0x7604c7a0a)],
    [(10080,0xec22f989)],
    [(11520,0x70cf)]] (by decide +kernel)
private theorem pq195_1 : plan195.DiagAudit 11520 15840 0 :=
  Page.packT101_ok 4320 [
    [(13099,0x1)]] (by decide +kernel)
private theorem pq195_2 : plan195.DiagAudit 15840 18720 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq195_3 : plan195.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit195 : plan195.Audit 0 plan195.stop 121174729605566189706424320 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq195_0 pq195_1) (Page.DiagAudit.append pq195_2 pq195_3)) (by decide +kernel)

def plan198 : Page := ⟨75000,24618,339763,61,64,38768616,1038,46614,2847,99,24,741,1636,5570⟩
private theorem pq198_0 : plan198.DiagAudit 0 10800 158023785241095455738880000 :=
  Page.packT101_ok 1800 [
    [(1800,0xed888be39393fe67396affb1f)],
    [(1800,0x3b00e7c6bf27bcd372a03aee),(3600,0xec0d389de423989c7ae8)],
    [(1800,0x76c1578c7e4ef9b3e8bfaad),(5400,0x3b009e20f8486faa5)],
    [(1800,0x3b02ce2c3937e70fa55),(7200,0x3b106a7a4a)],
    [(9000,0x7604339cb)],
    [(10800,0x1c08b90f)]] (by decide +kernel)
private theorem pq198_1 : plan198.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq198_2 : plan198.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq198_3 : plan198.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit198 : plan198.Audit 0 plan198.stop 158023785241095455738880000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq198_0 pq198_1) (Page.DiagAudit.append pq198_2 pq198_3)) (by decide +kernel)

def plan208 : Page := ⟨52000,17068,342646,1,1,40828628,1038,46614,2847,15,6,712,584,10401⟩
private theorem pq208_0 : plan208.DiagAudit 0 13120 23856364247387173337273808 :=
  Page.packT101_ok 820 [
    [(820,0x1d892404e2e4ecabb6aee87bcd)],
    [(1450,0x1d912020aad4ec77b60ee6fbc9),(1640,0x3b1409122cfec6bb5eee6bbc9)],
    [(1450,0x3b12402dac1ec3bb55ee4fbc5),(2460,0x3b30492a2bcec2fb53ee4bbc5)],
    [(1450,0x7624820dabf7b49ee2fbc1),(3280,0x762490a2a7ebebb46ee2bbc0)],
    [(1450,0x7644025a95ebabb3aee07bbb),(4100,0xe4812628feb9bb38ee03bbb)],
    [(1450,0xe4410527beb57b2aeddbbb5),(4920,0xec5022274eb43b27edd7bb5)],
    [(1450,0x1d91002aaf3b17eda7bae),(5740,0x1c9105254eadbb13eda3bad)],
    [(1450,0x3b1008aa7fb00ed6bba5),(6560,0x72249aa63afced63ba4)],
    [(1450,0x39804fba49f3ae5ed1fb9a),(7380,0xe44269d3ae0ed13b99)],
    [(1450,0x7304078494fac4ecbfb8c),(8200,0x1c494927abeecb3b8b)],
    [(1450,0x1c412eeaa9bec47b7a),(8869,0x1d002853a94ec3bb79)],
    [(1450,0x1d88dbe1266ebabb62),(8049,0x7222a5deb97b60)],
    [(1450,0x3b01fbc220ead3b40),(7229,0xe25213eab7b3d)],
    [(1775,0x7059e3ff9aae973b08),(6409,0x163eb9aae973b08)],
    [(5589,0xb0767aae)],
    [(2600,0x70e8),(4769,0x23579f1)]] (by decide +kernel)
private theorem pq208_1 : plan208.DiagAudit 13120 13364 0 :=
  Page.packT101_ok 244 [
    [(3949,0x1)]] (by decide +kernel)
theorem audit208 : plan208.Audit 0 plan208.stop 23856364247387173337273808 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq208_0 pq208_1) (by decide +kernel)

def plan222 : Page := ⟨52000,17068,212677,17,18,40779328,1038,46614,2847,34,12,895,734,10401⟩
private theorem pq222_0 : plan222.DiagAudit 0 9840 11097245818331798753817984 :=
  Page.packT101_ok 820 [
    [(820,0x76227f913e127aebcbb5f)],
    [(1450,0xec17782abd254eb53b4c),(1640,0x3b205a46eb37b4a)],
    [(1450,0xec44b7235c229eacfb36),(2460,0x7605219eaabb33)],
    [(1450,0xec12b8d7e59b9f7ea33b1b),(3280,0xe441e5ea0bb18)],
    [(1450,0x76115c91f697bafb),(4100,0xec41aae94faf7)],
    [(1450,0x76035b97de8a3ad5),(4920,0x1d857f686fad0)],
    [(1450,0xec1eb930e7a7aa6),(5740,0x710767aa1)],
    [(1450,0x1c0338d3e677a6e),(6560,0x70b0e62ba66)],
    [(1450,0x7063e50ba27),(7380,0xe24aba1e)],
    [(1450,0xec3439cf),(8200,0x1c2cb9c4)],
    [(1450,0x1c0f395e),(8869,0x2057950)],
    [(1450,0x70cb),(8049,0x70b7)]] (by decide +kernel)
private theorem pq222_1 : plan222.DiagAudit 9840 11480 0 :=
  Page.packT101_ok 1640 [
    [(7229,0x7000)]] (by decide +kernel)
private theorem pq222_2 : plan222.DiagAudit 11480 13364 0 :=
  Page.packT101_ok 1884 [
    [(5589,0x1)]] (by decide +kernel)
theorem audit222 : plan222.Audit 0 plan222.stop 11097245818331798753817984 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq222_0 (Page.DiagAudit.append pq222_1 pq222_2)) (by decide +kernel)

def plan231 : Page := ⟨52000,17068,244430,65,68,40634328,1038,46614,2847,71,24,543,1227,3761⟩
private theorem pq231_0 : plan231.DiagAudit 0 8200 24398116634474618483598720 :=
  Page.packT101_ok 820 [
    [(820,0x1d839f1e5cbaf6a27b13)],
    [(1450,0x1d8127159c9bf2977af3),(1640,0x760d3c7e7891baeb)],
    [(1450,0x3b05be3bf989e8a7acd),(2460,0xe017c557483fac4)],
    [(1450,0xec273941e7b7a9f),(3280,0xec127908e737a94)],
    [(1450,0xec0e38ebe697a68),(4100,0x7605ffa59)],
    [(1790,0x3b06ce4eba14),(4920,0xe4483a11)],
    [(5740,0xec2a79b7)],
    [(6560,0x2033943)],
    [(7380,0x8a8)],
    [(8200,0x1)]] (by decide +kernel)
private theorem pq231_1 : plan231.DiagAudit 8200 10660 0 :=
  Page.packT101_ok 2460 [
    [(8869,0x1)]] (by decide +kernel)
private theorem pq231_2 : plan231.DiagAudit 10660 13120 0 :=
  Page.packT101_ok 820 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq231_3 : plan231.DiagAudit 13120 13364 0 :=
  Page.packT101_ok 244 [
    []] (by decide +kernel)
theorem audit231 : plan231.Audit 0 plan231.stop 24398116634474618483598720 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq231_0 pq231_1) (Page.DiagAudit.append pq231_2 pq231_3)) (by decide +kernel)

def plan235 : Page := ⟨52000,17068,271072,79,80,40599528,1038,46614,2847,81,16,366,909,3432⟩
private theorem pq235_0 : plan235.DiagAudit 0 7700 25250274284405827686092800 :=
  Page.packT101_ok 1100 [
    [(1100,0xed81165c151e68f86a93af9)],
    [(1750,0xed825f141c7bf2a1cd5f29a7ac9),(2200,0x1db049e41696bac3)],
    [(1750,0x3b6055c0ece53f9b6e883a8c),(3300,0xecc04837a84)],
    [(1750,0x1db06ee37394ee70fa3d),(4400,0x1da026afa32)],
    [(5500,0x3b644af9c6)],
    [(6600,0xec1eb932)],
    [(7700,0x858)]] (by decide +kernel)
private theorem pq235_1 : plan235.DiagAudit 7700 11000 0 :=
  Page.packT101_ok 3300 [
    [(9369,0x1)]] (by decide +kernel)
private theorem pq235_2 : plan235.DiagAudit 11000 13200 0 :=
  Page.packT101_ok 1100 [
    [],
    []] (by decide +kernel)
private theorem pq235_3 : plan235.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    []] (by decide +kernel)
theorem audit235 : plan235.Audit 0 plan235.stop 25250274284405827686092800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq235_0 pq235_1) (Page.DiagAudit.append pq235_2 pq235_3)) (by decide +kernel)

def plan236 : Page := ⟨52000,17068,274253,81,90,49018430,1038,46614,2847,82,12,569,1435,3386⟩
private theorem pq236_0 : plan236.DiagAudit 0 7200 23579413390801143526832640 :=
  Page.packT101_ok 1440 [
    [(1440,0x1db60847f242f80737a0a67ade)],
    [(1600,0x1db620117e4d67291fa96),(2880,0xedb144848eba90)],
    [(1600,0x3b6c43f7049f97ee75fa33),(4320,0x76c50071ba2c)],
    [(5760,0x1db2248f99c)],
    [(7200,0x1c0a78c3)]] (by decide +kernel)
private theorem pq236_1 : plan236.DiagAudit 7200 11520 0 :=
  Page.packT101_ok 4320 [
    [(9869,0x1)]] (by decide +kernel)
private theorem pq236_2 : plan236.DiagAudit 11520 12960 0 :=
  Page.packT101_ok 1440 [
    []] (by decide +kernel)
private theorem pq236_3 : plan236.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    []] (by decide +kernel)
theorem audit236 : plan236.Audit 0 plan236.stop 23579413390801143526832640 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq236_0 pq236_1) (Page.DiagAudit.append pq236_2 pq236_3)) (by decide +kernel)

def plan258 : Page := ⟨88021,28892,530000,3,3,36833541,1038,48254,2760,30,12,1771,1453,17605⟩
private theorem pq258_0 : plan258.DiagAudit 0 22500 338081843384895706741047600 :=
  Page.packT101_ok 2500 [
    [(2100,0x1d9120b4f462b5ec17b4fee43bc5),(2500,0x399159c90aaaeec03b4cee3fbc4)],
    [(2100,0x76241305d3ab93b37ee03bbc),(5000,0x710b9c829284eb7fb34edffbbb)],
    [(2100,0xec480125deaf7b18edb3bb0),(7500,0x1d8a24dcbaadbb15edabbb0)],
    [(2100,0x38a1d5c08a2faf2ed47ba1),(10000,0x7620a6a0baeded3fba1)],
    [(2100,0x7200b1f492fabfecb7b8d),(12500,0xe24a678903ab8ecabb8c)],
    [(2100,0x1d88f2e2279ebebb6e),(15000,0x390279ba70ebd7b6d)],
    [(2100,0x380e6e5efa13eab7b3e),(13893,0xe61205ea97b3b)],
    [(2100,0x1c05c768abae3),(11393,0x716877ae2)],
    [(8893,0x23cfa0d)]] (by decide +kernel)
private theorem pq258_1 : plan258.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    [(6393,0x1)]] (by decide +kernel)
theorem audit258 : plan258.Audit 0 plan258.stop 338081843384895706741047600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq258_0 pq258_1) (by decide +kernel)

def plan283 : Page := ⟨88021,28892,378125,49,52,36691441,1038,48254,2760,108,48,1006,1881,7717⟩
private theorem pq283_0 : plan283.DiagAudit 0 14400 322197977281338948641690880 :=
  Page.packT101_ok 1440 [
    [(1440,0x76105c91f69ebb27)],
    [(1600,0x7032e37f991e933b09),(2880,0x7003e2df96fe8c7aff)],
    [(1600,0xec24394fe85bae5),(4320,0x1c187927e7dbad9)],
    [(1600,0x1c0cf901e75fab9),(5760,0x3b0d2e6cbaab)],
    [(1600,0x70a5e637a83),(7200,0x706ce57fa72)],
    [(1600,0x7034e4cba40),(8640,0xec3eba2b)],
    [(2524,0x1c26b9d1),(10080,0x1c1df9d1)],
    [(11520,0x715e)],
    [(12960,0x8c1)],
    [(14400,0x1)]] (by decide +kernel)
private theorem pq283_1 : plan283.DiagAudit 14400 18720 0 :=
  Page.packT101_ok 4320 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq283_2 : plan283.DiagAudit 18720 21600 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq283_3 : plan283.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit283 : plan283.Audit 0 plan283.stop 322197977281338948641690880 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq283_0 pq283_1) (Page.DiagAudit.append pq283_2 pq283_3)) (by decide +kernel)

def plan286 : Page := ⟨88021,28892,398750,61,64,36656641,1038,48254,2760,116,48,754,1664,6537⟩
private theorem pq286_0 : plan286.DiagAudit 0 13200 385457725911777363926769600 :=
  Page.packT101_ok 1100 [
    [(1100,0x381d7191cadf6a4bb2e)],
    [(1750,0x76121c95729c7b18),(2200,0x7062e4079a7e95bb0f)],
    [(1750,0x7052e3cf99be92fafe),(3300,0x701de317974e8b7af4)],
    [(1750,0x700be2db966e887ae1),(4400,0xec20b93ae7fbad5)],
    [(1750,0xec1c392be7c3abe),(5500,0x1c0d38f9e723ab0)],
    [(1750,0x1c0838e7e6e3a95),(6600,0x3b0ade62ba85)],
    [(1814,0x3b097e5dba64),(7700,0x7051e50ba51)],
    [(8800,0x7006e407a14)],
    [(9900,0x1c2139ca)],
    [(11000,0x200b96e)],
    [(12100,0x8fb)],
    [(13200,0x863)]] (by decide +kernel)
private theorem pq286_1 : plan286.DiagAudit 13200 15400 0 :=
  Page.packT101_ok 2200 [
    [(15400,0x1)]] (by decide +kernel)
private theorem pq286_2 : plan286.DiagAudit 15400 18700 0 :=
  Page.packT101_ok 3300 [
    [(13493,0x1)]] (by decide +kernel)
private theorem pq286_3 : plan286.DiagAudit 18700 22000 0 :=
  Page.packT101_ok 1100 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq286_4 : plan286.DiagAudit 22000 22622 0 :=
  Page.packT101_ok 622 [
    []] (by decide +kernel)
theorem audit286 : plan286.Audit 0 plan286.stop 385457725911777363926769600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq286_0 pq286_1) (Page.DiagAudit.append pq286_2 (Page.DiagAudit.append pq286_3 pq286_4))) (by decide +kernel)

def plan294 : Page := ⟨88021,28892,448077,75,75,36624741,1038,48254,2760,132,24,775,1875,5975⟩
private theorem pq294_0 : plan294.DiagAudit 0 12600 377543375283292218891050400 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b604023bcb0f07bfa4b37b16)],
    [(1800,0xed80043b834fcfb76a6baeb),(3600,0x1db0127c12fe5ffa8a37ae6)],
    [(1800,0x1db002a78fbe0d37296bab6),(5400,0x3b601c78c7e47fa2927aaf)],
    [(1800,0x3b6221f8e3e50b9a4e827a71),(7200,0x1db044e29b907d3a68)],
    [(9000,0x1db023e24b904e61ba0a)],
    [(10800,0x7643cb98c)],
    [(12600,0x20738d8)]] (by decide +kernel)
private theorem pq294_1 : plan294.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq294_2 : plan294.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq294_3 : plan294.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit294 : plan294.Audit 0 plan294.stop 377543375283292218891050400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq294_0 pq294_1) (Page.DiagAudit.append pq294_2 pq294_3)) (by decide +kernel)

def plan319 : Page := ⟨75000,24618,272662,21,24,38884616,1038,48254,2760,55,24,1382,1311,12984⟩
private theorem pq319_0 : plan319.DiagAudit 0 15840 86036488386460610154301440 :=
  Page.packT101_ok 1440 [
    [(1440,0x1d844722dca3deb4fb5d)],
    [(1600,0xec0c38c9e597a05eaa7b44),(2880,0x3b09ce4fb9ecea73b40)],
    [(1600,0x760dfc8bfa9dbb24),(4320,0x7038e3a79a6e99bb1f)],
    [(1600,0x1c05df28e7afc),(5760,0xec20b952e89baf5)],
    [(1600,0x1c12b919e7bbac9),(7200,0x70075bac1)],
    [(1600,0x3b0a4e647a87),(8640,0xe05cfa7c)],
    [(1600,0x700ee46fa31),(10080,0x1c3d3a23)],
    [(1600,0x1c1fb9be),(11520,0x1c1279ab)],
    [(1600,0x711e),(12960,0x7103)],
    [(1600,0x7034),(11659,0x80c)],
    [(10219,0x800)]] (by decide +kernel)
private theorem pq319_1 : plan319.DiagAudit 15840 19275 0 :=
  Page.packT101_ok 3435 [
    [(8779,0x1)]] (by decide +kernel)
theorem audit319 : plan319.Audit 0 plan319.stop 86036488386460610154301440 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq319_0 pq319_1) (by decide +kernel)

def plan327 : Page := ⟨75000,24618,352544,65,68,38757016,1038,48254,2760,102,24,609,1383,5424⟩
private theorem pq327_0 : plan327.DiagAudit 0 10800 171253684315621846237939200 :=
  Page.packT101_ok 1800 [
    [(1800,0xed80a4e3e7950e6ab96b0bb1e)],
    [(1800,0x1db1119c75f29bcd976a13aed),(3600,0xed80b3e467a69cfae7)],
    [(1800,0xed83671b3ca4708cfaac),(5400,0x1d811712dc887687baa4)],
    [(1800,0x3b041e303941e723a54),(7200,0x1db126b3a48)],
    [(9000,0x76443f9c8)],
    [(10800,0x209390a)]] (by decide +kernel)
private theorem pq327_1 : plan327.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq327_2 : plan327.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq327_3 : plan327.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit327 : plan327.Audit 0 plan327.stop 171253684315621846237939200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq327_0 pq327_1) (Page.DiagAudit.append pq327_2 pq327_3)) (by decide +kernel)

def plan338 : Page := ⟨52000,17068,313107,3,3,40822828,1038,48254,2760,18,8,1047,859,10401⟩
private theorem pq338_0 : plan338.DiagAudit 0 12600 23231157277426205785344000 :=
  Page.packT101_ok 1800 [
    [(1800,0x1cc1277caab13b22eddbbb9)],
    [(1800,0x72001aa57afded77bac),(3600,0x76409aa37af9ed6fbac)],
    [(1800,0x3911edcb576963aceecf7b9a),(5400,0x1c41693bac8ecebb9a)],
    [(1800,0xec07ff2823a8eec3fb81),(7200,0x39007eba86ec2fb80)],
    [(1800,0x70205d233eb33b59),(9000,0xe41a27eb1bb58)],
    [(1800,0xe07bc78f8983b16),(8069,0x1834b993e95bb13)],
    [(6269,0xe05ffa81)]] (by decide +kernel)
private theorem pq338_1 : plan338.DiagAudit 12600 13364 260014204198956287232 :=
  Page.packT101_ok 764 [
    [(4469,0x86f)]] (by decide +kernel)
theorem audit338 : plan338.Audit 0 plan338.stop 23231417291630404741631232 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq338_0 pq338_1) (by decide +kernel)

def plan340 : Page := ⟨52000,17068,307199,5,5,40817028,1038,48254,2760,21,12,1078,884,10401⟩
private theorem pq340_0 : plan340.DiagAudit 0 12960 22041147566864016931484160 :=
  Page.packT101_ok 1440 [
    [(1440,0xec487f28a3ab6ecefba9)],
    [(1600,0x1c062707cba8bec7fb9b),(2880,0x398278ba82ec6fb9a)],
    [(1600,0x7021de258ebf3b8a),(4320,0xe42a4cebdbb88)],
    [(1600,0x76163ca19eb3fb73),(5760,0xe11dd20aeb23b71)],
    [(1600,0x703ce4079c9ea57b54),(7200,0x2c1b7ea33b51)],
    [(1600,0x1c207961e91fb27),(8640,0x4149e8efb24)],
    [(1600,0x70d1e767ae4),(8429,0xe671fadf)],
    [(1600,0x1c4bba75),(6989,0x1c443a6b)],
    [(5549,0x7180)]] (by decide +kernel)
private theorem pq340_1 : plan340.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit340 : plan340.Audit 0 plan340.stop 22041147566864016931484160 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq340_0 pq340_1) (by decide +kernel)

def plan347 : Page := ⟨52000,17068,277661,12,12,40796728,1038,48254,2760,25,12,1139,934,10401⟩
private theorem pq347_0 : plan347.DiagAudit 0 12960 21226342026887079337739520 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b01a1ca574917ac3ece7b9e)],
    [(1600,0x760ddc79f0813a8fec57b8a),(2880,0x39027c3a83ec43b89)],
    [(1600,0x3b023dd24eeb9fb71),(4320,0xe41a3feb83b6f)],
    [(1600,0x390abe54b9fdeaafb4e),(5760,0x1c01eaea8bb4b)],
    [(1600,0xe02bc6a7a96fb1d),(7200,0x1c2b397ce93fb19)],
    [(1600,0x1c0ab90ae7bbad7),(8640,0xe4777ad1)],
    [(1600,0x7042e54ba6b),(8429,0x124e3a62)],
    [(1600,0x1c16f9bb),(6989,0x20bb9ab)],
    [(5549,0x83e)]] (by decide +kernel)
private theorem pq347_1 : plan347.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit347 : plan347.Audit 0 plan347.stop 21226342026887079337739520 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq347_0 pq347_1) (by decide +kernel)

def plan351 : Page := ⟨52000,17068,200861,19,20,40773528,1038,48254,2760,36,12,1261,1034,10401⟩
private theorem pq351_0 : plan351.DiagAudit 0 10800 13507008533549045674473600 :=
  Page.packT101_ok 1800 [
    [(1800,0x76229f917e1274eba7b55)],
    [(1800,0x76022390ae63ba15ea7bb22),(3600,0x3b31c3d203ea53b1f)],
    [(1800,0x760bfc7cf28dbad7),(5400,0x39868a3ad2)],
    [(1800,0x1c08b8dfe67fa66),(7200,0xe062fa5e)],
    [(1800,0xec2df9b0),(9000,0x1c2579a3)],
    [(1800,0x706e),(8069,0x855)]] (by decide +kernel)
private theorem pq351_1 : plan351.DiagAudit 10800 13364 0 :=
  Page.packT101_ok 2564 [
    [(6269,0x1)]] (by decide +kernel)
theorem audit351 : plan351.Audit 0 plan351.stop 13507008533549045674473600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq351_0 pq351_1) (by decide +kernel)

def plan359 : Page := ⟨52000,17068,244430,65,68,40634328,1038,48254,2760,71,16,479,1084,3761⟩
private theorem pq359_0 : plan359.DiagAudit 0 7200 26400666816774374182410240 :=
  Page.packT101_ok 1440 [
    [(1440,0xed825703cb948e68388adbb11)],
    [(1600,0x1d80870343932e65f9ffe9a7ad5),(2880,0xec06b882e8b5f8967ace)],
    [(1600,0xed80a2e453989e80fa81),(4320,0x1d8847b7a77)],
    [(2160,0xec0db8c4e5579fb),(5760,0x7305579fb)],
    [(7200,0x1c1c7940)]] (by decide +kernel)
private theorem pq359_1 : plan359.DiagAudit 7200 11520 0 :=
  Page.packT101_ok 4320 [
    [(9869,0x1)]] (by decide +kernel)
private theorem pq359_2 : plan359.DiagAudit 11520 12960 0 :=
  Page.packT101_ok 1440 [
    []] (by decide +kernel)
private theorem pq359_3 : plan359.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    []] (by decide +kernel)
theorem audit359 : plan359.Audit 0 plan359.stop 26400666816774374182410240 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq359_0 pq359_1) (Page.DiagAudit.append pq359_2 pq359_3)) (by decide +kernel)

def plan362 : Page := ⟨52000,17068,267891,77,78,40605328,1038,48254,2760,79,24,516,1267,3480⟩
private theorem pq362_0 : plan362.DiagAudit 0 8200 26143220534021476765212960 :=
  Page.packT101_ok 820 [
    [(820,0x76045c4af215cc172a07b02)],
    [(1450,0xec1278c6e5179cae953ae0),(1640,0x76109c85f88f3ad7)],
    [(1450,0x3b077e3ff98ce883ab8),(2460,0xe053c5df280faad)],
    [(1450,0x7019e2b7944e78ba88),(3280,0xec16f907e703a7b)],
    [(1450,0xec12f8efe667a4d),(4100,0x3b0a5e5c3a3d)],
    [(2071,0x3b05ce4739f2),(4920,0xe243f9f2)],
    [(5740,0x1c253993)],
    [(6560,0x7118)],
    [(7380,0x873)],
    [(8200,0x1)]] (by decide +kernel)
private theorem pq362_1 : plan362.DiagAudit 8200 10660 0 :=
  Page.packT101_ok 2460 [
    [(8869,0x1)]] (by decide +kernel)
private theorem pq362_2 : plan362.DiagAudit 10660 13120 0 :=
  Page.packT101_ok 820 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq362_3 : plan362.DiagAudit 13120 13364 0 :=
  Page.packT101_ok 244 [
    []] (by decide +kernel)
theorem audit362 : plan362.Audit 0 plan362.stop 26143220534021476765212960 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq362_0 pq362_1) (Page.DiagAudit.append pq362_2 pq362_3)) (by decide +kernel)

def plan367 : Page := ⟨37000,12145,222788,3,4,45043879,1038,48254,2760,13,6,964,792,7401⟩
private theorem pq367_0 : plan367.DiagAudit 0 8800 3843098104746068360148000 :=
  Page.packT101_ok 1100 [
    [(1100,0x3b2001aa7bb05ed8fbb0)],
    [(1750,0x3b314fc069c3ae2ed2fba3),(2200,0xe840a99fadced27ba3)],
    [(1750,0x76209ef28dfab5ecb3b93),(3300,0x1cc828b3aafeca7b92)],
    [(1750,0xe037f967e7c7a7dec13b7c),(4400,0x391078fa74ec03b7b)],
    [(1750,0x3833f1fdd233eb3bb5c),(5500,0x125227eb23b5a)],
    [(1750,0x706fe4779cdea03b2d),(6600,0x241bde9e3b2a)],
    [(1750,0x383572833ae0),(5546,0x867ffadc)],
    [(4446,0x104a7a49)]] (by decide +kernel)
private theorem pq367_1 : plan367.DiagAudit 8800 9509 253833743730518009856 :=
  Page.packT101_ok 709 [
    [(3346,0x8a8)]] (by decide +kernel)
theorem audit367 : plan367.Audit 0 plan367.stop 3843351938489798878157856 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq367_0 pq367_1) (by decide +kernel)

def plan370 : Page := ⟨37000,12145,212279,9,10,45026479,1038,48254,2760,17,6,935,768,7401⟩
private theorem pq370_0 : plan370.DiagAudit 0 8640 3814159366447186344359160 :=
  Page.packT101_ok 1440 [
    [(1440,0xec8823bc94a5faf5ed2fb96)],
    [(1600,0xec0006ab5ec77b79),(2880,0xe64148f7aaeec67b78)],
    [(1600,0x1d80eae4a5eeb6fb4f),(4320,0x7205a54eb5bb4d)],
    [(1600,0x7017bca7f89e7b0c),(5760,0x1c49d4e9c7b09)],
    [(1600,0x1c1c7927e783a9c),(6386,0x8274fa98)],
    [(1600,0xec34b9cd),(4946,0x22e79c3)]] (by decide +kernel)
private theorem pq370_1 : plan370.DiagAudit 8640 9509 0 :=
  Page.packT101_ok 869 [
    [(3506,0x1)]] (by decide +kernel)
theorem audit370 : plan370.Audit 0 plan370.stop 3814159366447186344359160 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq370_0 pq370_1) (by decide +kernel)

def plan379 : Page := ⟨37000,12145,164779,57,64,44869879,1038,48254,2760,48,12,486,1021,2891⟩
private theorem pq379_0 : plan379.DiagAudit 0 5500 4250773016165616638768400 :=
  Page.packT101_ok 1100 [
    [(1100,0x3b6025b8f8e57384a63b02)],
    [(1750,0xed83571b7ca7f0907abd),(2200,0xe488e768bbab6)],
    [(1750,0x3b02de2cf93ce727a5c),(3300,0x3b206bfa51)],
    [(2160,0x3b04be3e79bd),(4400,0x143e39bd)],
    [(5500,0x70d3)]] (by decide +kernel)
private theorem pq379_1 : plan379.DiagAudit 5500 7700 0 :=
  Page.packT101_ok 2200 [
    [(6646,0x1)]] (by decide +kernel)
private theorem pq379_2 : plan379.DiagAudit 7700 8800 0 :=
  Page.packT101_ok 1100 [
    []] (by decide +kernel)
private theorem pq379_3 : plan379.DiagAudit 8800 9509 0 :=
  Page.packT101_ok 709 [
    []] (by decide +kernel)
theorem audit379 : plan379.Audit 0 plan379.stop 4250773016165616638768400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq379_0 pq379_1) (Page.DiagAudit.append pq379_2 pq379_3)) (by decide +kernel)

def plan412 : Page := ⟨88021,28892,388000,53,56,36679841,1467,48284,3000,112,48,458,903,7321⟩
private theorem pq412_0 : plan412.DiagAudit 0 15000 416721397932904098027244800 :=
  Page.packT101_ok 2500 [
    [(2100,0x76121c97789f7b25),(2500,0xe0b5c807899bb1e)],
    [(2100,0xec2c7968e8a3aec),(5000,0x1c1d7935e82bae2)],
    [(2100,0x1c02f8dee6dfa9d),(7500,0x7099e63fa8e)],
    [(2280,0x7016e45ba25),(10000,0x1c38fa15)],
    [(12500,0x715c)],
    [(15000,0x81f)]] (by decide +kernel)
private theorem pq412_1 : plan412.DiagAudit 15000 20000 0 :=
  Page.packT101_ok 5000 [
    [(13893,0x1)]] (by decide +kernel)
private theorem pq412_2 : plan412.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq412_3 : plan412.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit412 : plan412.Audit 0 plan412.stop 416721397932904098027244800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq412_0 pq412_1) (Page.DiagAudit.append pq412_2 pq412_3)) (by decide +kernel)

def plan418 : Page := ⟨88021,28892,436250,71,71,36636341,1467,48284,3000,127,48,385,903,6145⟩
private theorem pq418_0 : plan418.DiagAudit 0 12500 515304705675460943013309600 :=
  Page.packT101_ok 2500 [
    [(2100,0x1d824f1a3caf74a23b1e),(2500,0x3807f13fc99789cbb17)],
    [(2100,0x3b048e39b989e8d3ae3),(5000,0x7006e2b7958e85fad9)],
    [(2100,0x1c123902e713a91),(7500,0x3b0bee673a82)],
    [(10000,0x7007e3dba03)],
    [(12500,0x7140)]] (by decide +kernel)
private theorem pq418_1 : plan418.DiagAudit 12500 20000 0 :=
  Page.packT101_ok 7500 [
    [(16393,0x1)]] (by decide +kernel)
private theorem pq418_2 : plan418.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq418_3 : plan418.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit418 : plan418.Audit 0 plan418.stop 515304705675460943013309600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq418_0 pq418_1) (Page.DiagAudit.append pq418_2 pq418_3)) (by decide +kernel)

def plan419 : Page := ⟨88021,28892,440000,72,72,36633441,1467,48284,3000,128,48,382,903,6112⟩
private theorem pq419_0 : plan419.DiagAudit 0 12500 522458071015817685881971200 :=
  Page.packT101_ok 2500 [
    [(2100,0x1d826f1abcb0f6a27b1e),(2500,0x380a7147c9a7a9cfb16)],
    [(2100,0x3b04de3a798be8d7ae3),(5000,0x700ae2c3959e85fad8)],
    [(2100,0x1c12f904e717a90),(7500,0x3b0c1e673a81)],
    [(10000,0x7008e3d7a02)],
    [(12500,0x713e)]] (by decide +kernel)
private theorem pq419_1 : plan419.DiagAudit 12500 20000 0 :=
  Page.packT101_ok 7500 [
    [(16393,0x1)]] (by decide +kernel)
private theorem pq419_2 : plan419.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq419_3 : plan419.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit419 : plan419.Audit 0 plan419.stop 522458071015817685881971200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq419_0 pq419_1) (Page.DiagAudit.append pq419_2 pq419_3)) (by decide +kernel)

def plan424 : Page := ⟨88021,28892,453462,77,77,36618941,1467,48284,3000,134,48,295,723,5890⟩
private theorem pq424_0 : plan424.DiagAudit 0 12500 544263484229745506382588000 :=
  Page.packT101_ok 2500 [
    [(2100,0x1d82ff1c5cb4f2a1fb18),(2500,0x3813f161c9ef89c7b10)],
    [(2100,0x3b05be3cb98ee8cfadb),(5000,0x7019e2e795de857ad1)],
    [(2100,0xec157907e70ba86),(7500,0x1c0178c4e667a77)],
    [(10000,0xec3ab9f5)],
    [(12500,0x712c)]] (by decide +kernel)
private theorem pq424_1 : plan424.DiagAudit 12500 17500 0 :=
  Page.packT101_ok 5000 [
    [(16393,0x1)]] (by decide +kernel)
private theorem pq424_2 : plan424.DiagAudit 17500 22500 0 :=
  Page.packT101_ok 2500 [
    [],
    []] (by decide +kernel)
private theorem pq424_3 : plan424.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit424 : plan424.Audit 0 plan424.stop 544263484229745506382588000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq424_0 pq424_1) (Page.DiagAudit.append pq424_2 pq424_3)) (by decide +kernel)

def plan426 : Page := ⟨88021,28892,458846,79,79,36613141,1467,48284,3000,137,48,243,602,5809⟩
private theorem pq426_0 : plan426.DiagAudit 0 12500 547366283500150629388140000 :=
  Page.packT101_ok 2500 [
    [(2100,0x1d831f1cbcb574a17b14),(2500,0x3815f167c9f749bbb0c)],
    [(2100,0x3b05ee3cf98de8c3ad6),(5000,0x701ce2eb95ce847acb)],
    [(2100,0xec15b905e6fba80),(7500,0x1c01b8c2e657a70)],
    [(10000,0xec3939ec)],
    [(12500,0x7121)]] (by decide +kernel)
private theorem pq426_1 : plan426.DiagAudit 12500 17500 0 :=
  Page.packT101_ok 5000 [
    [(16393,0x1)]] (by decide +kernel)
private theorem pq426_2 : plan426.DiagAudit 17500 22500 0 :=
  Page.packT101_ok 2500 [
    [],
    []] (by decide +kernel)
private theorem pq426_3 : plan426.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit426 : plan426.Audit 0 plan426.stop 547366283500150629388140000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq426_0 pq426_1) (Page.DiagAudit.append pq426_2 pq426_3)) (by decide +kernel)

def plan447 : Page := ⟨75000,24618,272662,21,24,38884616,1467,48284,3000,55,24,590,560,12984⟩
private theorem pq447_0 : plan447.DiagAudit 0 15000 104122336923188014087584000 :=
  Page.packT101_ok 2500 [
    [(2100,0x1d841f225c23beb4bb5d),(2500,0x1d823f1c7da27eb23b5a)],
    [(2100,0x3b083e4a79d4ea0fb2d),(5000,0x1c41b9e9d7b28)],
    [(2100,0xec20f949e85bae5),(7500,0x70680bade)],
    [(2100,0x7084e5e3a76),(10000,0x704ce56fa6c)],
    [(2100,0x1c2139c4),(12500,0x1c1539b2)],
    [(2100,0x7084),(12119,0x865)]] (by decide +kernel)
private theorem pq447_1 : plan447.DiagAudit 15000 19275 0 :=
  Page.packT101_ok 4275 [
    [(9619,0x1)]] (by decide +kernel)
theorem audit447 : plan447.Audit 0 plan447.stop 104122336923188014087584000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq447_0 pq447_1) (by decide +kernel)

def plan458 : Page := ⟨75000,24618,381793,75,76,38733816,1467,48284,3000,112,48,255,616,5091⟩
private theorem pq458_0 : plan458.DiagAudit 0 10800 226667150314281107648582400 :=
  Page.packT101_ok 1800 [
    [(1800,0x760d5c85f298bb12)],
    [(1800,0xec27f957e863ae0),(3600,0x1c18f923e7d3ad3)],
    [(1800,0x1c05f8e4e6eba9d),(5400,0x70a2e633a8c)],
    [(2110,0x7041e4d7a3a),(7200,0xec413a2c)],
    [(9000,0x1c1179a6)],
    [(10800,0x8df)]] (by decide +kernel)
private theorem pq458_1 : plan458.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq458_2 : plan458.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq458_3 : plan458.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit458 : plan458.Audit 0 plan458.stop 226667150314281107648582400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq458_0 pq458_1) (Page.DiagAudit.append pq458_2 pq458_3)) (by decide +kernel)

def plan471 : Page := ⟨52000,17068,299815,8,8,40808328,1467,48284,3000,24,24,416,341,10401⟩
private theorem pq471_0 : plan471.DiagAudit 0 12960 27144666599077457685043200 :=
  Page.packT101_ok 1440 [
    [(1440,0x1c28f9a8eacfb9c)],
    [(1600,0x211f962ea13b8b),(2880,0x4944e9dbb89)],
    [(1600,0x710ee92bb75),(4320,0x70eae8ebb71)],
    [(1600,0x70a7e80bb57),(5760,0x87be7bbb53)],
    [(1600,0x824e6a3b2f),(7200,0x1c63bb29)],
    [(1600,0x1c4c7af6),(8640,0x243baed)],
    [(1600,0x222faa0),(8429,0x2163a93)],
    [(1600,0x7215),(6989,0x9ff)],
    [(5549,0x8da)]] (by decide +kernel)
private theorem pq471_1 : plan471.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit471 : plan471.Audit 0 plan471.stop 27144666599077457685043200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq471_0 pq471_1) (by decide +kernel)

def plan476 : Page := ⟨52000,17068,259938,13,14,40790928,1467,48284,3000,27,24,591,485,10401⟩
private theorem pq476_0 : plan476.DiagAudit 0 11520 24976135388825937060249600 :=
  Page.packT101_ok 1440 [
    [(1440,0x1c34b9c2eae7b93)],
    [(1600,0x1c1ab972ea0bb7d),(2880,0x20bb94fe9cbb7a)],
    [(1600,0x7110e8f3b5f),(4320,0x70e5e8a3b5b)],
    [(1600,0xe0797b37),(5760,0x85de72fb31)],
    [(1600,0x1c5cfafd),(7200,0x1c547af5)],
    [(1600,0x1c367aaa),(8640,0x22a7a9d)],
    [(1600,0x722c),(8429,0x7218)],
    [(1600,0x964),(6989,0x942)]] (by decide +kernel)
private theorem pq476_1 : plan476.DiagAudit 11520 13364 0 :=
  Page.packT101_ok 1844 [
    [(5549,0x800)]] (by decide +kernel)
theorem audit476 : plan476.Audit 0 plan476.stop 24976135388825937060249600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq476_0 pq476_1) (by decide +kernel)

def plan478 : Page := ⟨52000,17068,212677,17,18,40779328,1467,48284,3000,34,24,521,427,10401⟩
private theorem pq478_0 : plan478.DiagAudit 0 10800 18563372270989650091324800 :=
  Page.packT101_ok 1800 [
    [(1800,0x1c29798ee9fbb61)],
    [(1800,0x380578897b33),(3600,0x70e8e83fb2e)],
    [(1800,0x7072e6b7af1),(5400,0x16643ae9)],
    [(1800,0x1c417a8d),(7200,0x1c36fa80)],
    [(1800,0x201b9ee),(9000,0x71da)],
    [(1800,0x8e1),(8069,0x8bc)]] (by decide +kernel)
private theorem pq478_1 : plan478.DiagAudit 10800 13364 0 :=
  Page.packT101_ok 2564 [
    [(6269,0x800)]] (by decide +kernel)
theorem audit478 : plan478.Audit 0 plan478.stop 18563372270989650091324800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq478_0 pq478_1) (by decide +kernel)

def plan496 : Page := ⟨37000,12145,218584,5,6,45038079,1467,48284,3000,15,12,420,345,7401⟩
private theorem pq496_0 : plan496.DiagAudit 0 8640 4658902542542059487062560 :=
  Page.packT101_ok 1440 [
    [(1440,0xe12bd22aebd7ba0)],
    [(1600,0x815e3db9d9eafbb89),(2880,0x389c7eadbb88)],
    [(1600,0x1c1bf96fe9d3b68),(4320,0x4958e9a7b66)],
    [(1600,0xea833b36),(5760,0x8bee7f3b32)],
    [(1600,0x804e5c3ae3),(6386,0x1c55fadc)],
    [(1600,0x2197a46),(4946,0x20d7a38)]] (by decide +kernel)
private theorem pq496_1 : plan496.DiagAudit 8640 9509 276010689251489829120 :=
  Page.packT101_ok 869 [
    [(3506,0x85e)]] (by decide +kernel)
theorem audit496 : plan496.Audit 0 plan496.stop 4659178553231310976891680 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq496_0 pq496_1) (by decide +kernel)

def plan497 : Page := ⟨37000,12145,214381,7,8,45032279,1467,48284,3000,17,12,463,380,7401⟩
private theorem pq497_0 : plan497.DiagAudit 0 9000 4728920692037760547561920 :=
  Page.packT101_ok 1800 [
    [(1800,0xe137c220eb97b90)],
    [(1800,0x1c32f9adea53b6a),(3600,0x1c2a7999ea2fb68)],
    [(1800,0xea87bb2d),(5400,0x70ece83fb29)],
    [(1800,0x808e587ac1),(6746,0x1c523aba)],
    [(1800,0x71e2),(4946,0x9d1)]] (by decide +kernel)
private theorem pq497_1 : plan497.DiagAudit 9000 9509 0 :=
  Page.packT101_ok 509 [
    [(3146,0x1)]] (by decide +kernel)
theorem audit497 : plan497.Audit 0 plan497.stop 4728920692037760547561920 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq497_0 pq497_1) (by decide +kernel)

def plan505 : Page := ⟨37000,12145,138367,41,48,44916279,1467,48284,3000,40,12,211,380,3375⟩
private theorem pq505_0 : plan505.DiagAudit 0 5400 4492442717545575958948800 :=
  Page.packT101_ok 1800 [
    [(1800,0x1d80b6e4af88a6fb15)],
    [(1800,0x3b037e32f962e7ffa9f),(3600,0x3b127aba97)],
    [(2026,0x7004e3679b6),(5400,0x1c3239b6)]] (by decide +kernel)
private theorem pq505_1 : plan505.DiagAudit 5400 9000 0 :=
  Page.packT101_ok 3600 [
    [(6746,0x1)]] (by decide +kernel)
private theorem pq505_2 : plan505.DiagAudit 9000 9509 0 :=
  Page.packT101_ok 509 [
    []] (by decide +kernel)
theorem audit505 : plan505.Audit 0 plan505.stop 4492442717545575958948800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq505_0 (Page.DiagAudit.append pq505_1 pq505_2)) (by decide +kernel)

def plan513 : Page := ⟨88021,28892,555000,2,2,36836441,5473,48752,4404,28,48,3521,2890,17605⟩
private theorem pq513_0 : plan513.DiagAudit 0 16000 1423699635528433646088192000 :=
  Page.packT101_ok 16000 [
    [(16000,0x2103a1debe7bcc)]] (by decide +kernel)
private theorem pq513_1 : plan513.DiagAudit 16000 22622 104420918828140386220189056 :=
  Page.packT101_ok 6622 [
    [(12893,0x2347b48)]] (by decide +kernel)
theorem audit513 : plan513.Audit 0 plan513.stop 1528120554356574032308381056 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq513_0 pq513_1) (by decide +kernel)

def plan516 : Page := ⟨88021,28892,520000,5,5,36827741,5473,48752,4404,35,48,3521,2890,17605⟩
private theorem pq516_0 : plan516.DiagAudit 0 16000 1439353576000247687085696000 :=
  Page.packT101_ok 16000 [
    [(16000,0x20ab9f4eb73bb7)]] (by decide +kernel)
private theorem pq516_1 : plan516.DiagAudit 16000 22622 69718104290011356999447936 :=
  Page.packT101_ok 6622 [
    [(12893,0x2113ade)]] (by decide +kernel)
theorem audit516 : plan516.Audit 0 plan516.stop 1509071680290259044085143936 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq516_0 pq516_1) (by decide +kernel)

def plan524 : Page := ⟨88021,28892,440000,13,13,36804541,5473,48752,4404,46,48,3521,2890,17605⟩
private theorem pq524_0 : plan524.DiagAudit 0 12000 894958638003265520855808000 :=
  Page.packT101_ok 12000 [
    [(12000,0x1c1a79aceab3b9b)]] (by decide +kernel)
private theorem pq524_1 : plan524.DiagAudit 12000 22622 221138415869233428431564544 :=
  Page.packT101_ok 10622 [
    [(16893,0x22fbacd)]] (by decide +kernel)
theorem audit524 : plan524.Audit 0 plan524.stop 1116097053872498949287372544 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq524_0 pq524_1) (by decide +kernel)

def plan537 : Page := ⟨88021,28892,329167,41,44,36714641,5473,48752,4404,94,48,1606,2890,8029⟩
private theorem pq537_0 : plan537.DiagAudit 0 16800 941954487334446142489766400 :=
  Page.packT101_ok 8400 [
    [(8400,0x7033e3c39b2e9e7b39)],
    [(16800,0x1c2fba13)]] (by decide +kernel)
private theorem pq537_1 : plan537.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit537 : plan537.Audit 0 plan537.stop 941954487334446142489766400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq537_0 pq537_1) (by decide +kernel)

def plan542 : Page := ⟨88021,28892,398750,61,64,36656641,5473,48752,4404,116,48,1308,2890,6537⟩
private theorem pq542_0 : plan542.DiagAudit 0 16800 1346833111909205975117817600 :=
  Page.packT101_ok 8400 [
    [(8400,0x380a4e5079e3ea2bb2b)],
    [(16800,0x1c2b39e6)]] (by decide +kernel)
private theorem pq542_1 : plan542.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit542 : plan542.Audit 0 plan542.stop 1346833111909205975117817600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq542_0 pq542_1) (by decide +kernel)

def plan550 : Page := ⟨88021,28892,448077,75,75,36624741,5473,48752,4404,132,48,1195,2890,5975⟩
private theorem pq550_0 : plan550.DiagAudit 0 16800 1506017086668817107290035200 :=
  Page.packT101_ok 8400 [
    [(8400,0x3b0181ca8f8a03b17)],
    [(16800,0x1c25f9bb)]] (by decide +kernel)
private theorem pq550_1 : plan550.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit550 : plan550.Audit 0 plan550.stop 1506017086668817107290035200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq550_0 pq550_1) (by decide +kernel)

def plan565 : Page := ⟨75000,24618,432425,8,8,38931016,5473,48752,4404,34,48,3001,2462,15001⟩
private theorem pq565_0 : plan565.DiagAudit 0 12000 563163789917998275798528000 :=
  Page.packT101_ok 12000 [
    [(12000,0x715fea8fba6)]] (by decide +kernel)
private theorem pq565_1 : plan565.DiagAudit 12000 19275 68492487155121907181869824 :=
  Page.packT101_ok 7275 [
    [(12619,0x2057ad2)]] (by decide +kernel)
theorem audit565 : plan565.Audit 0 plan565.stop 631656277073120182980397824 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq565_0 pq565_1) (by decide +kernel)

def plan566 : Page := ⟨75000,24618,430295,9,9,38928116,5473,48752,4404,34,48,3001,2462,15001⟩
private theorem pq566_0 : plan566.DiagAudit 0 12000 586023317029635135045120000 :=
  Page.packT101_ok 12000 [
    [(12000,0x715fea8fba9)]] (by decide +kernel)
private theorem pq566_1 : plan566.DiagAudit 12000 19275 68145816374175281688350208 :=
  Page.packT101_ok 7275 [
    [(12619,0x2053ad1)]] (by decide +kernel)
theorem audit566 : plan566.Audit 0 plan566.stop 654169133403810416733470208 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq566_0 pq566_1) (by decide +kernel)

def plan586 : Page := ⟨75000,24618,381793,75,76,38733816,5473,48752,4404,112,48,1019,2462,5091⟩
private theorem pq586_0 : plan586.DiagAudit 0 16800 877302872235713842425255168 :=
  Page.packT101_ok 8400 [
    [(8400,0x7608bc7974967b0f)],
    [(16219,0x712b)]] (by decide +kernel)
private theorem pq586_1 : plan586.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit586 : plan586.Audit 0 plan586.stop 877302872235713842425255168 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq586_0 pq586_1) (by decide +kernel)

def plan599 : Page := ⟨52000,17068,299815,8,8,40808328,5473,48752,4404,24,48,2081,1707,10401⟩
private theorem pq599_0 : plan599.DiagAudit 0 12400 97805823235292609056933632 :=
  Page.packT101_ok 6200 [
    [(6200,0x1c8a3b9d)],
    [(10869,0x7322)]] (by decide +kernel)
private theorem pq599_1 : plan599.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    [(4669,0x1)]] (by decide +kernel)
theorem audit599 : plan599.Audit 0 plan599.stop 97805823235292609056933632 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq599_0 pq599_1) (by decide +kernel)

def plan610 : Page := ⟨52000,17068,189046,29,32,40738728,5473,48752,4404,46,48,1304,1707,6519⟩
private theorem pq610_0 : plan610.DiagAudit 0 12400 86953628934777741410407680 :=
  Page.packT101_ok 6200 [
    [(6200,0x828e6bfb3c)],
    [(10869,0x71b3)]] (by decide +kernel)
private theorem pq610_1 : plan610.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    []] (by decide +kernel)
theorem audit610 : plan610.Audit 0 plan610.stop 86953628934777741410407680 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq610_0 pq610_1) (by decide +kernel)

def plan611 : Page := ⟨52000,17068,190523,33,40,40715528,5473,48752,4404,50,24,1155,1707,5774⟩
private theorem pq611_0 : plan611.DiagAudit 0 12400 74980866052647081696999168 :=
  Page.packT101_ok 6200 [
    [(6200,0x3b064e45f9cdea1fb3a)],
    [(10869,0x3b17a)]] (by decide +kernel)
private theorem pq611_1 : plan611.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    []] (by decide +kernel)
theorem audit611 : plan611.Audit 0 plan611.stop 74980866052647081696999168 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq611_0 pq611_1) (by decide +kernel)

def plan612 : Page := ⟨52000,17068,194461,41,48,40692328,5473,48752,4404,56,24,949,1707,4743⟩
private theorem pq612_0 : plan612.DiagAudit 0 12400 86108808746417661064912896 :=
  Page.packT101_ok 6200 [
    [(6200,0x3b08de4c79daea1bb2d)],
    [(10869,0x7145)]] (by decide +kernel)
private theorem pq612_1 : plan612.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    []] (by decide +kernel)
theorem audit612 : plan612.Audit 0 plan612.stop 86108808746417661064912896 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq612_0 pq612_1) (by decide +kernel)

def plan616 : Page := ⟨52000,17068,253292,69,72,40622728,5473,48752,4404,74,24,735,1707,3671⟩
private theorem pq616_0 : plan616.DiagAudit 0 12400 127109251664879155955218944 :=
  Page.packT101_ok 6200 [
    [(6200,0x1d82ff1c7cb4f6a03b0b)],
    [(10869,0x70e1)]] (by decide +kernel)
private theorem pq616_1 : plan616.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    []] (by decide +kernel)
theorem audit616 : plan616.Audit 0 plan616.stop 127109251664879155955218944 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq616_0 pq616_1) (by decide +kernel)

def plan622 : Page := ⟨37000,12145,243805,1,2,45049679,5473,48752,4404,11,24,1481,1215,7401⟩
private theorem pq622_0 : plan622.DiagAudit 0 6200 16617933693394452544320000 :=
  Page.packT101_ok 6200 [
    [(6200,0x91aeb5bbc5)]] (by decide +kernel)
private theorem pq622_1 : plan622.DiagAudit 6200 9509 2601021057379745759056512 :=
  Page.packT101_ok 3309 [
    [(5946,0x21abb51)]] (by decide +kernel)
theorem audit622 : plan622.Audit 0 plan622.stop 19218954750774198303376512 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq622_0 pq622_1) (by decide +kernel)

def plan625 : Page := ⟨37000,12145,214381,7,8,45032279,5473,48752,4404,17,24,1481,1215,7401⟩
private theorem pq625_0 : plan625.DiagAudit 0 6200 16895514430272883302144000 :=
  Page.packT101_ok 6200 [
    [(6200,0x8fdea63b90)]] (by decide +kernel)
private theorem pq625_1 : plan625.DiagAudit 6200 9509 1243630638717992183763072 :=
  Page.packT101_ok 3309 [
    [(5946,0x7277)]] (by decide +kernel)
theorem audit625 : plan625.Audit 0 plan625.stop 18139145068990875485907072 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq625_0 pq625_1) (by decide +kernel)

end Iris71.Geo.Radial.Quintic.Grid
