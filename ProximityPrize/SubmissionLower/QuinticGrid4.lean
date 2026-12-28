import ProximityPrize.SubmissionLower.Iris7112
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 39000000
set_option maxRecDepth 54000
namespace Iris71.Geo.Radial.Quintic.Grid
def plan3 : Page := ⟨88021,28892,525000,4,4,37769296,1038,46438,2910,32,3,368,302,17605⟩
private theorem pq3_0 : plan3.DiagAudit 0 22140 240279364658620532363968260 :=
  Page.packT101_ok 820 [
    [(820,0x1db6db6c104484492110820814094094424122522924ec7bbd)],
    [(1450,0x76db6db204941025024a01124844224a24a28a4532eb7bba),(1640,0x1db6db60892484492420492492492822894522ca4eb7bba)],
    [(1450,0x1db6db644224224908841028125028225144b25a2ea7bb7),(2460,0x3b6db6c4a05028205008208141044928a2592cb2ea7bb7)],
    [(1450,0x3b6db6c492812814092492422110892894522924e97bb3),(3280,0xedb6db044224908824924924225044a29148b4e97bb3)],
    [(1450,0xedb6db04110890884102812492504184896532e83baf),(4100,0x1db6db624928128108140940941048244b2924e83baf)],
    [(1450,0x1db6db644924940924844208208224a28a4532e6fbab),(4920,0x76db6d8a0884102490884110892514516524e6fbab)],
    [(1450,0x76db6d8940a08208124924908925128a4596e5bba6),(5740,0x1db6db22422490494084492492894516532e57ba6)],
    [(1450,0x1db6db208908921041028124928244a45a2e3fba1),(6560,0x3b6db6c4924921028128124a0894522932e3fba1)],
    [(1450,0x76db6c4228124908908140a0514192d16e27b9b),(7380,0xedb6d8a05021108208140a0894522932e23b9b)],
    [(1450,0xedb6d8925025024921108144244a2cb2e07b95),(8200,0x3b6db605024224221041044944b2926e07b94)],
    [(1450,0x3b6db624a05040924908841128a2996de7b8d),(9020,0xedb6c8124844908844208941948b6de7b8d)],
    [(1450,0xedb6c494104102492110886114924dc3b86),(9840,0x1db6db108908921108221128a2cb4dbfb85)],
    [(1450,0x1db6db128205028108841124a4596d9bb7d),(10660,0x76db60504112110820512514926d97b7c)],
    [(1450,0x76db6c4940a0492420504184924d6bb73),(11480,0x1db6d8925044205024a08a4534d67b72)],
    [(1450,0x1db6d822812490820492824526d37b67),(12300,0x76db644925024924924b0cb4d33b67)],
    [(1450,0x76db62884484092484430ca6cfbb5a),(13120,0x1db6c4a0884420814120cb4cf7b5a)],
    [(1450,0x1db6d914092490812494594cb3b4b),(13940,0x76db14492492422492cb2cafb4b)],
    [(1450,0x76db641040924204a0924c63b39),(14760,0x1db6c112502484492924c5fb39)],
    [(1450,0x1db6c5040a04828128a4c03b24),(14133,0x76d984492484112524bffb24)],
    [(1450,0x76db124924824908a4b93b0b),(13313,0x1db644a0812494124b8bb0a)],
    [(1450,0x1db6c4a0810812122b07aec),(12493,0x76d912820492514affaeb)],
    [(1450,0x3b6db6c500494ee482933a80),(11673,0x1db62510882822a53ac5)],
    [(1995,0x3b6db6c482002787a1c),(10853,0x1d8a2812112977a93)],
    [(2600,0x3b6db6400053b992),(10033,0xec8a0422857a51)],
    [(2600,0x1),(9213,0x7144846c79f5)],
    [(8393,0x51246796a)],
    [(7573,0x200b86c)]] (by decide +kernel)
private theorem pq3_1 : plan3.DiagAudit 22140 22622 0 :=
  Page.packT101_ok 482 [
    [(6753,0x1)]] (by decide +kernel)
theorem audit3 : plan3.Audit 0 plan3.stop 240279364658620532363968260 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq3_0 pq3_1) (by decide +kernel)

def plan38 : Page := ⟨88021,28892,448077,75,75,37563396,1038,46438,2910,132,24,612,1476,5975⟩
private theorem pq38_0 : plan38.DiagAudit 0 14400 331581693627576235924761600 :=
  Page.packT101_ok 1440 [
    [(1440,0x76d8818bc0333c08b1bb10)],
    [(1600,0x3b6c83cf185c15ae6a392a73aee),(2880,0xedb0039b935e61ba8a47ae9)],
    [(1600,0xed886fe2ff82cbcdd729b3ac6),(4320,0x76c00e6e4f38697bac0)],
    [(1600,0x1db002f3916e5cb9d0e8c7a94),(5760,0xed8088e39b94887a8d)],
    [(1600,0x3b6c1578b7e46f981e7afa57),(7200,0xed80af0f9d15fe75ba4f)],
    [(8640,0x3b6015c3f705efa01)],
    [(10080,0x76241f99e)],
    [(11520,0x1c1bb91d)],
    [(12960,0x869)],
    [(14400,0x1)]] (by decide +kernel)
private theorem pq38_1 : plan38.DiagAudit 14400 18720 0 :=
  Page.packT101_ok 4320 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq38_2 : plan38.DiagAudit 18720 21600 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq38_3 : plan38.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit38 : plan38.Audit 0 plan38.stop 331581693627576235924761600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq38_0 pq38_1) (Page.DiagAudit.append pq38_2 pq38_3)) (by decide +kernel)

def plan42 : Page := ⟨88021,28892,458846,79,79,37551796,1038,46438,2910,137,24,539,1340,5809⟩
private theorem pq42_0 : plan42.DiagAudit 0 14400 340849968148660849863356160 :=
  Page.packT101_ok 1440 [
    [(1440,0x76c0119dc156e008b0bb0a)],
    [(1600,0x76d80195c15ee0fc74a63ae8),(2880,0x1db000139e61f96a33ae3)],
    [(1600,0x1db10efc115e0dd7499fabe),(4320,0x3b6c00eae4fb86967ab9)],
    [(1600,0x3b62060722fcb8f08b3a8c),(5760,0xed888ce39f8486fa85)],
    [(1600,0x3b6c1678b8e46797de793a4e),(7200,0x1db019e1f78073fa45)],
    [(8640,0x3b6007c3a725cf9f6)],
    [(10080,0x7623f7991)],
    [(11520,0x1c18b90d)],
    [(12960,0x855)],
    [(14400,0x1)]] (by decide +kernel)
private theorem pq42_1 : plan42.DiagAudit 14400 18720 0 :=
  Page.packT101_ok 4320 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq42_2 : plan42.DiagAudit 18720 21600 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq42_3 : plan42.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit42 : plan42.Audit 0 plan42.stop 340849968148660849863356160 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq42_0 pq42_1) (Page.DiagAudit.append pq42_2 pq42_3)) (by decide +kernel)

def plan50 : Page := ⟨75000,24618,443076,5,5,39409044,1038,46438,2910,30,6,382,313,15001⟩
private theorem pq50_0 : plan50.DiagAudit 0 18240 97900242071669142331106688 :=
  Page.packT101_ok 380 [
    [(380,0x76d8a0820102524ecae3bbaf)],
    [(760,0x76d912484084126acae2fbad)],
    [(985,0x76d8a0492090ca8d9bf8e23bab),(1140,0x76d8a08120829276360ee23baa)],
    [(985,0x76d8a2102102599235dee17ba8),(1520,0x1db22110482124edae13ba8)],
    [(985,0xed9124204841a56359ee0bba6),(1900,0x76d8924824dff4528d957ae07ba6)],
    [(985,0xedb125004924b6d93fadfbba3),(1970,0x1db125020809356353edfbba3),(2280,0x1db145024909356353edfbba3)],
    [(985,0xedb308124125256350edefba1),(1970,0x1db14102402535634eedebba0),(2660,0x3b64820492535634eedebba0)],
    [(985,0x1db14110420525634beddfb9e),(1970,0xedb221024cdf253518cfaddbb9e),(3040,0x3b6250441253518cfaddbb9e)],
    [(985,0x1db624840841256346edcfb9b),(1970,0x1db108904c7728a76344edcbb9b),(3420,0x3b6c5121028a76344edcbb9b)],
    [(985,0x3b64500810836eb41edbfb98),(1970,0x1db62492527908a72b3fedbbb98),(3800,0x76c5124208a72b3fedbbb98)],
    [(985,0x3b62492412126e33bedafb95),(1970,0x76c4a00808a72339edabb95),(4180,0x76c8224908a72339edabb95)],
    [(985,0x3b6cc20412498980fad9bb92),(1970,0xed892879f4597a0936bfbb34ed97b91),(4560,0x76c120420936bfbb34ed97b91)],
    [(985,0x76c504020124d7d7ad87b8e),(1970,0x76d8a0402125632ded83b8e),(4940,0xed912492125632ded83b8e)],
    [(985,0x76d8204901236329ed73b8a),(1970,0x3b660a219ca3744352b27ed6fb8a),(5320,0xed9124844352b27ed6fb8a)],
    [(985,0xed8a08024952b23ed5fb86),(1970,0x76cc1249bf41172320ed5bb86),(5700,0x1db224841172320ed5bb86)],
    [(985,0xed8a0490432eb1ced4bb82),(1970,0x1db14000826eb19ed43b82),(6080,0x1db14490826eb19ed43b82)],
    [(985,0x76d82042349d14e314ed33b7e),(1970,0xed892004126b57b12ed2bb7d),(6460,0x1d922104126b57b12ed2bb7d)],
    [(985,0x1db14090106ab0ded1bb79),(1970,0x1db22400496eb0aed13b79),(6840,0x3b62820496eb0aed13b79)],
    [(985,0x1db240824151b04ecffb75),(1970,0x1db2207872494d617acf7b74),(7220,0x3b64812494d617acf7b74)],
    [(985,0x3b62420094aafcece3b6f),(1970,0x1db1426f8242322f9ecdfb6f),(7600,0x76289242322f9ecdfb6f)],
    [(985,0x3b60882022e2f3ecc7b6a),(1970,0x3b6246474094eaf0ecbfb69),(7980,0x76cc84094eaf0ecbfb69)],
    [(985,0x762500484a2e9eca7b64),(1970,0x3b6405972486aae6ec9fb63),(8360,0xec892486aae6ec9fb63)],
    [(985,0x76c490404dadfec87b5e),(1970,0xec402094aadcec7fb5d),(8740,0xecc22094aadcec7fb5d)],
    [(985,0x76c5024b8f415ac63b57),(1970,0x76c041f2422aad1ec5bb56),(9120,0x1d892422aad1ec5bb56)],
    [(985,0xed9120049ac9ec3fb50),(1970,0xed880804dac5ec37b4f),(9500,0x1d920804dac5ec37b4f)],
    [(985,0x76cc12527929abdec17b48),(1970,0x1d882102a2b9ec0fb48),(9880,0x3b22102a2b9ec0fb48)],
    [(985,0x3b2080053abebb40),(1970,0x1db02102a2acebe3b3f),(10260,0x3b22102a2acebe3b3f)],
    [(985,0x3b644020c8bbfb38),(1970,0x76048254abb3b36),(10640,0x76648254abb3b36)],
    [(985,0x7644100bab8fb2e),(11020,0x76c8904cab83b2d)],
    [(985,0x76c4100aab5bb24),(11400,0xecc2013ab4fb23)],
    [(985,0x76c81009ab23b19),(11780,0xecc9212ab13b17)],
    [(985,0x76485972026ae3b0d),(12160,0xecc2295d2aad7b0b)],
    [(985,0x76c80266ba8aa3aff),(12459,0x1d9904a8a93afe)],
    [(985,0xec8805ffa6a5baf1),(12079,0x3b2209aa4baef)],
    [(985,0xed8220bc94a0bae1),(11699,0x3b2408a9fbadf)],
    [(985,0xec50e3e50f949b7ad0),(11319,0x1db3195c989a3acd)],
    [(985,0xed88bde4c3f4957abc),(10939,0x76448493faba)],
    [(985,0x7622078e6e5379b6e887a8e),(10559,0xe48128d3aa4)],
    [(985,0xedb05ce33f944e6f3a37),(10179,0xec88285ba8b)],
    [(985,0x3b6c05389be4979b3),(9799,0x1c8927d7a6f)],
    [(1235,0xedb027e2f7958),(9419,0x1d89073fa50)],
    [(1710,0x1db028e2fb958),(9039,0x3a0068fa2b)],
    [(2185,0x1db029e2ff959),(2600,0x3829785af9f1),(8659,0xa25c7a00)],
    [(2600,0x3b004e27b93c),(8279,0xb24d79ce)],
    [(2600,0x3b000),(7899,0x143b7991)],
    [(7519,0x224b945)],
    [(7139,0x20738e3)],
    [(6759,0x85c)]] (by decide +kernel)
private theorem pq50_1 : plan50.DiagAudit 18240 19275 0 :=
  Page.packT101_ok 1035 [
    [(6379,0x1)]] (by decide +kernel)
theorem audit50 : plan50.Audit 0 plan50.stop 97900242071669142331106688 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq50_0 pq50_1) (by decide +kernel)

def plan57 : Page := ⟨75000,24618,400473,12,12,39388744,1038,46438,2910,37,6,688,565,15001⟩
private theorem pq57_0 : plan57.DiagAudit 0 17600 97293026829434604237763848 :=
  Page.packT101_ok 1100 [
    [(1100,0x76db62494020484124d56dfbb9e)],
    [(1750,0x1db6c8a0484020514dbadcbb94),(2200,0x3b6c485ee820492826a3adc7b94)],
    [(1750,0x76db22420482494d4ad93b89),(3300,0x76db020e8924841166bad8bb88)],
    [(1750,0xedb624924120a2958d4fb7c),(4400,0x1db64492492188a324ed4bb7b)],
    [(1750,0x3b6d902482412d3ad03b6d),(5500,0x3b6d82288c74422d4acfbb6c)],
    [(1750,0xedb124820925b8ca7b5b),(6600,0x1db64820494558c9fb5a)],
    [(1750,0x1db64500480938c3fb46),(7700,0x76c8a04928cac37b45)],
    [(1750,0x76d890480838bc3b2d),(8800,0xedb2242053abb7b2b)],
    [(1750,0xedb220820a6b2bb0e),(9900,0x3b648124aab1fb0c)],
    [(1750,0x1db62092d5c88a77ae8),(11000,0xecc9210aa67ae6)],
    [(1750,0x76c5022dc84997ab9),(12100,0x1db30424983ab7)],
    [(1750,0x76d88b0e4b372883a7e),(12519,0x76641286ba7c)],
    [(1750,0x3b6247d72727a32),(11419,0x1c902707a2f)],
    [(1750,0xed88e1e55b9ce),(10319,0x3b045339c9)],
    [(9219,0x7642a393c)],
    [(2600,0x7000),(8119,0x862)]] (by decide +kernel)
private theorem pq57_1 : plan57.DiagAudit 17600 19275 0 :=
  Page.packT101_ok 1675 [
    [(7019,0x1)]] (by decide +kernel)
theorem audit57 : plan57.Audit 0 plan57.stop 97293026829434604237763848 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq57_0 pq57_1) (by decide +kernel)

def plan58 : Page := ⟨75000,24618,374911,13,13,39385844,1038,46438,2910,39,6,671,550,15001⟩
private theorem pq58_0 : plan58.DiagAudit 0 16500 85957355307951476059004184 :=
  Page.packT101_ok 1100 [
    [(1100,0xedb64814084022122dbadcfb93)],
    [(1750,0x1db6d8924904905069bad97b88),(2200,0x76db008204924a4d4ad93b88)],
    [(1750,0x76db04420482424948d57b7c),(3300,0x76db00ae5108840a49c8d4fb7b)],
    [(1750,0x1db6c8924104945b8d0bb6d),(4400,0x1db6c5121105151311ed07b6c)],
    [(1750,0x3b6d89210208492acb7b5c),(5500,0xedb241040945bacafb5b)],
    [(1750,0xedb608120205a8c4fb47),(6600,0x1db64890820948c47b46)],
    [(1750,0x3b6c102402526bd7b2f),(7700,0x76d8a2102538bcfb2e)],
    [(1750,0x1db608920bd187e516b4bb12),(8800,0x1db141104b8b3fb10)],
    [(1750,0xedb204941e488aa3aee),(9900,0x3b6c890828a93aec)],
    [(1750,0x76c8900129d3ac3),(11000,0xed9201069c3ac1)],
    [(1750,0x76d9000c4748dba8d),(12100,0x3b324148c3a8a)],
    [(1750,0x3b640007a3a49),(12519,0xec812787a46)],
    [(1750,0x76c411ae6179f2),(11419,0x1d9825f39ee)],
    [(1750,0x1d9089e40f97f),(10319,0x7623df97a)],
    [(9219,0xec0ef8d7)]] (by decide +kernel)
private theorem pq58_1 : plan58.DiagAudit 16500 19275 0 :=
  Page.packT101_ok 2775 [
    [(8119,0x800)]] (by decide +kernel)
theorem audit58 : plan58.Audit 0 plan58.stop 85957355307951476059004184 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq58_0 pq58_1) (by decide +kernel)

def plan61 : Page := ⟨75000,24618,306745,17,18,39371344,1038,46438,2910,49,6,651,534,15001⟩
private theorem pq61_0 : plan61.DiagAudit 0 14300 58965298473692410608129552 :=
  Page.packT101_ok 1100 [
    [(1100,0x76db6c502804090822928d0fb66)],
    [(1750,0x1db6d8224920824941b4cbbb55),(2200,0x3b6db023e8924208229a6cb3b54)],
    [(1750,0x76db640a0412412918c5fb41),(3300,0x1db6c5124908228b8c57b40)],
    [(1750,0x1db6d8a0490412526befb29),(4400,0x76db144908144b8be7b28)],
    [(1750,0x76db62482412116b6fb0e),(5500,0x1db6c8924908b4b63b0d)],
    [(1750,0x1db6c8920820a4ad7aed),(6600,0x3b6d992110516acbaec)],
    [(1750,0x76db20480422a23ac6),(7700,0xedb644920a4a13ac4)],
    [(1750,0x1db6c88201094ba97),(8800,0x3b6c52010493ba95)],
    [(1750,0x76d90200284ba5d),(9900,0x76d91448ba0833a5b)],
    [(1750,0x76db020171e70fa17),(11000,0x3b648206f3a13)],
    [(1750,0x1db6c4107e58b9bf),(12100,0xed9805679bb)],
    [(1750,0xedb2039f94f),(12519,0x3b6436f949)],
    [(1750,0x3b6c11b8be),(11419,0xec0db8b8)]] (by decide +kernel)
private theorem pq61_1 : plan61.DiagAudit 14300 16500 0 :=
  Page.packT101_ok 2200 [
    [(10319,0x1db000)]] (by decide +kernel)
private theorem pq61_2 : plan61.DiagAudit 16500 19275 0 :=
  Page.packT101_ok 2775 [
    [(8119,0x1)]] (by decide +kernel)
theorem audit61 : plan61.Audit 0 plan61.stop 58965298473692410608129552 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq61_0 (Page.DiagAudit.append pq61_1 pq61_2)) (by decide +kernel)

def plan72 : Page := ⟨75000,24618,365325,69,72,39214744,1038,46438,2910,107,24,508,1181,5295⟩
private theorem pq72_0 : plan72.DiagAudit 0 12100 143540589890093686268959200 :=
  Page.packT101_ok 1100 [
    [(1100,0x3b6007a7068f88ae3b13)],
    [(1750,0x3b60b1c10ee5af82a4baf6),(2200,0xec00dbe4f3aaa17af0)],
    [(1750,0x3b10d1c64f259cc97299fad3),(3300,0x1d808ee3db8895facc)],
    [(1750,0x7621eb8e4e5439c0e8cfaa9),(4400,0x1d81a714bc8ff6887aa1)],
    [(1750,0x1d808fe40f97be7dfa77),(5500,0xec10f82787a6e)],
    [(1956,0x3b01fe27f921e6a3a35),(6600,0x1d98fbe653a2f)],
    [(7700,0x1db08de4df9e3)],
    [(8800,0xec30f983)],
    [(9900,0x1c0af907)],
    [(11000,0x861)],
    [(12100,0x1)]] (by decide +kernel)
private theorem pq72_1 : plan72.DiagAudit 12100 15400 0 :=
  Page.packT101_ok 3300 [
    [(12519,0x1)]] (by decide +kernel)
private theorem pq72_2 : plan72.DiagAudit 15400 18700 0 :=
  Page.packT101_ok 1100 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq72_3 : plan72.DiagAudit 18700 19275 0 :=
  Page.packT101_ok 575 [
    []] (by decide +kernel)
theorem audit72 : plan72.Audit 0 plan72.stop 143540589890093686268959200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq72_0 pq72_1) (Page.DiagAudit.append pq72_2 pq72_3)) (by decide +kernel)

def plan73 : Page := ⟨75000,24618,377204,73,74,39208944,1038,46438,2910,110,24,526,1251,5168⟩
private theorem pq73_0 : plan73.DiagAudit 0 12100 143885227652566625605459200 :=
  Page.packT101_ok 1100 [
    [(1100,0x1db050e07b7297c06acfb0d)],
    [(1750,0x3b002d790fe5af82a37aef),(2200,0x3b6041c0dce4f39aa03aea)],
    [(1750,0x3b00d5c657259cc870987acc),(3300,0x76c0ab88fe3db96947ac5)],
    [(1750,0x7621ef8e3e53b9bce8bbaa2),(4400,0x1db035e2938486fa9a)],
    [(1750,0xec07788ee407977e7c7a6f),(5500,0x3b6087c950e76ba66)],
    [(2083,0x3b018e25f918e677a28),(6600,0x1d90f6e637a26)],
    [(7700,0x3b604c39d9)],
    [(8800,0xec2ef978)],
    [(9900,0x1c0878fb)],
    [(11000,0x852)],
    [(12100,0x1)]] (by decide +kernel)
private theorem pq73_1 : plan73.DiagAudit 12100 15400 0 :=
  Page.packT101_ok 3300 [
    [(12519,0x1)]] (by decide +kernel)
private theorem pq73_2 : plan73.DiagAudit 15400 18700 0 :=
  Page.packT101_ok 1100 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq73_3 : plan73.DiagAudit 18700 19275 0 :=
  Page.packT101_ok 575 [
    []] (by decide +kernel)
theorem audit73 : plan73.Audit 0 plan73.stop 143885227652566625605459200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq73_0 pq73_1) (Page.DiagAudit.append pq73_2 pq73_3)) (by decide +kernel)

def plan82 : Page := ⟨52000,17068,313107,3,3,41714551,1038,46438,2910,18,3,292,239,10401⟩
private theorem pq82_0 : plan82.DiagAudit 0 12880 16232084265091257120668400 :=
  Page.packT101_ok 460 [
    [(460,0xedb60c12492102504596db8e83bb8)],
    [(920,0x1db624941024205048a6db8e73bb5)],
    [(1250,0x3b6c5041040221048a6d56e5fbb1),(1380,0x76d8941108204a2534dc8e5fbb1)],
    [(1250,0x3b6d9044208108848a5148e4fbae),(1840,0xedb308844205045331c8e4bbad)],
    [(1250,0x76db20890812422524dc8e3bbaa),(2300,0xedb12822420814525156e37baa)],
    [(1250,0x76d9044841180e890924a46e23ba6),(2760,0x1db625044208144b4dcae23ba5)],
    [(1250,0x1db608224124844a69cae0fba1),(3220,0x3b6c904104094195158e0bba1)],
    [(1250,0x3b6c8841024208a4a48df3b9c),(3680,0x76d920814092516dcadf3b9c)],
    [(1250,0x76c5040924205169c8dd7b97),(4140,0xed8a25024224a69cadd7b97)],
    [(1250,0x76d8924924124a314adbbb91),(4600,0x1db30890882834a3adb7b91)],
    [(1250,0xedb22422090824d58d97b8a),(5060,0x3b624a04924a4a48d93b8a)],
    [(1250,0x1db661024824a2a3ad73b83),(5520,0x3b6c822420513158d6fb83)],
    [(1250,0x3b6c112092104d4ad4bb7b),(5980,0x76c5124921149cad47b7b)],
    [(1250,0x3b64492100894db17ed1fb72),(6440,0xed912492492dc8d17b72)],
    [(1250,0xed83049042294acebb68),(6900,0x1db225021129cace7b68)],
    [(1250,0x1db24090420ccacb3b5d),(7360,0x3b62892104948cabb5d)],
    [(1250,0x1db0448209492e3ec73b50),(7820,0x76c5040925c8c6bb50)],
    [(1250,0x76c81240292ac27b41),(8280,0xec9108141b8c1fb41)],
    [(1250,0xed8a04108aabd3b30),(8740,0x1d92081253abcbb2f)],
    [(1250,0xed8924a0f24b6b6fb1c),(8329,0x3b3248412ab67b1b)],
    [(1250,0xed8a18dd154e4a6afbb04),(7869,0x7648904b6aefb03)],
    [(1250,0x3b62111be424a6fae7),(7409,0xec9120a6a63ae6)],
    [(1250,0x76c5024fc929c7ac4),(6949,0x39921069b7ac2)],
    [(1475,0x76c50c7e47f928dfa95),(6489,0x7244128dfa95)],
    [(6029,0x762892f47cfa5a)],
    [(5569,0x391065ba0a)],
    [(5109,0xb0447997)],
    [(2600,0x1),(4649,0x20d38d9)]] (by decide +kernel)
private theorem pq82_1 : plan82.DiagAudit 12880 13364 0 :=
  Page.packT101_ok 484 [
    [(4189,0x1)]] (by decide +kernel)
theorem audit82 : plan82.Audit 0 plan82.stop 16232084265091257120668400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq82_0 pq82_1) (by decide +kernel)

def plan97 : Page := ⟨52000,17068,189046,25,28,41642051,1038,46438,2910,43,12,681,767,7562⟩
private theorem pq97_0 : plan97.DiagAudit 0 9020 10394244143624517006355968 :=
  Page.packT101_ok 820 [
    [(820,0x3b62096f329da6aeb53b39)],
    [(1450,0xec40eee5738aac7b20),(1640,0x1d91273da2feaa7b1d)],
    [(1450,0xec0c78237cc976a23b02),(2460,0x76c81a9fbafe)],
    [(1450,0x1db01a1ca870963ade),(3280,0x766497fa937ad9)],
    [(1450,0x3b60f1c8170883ab2),(4100,0xecc6e7484baad)],
    [(1450,0x76229f93fe773a7d),(4920,0x1d9122e72fa76)],
    [(1450,0xec0df8dfe62fa3b),(5740,0x3b0bbe5dba33)],
    [(1450,0x3b068e49b9ea),(6560,0xe24379e0)],
    [(1450,0xec2a3983),(7380,0x1c21f976)],
    [(1450,0x3b0fc),(8200,0x70eb)],
    [(8869,0x7029)]] (by decide +kernel)
private theorem pq97_1 : plan97.DiagAudit 9020 10660 0 :=
  Page.packT101_ok 1640 [
    [(8049,0x800)]] (by decide +kernel)
private theorem pq97_2 : plan97.DiagAudit 10660 13120 0 :=
  Page.packT101_ok 2460 [
    [(6409,0x1)]] (by decide +kernel)
private theorem pq97_3 : plan97.DiagAudit 13120 13364 0 :=
  Page.packT101_ok 244 [
    []] (by decide +kernel)
theorem audit97 : plan97.Audit 0 plan97.stop 10394244143624517006355968 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq97_0 pq97_1) (Page.DiagAudit.append pq97_2 pq97_3)) (by decide +kernel)

def plan101 : Page := ⟨52000,17068,223384,49,56,41560851,1038,46438,2910,64,12,431,807,4559⟩
private theorem pq101_0 : plan101.DiagAudit 0 7700 17663193783856945984281600 :=
  Page.packT101_ok 1100 [
    [(1100,0xedb100140e016b13b11)],
    [(1750,0x1db600138e0f074a3bae5),(2200,0x1db14026a13ae1)],
    [(1750,0x1db1034b92de62b9e9e92baad),(3300,0x3b648068fbaa7)],
    [(1750,0x76d80b8e47f988e7d7a64),(4400,0xed080793a5d)],
    [(1750,0x3b6025790ce61ba04),(5500,0x1d90e7e5c39fb)],
    [(6600,0x76434f975)],
    [(7700,0x3b0b4)]] (by decide +kernel)
private theorem pq101_1 : plan101.DiagAudit 7700 11000 0 :=
  Page.packT101_ok 3300 [
    [(9369,0x1)]] (by decide +kernel)
private theorem pq101_2 : plan101.DiagAudit 11000 13200 0 :=
  Page.packT101_ok 1100 [
    [],
    []] (by decide +kernel)
private theorem pq101_3 : plan101.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    []] (by decide +kernel)
theorem audit101 : plan101.Audit 0 plan101.stop 17663193783856945984281600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq101_0 pq101_1) (Page.DiagAudit.append pq101_2 pq101_3)) (by decide +kernel)

def plan109 : Page := ⟨52000,17068,291249,91,100,48989430,1038,46438,2910,87,12,342,907,3201⟩
private theorem pq109_0 : plan109.DiagAudit 0 7700 23279441091732667895314800 :=
  Page.packT101_ok 1100 [
    [(1100,0x1db6c411c5c95ae012a63ad9)],
    [(1750,0x76db20fbc0285c0296faa3),(2200,0x76d8a241493fa9e)],
    [(1750,0xedb6046d7249cb87083ba5f),(3300,0x1db64804803a59)],
    [(1850,0x76d80a3e3e394fe6a3a03),(4400,0x76cc9266b9ff)],
    [(5500,0x1db22453989)],
    [(6600,0xec1678e5)],
    [(7700,0x1)]] (by decide +kernel)
private theorem pq109_1 : plan109.DiagAudit 7700 11000 0 :=
  Page.packT101_ok 3300 [
    [(9369,0x1)]] (by decide +kernel)
private theorem pq109_2 : plan109.DiagAudit 11000 13200 0 :=
  Page.packT101_ok 1100 [
    [],
    []] (by decide +kernel)
private theorem pq109_3 : plan109.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    []] (by decide +kernel)
theorem audit109 : plan109.Audit 0 plan109.stop 23279441091732667895314800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq109_0 pq109_1) (Page.DiagAudit.append pq109_2 pq109_3)) (by decide +kernel)

def plan132 : Page := ⟨88021,28892,520000,5,5,36827741,1038,46614,2847,35,12,1087,892,17605⟩
private theorem pq132_0 : plan132.DiagAudit 0 22000 271172651484000305256872604 :=
  Page.packT101_ok 1100 [
    [(1100,0x7624804cabd7b3eee03bb6)],
    [(1750,0x3b140805a95eb9bb32eddfbb1),(2200,0x3b0438f935e8cab83b2feddbbb1)],
    [(1750,0x7644008a80eb57b25edbbbab),(3300,0x76285ff044ab3fb22edb3bab)],
    [(1750,0xec880428b0bb17ed93ba5),(4400,0xec04bf00baaf3b13ed8bba5)],
    [(1750,0xec50e6e098abbb07ed63b9e),(5500,0x7641b7904a47ea9fb02ed5bb9e)],
    [(1750,0x1d8a0086a5faf5ed33b97),(6600,0x1d81f7209aa43af0ed27b96)],
    [(1750,0x1d8804dbf89ffae1ecf7b8e),(7700,0x3804f40269dbadcecefb8d)],
    [(1750,0x3b024b38498facbecb7b84),(8800,0x760814967ac5ecabb83)],
    [(1750,0x3b200b572913ab2ec6bb78),(9900,0xec4928e7aabec5fb77)],
    [(1750,0xec413de2a95ec17b6a),(11000,0x39826a8dec07b69)],
    [(1750,0x1c410ae1a74ebb3b5a),(12100,0x3b202a6ceba3b59)],
    [(1750,0x1d8029dda4feb3fb47),(13200,0x39926fe245eb2bb45)],
    [(1750,0x1cc46f225d223eab3b30),(14300,0xe05217ea9bb2d)],
    [(1750,0xe03338aa0fb13),(14593,0x73251b9e0e9f3b10)],
    [(1750,0xec089f4943aef),(13493,0x381891faec)],
    [(1750,0x1c85c70847ac1),(12393,0x714817abc)],
    [(1750,0x3b097e57fa31),(11293,0xb06bfa7d)],
    [(2600,0xec2d79a7),(10193,0x104e3a24)],
    [(9093,0x220f99b)],
    [(7993,0x8a3)]] (by decide +kernel)
private theorem pq132_1 : plan132.DiagAudit 22000 22622 0 :=
  Page.packT101_ok 622 [
    [(6893,0x1)]] (by decide +kernel)
theorem audit132 : plan132.Audit 0 plan132.stop 271172651484000305256872604 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq132_0 pq132_1) (by decide +kernel)

def plan137 : Page := ⟨88021,28892,502500,10,10,36813241,1038,46614,2847,40,12,1170,960,17605⟩
private theorem pq137_0 : plan137.DiagAudit 0 21600 296339232262053405292502400 :=
  Page.packT101_ok 1800 [
    [(1800,0xed8904999e8babffb41edf7bb0)],
    [(1800,0x3b6408043ab8bb2aedb3ba5),(3600,0x3b2207cf213ab6fb26edabba4)],
    [(1800,0x1db3109d124e0a6afbb0eed63b98),(5400,0x3b122c7924a60eadfb09ed57b97)],
    [(1800,0xed8824cb912aececffb88),(7200,0xec82ef2028a33ae7ecf3b87)],
    [(1800,0x1d90050b9298fac4ec83b73),(9000,0x3b64094963abdec77b72)],
    [(1800,0x3b210fc955e2292ebebb5a),(10800,0x1d8829a89ebdbb58)],
    [(1800,0x76421b82d5d254eb27b38),(12600,0x3b121a49eb0fb36)],
    [(1800,0xe420b901e60ba05ea2bb0a),(14400,0x76441f7ea0bb08)],
    [(1800,0xec085f28d7acc),(14493,0x38868afac8)],
    [(1800,0xec19b911e6ffa71),(12693,0x7126c7a6b)],
    [(2295,0xec3439a8),(10893,0x163df9da)],
    [(9093,0x8d5)]] (by decide +kernel)
private theorem pq137_1 : plan137.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    [(7293,0x1)]] (by decide +kernel)
theorem audit137 : plan137.Audit 0 plan137.stop 296339232262053405292502400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq137_0 pq137_1) (by decide +kernel)

def plan146 : Page := ⟨88021,28892,340000,19,20,36784241,1038,46614,2847,61,24,1417,1163,17605⟩
private theorem pq146_0 : plan146.DiagAudit 0 16500 169243669589104535828019168 :=
  Page.packT101_ok 1100 [
    [(1100,0xec074f2d1d26eebc7b67)],
    [(1750,0xec05bf279d24feb67b59),(2200,0x1c047f233e23eeb43b56)],
    [(1750,0x1d840f21bc22ceafbb48),(3300,0x1d82a71cdd219ead7b45)],
    [(1750,0xec1178d8e5b7a05ea87b35),(4400,0x38097159c1f0ea5bb31)],
    [(1750,0x7613bc9d7a9ffb1f),(5500,0x760d9c1c3e9cfb1b)],
    [(1750,0x760b5c80f8967b05),(6600,0xe045c190e92fb00)],
    [(1750,0xe01dc60708b7ae7),(7700,0x3b06877ae2)],
    [(1750,0xec1df936e7efac4),(8800,0x7227a7abe)],
    [(1750,0x1c0878efe70ba9b),(9900,0x3b0c7e6b3a93)],
    [(1750,0x3b09de5ffa6a),(11000,0x706de59ba61)],
    [(1750,0x703ae4c7a2f),(12100,0xec44fa24)],
    [(1750,0xec34f9e8),(13200,0x1c2bf9db)],
    [(1750,0x1c17f992),(14300,0x1c0cb982)],
    [(1750,0x3b126),(14593,0x7111)],
    [(1750,0x709e),(13493,0x7083)]] (by decide +kernel)
private theorem pq146_1 : plan146.DiagAudit 16500 18700 0 :=
  Page.packT101_ok 2200 [
    [(12393,0x800)]] (by decide +kernel)
private theorem pq146_2 : plan146.DiagAudit 18700 22622 0 :=
  Page.packT101_ok 3922 [
    [(10193,0x1)]] (by decide +kernel)
theorem audit146 : plan146.Audit 0 plan146.stop 169243669589104535828019168 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq146_0 (Page.DiagAudit.append pq146_1 pq146_2)) (by decide +kernel)

def plan155 : Page := ⟨88021,28892,378125,49,52,36691441,1038,46614,2847,108,24,890,1664,7717⟩
private theorem pq155_0 : plan155.DiagAudit 0 15000 307286869000926176323174800 :=
  Page.packT101_ok 2500 [
    [(2100,0xed80187c16be707a6b33b23),(2500,0x1db0039f93fe5261eb0fb1f)],
    [(2100,0x1db112dc7a72a9cdbf4a0fae9),(5000,0xed82c7177c189dbae4)],
    [(2100,0x76c1638c6e4db9a9e883a99),(7500,0x3b00ae8847483ba91)],
    [(2100,0x76c21790be657a25),(10000,0x3b205f3a1a)],
    [(12500,0xec283965)],
    [(15000,0x831)]] (by decide +kernel)
private theorem pq155_1 : plan155.DiagAudit 15000 20000 0 :=
  Page.packT101_ok 5000 [
    [(13893,0x1)]] (by decide +kernel)
private theorem pq155_2 : plan155.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq155_3 : plan155.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit155 : plan155.Audit 0 plan155.stop 307286869000926176323174800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq155_0 pq155_1) (Page.DiagAudit.append pq155_2 pq155_3)) (by decide +kernel)

def plan156 : Page := ⟨88021,28892,388000,53,56,36679841,1038,46614,2847,112,48,822,1622,7321⟩
private theorem pq156_0 : plan156.DiagAudit 0 13200 321240533138294659181952000 :=
  Page.packT101_ok 1100 [
    [(1100,0x76123c97f69f7b25)],
    [(1750,0x760adc7e7096bb0e),(2200,0x7025e347983e907b06)],
    [(1750,0x7014e30f977e8d3af4),(3300,0xec24f94fe85baea)],
    [(1750,0xec20f941e823ad6),(4400,0x1c137913e79faca)],
    [(1750,0x1c0eb904e75bab2),(5500,0x3b0d0e6c3aa5)],
    [(1750,0x3b0bee677a89),(6600,0x7081e5c7a7a)],
    [(1750,0x706de56fa59),(7700,0x7025e4a3a46)],
    [(2130,0xec407a15),(8800,0x1c34ba09)],
    [(9900,0x1c1bf9bf)],
    [(11000,0x7166)],
    [(12100,0x70f5)],
    [(13200,0x861)]] (by decide +kernel)
private theorem pq156_1 : plan156.DiagAudit 13200 15400 0 :=
  Page.packT101_ok 2200 [
    [(15400,0x1)]] (by decide +kernel)
private theorem pq156_2 : plan156.DiagAudit 15400 18700 0 :=
  Page.packT101_ok 3300 [
    [(13493,0x1)]] (by decide +kernel)
private theorem pq156_3 : plan156.DiagAudit 18700 22000 0 :=
  Page.packT101_ok 1100 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq156_4 : plan156.DiagAudit 22000 22622 0 :=
  Page.packT101_ok 622 [
    []] (by decide +kernel)
theorem audit156 : plan156.Audit 0 plan156.stop 321240533138294659181952000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq156_0 pq156_1) (Page.DiagAudit.append pq156_2 (Page.DiagAudit.append pq156_3 pq156_4))) (by decide +kernel)

def plan173 : Page := ⟨88021,28892,493000,91,100,48989430,1038,46614,2847,148,48,769,2050,5418⟩
private theorem pq173_0 : plan173.DiagAudit 0 12960 374953655105028450773498880 :=
  Page.packT101_ok 1440 [
    [(1440,0x1c04f89ae48f9b2e91fadf)],
    [(1600,0x3b04ae373974e84fab7),(2880,0x7019e2cb94fe7d3aac)],
    [(1600,0xec22b92ce75ba88),(4320,0xec163901e6cba7a)],
    [(1600,0x1c09f8d7e63ba4f),(5760,0x3b0a4e58fa3f)],
    [(1943,0x3b064e4b7a01),(7200,0x7023e4139f6)],
    [(8640,0xec23399b)],
    [(10080,0x7127)],
    [(11520,0x88c)],
    [(12960,0x1)]] (by decide +kernel)
private theorem pq173_1 : plan173.DiagAudit 12960 17280 0 :=
  Page.packT101_ok 4320 [
    [(15933,0x1)]] (by decide +kernel)
private theorem pq173_2 : plan173.DiagAudit 17280 21600 0 :=
  Page.packT101_ok 1440 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq173_3 : plan173.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit173 : plan173.Audit 0 plan173.stop 374953655105028450773498880 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq173_0 pq173_1) (Page.DiagAudit.append pq173_2 pq173_3)) (by decide +kernel)

def plan175 : Page := ⟨75000,24618,472899,2,2,38948416,1038,46614,2847,24,6,891,731,15001⟩
private theorem pq175_0 : plan175.DiagAudit 0 18000 142106204703854259442195200 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b625040205069c8d7fb87eeabbc7)],
    [(1800,0xed8a08821045396b79ee83bc1),(3600,0x76c07fa2492112dcad33b78ee7fbc0)],
    [(1800,0x1db140920945bace7b69ee53bb8),(5400,0x3b228204a0d4605eb67ee4fbb8)],
    [(1800,0x3b628204128d6c7fb55ee17bae),(7200,0x3b660a04949ae2ec77b53ee13bae)],
    [(1800,0xed8924028b8bffb3bedc7ba1),(9000,0x1d91409253abf3b39edc3ba1)],
    [(1800,0x7628104172b19ed63b90),(10800,0x762492136b47b17ed5fb8f)],
    [(1800,0x7624916e8d974eaececd7b77),(12600,0x39924852ae8eccfb77)],
    [(1800,0x76240062acec0fb53),(12019,0xe6490aaa6ebffb52)],
    [(1800,0xec855f05dfaaacbb17),(10219,0x3a024a3feab7b15)],
    [(2600,0x3b04ae32b94ee75ba63),(8419,0x3882853aa0)]] (by decide +kernel)
private theorem pq175_1 : plan175.DiagAudit 18000 19275 15125670408990404203200 :=
  Page.packT101_ok 1275 [
    [(6619,0x21f7957)]] (by decide +kernel)
theorem audit175 : plan175.Audit 0 plan175.stop 142121330374263249846398400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq175_0 pq175_1) (by decide +kernel)

def plan181 : Page := ⟨75000,24618,432425,8,8,38931016,1038,46614,2847,34,12,1103,904,15001⟩
private theorem pq181_0 : plan181.DiagAudit 0 17600 114409661392226253468667296 :=
  Page.packT101_ok 1100 [
    [(1100,0x76c88f8e0a8aebb11ed87ba5)],
    [(1750,0xec88061bb4a8baffed53b9d),(2200,0x1d825f0428a6bafaed4bb9c)],
    [(1750,0x3b20006a23aeaed17b94),(3300,0x1d809f20289ffae4ed0bb93)],
    [(1750,0x1d9024d3869afad2ecd3b89),(4400,0x762494983accecc7b88)],
    [(1750,0x3b204138292bab8ec83b7d),(5500,0xec8128fbab1ec77b7c)],
    [(1750,0x3b219fc9b2e897a9aec2bb6f),(6600,0xec890863a92ec1bb6e)],
    [(1750,0xec810ae1a77ebc3b5f),(7700,0x1d98ede626eebb3b5d)],
    [(1750,0xec466f299d250eb4bb4b),(8800,0x7305245eb37b49)],
    [(1750,0x1d810ee65fa22eabfb33),(9900,0x731e5d216eaa3b31)],
    [(1750,0x7218dcac7aa13b17),(11000,0xe609dfe9f7b14)],
    [(1750,0x760e1c877894baf3),(12100,0x3898923af0)],
    [(1750,0x1c45a70853ac7),(12519,0x712823ac3)],
    [(1750,0x1c10f903e71ba8d),(11419,0xb06e3a88)],
    [(1750,0x7089e58ba41),(10319,0xe053fa3a)],
    [(9219,0x1c2fb9cd)],
    [(2600,0x701a),(8119,0x927)]] (by decide +kernel)
private theorem pq181_1 : plan181.DiagAudit 17600 19275 0 :=
  Page.packT101_ok 1675 [
    [(7019,0x1)]] (by decide +kernel)
theorem audit181 : plan181.Audit 0 plan181.stop 114409661392226253468667296 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq181_0 pq181_1) (by decide +kernel)

def plan187 : Page := ⟨75000,24618,349348,14,14,38913616,1038,46614,2847,43,12,1208,991,15001⟩
private theorem pq187_0 : plan187.DiagAudit 0 16200 88505082301808252490422400 :=
  Page.packT101_ok 1800 [
    [(1800,0xed810084a53ae9ece3b80)],
    [(1800,0x1db123bf80a2bdec5fb69),(3600,0x1d803f4094953ab6ec4fb67)],
    [(1800,0x1db223c79375e288ebb7b4c),(5400,0xed9106a7feba3b4a)],
    [(1800,0xec80f3e58baaae3b26),(7200,0x3b22123aeacbb24)],
    [(1800,0x1db079e3d7849d3af4),(9000,0xec8189b3af1)],
    [(1800,0x7603e3988e86fab0),(10800,0x3884847aac)],
    [(1800,0xec14f8fae693a51),(12600,0x390e0e657a4c)],
    [(1800,0x7031e3ef9c9),(12019,0xe439b9c1)],
    [(1800,0x3b0f8),(10219,0x70ea)]] (by decide +kernel)
private theorem pq187_1 : plan187.DiagAudit 16200 19275 0 :=
  Page.packT101_ok 3075 [
    [(8419,0x800)]] (by decide +kernel)
theorem audit187 : plan187.Audit 0 plan187.stop 88505082301808252490422400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq187_0 pq187_1) (by decide +kernel)

def plan211 : Page := ⟨52000,17068,310153,4,4,40819928,1038,46614,2847,19,6,789,647,10401⟩
private theorem pq211_0 : plan211.DiagAudit 0 13200 19397829224929747742924400 :=
  Page.packT101_ok 1100 [
    [(1100,0xed9120129ac2ec23b49ee0fbb5)],
    [(1750,0x3b644804babbfb36eddbbac),(2200,0x3b30882629eebafb33edd7bac)],
    [(1750,0x3b64093de838b4bb1fed9bba2),(3300,0xec89052ab37b1ced93ba2)],
    [(1750,0xec900098ac7b05ed4bb96),(4400,0x1d89249aaafb01ed47b95)],
    [(1750,0x1d9804b974eae4ecefb86),(5500,0x3b22098a0bae0ece3b86)],
    [(1750,0x72209672aabdec77b73),(6600,0xe4414943ab8ec6bb72)],
    [(1750,0xec4143e5a8bebdfb5a),(7700,0x1c89084ba85ebcfb58)],
    [(1750,0x1d802b5d24ceb17b37),(8800,0x398c8e5a43eb03b36)],
    [(1750,0x3b01d3cb7faa07b07),(8269,0x1cc1a9ebb05)],
    [(1750,0x1c4727087babe),(7169,0x306474853aba)],
    [(6069,0xe05bfa3c)],
    [(2600,0x200f8ff),(4969,0x205b933)]] (by decide +kernel)
private theorem pq211_1 : plan211.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    [(3869,0x1)]] (by decide +kernel)
theorem audit211 : plan211.Audit 0 plan211.stop 19397829224929747742924400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq211_0 pq211_1) (by decide +kernel)

def plan214 : Page := ⟨52000,17068,301292,7,7,40811228,1038,46614,2847,24,6,862,707,10401⟩
private theorem pq214_0 : plan214.DiagAudit 0 12100 16325390762349909360582000 :=
  Page.packT101_ok 1100 [
    [(1100,0xedb124804b8ba3b28ed8fb97)],
    [(1750,0x3b624104a6b27b0fed43b8a),(2200,0x7645008a8b13b0ced3bb8a)],
    [(1750,0xed892004eaf2ecebb7a),(3300,0xec892116a7faeeece3b7a)],
    [(1750,0xed9024bb92aacfec7bb67),(4400,0x3b32484aacaec73b66)],
    [(1750,0x3b2238f9062a5ebf7b4f),(5500,0xe6482a29febebb4e)],
    [(1750,0x764474f05271eb4fb30),(6600,0x1d900926aeb43b2f)],
    [(1750,0x3b1000aa7fb09),(7700,0x3b040a28ea6bb07)],
    [(1750,0x39879e0b3f696fad4),(8800,0x1c486953ad2)],
    [(1750,0xec476707ffa8b),(8269,0x1cc6a727dba88)],
    [(1750,0xec0f78dce5f7a21),(7169,0x60c5e5bfa1b)],
    [(6069,0x1c25f96c)]] (by decide +kernel)
private theorem pq214_1 : plan214.DiagAudit 12100 13364 0 :=
  Page.packT101_ok 1264 [
    [(4969,0x1)]] (by decide +kernel)
theorem audit214 : plan214.Audit 0 plan214.stop 16325390762349909360582000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq214_0 pq214_1) (by decide +kernel)

def plan216 : Page := ⟨52000,17068,298338,9,9,40805428,1038,46614,2847,24,6,838,687,10401⟩
private theorem pq216_0 : plan216.DiagAudit 0 12960 18752037079161737234517120 :=
  Page.packT101_ok 1440 [
    [(1440,0x76d8924024b8be7b36edb7b9e)],
    [(1600,0x1db240804a6b3fb14ed53b8d),(2880,0x76cca00a56b10ed4bb8c)],
    [(1600,0x76c490024a73aeaeccfb76),(4320,0x1db220932ae5ecc7b75)],
    [(1600,0x1db024aa70a2b3ec23b57),(5760,0x764490e2adec17b56)],
    [(1600,0x76240349da6ceb3fb2d),(7200,0x1d8922264eb2bb2b)],
    [(1600,0x3b0049f889ffaf0),(8640,0xe448a9e7aee)],
    [(1600,0xec07e7082fa95),(8429,0x388480ba91)],
    [(1600,0x388ace54f9fe),(6989,0xe05139f8)],
    [(5549,0x70cb)]] (by decide +kernel)
private theorem pq216_1 : plan216.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit216 : plan216.Audit 0 plan216.stop 18752037079161737234517120 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq216_0 pq216_1) (by decide +kernel)

def plan218 : Page := ⟨52000,17068,295384,11,11,40799628,1038,46614,2847,24,12,887,727,10401⟩
private theorem pq218_0 : plan218.DiagAudit 0 12300 20705841379887559582620096 :=
  Page.packT101_ok 820 [
    [(820,0x7623638093bacded0fba5)],
    [(1450,0x71149c92f28b7ab2ecc7b9c),(1640,0x1d892873aa8ecb3b9a)],
    [(1450,0x760d7c797081fa94ec73b91),(2460,0x38927d7a89ec5fb8f)],
    [(1450,0x1c45d7295e272ec13b84),(3280,0x3b02727a66ebfbb82)],
    [(1450,0x1d83d7227d24ceba7b75),(4100,0xe4223eeb8bb73)],
    [(1450,0x701a9c220eb27b63),(4920,0xec1210eb07b61)],
    [(1450,0x3b08ce4ef9eeea8fb4e),(5740,0x1c41dbea6bb4b)],
    [(1450,0x7038e3d39b4e9dfb33),(6560,0x2c19ee9b3b30)],
    [(1450,0x3850f690bb13),(7380,0x38156e8dbb0f)],
    [(1450,0x1c0f791de80faeb),(8200,0xb47cfae6)],
    [(1450,0x70bae6d7ab7),(8869,0xe0687ab0)],
    [(1450,0x703ae54fa74),(8049,0x144eba6b)],
    [(1450,0x1c34ba19),(7229,0x22c3a0d)],
    [(6409,0x7188)],
    [(5589,0x8b7)]] (by decide +kernel)
private theorem pq218_1 : plan218.DiagAudit 12300 13364 0 :=
  Page.packT101_ok 1064 [
    [(4769,0x1)]] (by decide +kernel)
theorem audit218 : plan218.Audit 0 plan218.stop 20705841379887559582620096 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq218_0 pq218_1) (by decide +kernel)

def plan220 : Page := ⟨52000,17068,259938,13,14,40790928,1038,46614,2847,27,5,814,667,10401⟩
private theorem pq220_0 : plan220.DiagAudit 0 11520 16270138857902917553414400 :=
  Page.packT101_ok 1440 [
    [(1440,0x76db124904824a5233eedabb91)],
    [(1600,0x76d822410420dcad2fb7a),(2880,0xed922420826ab15ed2bb7a)],
    [(1600,0x1db624900929ae7ec93b5c),(4320,0x76d9124129cac87b5b)],
    [(1600,0x3b6c491efd185e4b8bbbb32),(5760,0x3b6448413abafb31)],
    [(1600,0x3b644904e094a93af7),(7200,0x1d920118a83af5)],
    [(1600,0x1db10453828f3aa0),(8640,0x7644228d7a9d)],
    [(1600,0x76c4597068ba1c),(8429,0x3912663a18)],
    [(1600,0x7602bb94a),(6989,0x1c277942)]] (by decide +kernel)
private theorem pq220_1 : plan220.DiagAudit 11520 13364 0 :=
  Page.packT101_ok 1844 [
    [(5549,0x800)]] (by decide +kernel)
theorem audit220 : plan220.Audit 0 plan220.stop 16270138857902917553414400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq220_0 pq220_1) (by decide +kernel)

def plan223 : Page := ⟨52000,17068,200861,19,20,40773528,1038,46614,2847,36,12,887,727,10401⟩
private theorem pq223_0 : plan223.DiagAudit 0 11000 11283152262373458015450000 :=
  Page.packT101_ok 1100 [
    [(1100,0x3b1147c8a730fda73eba3b55)],
    [(1750,0xec061727dc23ceaf7b38),(2200,0x39a237da2dead7b35)],
    [(1750,0x1d82ff1cdcb7f8a27b14),(3300,0xe411e9e9ffb10)],
    [(1750,0x760f9c89f2927ae6),(4400,0x1c477fa8f7ae1)],
    [(1750,0xec28794be7e7aab),(5500,0x7127abaa5)],
    [(1750,0x1c03f8d0e653a5d),(6600,0x70ace603a56)],
    [(1750,0x702fe4439f6),(7700,0x1c3d79ec)],
    [(1750,0x1c16b968),(8800,0x20d395a)],
    [(1750,0x709c),(8269,0x886)],
    [(7169,0x800)]] (by decide +kernel)
private theorem pq223_1 : plan223.DiagAudit 11000 13364 0 :=
  Page.packT101_ok 2364 [
    [(6069,0x1)]] (by decide +kernel)
theorem audit223 : plan223.Audit 0 plan223.stop 11283152262373458015450000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq223_0 pq223_1) (by decide +kernel)

def plan225 : Page := ⟨52000,17068,189046,25,28,40750328,1038,46614,2847,43,12,849,959,7562⟩
private theorem pq225_0 : plan225.DiagAudit 0 8640 12831495888844821957834240 :=
  Page.packT101_ok 1440 [
    [(1440,0x7620138e1271eb6bb3d)],
    [(1600,0xed80c5e4df8aa6bb0e),(2880,0x3b401210ea43b0b)],
    [(1600,0x3b0165c9af0913ace),(4320,0x1d8948dfac9)],
    [(1600,0x76c263932e747a73),(5760,0x3b206ffa6c)],
    [(1600,0x3b073e4bf9f0),(7200,0xe24579e6)],
    [(1600,0xec0e3928),(8640,0x1c037917)]] (by decide +kernel)
private theorem pq225_1 : plan225.DiagAudit 8640 12960 0 :=
  Page.packT101_ok 4320 [
    [(8429,0x800)]] (by decide +kernel)
private theorem pq225_2 : plan225.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    []] (by decide +kernel)
theorem audit225 : plan225.Audit 0 plan225.stop 12831495888844821957834240 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq225_0 (Page.DiagAudit.append pq225_1 pq225_2)) (by decide +kernel)

def plan229 : Page := ⟨52000,17068,223384,49,56,40669128,1038,46614,2847,64,12,570,1067,4559⟩
private theorem pq229_0 : plan229.DiagAudit 0 8640 20380199692398714225561600 :=
  Page.packT101_ok 1440 [
    [(1440,0x1db605bd0bbe40b932dc16b2bb16)],
    [(1600,0xedb2105c126e5eb94a0bada),(2880,0x1db224889dfad6)],
    [(1600,0xed801e9c1bae883a89),(4320,0x76c812847a82)],
    [(1600,0x1db03be2b7922e667a14),(5760,0xed90fde60fa0b)],
    [(7200,0x7682c7958)],
    [(8640,0x82c)]] (by decide +kernel)
private theorem pq229_1 : plan229.DiagAudit 8640 11520 0 :=
  Page.packT101_ok 2880 [
    [(8429,0x1)]] (by decide +kernel)
private theorem pq229_2 : plan229.DiagAudit 11520 12960 0 :=
  Page.packT101_ok 1440 [
    []] (by decide +kernel)
private theorem pq229_3 : plan229.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    []] (by decide +kernel)
theorem audit229 : plan229.Audit 0 plan229.stop 20380199692398714225561600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq229_0 pq229_1) (Page.DiagAudit.append pq229_2 pq229_3)) (by decide +kernel)

def plan230 : Page := ⟨52000,17068,231581,57,64,40645928,1038,46614,2847,67,12,520,1090,4063⟩
private theorem pq230_0 : plan230.DiagAudit 0 7700 21805007911972655135884800 :=
  Page.packT101_ok 1100 [
    [(1100,0x3b6c411cbc0367ca4b53b1b)],
    [(1750,0x76d81199c162e6bf94a83af0),(2200,0xed820498a5baec)],
    [(1750,0x1db102b38ffe0d5f297bab9),(3300,0x1db62486947ab3)],
    [(1750,0x3b602138e2e50b9a4e827a71),(4400,0x76cc027e7a6a)],
    [(2088,0x1db035e293915e627a08),(5500,0x1db2061ba08)],
    [(6600,0x7623a3981)],
    [(7700,0x70bd)]] (by decide +kernel)
private theorem pq230_1 : plan230.DiagAudit 7700 11000 0 :=
  Page.packT101_ok 3300 [
    [(9369,0x1)]] (by decide +kernel)
private theorem pq230_2 : plan230.DiagAudit 11000 13200 0 :=
  Page.packT101_ok 1100 [
    [],
    []] (by decide +kernel)
private theorem pq230_3 : plan230.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    []] (by decide +kernel)
theorem audit230 : plan230.Audit 0 plan230.stop 21805007911972655135884800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq230_0 pq230_1) (Page.DiagAudit.append pq230_2 pq230_3)) (by decide +kernel)

def plan234 : Page := ⟨52000,17068,267891,77,78,40605328,1038,46614,2847,79,24,500,1227,3480⟩
private theorem pq234_0 : plan234.DiagAudit 0 8200 25892434491376120035243840 :=
  Page.packT101_ok 820 [
    [(820,0xec047f20bcbff4a03b02)],
    [(1450,0x1d8217181ca0f094fae0),(1640,0x760fdc83788f3ad7)],
    [(1450,0x3b070e3eb989e87bab8),(2460,0xe045c5af280faad)],
    [(1450,0x7012e29f940e783a87),(3280,0xec157907e703a7b)],
    [(1450,0xec1138eae65fa4c),(4100,0x3b0a5e5c3a3d)],
    [(2071,0x3b056e4679f2),(4920,0xe243f9f2)],
    [(5740,0x1c253993)],
    [(6560,0x7118)],
    [(7380,0x873)],
    [(8200,0x1)]] (by decide +kernel)
private theorem pq234_1 : plan234.DiagAudit 8200 10660 0 :=
  Page.packT101_ok 2460 [
    [(8869,0x1)]] (by decide +kernel)
private theorem pq234_2 : plan234.DiagAudit 10660 13120 0 :=
  Page.packT101_ok 820 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq234_3 : plan234.DiagAudit 13120 13364 0 :=
  Page.packT101_ok 244 [
    []] (by decide +kernel)
theorem audit234 : plan234.Audit 0 plan234.stop 25892434491376120035243840 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq234_0 pq234_1) (Page.DiagAudit.append pq234_2 pq234_3)) (by decide +kernel)

def plan243 : Page := ⟨37000,12145,210177,11,12,45020679,1038,46614,2847,17,6,684,560,7401⟩
private theorem pq243_0 : plan243.DiagAudit 0 9020 3471114543874956375660360 :=
  Page.packT101_ok 820 [
    [(820,0x3b624717265ba8aabb03ed5bb9d)],
    [(1450,0x1d891efc149ffae1ecf7b8e),(1640,0x7324269d7adbecebb8d)],
    [(1450,0x3b0043b90937ab9ec7fb7b),(2460,0xe4814907ab1ec73b7a)],
    [(1450,0x7642e792ae2288ebefb63),(3280,0x1d01080fa7febdbb62)],
    [(1450,0xec4677297da4ceb33b45),(4100,0x7221240eb1fb43)],
    [(1450,0x1d80e6e5cba01ea4bb1d),(4920,0xe409f3ea2bb1b)],
    [(1450,0x760cfc827491bae8),(5740,0x38888f3ae4)],
    [(1450,0xec1cf928e787a9e),(6406,0x90753a99)],
    [(1450,0x7080e55fa34),(5586,0x12517a2d)],
    [(1450,0x1c22b995),(4766,0x21b398a)],
    [(3946,0x863)]] (by decide +kernel)
private theorem pq243_1 : plan243.DiagAudit 9020 9509 0 :=
  Page.packT101_ok 489 [
    [(3126,0x1)]] (by decide +kernel)
theorem audit243 : plan243.Audit 0 plan243.stop 3471114543874956375660360 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq243_0 pq243_1) (by decide +kernel)

def plan253 : Page := ⟨37000,12145,186087,73,80,44823479,1038,46614,2847,54,12,340,807,2550⟩
private theorem pq253_0 : plan253.DiagAudit 0 5740 4658385984772505935838640 :=
  Page.packT101_ok 820 [
    [(820,0x76c03af199c92f301ceef4a77afd)],
    [(1450,0x762061f24bcc5f097baca),(1640,0x76c80693bac4)],
    [(1450,0x76c1238b6e49b998e83fa89),(2460,0x1d9027eba80)],
    [(1450,0x3b027e297925e6aba34),(3280,0x3b1263fa28)],
    [(4100,0x7643ff9b1)],
    [(4920,0x1c0c7909)],
    [(5740,0x804)]] (by decide +kernel)
private theorem pq253_1 : plan253.DiagAudit 5740 7380 0 :=
  Page.packT101_ok 1640 [
    [(6406,0x1)]] (by decide +kernel)
private theorem pq253_2 : plan253.DiagAudit 7380 9020 0 :=
  Page.packT101_ok 820 [
    [],
    []] (by decide +kernel)
private theorem pq253_3 : plan253.DiagAudit 9020 9509 0 :=
  Page.packT101_ok 489 [
    []] (by decide +kernel)
theorem audit253 : plan253.Audit 0 plan253.stop 4658385984772505935838640 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq253_0 pq253_1) (Page.DiagAudit.append pq253_2 pq253_3)) (by decide +kernel)

def plan254 : Page := ⟨37000,12145,195141,81,90,49018430,1038,46614,2847,58,12,347,874,2410⟩
private theorem pq254_0 : plan254.DiagAudit 0 4920 4337688532275260878245600 :=
  Page.packT101_ok 820 [
    [(820,0xed885fe086f2cdce172a03ae0)],
    [(1450,0x3b608fc109e5b39d3e8f7aa9),(1640,0x76c8068b3aa1)],
    [(1450,0xed8095e40f974e7a7a62),(2460,0x1d90074fa59)],
    [(1501,0x76c1e38f7e5eba02),(3280,0x3b125879f9)],
    [(4100,0x768323979)],
    [(4920,0x70c3)]] (by decide +kernel)
private theorem pq254_1 : plan254.DiagAudit 4920 7380 0 :=
  Page.packT101_ok 2460 [
    [(7226,0x1)]] (by decide +kernel)
private theorem pq254_2 : plan254.DiagAudit 7380 9020 0 :=
  Page.packT101_ok 820 [
    [],
    []] (by decide +kernel)
private theorem pq254_3 : plan254.DiagAudit 9020 9509 0 :=
  Page.packT101_ok 489 [
    []] (by decide +kernel)
theorem audit254 : plan254.Audit 0 plan254.stop 4337688532275260878245600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq254_0 pq254_1) (Page.DiagAudit.append pq254_2 pq254_3)) (by decide +kernel)

def plan268 : Page := ⟨88021,28892,440000,13,13,36804541,1038,48254,2760,46,24,1926,1580,17605⟩
private theorem pq268_0 : plan268.DiagAudit 0 19800 277092143094830382571473792 :=
  Page.packT101_ok 1800 [
    [(1800,0x760f1c7ff0853aa1eca3b9b)],
    [(1800,0x1c45d7297ea78ec33b8c),(3600,0xec25b92ce71fa69ec17b8b)],
    [(1800,0x1d834f20dd248ebabb7a),(5400,0x381f71c3e236eb87b78)],
    [(1800,0x388b4e57fa0feb07b64),(7200,0x76113d1faeadbb61)],
    [(1800,0x7052e4379cbea3bb48),(9000,0xe03dc9b3ea0bb44)],
    [(1800,0x1d85578943b23),(10800,0x3815ce907b1f)],
    [(1800,0x1c0bb916e80faf3),(12600,0xe87c3aed)],
    [(1800,0x7097e687ab3),(14400,0xe0623aab)],
    [(1800,0x1c47fa5b),(14493,0x1c3fba50)],
    [(1800,0x1c1ab9de),(12693,0x20e79cd)],
    [(2295,0x70dc),(10893,0x903)]] (by decide +kernel)
private theorem pq268_1 : plan268.DiagAudit 19800 22622 0 :=
  Page.packT101_ok 2822 [
    [(9093,0x1)]] (by decide +kernel)
theorem audit268 : plan268.Audit 0 plan268.stop 277092143094830382571473792 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq268_0 pq268_1) (by decide +kernel)

def plan272 : Page := ⟨88021,28892,360000,17,17,36792941,1038,48254,2760,57,24,1743,1429,17605⟩
private theorem pq272_0 : plan272.DiagAudit 0 18000 190813682421026782279089408 :=
  Page.packT101_ok 1800 [
    [(1800,0xec46d72bbe26eebd7b70)],
    [(1800,0x1d844f22fc23beb43b59),(3600,0x1d82ff1e5e229eb1bb56)],
    [(1800,0x1c0ab8c4e583a00ea8bb3d),(5400,0x76131c9eaea5fb39)],
    [(1800,0x760c5c867a9afb19),(7200,0xe059c99fe977b15)],
    [(1800,0xec29b964e89faec),(9000,0x71685bae6)],
    [(1800,0x1c09f8fbe74fab2),(10800,0x7606fbaaa)],
    [(1800,0x7075e5a7a65),(12600,0xe053ba5c)],
    [(1800,0x1c37b9ff),(14400,0x1c2eb9f2)],
    [(1800,0x1c077972),(14493,0x715f)],
    [(1800,0x70a3),(12693,0x886)]] (by decide +kernel)
private theorem pq272_1 : plan272.DiagAudit 18000 22622 0 :=
  Page.packT101_ok 4622 [
    [(10893,0x800)]] (by decide +kernel)
theorem audit272 : plan272.Audit 0 plan272.stop 190813682421026782279089408 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq272_0 pq272_1) (by decide +kernel)

def plan282 : Page := ⟨88021,28892,350625,45,48,36703041,1038,48254,2760,101,48,1046,1937,7792⟩
private theorem pq282_0 : plan282.DiagAudit 0 14400 308153626543479445207649280 :=
  Page.packT101_ok 1440 [
    [(1440,0x760dfc8c769f7b31)],
    [(1600,0xe03dc69f0943b14),(2880,0xec2ab96be8d7b0b)],
    [(1600,0x1c20f94ae86faf1),(4320,0x1c153922e7efae6)],
    [(1600,0x1c0978fce773ac7),(5760,0x3b0cde6dfaba)],
    [(1600,0x709fe64ba93),(7200,0x7066e593a82)],
    [(1600,0x702ee4e3a52),(8640,0xec403a3e)],
    [(2449,0x1c2979e7),(10080,0x1c1fb9e7)],
    [(11520,0x7176)],
    [(12960,0x8de)],
    [(14400,0x800)]] (by decide +kernel)
private theorem pq282_1 : plan282.DiagAudit 14400 18720 0 :=
  Page.packT101_ok 4320 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq282_2 : plan282.DiagAudit 18720 21600 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq282_3 : plan282.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit282 : plan282.Audit 0 plan282.stop 308153626543479445207649280 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq282_0 pq282_1) (Page.DiagAudit.append pq282_2 pq282_3)) (by decide +kernel)

def plan284 : Page := ⟨88021,28892,388000,53,56,36679841,1038,48254,2760,112,48,930,1834,7321⟩
private theorem pq284_0 : plan284.DiagAudit 0 14400 344500949571654382811596800 :=
  Page.packT101_ok 1440 [
    [(1440,0x76131c99f69fbb25)],
    [(1600,0xe095c7870947b07),(2880,0x701ce32397ae8dbafe)],
    [(1600,0xec28b95ae86fae3),(4320,0x1c1d3933e7efad7)],
    [(1600,0x1c11f90de773ab6),(5760,0x1c03f8dee6dbaa8)],
    [(1600,0x3b0b1e647a80),(7200,0x7079e593a6e)],
    [(1600,0x7041e4dfa3c),(8640,0xec3fba26)],
    [(10080,0x1c2339cb)],
    [(11520,0x7155)],
    [(12960,0x8b5)],
    [(14400,0x1)]] (by decide +kernel)
private theorem pq284_1 : plan284.DiagAudit 14400 18720 0 :=
  Page.packT101_ok 4320 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq284_2 : plan284.DiagAudit 18720 21600 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq284_3 : plan284.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit284 : plan284.Audit 0 plan284.stop 344500949571654382811596800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq284_0 pq284_1) (Page.DiagAudit.append pq284_2 pq284_3)) (by decide +kernel)

def plan291 : Page := ⟨88021,28892,440000,72,72,36633441,1038,48254,2760,128,48,707,1671,6112⟩
private theorem pq291_0 : plan291.DiagAudit 0 14300 403540850363971815823680000 :=
  Page.packT101_ok 1100 [
    [(1100,0x1d82bf1bbcb374a2fb1f)],
    [(1750,0x380d714dc9b709a7b07),(2200,0x3b078e4379a9e93bafe)],
    [(1750,0x3b068e40399de90faec),(3300,0x7035e34b976e893ae1)],
    [(1750,0x7023e30f969e85facc),(4400,0xec24393ce7d3ac0)],
    [(1750,0xec1fb92de79baa8),(5500,0x1c10f8fbe6f7a99)],
    [(1750,0x1c0bf8eae6b7a7d),(6600,0x3b0afe5fba6b)],
    [(2239,0x3b089e573a3e),(7700,0x7041e4d7a36)],
    [(8800,0xec3879f5)],
    [(9900,0x1c1d39a8)],
    [(11000,0x7148)],
    [(12100,0x8cf)],
    [(13200,0x82f)],
    [(14300,0x1)]] (by decide +kernel)
private theorem pq291_1 : plan291.DiagAudit 14300 17600 0 :=
  Page.packT101_ok 3300 [
    [(14593,0x1)]] (by decide +kernel)
private theorem pq291_2 : plan291.DiagAudit 17600 22000 0 :=
  Page.packT101_ok 1100 [
    [],
    [],
    [],
    []] (by decide +kernel)
private theorem pq291_3 : plan291.DiagAudit 22000 22622 0 :=
  Page.packT101_ok 622 [
    []] (by decide +kernel)
theorem audit291 : plan291.Audit 0 plan291.stop 403540850363971815823680000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq291_0 pq291_1) (Page.DiagAudit.append pq291_2 pq291_3)) (by decide +kernel)

def plan296 : Page := ⟨88021,28892,453462,77,77,36618941,1038,48254,2760,134,24,615,1505,5890⟩
private theorem pq296_0 : plan296.DiagAudit 0 12600 386542486687955254647962400 :=
  Page.packT101_ok 1800 [
    [(1800,0x76c081c1c166e008b37b14)],
    [(1800,0xedb00089f2bbc02a67aea),(3600,0xed80133c133e60b96a33ae5)],
    [(1800,0xed8015dc7ff2a5cd3f0967ab4),(5400,0x3b601db8cbe48b86927aad)],
    [(1800,0x3b6022f8e6e5139a4e823a6e),(7200,0x1db048e2a7827cfa65)],
    [(9000,0x3b6045c4870613a07)],
    [(10800,0x7643c3988)],
    [(12600,0x20678d3)]] (by decide +kernel)
private theorem pq296_1 : plan296.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq296_2 : plan296.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq296_3 : plan296.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit296 : plan296.Audit 0 plan296.stop 386542486687955254647962400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq296_0 pq296_1) (Page.DiagAudit.append pq296_2 pq296_3)) (by decide +kernel)

def plan299 : Page := ⟨88021,28892,461538,80,80,36610241,1038,48254,2760,138,24,670,1674,5770⟩
private theorem pq299_0 : plan299.DiagAudit 0 12600 393312679836578979143227200 :=
  Page.packT101_ok 1800 [
    [(1800,0x1db6051c8049f835bc16b27b0f)],
    [(1800,0x3b6c4447045b95fe0fbf4a57ae4),(3600,0x76c409ee3a3934e60b88a23adf)],
    [(1800,0xed8063e080f2a5cd370953aad),(5400,0x3b604fc0cde48ba290faa6)],
    [(1800,0x1db034e2338e6e50b9a0e80ba67),(7200,0x1db04ae2a7927b7a5d)],
    [(9000,0x3b6037c44705f79fe)],
    [(10800,0x76039b97d)],
    [(12600,0x20338c4)]] (by decide +kernel)
private theorem pq299_1 : plan299.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq299_2 : plan299.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq299_3 : plan299.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit299 : plan299.Audit 0 plan299.stop 393312679836578979143227200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq299_0 pq299_1) (Page.DiagAudit.append pq299_2 pq299_3)) (by decide +kernel)

def plan300 : Page := ⟨88021,28892,464231,81,90,49018430,1038,48254,2760,139,48,970,2445,5732⟩
private theorem pq300_0 : plan300.DiagAudit 0 12600 379147921854166654588540800 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b087e45b9abe91fae5)],
    [(1800,0x701fe2ef95ce817ab4),(3600,0xec227931e78faa8)],
    [(1800,0x1c1378fce6d3a77),(5400,0x1c03b8c7e62fa67)],
    [(1800,0x3b086e547a28),(7200,0x7042e473a14)],
    [(9000,0x1c2579a7)],
    [(10800,0x7115)],
    [(12600,0x83f)]] (by decide +kernel)
private theorem pq300_1 : plan300.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq300_2 : plan300.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq300_3 : plan300.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit300 : plan300.Audit 0 plan300.stop 379147921854166654588540800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq300_0 pq300_1) (Page.DiagAudit.append pq300_2 pq300_3)) (by decide +kernel)

def plan306 : Page := ⟨75000,24618,443076,5,5,38939716,1038,48254,2760,30,12,1729,1419,15001⟩
private theorem pq306_0 : plan306.DiagAudit 0 17500 141339957438366248007744000 :=
  Page.packT101_ok 2500 [
    [(2100,0x762493ee125deaf7b18edafbb0),(2500,0x3b1243aad7b14edabbb0)],
    [(2100,0x3b20008a27af0ed43ba1),(5000,0x764098a03aebed3bba0)],
    [(2100,0x7303b782923abdecb3b8c),(7500,0xec8068f7ab6eca3b8b)],
    [(2100,0x1d80f0e2278ebe7b6e),(10000,0x7206a6febd7b6c)],
    [(2100,0x711dbca19eac7b41),(12500,0x7319dd20ceaafb3f)],
    [(2100,0x1c06d7490baf7),(12119,0x1c2e7977e8e3af4)],
    [(2100,0x709ce607a6c),(9619,0x105b3a65)]] (by decide +kernel)
private theorem pq306_1 : plan306.DiagAudit 17500 19275 27422859851007315480000 :=
  Page.packT101_ok 1775 [
    [(7119,0x8e3)]] (by decide +kernel)
theorem audit306 : plan306.Audit 0 plan306.stop 141367380298217255323224000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq306_0 pq306_1) (by decide +kernel)

def plan307 : Page := ⟨75000,24618,438816,6,6,38936816,1038,48254,2760,32,12,1641,1347,15001⟩
private theorem pq307_0 : plan307.DiagAudit 0 17500 136226046318409919492635200 :=
  Page.packT101_ok 2500 [
    [(2100,0x1d90002aadfb11ed93ba9),(2500,0x1c007920aaabfb0ded8bba8)],
    [(2100,0x1d981cbc86a03ae6ed1bb97),(5000,0x7624189dfae1ed0fb97)],
    [(2100,0xe40156eaaafec7bb7f),(7500,0xec8128bfaa8ec6bb7e)],
    [(2100,0x1d88e1e1265eb9fb5d),(10000,0x7305a5beb8bb5c)],
    [(2100,0x711abc200ea63b2a),(12500,0xe801f1ea47b28)],
    [(2100,0x1c05b72883ad7),(12119,0x706853ad3)],
    [(2100,0x7068e53ba3c),(9619,0x124e3a33)]] (by decide +kernel)
private theorem pq307_1 : plan307.DiagAudit 17500 19275 10204920357035650569600 :=
  Page.packT101_ok 1775 [
    [(7119,0x88d)]] (by decide +kernel)
theorem audit307 : plan307.Audit 0 plan307.stop 136236251238766955143204800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq307_0 pq307_1) (by decide +kernel)

def plan320 : Page := ⟨75000,24618,272662,25,28,38873016,1038,48254,2760,61,24,1225,1383,10907⟩
private theorem pq320_0 : plan320.DiagAudit 0 12600 93752281734522236357875200 :=
  Page.packT101_ok 1800 [
    [(1800,0xec450f24dc23ceb2bb4f)],
    [(1800,0xec0c38c3e5679f3ea47b2a),(3600,0x7611bc9d8ea0fb25)],
    [(1800,0x76093c77f0927afa),(5400,0x1c00f8a8dfaf3)],
    [(1800,0xec1a7928e7b7ab9),(7200,0x71475bab0)],
    [(1800,0x3b093e5d7a60),(9000,0xe2557a54)],
    [(1800,0xec33f9e2),(10800,0x1c2879d1)],
    [(1800,0x3b129),(12600,0x710f)]] (by decide +kernel)
private theorem pq320_1 : plan320.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(12019,0x800)]] (by decide +kernel)
private theorem pq320_2 : plan320.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit320 : plan320.Audit 0 plan320.stop 93752281734522236357875200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq320_0 (Page.DiagAudit.append pq320_1 pq320_2)) (by decide +kernel)

def plan321 : Page := ⟨75000,24618,272662,29,32,38861416,1038,48254,2760,66,24,1261,1651,9403⟩
private theorem pq321_0 : plan321.DiagAudit 0 12600 97911096578411462663961600 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b03ce2e7938e6eba3feb1bb45)],
    [(1800,0x1d824f1abcb1faa33b1e),(3600,0x1c02f89ee4df9d9e9f7b19)],
    [(1800,0x3b05ae3e399ae907aea),(5400,0xe027c60788bbae3)],
    [(1800,0xec1bf925e78baa4),(7200,0x712727a9b)],
    [(1800,0x3b08be58fa44),(9000,0xe0507a37)],
    [(1800,0xec2cf9bc),(10800,0x1c20b9a9)],
    [(12600,0x70d2)]] (by decide +kernel)
private theorem pq321_1 : plan321.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(12019,0x1)]] (by decide +kernel)
private theorem pq321_2 : plan321.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit321 : plan321.Audit 0 plan321.stop 97911096578411462663961600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq321_0 (Page.DiagAudit.append pq321_1 pq321_2)) (by decide +kernel)

def plan328 : Page := ⟨75000,24618,365325,69,72,38745416,1038,48254,2760,107,24,687,1597,5295⟩
private theorem pq328_0 : plan328.DiagAudit 0 11520 159133980945386397804917760 :=
  Page.packT101_ok 1440 [
    [(1440,0xec08aee403955e6b386af3b16)],
    [(1600,0x3b602af906e58f80a2baef),(2880,0x3b00efc6b726fccdf89efae9)],
    [(1600,0x76c4547219cba7093babe),(4320,0xec43771afca2728ebab6)],
    [(1600,0x76c0d38a3e453989e80ba80),(5760,0x1db061e367960e7aba76)],
    [(2066,0x76022390be64fa23),(7200,0x1d90e9e617a23)],
    [(8640,0x7624079b6)],
    [(10080,0x1c12f921)],
    [(11520,0x846)]] (by decide +kernel)
private theorem pq328_1 : plan328.DiagAudit 11520 15840 0 :=
  Page.packT101_ok 4320 [
    [(13099,0x1)]] (by decide +kernel)
private theorem pq328_2 : plan328.DiagAudit 15840 18720 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq328_3 : plan328.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit328 : plan328.Audit 0 plan328.stop 159133980945386397804917760 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq328_0 pq328_1) (Page.DiagAudit.append pq328_2 pq328_3)) (by decide +kernel)

def plan344 : Page := ⟨52000,17068,298338,9,9,40805428,1038,48254,2760,24,12,1139,934,10401⟩
private theorem pq344_0 : plan344.DiagAudit 0 12960 21681920870746666265767680 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b116bc9a728e3abbecdfb9f)],
    [(1600,0x76038b96de7efa8bec57b8d),(2880,0x1d05ef27a7a80ec43b8c)],
    [(1600,0x1d8407231e250ebafb77),(4320,0xe22242eb97b75)],
    [(1600,0x7115dc206ead7b58),(5760,0x1c49f5eab7b56)],
    [(1600,0x7028e39f9a9e9bfb2e),(7200,0x38193e993b2b)],
    [(1600,0x1c14392de83faf3),(8640,0xa6803aee)],
    [(1600,0x7080e623a99),(8429,0x105cba91)],
    [(1600,0x1c2dfa05),(6989,0x22479f8)],
    [(5549,0x8cb)]] (by decide +kernel)
private theorem pq344_1 : plan344.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit344 : plan344.Audit 0 plan344.stop 21681920870746666265767680 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq344_0 pq344_1) (by decide +kernel)

def plan345 : Page := ⟨52000,17068,296861,10,10,40802528,1038,48254,2760,24,12,1139,934,10401⟩
private theorem pq345_0 : plan345.DiagAudit 0 12960 22488284563678291249670400 :=
  Page.packT101_ok 1440 [
    [(1440,0x7600a2f4913ac4ecf7ba2)],
    [(1600,0x760d7c797081fa94ec73b91),(2880,0x38907d3a89ec5fb8f)],
    [(1600,0x1d847f249da58ebc7b7a),(4320,0xe2224aebafb78)],
    [(1600,0x388bae58ba0deaefb5b),(5760,0xe121d1fceacbb59)],
    [(1600,0x7030e3bb9aee9cfb31),(7200,0x38998e99fb2d)],
    [(1600,0x1c153930e847af4),(8640,0xa880baef)],
    [(1600,0x707ee61fa97),(8429,0x125c3a8f)],
    [(1600,0x1c2bf9ff),(6989,0x22239f2)],
    [(5549,0x8ba)]] (by decide +kernel)
private theorem pq345_1 : plan345.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit345 : plan345.Audit 0 plan345.stop 22488284563678291249670400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq345_0 pq345_1) (by decide +kernel)

def plan353 : Page := ⟨52000,17068,189046,25,28,40750328,1038,48254,2760,43,12,960,1084,7562⟩
private theorem pq353_0 : plan353.DiagAudit 0 9000 14326564867274358845596800 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b1009df341d272eb6fb3e)],
    [(1800,0x1d88a7e46f86a1fb00),(3600,0x76241f7e9f3afc)],
    [(1800,0x1db064e3bf97ee843aa5),(5400,0x3982803a9f)],
    [(1800,0x1db0ade57fa17),(7200,0xe051ba0d)],
    [(1800,0xec0eb929),(9000,0x2037917)]] (by decide +kernel)
private theorem pq353_1 : plan353.DiagAudit 9000 12600 0 :=
  Page.packT101_ok 3600 [
    [(8069,0x800)]] (by decide +kernel)
private theorem pq353_2 : plan353.DiagAudit 12600 13364 0 :=
  Page.packT101_ok 764 [
    []] (by decide +kernel)
theorem audit353 : plan353.Audit 0 plan353.stop 14326564867274358845596800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq353_0 (Page.DiagAudit.append pq353_1 pq353_2)) (by decide +kernel)

def plan365 : Page := ⟨52000,17068,291249,91,100,48989430,1038,48254,2760,87,12,408,1084,3201⟩
private theorem pq365_0 : plan365.DiagAudit 0 7200 26576481980942736137107200 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b6c800491f0004a67ad9)],
    [(1600,0x76d81147c02ddcda7091ba91),(2880,0x3b6013c27f40148e7a8b)],
    [(1600,0x1db608bc8e1e4c3982e75ba2d),(4320,0x3b6c892713a24)],
    [(5760,0x1db3047f993)],
    [(7200,0x1c0878b4)]] (by decide +kernel)
private theorem pq365_1 : plan365.DiagAudit 7200 11520 0 :=
  Page.packT101_ok 4320 [
    [(9869,0x1)]] (by decide +kernel)
private theorem pq365_2 : plan365.DiagAudit 11520 12960 0 :=
  Page.packT101_ok 1440 [
    []] (by decide +kernel)
private theorem pq365_3 : plan365.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    []] (by decide +kernel)
theorem audit365 : plan365.Audit 0 plan365.stop 26576481980942736137107200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq365_0 pq365_1) (Page.DiagAudit.append pq365_2 pq365_3)) (by decide +kernel)

def plan369 : Page := ⟨37000,12145,214381,7,8,45032279,1038,48254,2760,17,6,935,768,7401⟩
private theorem pq369_0 : plan369.DiagAudit 0 8640 3514790555258052668531160 :=
  Page.packT101_ok 1440 [
    [(1440,0x1d911f5c14a0bae4ecffb8f)],
    [(1600,0x762875f0a2a5ec47b72),(2880,0xec8940eea9eec3bb71)],
    [(1600,0xec46a72a3d251eb47b48),(4320,0x7221a47eb33b46)],
    [(1600,0x70161ca27a9cfb08),(5760,0x1c09cce9afb05)],
    [(1600,0x1c1c7927e787a9d),(6386,0x90753a99)],
    [(1600,0xec38f9da),(4946,0x232b9d1)]] (by decide +kernel)
private theorem pq369_1 : plan369.DiagAudit 8640 9509 0 :=
  Page.packT101_ok 869 [
    [(3506,0x1)]] (by decide +kernel)
theorem audit369 : plan369.Audit 0 plan369.stop 3514790555258052668531160 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq369_0 pq369_1) (by decide +kernel)

def plan382 : Page := ⟨37000,12145,195141,81,90,49018430,1038,48254,2760,58,12,323,815,2410⟩
private theorem pq382_0 : plan382.DiagAudit 0 4920 4383674366950993404201360 :=
  Page.packT101_ok 820 [
    [(820,0x1db102ef911e5a782a07ae0)],
    [(1450,0x3b609dc10de5bf9d5e8fbaa9),(1640,0x76c8068b3aa1)],
    [(1450,0x76c0bf89ae41f977e7afa62),(2460,0x1d90074fa59)],
    [(1501,0x7601f78fae5f3a03),(3280,0x3b125879f9)],
    [(4100,0x768323979)],
    [(4920,0x70c3)]] (by decide +kernel)
private theorem pq382_1 : plan382.DiagAudit 4920 7380 0 :=
  Page.packT101_ok 2460 [
    [(7226,0x1)]] (by decide +kernel)
private theorem pq382_2 : plan382.DiagAudit 7380 9020 0 :=
  Page.packT101_ok 820 [
    [],
    []] (by decide +kernel)
private theorem pq382_3 : plan382.DiagAudit 9020 9509 0 :=
  Page.packT101_ok 489 [
    []] (by decide +kernel)
theorem audit382 : plan382.Audit 0 plan382.stop 4383674366950993404201360 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq382_0 pq382_1) (Page.DiagAudit.append pq382_2 pq382_3)) (by decide +kernel)

def plan390 : Page := ⟨88021,28892,510000,7,7,36821941,1467,48284,3000,40,24,704,578,17605⟩
private theorem pq390_0 : plan390.DiagAudit 0 20400 367984046253050899011917424 :=
  Page.packT101_ok 3400 [
    [(2100,0xe035796be80fa9decbfba7),(3400,0xe037c5af27cba93ecafba6)],
    [(2100,0x71205ea57ec03b91),(6800,0x3818f0657a4aebebb90)],
    [(2100,0x7079e4e39faeaffb71),(10200,0x1c49e9eadfb6f)],
    [(2100,0x1c26f97ce98bb40),(13600,0x1c1cb963e95bb3d)],
    [(2100,0x70c0e753aee),(15293,0xe2707ae8)],
    [(2100,0x1c37fa50),(11893,0x22eba44)]] (by decide +kernel)
private theorem pq390_1 : plan390.DiagAudit 20400 22622 35069596961371440297984 :=
  Page.packT101_ok 2222 [
    [(8493,0x87c)]] (by decide +kernel)
theorem audit390 : plan390.Audit 0 plan390.stop 368019115850012270452215408 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq390_0 pq390_1) (by decide +kernel)

def plan392 : Page := ⟨88021,28892,505000,9,9,36816141,1467,48284,3000,40,24,704,578,17605⟩
private theorem pq392_0 : plan392.DiagAudit 0 20400 395683169596034729093280768 :=
  Page.packT101_ok 3400 [
    [(2100,0xec07e7087bab1ecf3bad),(3400,0xe091c6df4837aa7ece3bac)],
    [(2100,0x3b0241ea6aec37b97),(6800,0x382a706b7a5dec1fb96)],
    [(2100,0xe125ca0beb2bb77),(10200,0x1c51f9eb0bb75)],
    [(2100,0x1c2a7986e9abb44),(13600,0x3816de977b40)],
    [(2100,0x70c1e753aed),(15293,0xe4703ae7)],
    [(2100,0x1c343a46),(11893,0x22a7a39)]] (by decide +kernel)
private theorem pq392_1 : plan392.DiagAudit 20400 22622 15066533830086616356864 :=
  Page.packT101_ok 2222 [
    [(8493,0x854)]] (by decide +kernel)
theorem audit392 : plan392.Audit 0 plan392.stop 395698236129864815709637632 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq392_0 pq392_1) (by decide +kernel)

def plan421 : Page := ⟨88021,28892,445385,74,74,36627641,1467,48284,3000,130,48,301,723,6019⟩
private theorem pq421_0 : plan421.DiagAudit 0 12500 534902842141192470294192000 :=
  Page.packT101_ok 2500 [
    [(2100,0x1d82b71b9cb2f6a2bb1d),(2500,0x380ef155c9cf69cfb15)],
    [(2100,0x3b054e3bb98ee8dbae1),(5000,0x7012e2d795de863ad7)],
    [(2100,0x1c147907e717a8e),(7500,0x1c00b8c4e677a7f)],
    [(10000,0x7007e3cb9ff)],
    [(12500,0x713a)]] (by decide +kernel)
private theorem pq421_1 : plan421.DiagAudit 12500 17500 0 :=
  Page.packT101_ok 5000 [
    [(16393,0x1)]] (by decide +kernel)
private theorem pq421_2 : plan421.DiagAudit 17500 22500 0 :=
  Page.packT101_ok 2500 [
    [],
    []] (by decide +kernel)
private theorem pq421_3 : plan421.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit421 : plan421.Audit 0 plan421.stop 534902842141192470294192000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq421_0 pq421_1) (Page.DiagAudit.append pq421_2 pq421_3)) (by decide +kernel)

def plan436 : Page := ⟨75000,24618,434555,7,7,38933916,1467,48284,3000,34,24,682,560,15001⟩
private theorem pq436_0 : plan436.DiagAudit 0 17000 175127708041120408463904000 :=
  Page.packT101_ok 3400 [
    [(2100,0x701cfe255ec2fba2),(3400,0x3803f061ba48ec17ba1)],
    [(2100,0x7056e4979f6eb2bb86),(6800,0x1c91e5eb0bb84)],
    [(2100,0x1c203974e9bbb5a),(10200,0x415be98bb57)],
    [(2100,0x70b2e77fb0f),(13600,0x1a733b0a)],
    [(2100,0x1c3a3a7d),(11019,0x230fa72)]] (by decide +kernel)
private theorem pq436_1 : plan436.DiagAudit 17000 19275 82884276158387809996800 :=
  Page.packT101_ok 2275 [
    [(2600,0x1),(7619,0x8c8)]] (by decide +kernel)
theorem audit436 : plan436.Audit 0 plan436.stop 175210592317278796273900800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq436_0 pq436_1) (by decide +kernel)

def plan454 : Page := ⟨75000,24618,339763,61,64,38768616,1467,48284,3000,99,48,349,770,5570⟩
private theorem pq454_0 : plan454.DiagAudit 0 10800 205268632887544990325971200 :=
  Page.packT101_ok 1800 [
    [(1800,0xe079c76f098fb23)],
    [(1800,0x1c1fb947e86baf3),(3600,0x1c103913e7dfae8)],
    [(1800,0x3b0d3e6f7ab4),(5400,0x7091e643aa5)],
    [(1800,0x703de517a5f),(7200,0x1c427a4a)],
    [(9000,0x1c13b9cb)],
    [(10800,0x710f)]] (by decide +kernel)
private theorem pq454_1 : plan454.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq454_2 : plan454.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq454_3 : plan454.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit454 : plan454.Audit 0 plan454.stop 205268632887544990325971200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq454_0 pq454_1) (Page.DiagAudit.append pq454_2 pq454_3)) (by decide +kernel)

def plan461 : Page := ⟨75000,24618,393262,80,80,38722216,1467,48284,3000,118,48,246,616,4916⟩
private theorem pq461_0 : plan461.DiagAudit 0 10800 223700110792762109188723200 :=
  Page.packT101_ok 1800 [
    [(1800,0x760e1c867096bb06)],
    [(1800,0xec283953e83fad2),(3600,0x1c19391fe7abac5)],
    [(1800,0x1c0638dfe6bfa8c),(5400,0x709de607a7b)],
    [(2285,0x7032e48ba20),(7200,0x1c3dba18)],
    [(9000,0x1c0d398d)],
    [(10800,0x8bf)]] (by decide +kernel)
private theorem pq461_1 : plan461.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq461_2 : plan461.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq461_3 : plan461.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit461 : plan461.Audit 0 plan461.stop 223700110792762109188723200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq461_0 pq461_1) (Page.DiagAudit.append pq461_2 pq461_3)) (by decide +kernel)

def plan468 : Page := ⟨52000,17068,307199,5,5,40817028,1467,48284,3000,21,24,347,284,10401⟩
private theorem pq468_0 : plan468.DiagAudit 0 12960 28587811001359518491258880 :=
  Page.packT101_ok 1440 [
    [(1440,0x1c21b99ceadfbaa)],
    [(1600,0x20c795cea37b9c),(2880,0x4942ea0bb9a)],
    [(1600,0x7111e96bb8b),(4320,0x70f1e933b88)],
    [(1600,0x70b5e873b74),(5760,0x88ee82bb71)],
    [(1600,0x18737b56),(7200,0x80de6dfb51)],
    [(1600,0x1c59fb2a),(8640,0x2527b24)],
    [(1600,0x2367ae9),(8429,0x22b7adf)],
    [(1600,0x727d),(6989,0x726b)],
    [(5549,0x980)]] (by decide +kernel)
private theorem pq468_1 : plan468.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit468 : plan468.Audit 0 plan468.stop 28587811001359518491258880 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq468_0 pq468_1) (by decide +kernel)

def plan477 : Page := ⟨52000,17068,224492,15,16,40785128,1467,48284,3000,31,24,416,341,10401⟩
private theorem pq477_0 : plan477.DiagAudit 0 11520 18918075108522520393943040 :=
  Page.packT101_ok 1440 [
    [(1440,0x1c2ab999ea43b74)],
    [(1600,0x1c0df93fe93fb56),(2880,0x7118e8f3b51)],
    [(1600,0xe07fbb2d),(4320,0x709ee79bb27)],
    [(1600,0x841e65faf6),(5760,0x1c5e3aed)],
    [(1600,0x1c43faa8),(7200,0x1c397a9c)],
    [(1600,0x2147a37),(8640,0x2053a26)],
    [(1600,0x718c),(8429,0x971)],
    [(1600,0x878),(6989,0x848)]] (by decide +kernel)
private theorem pq477_1 : plan477.DiagAudit 11520 13364 0 :=
  Page.packT101_ok 1844 [
    [(5549,0x1)]] (by decide +kernel)
theorem audit477 : plan477.Audit 0 plan477.stop 18918075108522520393943040 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq477_0 pq477_1) (by decide +kernel)

def plan483 : Page := ⟨52000,17068,190523,33,40,40715528,1467,48284,3000,50,24,289,427,5774⟩
private theorem pq483_0 : plan483.DiagAudit 0 8640 21475154938385259434073600 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b07ee4a39d7ea37b3c)],
    [(1600,0x1d857f28fbb0a),(2880,0x1c193944e89bb03)],
    [(1600,0x1c0438efe75bac5),(4320,0xe06dbabb)],
    [(1600,0x703de527a63),(5760,0x1c477a53)],
    [(1600,0x1c1ff9d0),(7200,0x20ef9b9)],
    [(8640,0x70bf)]] (by decide +kernel)
private theorem pq483_1 : plan483.DiagAudit 8640 11520 0 :=
  Page.packT101_ok 2880 [
    [(8429,0x1)]] (by decide +kernel)
private theorem pq483_2 : plan483.DiagAudit 11520 12960 0 :=
  Page.packT101_ok 1440 [
    []] (by decide +kernel)
private theorem pq483_3 : plan483.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    []] (by decide +kernel)
theorem audit483 : plan483.Audit 0 plan483.stop 21475154938385259434073600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq483_0 pq483_1) (Page.DiagAudit.append pq483_2 pq483_3)) (by decide +kernel)

def plan503 : Page := ⟨37000,12145,134513,25,32,44962679,1467,48284,3000,30,12,306,345,5381⟩
private theorem pq503_0 : plan503.DiagAudit 0 7200 3391615755471103765575360 :=
  Page.packT101_ok 1440 [
    [(1440,0x1d839f1ffc221ead7b42)],
    [(1600,0x7608fc77f492fafb),(2880,0x3b0a8ebaf5)],
    [(1600,0x1c0178d6e6b3a8a),(4320,0x70a6e64ba81)],
    [(1600,0xec2b39c9),(5760,0x1c1ff9b9)],
    [(6386,0x702e)]] (by decide +kernel)
private theorem pq503_1 : plan503.DiagAudit 7200 9509 0 :=
  Page.packT101_ok 2309 [
    [(4946,0x1)]] (by decide +kernel)
theorem audit503 : plan503.Audit 0 plan503.stop 3391615755471103765575360 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq503_0 pq503_1) (by decide +kernel)

def plan519 : Page := ⟨88021,28892,507500,8,8,36819041,5473,48752,4404,40,48,3521,2890,17605⟩
private theorem pq519_0 : plan519.DiagAudit 0 16000 1529331426169054318761984000 :=
  Page.packT101_ok 16000 [
    [(16000,0x21379d5eb1fbab)]] (by decide +kernel)
private theorem pq519_1 : plan519.DiagAudit 16000 22622 52347881183080626668980224 :=
  Page.packT101_ok 6622 [
    [(12893,0x728c)]] (by decide +kernel)
theorem audit519 : plan519.Audit 0 plan519.stop 1581679307352134945430964224 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq519_0 pq519_1) (by decide +kernel)

def plan527 : Page := ⟨88021,28892,370000,16,16,36795841,5473,48752,4404,55,48,3521,2890,17605⟩
private theorem pq527_0 : plan527.DiagAudit 0 12000 804497610393833095517184000 :=
  Page.packT101_ok 12000 [
    [(12000,0x1c10b967ea0fb76)]] (by decide +kernel)
private theorem pq527_1 : plan527.DiagAudit 12000 22622 120517771365660742543060992 :=
  Page.packT101_ok 10622 [
    [(16893,0x2067a43)]] (by decide +kernel)
theorem audit527 : plan527.Audit 0 plan527.stop 925015381759493838060244992 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq527_0 pq527_1) (by decide +kernel)

def plan535 : Page := ⟨88021,28892,322500,33,36,36737841,5473,48752,4404,84,48,1955,2890,9773⟩
private theorem pq535_0 : plan535.DiagAudit 0 12000 1297648932008742121691520000 :=
  Page.packT101_ok 12000 [
    [(12000,0xec32399ae9cfb44)]] (by decide +kernel)
private theorem pq535_1 : plan535.DiagAudit 12000 22622 22932800586787504998875136 :=
  Page.packT101_ok 10622 [
    [(16893,0x7108)]] (by decide +kernel)
theorem audit535 : plan535.Audit 0 plan535.stop 1320581732595529626690395136 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq535_0 pq535_1) (by decide +kernel)

def plan544 : Page := ⟨88021,28892,421250,67,68,36645041,5473,48752,4404,123,48,1258,2890,6288⟩
private theorem pq544_0 : plan544.DiagAudit 0 16800 1389195543678688062773164800 :=
  Page.packT101_ok 8400 [
    [(8400,0x3b0159ca27aa0fb20)],
    [(16800,0x1c27f9d0)]] (by decide +kernel)
private theorem pq544_1 : plan544.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit544 : plan544.Audit 0 plan544.stop 1389195543678688062773164800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq544_0 pq544_1) (by decide +kernel)

def plan551 : Page := ⟨88021,28892,450769,76,76,36621841,5473,48752,4404,133,48,1187,2890,5932⟩
private theorem pq551_0 : plan551.DiagAudit 0 16800 1525677913218000430338710400 :=
  Page.packT101_ok 8400 [
    [(8400,0x1d81af187ca9f6a03b16)],
    [(16800,0x1c25f9b9)]] (by decide +kernel)
private theorem pq551_1 : plan551.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit551 : plan551.Audit 0 plan551.stop 1525677913218000430338710400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq551_0 pq551_1) (by decide +kernel)

def plan561 : Page := ⟨75000,24618,447336,4,4,38942616,5473,48752,4404,27,48,3001,2462,15001⟩
private theorem pq561_0 : plan561.DiagAudit 0 12000 520847374141096459522560000 :=
  Page.packT101_ok 12000 [
    [(12000,0x716ceb1fbbd)]] (by decide +kernel)
private theorem pq561_1 : plan561.DiagAudit 12000 19275 93788827737448051464044544 :=
  Page.packT101_ok 7275 [
    [(12619,0x2223b38)]] (by decide +kernel)
theorem audit561 : plan561.Audit 0 plan561.stop 614636201878544510986604544 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq561_0 pq561_1) (by decide +kernel)

def plan589 : Page := ⟨75000,24618,393262,80,80,38722216,5473,48752,4404,118,48,984,2462,4916⟩
private theorem pq589_0 : plan589.DiagAudit 0 16800 892194938005503380651698176 :=
  Page.packT101_ok 8400 [
    [(8400,0x76097c79f2947b03)],
    [(16219,0x710e)]] (by decide +kernel)
private theorem pq589_1 : plan589.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit589 : plan589.Audit 0 plan589.stop 892194938005503380651698176 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq589_0 pq589_1) (by decide +kernel)

def plan591 : Page := ⟨75000,24618,420070,91,100,48989430,5473,48752,4404,126,48,924,2462,4617⟩
private theorem pq591_0 : plan591.DiagAudit 0 16800 912301725174254774329969152 :=
  Page.packT101_ok 8400 [
    [(8400,0x7017e30b970e897adc)],
    [(16219,0x8a7)]] (by decide +kernel)
private theorem pq591_1 : plan591.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit591 : plan591.Audit 0 plan591.stop 912301725174254774329969152 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq591_0 pq591_1) (by decide +kernel)

def plan602 : Page := ⟨52000,17068,295384,11,11,40799628,5473,48752,4404,24,48,2081,1707,10401⟩
private theorem pq602_0 : plan602.DiagAudit 0 12400 107171111568643132065783552 :=
  Page.packT101_ok 6200 [
    [(6200,0x1c8a3ba7)],
    [(10869,0x201bb28)]] (by decide +kernel)
private theorem pq602_1 : plan602.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    [(4669,0x1)]] (by decide +kernel)
theorem audit602 : plan602.Audit 0 plan602.stop 107171111568643132065783552 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq602_0 pq602_1) (by decide +kernel)

def plan606 : Page := ⟨52000,17068,212677,17,18,40779328,5473,48752,4404,34,48,2081,1707,10401⟩
private theorem pq606_0 : plan606.DiagAudit 0 12400 78452484983442914258552832 :=
  Page.packT101_ok 6200 [
    [(6200,0x1c707b62)],
    [(10869,0x726a)]] (by decide +kernel)
private theorem pq606_1 : plan606.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    [(4669,0x1)]] (by decide +kernel)
theorem audit606 : plan606.Audit 0 plan606.stop 78452484983442914258552832 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq606_0 pq606_1) (by decide +kernel)

def plan609 : Page := ⟨52000,17068,189046,25,28,40750328,5473,48752,4404,43,48,1513,1707,7562⟩
private theorem pq609_0 : plan609.DiagAudit 0 12400 80491029597616471137183744 :=
  Page.packT101_ok 6200 [
    [(6200,0x803e687b42)],
    [(10869,0x71d0)]] (by decide +kernel)
private theorem pq609_1 : plan609.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    []] (by decide +kernel)
theorem audit609 : plan609.Audit 0 plan609.stop 80491029597616471137183744 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq609_0 pq609_1) (by decide +kernel)

def plan613 : Page := ⟨52000,17068,223384,49,56,40669128,5473,48752,4404,64,24,912,1707,4559⟩
private theorem pq613_0 : plan613.DiagAudit 0 12400 97061605997023669330864128 :=
  Page.packT101_ok 6200 [
    [(6200,0x3b1153ca0789efb17)],
    [(10869,0x710e)]] (by decide +kernel)
private theorem pq613_1 : plan613.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    []] (by decide +kernel)
theorem audit613 : plan613.Audit 0 plan613.stop 97061605997023669330864128 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq613_0 pq613_1) (by decide +kernel)

def plan617 : Page := ⟨52000,17068,261528,73,76,40611128,5473,48752,4404,76,24,717,1707,3583⟩
private theorem pq617_0 : plan617.DiagAudit 0 12400 136286982855331461935698944 :=
  Page.packT101_ok 6200 [
    [(6200,0xed83871e3cba7aa13b0a)],
    [(10869,0x70dd)]] (by decide +kernel)
private theorem pq617_1 : plan617.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    []] (by decide +kernel)
theorem audit617 : plan617.Audit 0 plan617.stop 136286982855331461935698944 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq617_0 pq617_1) (by decide +kernel)

def plan620 : Page := ⟨52000,17068,274253,81,90,49018430,5473,48752,4404,82,24,678,1707,3386⟩
private theorem pq620_0 : plan620.DiagAudit 0 12400 130605859372765551256718208 :=
  Page.packT101_ok 6200 [
    [(6200,0x1d81bf175c9ff294fadf)],
    [(10869,0x866)]] (by decide +kernel)
private theorem pq620_1 : plan620.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    []] (by decide +kernel)
theorem audit620 : plan620.Audit 0 plan620.stop 130605859372765551256718208 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq620_0 pq620_1) (by decide +kernel)

def plan627 : Page := ⟨37000,12145,210177,11,12,45020679,5473,48752,4404,17,24,1481,1215,7401⟩
private theorem pq627_0 : plan627.DiagAudit 0 6200 20333243163426914301235200 :=
  Page.packT101_ok 6200 [
    [(6200,0x7143ea63b9e)]] (by decide +kernel)
private theorem pq627_1 : plan627.DiagAudit 6200 9509 1196404933431196486643328 :=
  Page.packT101_ok 3309 [
    [(5946,0x7271)]] (by decide +kernel)
theorem audit627 : plan627.Audit 0 plan627.stop 21529648096858110787878528 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq627_0 pq627_1) (by decide +kernel)

def plan637 : Page := ⟨37000,12145,186087,73,80,44823479,5473,48752,4404,54,48,510,1215,2550⟩
private theorem pq637_0 : plan637.DiagAudit 0 7500 19156618023287421374726400 :=
  Page.packT101_ok 2500 [
    [(2100,0x813e60fb05),(2500,0x1c53baf7)],
    [(2100,0x209fa42),(5000,0x7223)],
    [(7146,0x1)]] (by decide +kernel)
private theorem pq637_1 : plan637.DiagAudit 7500 9509 0 :=
  Page.packT101_ok 2009 [
    []] (by decide +kernel)
theorem audit637 : plan637.Audit 0 plan637.stop 19156618023287421374726400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq637_0 pq637_1) (by decide +kernel)

end Iris71.Geo.Radial.Quintic.Grid
