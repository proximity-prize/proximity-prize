import ProximityPrize.SubmissionLower.Iris7112

set_option linter.all false
set_option Elab.async false

section UnitQuinticGrid4
set_option maxHeartbeats 39000000
set_option maxRecDepth 54000
namespace Iris71.Geo.Radial.Quintic.Grid
def plan3 : Page := ⟨88021,28892,525000,4,4,37769296,1124,46438,2910,32,3,368,302,17605⟩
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

def plan38 : Page := ⟨88021,28892,448077,75,75,37563396,1124,46438,2910,132,24,612,1476,5975⟩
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

def plan42 : Page := ⟨88021,28892,458846,79,79,37551796,1124,46438,2910,137,24,539,1340,5809⟩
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

def plan50 : Page := ⟨75000,24618,443076,5,5,39409044,1124,46438,2910,30,6,382,313,15001⟩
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

def plan57 : Page := ⟨75000,24618,400473,12,12,39388744,1124,46438,2910,37,6,688,565,15001⟩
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

def plan58 : Page := ⟨75000,24618,374911,13,13,39385844,1124,46438,2910,39,6,671,550,15001⟩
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

def plan61 : Page := ⟨75000,24618,306745,17,18,39371344,1124,46438,2910,49,6,651,534,15001⟩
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

def plan72 : Page := ⟨75000,24618,365325,69,72,39214744,1124,46438,2910,107,24,508,1181,5295⟩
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

def plan73 : Page := ⟨75000,24618,377204,73,74,39208944,1124,46438,2910,110,24,526,1251,5168⟩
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

def plan82 : Page := ⟨52000,17068,313107,3,3,41714551,1124,46438,2910,18,3,292,239,10401⟩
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

def plan97 : Page := ⟨52000,17068,189046,25,28,41642051,1124,46438,2910,43,12,681,767,7562⟩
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

def plan101 : Page := ⟨52000,17068,223384,49,56,41560851,1124,46438,2910,64,12,431,807,4559⟩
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

def plan109 : Page := ⟨52000,17068,291249,91,100,48989430,1124,46438,2910,87,12,342,907,3201⟩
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

def plan132 : Page := ⟨88021,28892,520000,5,5,36827741,1124,46614,2847,35,12,1087,892,17605⟩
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

def plan137 : Page := ⟨88021,28892,502500,10,10,36813241,1124,46614,2847,40,12,1170,960,17605⟩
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

def plan146 : Page := ⟨88021,28892,340000,19,20,36784241,1124,46614,2847,61,24,1417,1163,17605⟩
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

def plan155 : Page := ⟨88021,28892,378125,49,52,36691441,1124,46614,2847,108,24,890,1664,7717⟩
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

def plan156 : Page := ⟨88021,28892,388000,53,56,36679841,1124,46614,2847,112,48,822,1622,7321⟩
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

def plan173 : Page := ⟨88021,28892,493000,91,100,48989430,1124,46614,2847,148,48,769,2050,5418⟩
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

def plan175 : Page := ⟨75000,24618,472899,2,2,38948416,1124,46614,2847,24,6,891,731,15001⟩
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

def plan181 : Page := ⟨75000,24618,432425,8,8,38931016,1124,46614,2847,34,12,1103,904,15001⟩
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

def plan187 : Page := ⟨75000,24618,349348,14,14,38913616,1124,46614,2847,43,12,1208,991,15001⟩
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

def plan211 : Page := ⟨52000,17068,310153,4,4,40819928,1124,46614,2847,19,6,789,647,10401⟩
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

def plan214 : Page := ⟨52000,17068,301292,7,7,40811228,1124,46614,2847,24,6,862,707,10401⟩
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

def plan216 : Page := ⟨52000,17068,298338,9,9,40805428,1124,46614,2847,24,6,838,687,10401⟩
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

def plan218 : Page := ⟨52000,17068,295384,11,11,40799628,1124,46614,2847,24,12,887,727,10401⟩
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

def plan220 : Page := ⟨52000,17068,259938,13,14,40790928,1124,46614,2847,27,5,814,667,10401⟩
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

def plan223 : Page := ⟨52000,17068,200861,19,20,40773528,1124,46614,2847,36,12,887,727,10401⟩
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

def plan225 : Page := ⟨52000,17068,189046,25,28,40750328,1124,46614,2847,43,12,849,959,7562⟩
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

def plan229 : Page := ⟨52000,17068,223384,49,56,40669128,1124,46614,2847,64,12,570,1067,4559⟩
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

def plan230 : Page := ⟨52000,17068,231581,57,64,40645928,1124,46614,2847,67,12,520,1090,4063⟩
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

def plan234 : Page := ⟨52000,17068,267891,77,78,40605328,1124,46614,2847,79,24,500,1227,3480⟩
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

def plan243 : Page := ⟨37000,12145,210177,11,12,45020679,1124,46614,2847,17,6,684,560,7401⟩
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

def plan253 : Page := ⟨37000,12145,186087,73,80,44823479,1124,46614,2847,54,12,340,807,2550⟩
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

def plan254 : Page := ⟨37000,12145,195141,81,90,49018430,1124,46614,2847,58,12,347,874,2410⟩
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

def plan268 : Page := ⟨88021,28892,440000,13,13,36804541,1124,48254,2760,46,24,1926,1580,17605⟩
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

def plan272 : Page := ⟨88021,28892,360000,17,17,36792941,1124,48254,2760,57,24,1743,1429,17605⟩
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

def plan282 : Page := ⟨88021,28892,350625,45,48,36703041,1124,48254,2760,101,48,1046,1937,7792⟩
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

def plan284 : Page := ⟨88021,28892,388000,53,56,36679841,1124,48254,2760,112,48,930,1834,7321⟩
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

def plan291 : Page := ⟨88021,28892,440000,72,72,36633441,1124,48254,2760,128,48,707,1671,6112⟩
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

def plan296 : Page := ⟨88021,28892,453462,77,77,36618941,1124,48254,2760,134,24,615,1505,5890⟩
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

def plan299 : Page := ⟨88021,28892,461538,80,80,36610241,1124,48254,2760,138,24,670,1674,5770⟩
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

def plan300 : Page := ⟨88021,28892,464231,81,90,49018430,1124,48254,2760,139,48,970,2445,5732⟩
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

def plan306 : Page := ⟨75000,24618,443076,5,5,38939716,1124,48254,2760,30,12,1729,1419,15001⟩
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

def plan307 : Page := ⟨75000,24618,438816,6,6,38936816,1124,48254,2760,32,12,1641,1347,15001⟩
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

def plan320 : Page := ⟨75000,24618,272662,25,28,38873016,1124,48254,2760,61,24,1225,1383,10907⟩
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

def plan321 : Page := ⟨75000,24618,272662,29,32,38861416,1124,48254,2760,66,24,1261,1651,9403⟩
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

def plan328 : Page := ⟨75000,24618,365325,69,72,38745416,1124,48254,2760,107,24,687,1597,5295⟩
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

def plan344 : Page := ⟨52000,17068,298338,9,9,40805428,1124,48254,2760,24,12,1139,934,10401⟩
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

def plan345 : Page := ⟨52000,17068,296861,10,10,40802528,1124,48254,2760,24,12,1139,934,10401⟩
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

def plan353 : Page := ⟨52000,17068,189046,25,28,40750328,1124,48254,2760,43,12,960,1084,7562⟩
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

def plan365 : Page := ⟨52000,17068,291249,91,100,48989430,1124,48254,2760,87,12,408,1084,3201⟩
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

def plan369 : Page := ⟨37000,12145,214381,7,8,45032279,1124,48254,2760,17,6,935,768,7401⟩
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

def plan382 : Page := ⟨37000,12145,195141,81,90,49018430,1124,48254,2760,58,12,323,815,2410⟩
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

def plan390 : Page := ⟨88021,28892,510000,7,7,36821941,1589,48284,3000,40,24,704,578,17605⟩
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

def plan392 : Page := ⟨88021,28892,505000,9,9,36816141,1589,48284,3000,40,24,704,578,17605⟩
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

def plan421 : Page := ⟨88021,28892,445385,74,74,36627641,1589,48284,3000,130,48,301,723,6019⟩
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

def plan436 : Page := ⟨75000,24618,434555,7,7,38933916,1589,48284,3000,34,24,682,560,15001⟩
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

def plan454 : Page := ⟨75000,24618,339763,61,64,38768616,1589,48284,3000,99,48,349,770,5570⟩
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

def plan461 : Page := ⟨75000,24618,393262,80,80,38722216,1589,48284,3000,118,48,246,616,4916⟩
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

def plan468 : Page := ⟨52000,17068,307199,5,5,40817028,1589,48284,3000,21,24,347,284,10401⟩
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

def plan477 : Page := ⟨52000,17068,224492,15,16,40785128,1589,48284,3000,31,24,416,341,10401⟩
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

def plan483 : Page := ⟨52000,17068,190523,33,40,40715528,1589,48284,3000,50,24,289,427,5774⟩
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

def plan503 : Page := ⟨37000,12145,134513,25,32,44962679,1589,48284,3000,30,12,306,345,5381⟩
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

def plan519 : Page := ⟨88021,28892,507500,8,8,36819041,5516,48752,4404,40,48,3521,2890,17605⟩
private theorem pq519_0 : plan519.DiagAudit 0 16000 1529331426169054318761984000 :=
  Page.packT101_ok 16000 [
    [(16000,0x21379d5eb1fbab)]] (by decide +kernel)
private theorem pq519_1 : plan519.DiagAudit 16000 22622 52347881183080626668980224 :=
  Page.packT101_ok 6622 [
    [(12893,0x728c)]] (by decide +kernel)
theorem audit519 : plan519.Audit 0 plan519.stop 1581679307352134945430964224 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq519_0 pq519_1) (by decide +kernel)

def plan527 : Page := ⟨88021,28892,370000,16,16,36795841,5516,48752,4404,55,48,3521,2890,17605⟩
private theorem pq527_0 : plan527.DiagAudit 0 12000 804497610393833095517184000 :=
  Page.packT101_ok 12000 [
    [(12000,0x1c10b967ea0fb76)]] (by decide +kernel)
private theorem pq527_1 : plan527.DiagAudit 12000 22622 120517771365660742543060992 :=
  Page.packT101_ok 10622 [
    [(16893,0x2067a43)]] (by decide +kernel)
theorem audit527 : plan527.Audit 0 plan527.stop 925015381759493838060244992 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq527_0 pq527_1) (by decide +kernel)

def plan535 : Page := ⟨88021,28892,322500,33,36,36737841,5516,48752,4404,84,48,1955,2890,9773⟩
private theorem pq535_0 : plan535.DiagAudit 0 12000 1297648932008742121691520000 :=
  Page.packT101_ok 12000 [
    [(12000,0xec32399ae9cfb44)]] (by decide +kernel)
private theorem pq535_1 : plan535.DiagAudit 12000 22622 22932800586787504998875136 :=
  Page.packT101_ok 10622 [
    [(16893,0x7108)]] (by decide +kernel)
theorem audit535 : plan535.Audit 0 plan535.stop 1320581732595529626690395136 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq535_0 pq535_1) (by decide +kernel)

def plan544 : Page := ⟨88021,28892,421250,67,68,36645041,5516,48752,4404,123,48,1258,2890,6288⟩
private theorem pq544_0 : plan544.DiagAudit 0 16800 1389195543678688062773164800 :=
  Page.packT101_ok 8400 [
    [(8400,0x3b0159ca27aa0fb20)],
    [(16800,0x1c27f9d0)]] (by decide +kernel)
private theorem pq544_1 : plan544.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit544 : plan544.Audit 0 plan544.stop 1389195543678688062773164800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq544_0 pq544_1) (by decide +kernel)

def plan551 : Page := ⟨88021,28892,450769,76,76,36621841,5516,48752,4404,133,48,1187,2890,5932⟩
private theorem pq551_0 : plan551.DiagAudit 0 16800 1525677913218000430338710400 :=
  Page.packT101_ok 8400 [
    [(8400,0x1d81af187ca9f6a03b16)],
    [(16800,0x1c25f9b9)]] (by decide +kernel)
private theorem pq551_1 : plan551.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit551 : plan551.Audit 0 plan551.stop 1525677913218000430338710400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq551_0 pq551_1) (by decide +kernel)

def plan561 : Page := ⟨75000,24618,447336,4,4,38942616,5516,48752,4404,27,48,3001,2462,15001⟩
private theorem pq561_0 : plan561.DiagAudit 0 12000 520847374141096459522560000 :=
  Page.packT101_ok 12000 [
    [(12000,0x716ceb1fbbd)]] (by decide +kernel)
private theorem pq561_1 : plan561.DiagAudit 12000 19275 93788827737448051464044544 :=
  Page.packT101_ok 7275 [
    [(12619,0x2223b38)]] (by decide +kernel)
theorem audit561 : plan561.Audit 0 plan561.stop 614636201878544510986604544 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq561_0 pq561_1) (by decide +kernel)

def plan589 : Page := ⟨75000,24618,393262,80,80,38722216,5516,48752,4404,118,48,984,2462,4916⟩
private theorem pq589_0 : plan589.DiagAudit 0 16800 892194938005503380651698176 :=
  Page.packT101_ok 8400 [
    [(8400,0x76097c79f2947b03)],
    [(16219,0x710e)]] (by decide +kernel)
private theorem pq589_1 : plan589.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit589 : plan589.Audit 0 plan589.stop 892194938005503380651698176 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq589_0 pq589_1) (by decide +kernel)

def plan591 : Page := ⟨75000,24618,420070,91,100,48989430,5516,48752,4404,126,48,924,2462,4617⟩
private theorem pq591_0 : plan591.DiagAudit 0 16800 912301725174254774329969152 :=
  Page.packT101_ok 8400 [
    [(8400,0x7017e30b970e897adc)],
    [(16219,0x8a7)]] (by decide +kernel)
private theorem pq591_1 : plan591.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit591 : plan591.Audit 0 plan591.stop 912301725174254774329969152 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq591_0 pq591_1) (by decide +kernel)

def plan602 : Page := ⟨52000,17068,295384,11,11,40799628,5516,48752,4404,24,48,2081,1707,10401⟩
private theorem pq602_0 : plan602.DiagAudit 0 12400 107171111568643132065783552 :=
  Page.packT101_ok 6200 [
    [(6200,0x1c8a3ba7)],
    [(10869,0x201bb28)]] (by decide +kernel)
private theorem pq602_1 : plan602.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    [(4669,0x1)]] (by decide +kernel)
theorem audit602 : plan602.Audit 0 plan602.stop 107171111568643132065783552 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq602_0 pq602_1) (by decide +kernel)

def plan606 : Page := ⟨52000,17068,212677,17,18,40779328,5516,48752,4404,34,48,2081,1707,10401⟩
private theorem pq606_0 : plan606.DiagAudit 0 12400 78452484983442914258552832 :=
  Page.packT101_ok 6200 [
    [(6200,0x1c707b62)],
    [(10869,0x726a)]] (by decide +kernel)
private theorem pq606_1 : plan606.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    [(4669,0x1)]] (by decide +kernel)
theorem audit606 : plan606.Audit 0 plan606.stop 78452484983442914258552832 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq606_0 pq606_1) (by decide +kernel)

def plan609 : Page := ⟨52000,17068,189046,25,28,40750328,5516,48752,4404,43,48,1513,1707,7562⟩
private theorem pq609_0 : plan609.DiagAudit 0 12400 80491029597616471137183744 :=
  Page.packT101_ok 6200 [
    [(6200,0x803e687b42)],
    [(10869,0x71d0)]] (by decide +kernel)
private theorem pq609_1 : plan609.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    []] (by decide +kernel)
theorem audit609 : plan609.Audit 0 plan609.stop 80491029597616471137183744 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq609_0 pq609_1) (by decide +kernel)

def plan613 : Page := ⟨52000,17068,223384,49,56,40669128,5516,48752,4404,64,24,912,1707,4559⟩
private theorem pq613_0 : plan613.DiagAudit 0 12400 97061605997023669330864128 :=
  Page.packT101_ok 6200 [
    [(6200,0x3b1153ca0789efb17)],
    [(10869,0x710e)]] (by decide +kernel)
private theorem pq613_1 : plan613.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    []] (by decide +kernel)
theorem audit613 : plan613.Audit 0 plan613.stop 97061605997023669330864128 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq613_0 pq613_1) (by decide +kernel)

def plan617 : Page := ⟨52000,17068,261528,73,76,40611128,5516,48752,4404,76,24,717,1707,3583⟩
private theorem pq617_0 : plan617.DiagAudit 0 12400 136286982855331461935698944 :=
  Page.packT101_ok 6200 [
    [(6200,0xed83871e3cba7aa13b0a)],
    [(10869,0x70dd)]] (by decide +kernel)
private theorem pq617_1 : plan617.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    []] (by decide +kernel)
theorem audit617 : plan617.Audit 0 plan617.stop 136286982855331461935698944 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq617_0 pq617_1) (by decide +kernel)

def plan620 : Page := ⟨52000,17068,274253,81,90,49018430,5516,48752,4404,82,24,678,1707,3386⟩
private theorem pq620_0 : plan620.DiagAudit 0 12400 130605859372765551256718208 :=
  Page.packT101_ok 6200 [
    [(6200,0x1d81bf175c9ff294fadf)],
    [(10869,0x866)]] (by decide +kernel)
private theorem pq620_1 : plan620.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    []] (by decide +kernel)
theorem audit620 : plan620.Audit 0 plan620.stop 130605859372765551256718208 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq620_0 pq620_1) (by decide +kernel)

def plan627 : Page := ⟨37000,12145,210177,11,12,45020679,5516,48752,4404,17,24,1481,1215,7401⟩
private theorem pq627_0 : plan627.DiagAudit 0 6200 20333243163426914301235200 :=
  Page.packT101_ok 6200 [
    [(6200,0x7143ea63b9e)]] (by decide +kernel)
private theorem pq627_1 : plan627.DiagAudit 6200 9509 1196404933431196486643328 :=
  Page.packT101_ok 3309 [
    [(5946,0x7271)]] (by decide +kernel)
theorem audit627 : plan627.Audit 0 plan627.stop 21529648096858110787878528 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq627_0 pq627_1) (by decide +kernel)

def plan637 : Page := ⟨37000,12145,186087,73,80,44823479,5516,48752,4404,54,48,510,1215,2550⟩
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
end UnitQuinticGrid4

section UnitQuinticGrid5
set_option maxHeartbeats 39000000
set_option maxRecDepth 54000
namespace Iris71.Geo.Radial.Quintic.Grid
def plan47 : Page := ⟨75000,24618,472899,2,2,39417744,1124,46438,2910,24,3,303,250,15001⟩
private theorem pq47_0 : plan47.DiagAudit 0 18600 117783496433372215917617520 :=
  Page.packT101_ok 620 [
    [(620,0x1db6d912492492490820820822894916926ee3bc6)],
    [(1240,0x3b6db141044208140924924944a29249a4ed7bc4)],
    [(1200,0x76db624924924924208208225145329a6ecfbc2),(1860,0x76db62822110822b3d108841141229249a4ecbbc2)],
    [(1200,0xedb6c5041044140924924928a2596926ec3bc0),(2480,0x1db6c8924924924124924a09129949b4ebfbbf)],
    [(1200,0x1db6d8924924921108140a24a2922da4eb3bbd),(2400,0x3b6d894104420420820822514594d34eb3bbd),(3100,0x76db12822422420820822514594d34eb3bbd)],
    [(1200,0x3b6d8941041028124844924a45249a6ea7bba),(2400,0x76db044924908124224928948b2da4ea3bba),(3720,0xedb644924928124224928948b2da4ea3bba)],
    [(1200,0x76db20892422420812812894524d26e97bb7),(2400,0xedb624a05024204a04a08a25a4936e97bb7),(4340,0x1db6c9028208204a04a08a25a4936e97bb7)],
    [(1200,0xedb60902502492422104122594d26e87bb4),(2400,0x1db6c0a21104908841044a29169a8e87bb3),(4960,0x3b6d8944844908841044a29169a8e87bb3)],
    [(1200,0x1db6c5041108140924224a2594d34e73bb0),(2400,0x3b6d8224920924908924a29249a6e73bb0),(5580,0x76db208940924908924a29249a6e73bb0)],
    [(1200,0x3b6d9044924221024925048b2d28e63bac),(2400,0x76db124924140924928229230c4e5fbac),(6200,0xedb624928140924928229230c4e5fbac)],
    [(1200,0x76db109024924208128228a4d34e4bba8),(2400,0xedb624a04208128128229169a6e4bba8),(6820,0x3b6c4a08208128128229169a6e4bba8)],
    [(1200,0xedb624940a04844205125329a8e37ba3),(2400,0xedb6282113d044205028228b2da6e33ba3),(7440,0x76d8941044205028228b2da6e33ba3)],
    [(1200,0x1db6c4940a0500884112524944e1bb9e),(2400,0x76d9024844208141048a65b6e1bb9e),(8060,0xedb128844208141048a65b6e1bb9e)],
    [(1200,0x76db14104092490822516626dffb98),(8680,0xedb601044208205045249a8dffb98)],
    [(1200,0xedb640a08124908145149b4ddfb92),(9300,0x1db6c1028840a04944b2d36ddfb92)],
    [(1200,0x1db6cc140924905028a2d36dbfb8b),(9920,0x3b6d8924a0502424124946dbbb8a)],
    [(1200,0x3b6d8924924824928249a6d97b83),(10540,0xedb141124921109149b6d93b82)],
    [(1200,0x76db221121024841229a6d6bb7a),(11160,0x1db60c208204928329b6d67b79)],
    [(1200,0x1db624a04920a0496538d3bb6f),(11780,0x3b6c9124224208949a8d37b6f)],
    [(1200,0x3b6d9108204840a2936cffb63),(12400,0xed8a2492490894936cfbb63)],
    [(1200,0x76db044840908148b8cbfb55),(12219,0x1db62892490824544cb7b55)],
    [(1200,0x1db62822090812926c6fb45),(11599,0x3b6c9044204a0cb8c6bb44)],
    [(1200,0x3b6d8924904841a6c13b31),(10979,0xed894492104534c0bb31)],
    [(1200,0xedb244904024a2b6fb0e),(10359,0x1db66110814134b9bb19)],
    [(1200,0x76db6d81048d7265b9095fa99),(9739,0x76c910884118b13afb)],
    [(1825,0x1db6d89149c82cbc9ebe8bfa75),(9119,0x3b32492114a63ad6)],
    [(2600,0x1db20cdc80597828c3a75),(8499,0x1c8920a297faa4)],
    [(2600,0xedb601b78d1),(7879,0xa210284ba60)],
    [(7259,0x288468f9fc)],
    [(6639,0xa23b3959)]] (by decide +kernel)
private theorem pq47_1 : plan47.DiagAudit 18600 19275 0 :=
  Page.packT101_ok 675 [
    [(6019,0x1)]] (by decide +kernel)
theorem audit47 : plan47.Audit 0 plan47.stop 117783496433372215917617520 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq47_0 pq47_1) (by decide +kernel)

def plan49 : Page := ⟨75000,24618,447336,4,4,39411944,1124,46438,2910,27,2,369,302,15001⟩
private theorem pq49_0 : plan49.DiagAudit 0 18860 104511579868824340925482496 :=
  Page.packT101_ok 820 [
    [(820,0x76db6db6c110890892484484422104102814104112504512894522ec7bbb)],
    [(1450,0x1db6db6db128128205040a04a04924924924240941128941928a4eb7bb7),(1640,0xedb6db6c4224924921041041028140a0504112504512896124eb7bb7)],
    [(1450,0xedb6db6c1121124924844908844205041028844a08a2514514ea3bb3),(2460,0x3b6db6db12814104092490892490892112494112892912914ea3bb3)],
    [(1450,0x3b6db6db12502820502814092812112492492510c22832586e8fbae),(3280,0xedb6db6c4224920a0820502814094094104494122514516e8fbae)],
    [(1450,0x1db6db6d9044844924224221040a05028144241128a28a4e77ba9),(4100,0x76db6db125024224908924221108844228144a2522524e77ba9)],
    [(1450,0x76db6db624925025024a04921121108908a08929064a4e5fba4),(4920,0x1db6db6c8204928125024940924924928224a2896194e5bba3)],
    [(1450,0x1db6db6d8a08208841041028124924940944944a44b2e3fb9d),(5740,0xedb6db640941041041040a0502814112512894914e3fb9d)],
    [(1450,0xedb6db621124224924221041028128221224a2c32e1fb96),(6560,0x3b6db6d814104484490884110820892512894914e1fb96)],
    [(1450,0x3b6db6d8924924940924224221028844944a44b2dfbb8e),(7380,0x1db6db64104492492484490884492512522594dfbb8e)],
    [(1450,0x1db6db6c4940940a04924908844224928a2914dd3b85),(8200,0xedb6d8a2112494092422490892512514524dd3b85)],
    [(1450,0xedb6db140a0502812492490884492894586da7b7b),(9020,0x3b6db6c8844924a04844921124a24a2922da3b7b)],
    [(1450,0x3b6db6cc125040940924221108228244b2d6fb6f),(9840,0x1db6db144224924844908844928948a4d6fb6f)],
    [(1450,0x1db6db645024a0492110820504494524d33b61),(10660,0xedb6cc141108844208141045128b2d2fb61)],
    [(1450,0xedb6d904492112104092492512524cebb51),(11480,0x3b6db64492502812492492824514ce7b51)],
    [(1450,0x3b6db6c4a05028124220a08228a2c93b3e),(12300,0x1db6d8928221108205028928b2c8fb3d)],
    [(1450,0x1db6db20820882812420884832c2bb26),(12319,0xedb6c4a08908841041048a2c27b26)],
    [(1450,0xedb6d9041040a0420820896bafb09),(11499,0x76db224a08205024944a2ba7b09)],
    [(1450,0x76db6c492484420422432b0fae5),(10679,0x3b6d920822420504114b0bae5)],
    [(1450,0x1db6db6c4908108b9f4084987a89),(9859,0x3b6c8304a0490894a3fab6)],
    [(2175,0x3b6db024901170e8e37487ba4a),(9039,0x7645108840a092ba77)],
    [(2600,0xedb6d9066e4906e4f3974),(8219,0xe24a04927afa1e)],
    [(7399,0x12820563995)],
    [(6579,0x211f897)]] (by decide +kernel)
private theorem pq49_1 : plan49.DiagAudit 18860 19275 0 :=
  Page.packT101_ok 415 [
    [(5759,0x1)]] (by decide +kernel)
theorem audit49 : plan49.Audit 0 plan49.stop 104511579868824340925482496 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq49_0 pq49_1) (by decide +kernel)

def plan52 : Page := ⟨75000,24618,434555,7,7,39403244,1124,46438,2910,34,3,372,306,15001⟩
private theorem pq52_0 : plan52.DiagAudit 0 18040 89397349264064540352593352 :=
  Page.packT101_ok 820 [
    [(820,0x1db6db6c4925024a0492110820822494832916e43ba0)],
    [(1450,0x76db6db141041041024924908909048328b4e27b9a),(1640,0x1db6db64484490492484484492512592cb2e23b9a)],
    [(1450,0x1db6db608224221108128121128148325a2e07b94),(2460,0x76db6d8224908124a04224928228a2ca6e07b93)],
    [(1450,0x76db6d9044924908840940924a24b0d16de7b8c),(3280,0x1db6db224920a04a0492492822522932de3b8c)],
    [(1450,0x1db6db624924924221028124a0c22ca6dc3b84),(4100,0x76db6c4840a0502502492504514924dbfb84)],
    [(1450,0x76db6c4225024844205024944a2924d97b7b),(4920,0xedb6db104940a04940924944a4596d97b7b)],
    [(1450,0xedb6db10892492420812492894596d6bb71),(5740,0x3b6db62492492812490894122924d67b71)],
    [(1450,0x3b6db6c1124224204924924a2924d37b66),(6560,0xedb6d8a08924924221124a4532d33b66)],
    [(1450,0xedb6d894110814090820894524cffb5a),(7380,0x3b6db624a21044140a0832534cfbb59)],
    [(1450,0x3b6db624928124208124a2526cbfb4b),(8200,0xedb6c8225024924844a2596cbbb4b)],
    [(1450,0xedb6d8a08908124841048a4c73b3b),(9020,0x3b6db228208204a04a2594c6fb3b)],
    [(1450,0x3b6db60892484092422524c1fb28),(9840,0xedb6c504420820504524c1bb28)],
    [(1450,0xedb6d8924921024224a4bbfb13),(10660,0x76db305108204a08b2bb7b12)],
    [(1450,0x76db22112102420516b4faf9),(11480,0x1db628a04a0112514b47af9)],
    [(1450,0x1db6c494090812114acbadc),(12300,0x76d9141041024a4ac3adb)],
    [(1450,0x76db12812482112a2bab8),(12319,0x1db644a0502494a23ab7)],
    [(1450,0x1db6c11241209296fa8d),(11499,0x76d8944204a0963a8c)],
    [(1450,0x76db04102090887a58),(10679,0x1db6449242287ba56)],
    [(1450,0x1db6d88238f906639d6),(9859,0xed914092757a13)],
    [(2175,0xedb6240f9e4ef97f),(9039,0xe28905d79bb)],
    [(2600,0x3b6c01b85c),(8219,0x7303c7941)],
    [(7399,0x2097886)]] (by decide +kernel)
private theorem pq52_1 : plan52.DiagAudit 18040 19275 0 :=
  Page.packT101_ok 1235 [
    [(6579,0x1)]] (by decide +kernel)
theorem audit52 : plan52.Audit 0 plan52.stop 89397349264064540352593352 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq52_0 pq52_1) (by decide +kernel)

def plan56 : Page := ⟨75000,24618,426035,11,11,39391644,1124,46438,2910,34,6,596,490,15001⟩
private theorem pq56_0 : plan56.DiagAudit 0 17600 113607943194513382764151728 :=
  Page.packT101_ok 1100 [
    [(1100,0x76db62492482420916a4ae3fbac)],
    [(1750,0x1db6c4a0420484124abae13ba4),(2200,0x3b6d890420502526a58e0fba4)],
    [(1750,0x3b6d9124204204a4dcade3b9b),(3300,0x76d903fe492490914e4addfb9b)],
    [(1750,0xedb628124121149dadabb90),(4400,0xedb64820812526e33deda7b90)],
    [(1750,0xedb64110412116db2bed6bb84),(5500,0x76d920820494ddad63b83)],
    [(1750,0x3b6c4a04820a4a314ed1fb75),(6600,0xedb14812112a4ad17b75)],
    [(1750,0x1db62482090cd8cc3b64),(7700,0x3b664a04849cacbbb63)],
    [(1750,0x1db64482020d2d8ec5bb4f),(8800,0xed91241454ac4fb4e)],
    [(1750,0xed89208212abdbb36),(9900,0x1db321028babcfb35)],
    [(1750,0x1db60480498b3fb17),(11000,0x764820528b2fb15)],
    [(1750,0x3b640826a7a4a7faf0),(12100,0xed984036a6faee)],
    [(1750,0xed89055792993abf),(12519,0x1d92250ba697fabc)],
    [(1750,0x1db1001b3e863a7f),(11419,0xec80484ba7c)],
    [(1750,0x3b6234f943e6d7a29),(10319,0x1d8a06b3a25)],
    [(9219,0x3b324839ad)],
    [(2600,0x3b000),(8119,0x21238f5)]] (by decide +kernel)
private theorem pq56_1 : plan56.DiagAudit 17600 19275 0 :=
  Page.packT101_ok 1675 [
    [(7019,0x1)]] (by decide +kernel)
theorem audit56 : plan56.Audit 0 plan56.stop 113607943194513382764151728 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq56_0 pq56_1) (by decide +kernel)

def plan74 : Page := ⟨75000,24618,381793,75,76,39203144,1124,46438,2910,112,24,504,1220,5091⟩
private theorem pq74_0 : plan74.DiagAudit 0 12100 146090196924104250044647200 :=
  Page.packT101_ok 1100 [
    [(1100,0xed88151c7d729dc06acbb0b)],
    [(1750,0x1db022eb912e0e5f4a33aed),(2200,0x3b6020b8dfe4fba89fbae7)],
    [(1750,0x3b60067725dcc8f2983ac9),(3300,0xed8093e3e3a493fac2)],
    [(1750,0x3b601ff8e6e53f9bce8b3a9e),(4400,0x1db039e29f94867a96)],
    [(1750,0xed8091e40b976e7bfa6b),(5500,0x76c11780763a62)],
    [(2160,0x3b016e253914e663a22),(6600,0x3b1062fa22)],
    [(7700,0x3b604b39d3)],
    [(8800,0xec2df971)],
    [(9900,0x20738f3)],
    [(11000,0x848)],
    [(12100,0x1)]] (by decide +kernel)
private theorem pq74_1 : plan74.DiagAudit 12100 15400 0 :=
  Page.packT101_ok 3300 [
    [(12519,0x1)]] (by decide +kernel)
private theorem pq74_2 : plan74.DiagAudit 15400 18700 0 :=
  Page.packT101_ok 1100 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq74_3 : plan74.DiagAudit 18700 19275 0 :=
  Page.packT101_ok 575 [
    []] (by decide +kernel)
theorem audit74 : plan74.Audit 0 plan74.stop 146090196924104250044647200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq74_0 pq74_1) (Page.DiagAudit.append pq74_2 pq74_3)) (by decide +kernel)

def plan85 : Page := ⟨52000,17068,304246,6,6,41705851,1124,46438,2910,22,3,397,327,10401⟩
private theorem pq85_0 : plan85.DiagAudit 0 12400 14517007438022922807834480 :=
  Page.packT101_ok 620 [
    [(620,0x3b6db128208124208225169b6e27ba2)],
    [(1240,0xedb625028124204a08b2a28e07b9b)],
    [(1200,0x1db6c892492412492832da8de7b95),(1860,0x3b6d8a08924841045169b8de3b94)],
    [(1200,0x3b6d8a08908121108a4946dbfb8d),(2480,0xedb225041024928a30d4dbbb8d)],
    [(1200,0xedb624a04908124a49aad97b84),(3100,0x1db6c8844921044969b8d93b84)],
    [(1200,0x1db6c822102484112da8d67b7b),(3720,0x3b6d912812490906948d63b7a)],
    [(1200,0x3b6d8224908044245b8d33b70),(4340,0xedb225028124965b8d2fb70)],
    [(1200,0xedb22492100822cb8cf7b64),(4960,0x1db60c1409249493acf3b63)],
    [(1200,0x1db608924121045a8cb3b56),(5580,0x76cc92490886546cabb55)],
    [(1200,0x3b6d904100492926c63b46),(6200,0xed8b0820494538c5fb45)],
    [(1200,0xedb12420420536c0bb33),(6820,0x1db628220a08c6c03b32)],
    [(1200,0x1db608920204b6ba3b1d),(7440,0x76c4a0812528b9bb1c)],
    [(1200,0x76d8a0480834b27b03),(8060,0xed984482836b1fb02)],
    [(1200,0x76d90439ba00a4a97ae4),(8680,0x3b225024a4a8bae3)],
    [(1200,0x3b628804149ebabf),(8389,0x76cc124949dbabd)],
    [(1200,0x3b6c42233c82913a90),(7769,0x1d992484903a8e)],
    [(1200,0x1db14002807a54),(7149,0x7648047f3a52)],
    [(1375,0x3b650727065b9f1),(6529,0xe6871f468fa03)],
    [(5909,0x3b224a3996)],
    [(5289,0x21b78f1)]] (by decide +kernel)
private theorem pq85_1 : plan85.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    [(4669,0x1)]] (by decide +kernel)
theorem audit85 : plan85.Audit 0 plan85.stop 14517007438022922807834480 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq85_0 pq85_1) (by decide +kernel)

def plan86 : Page := ⟨52000,17068,301292,7,7,41702951,1124,46438,2910,24,3,395,325,10401⟩
private theorem pq86_0 : plan86.DiagAudit 0 12400 13376216048309297972436600 :=
  Page.packT101_ok 620 [
    [(620,0x3b6db225024908204928a49a6defb95)],
    [(1240,0x76db621124920a01125165b6dcbb8d)],
    [(1200,0x1db6c82211050088412461ada7b85),(1860,0x3b6db228208124a0524628da3b85)],
    [(1200,0x3b6db140a0490502512d38d7bb7c),(2480,0xedb608924844224a2da8d77b7c)],
    [(1200,0xedb644921024908945b8d4bb72),(3100,0x1db6c8a08140924a4938d47b72)],
    [(1200,0x1db6c4928108124945b6d13b67),(3720,0x76d920884102822d36d0fb67)],
    [(1200,0x3b6d8a05024824945a6cd7b5b),(4340,0xedb128908840a29a8cd3b5a)],
    [(1200,0xedb62820484092928c93b4c),(4960,0x1db6c4a24204a25a8c8fb4c)],
    [(1200,0x1db6c494084022534c43b3c),(5580,0x76d920502492928c3fb3b)],
    [(1200,0x76d9121101028a6bebb29),(6200,0xedb141120a08c4be3b28)],
    [(1200,0xedb62492084118b87b13),(6820,0x3b628908828a8b7fb12)],
    [(1200,0x3b6c4920904a4b0fafa),(7440,0x76d8a20a04a6b07af9)],
    [(1200,0x76d8a0482422a83adc),(8060,0x1db144204a4a7badb)],
    [(1200,0x1db628024129dfab8),(8680,0x7644a01149d3ab6)],
    [(1200,0x3b6c49201291ba8c),(8389,0xed91241490fa8b)],
    [(1200,0xedb2008082ba57),(7769,0x3b1409281ba55)],
    [(1200,0x1db2232790703a14),(7149,0xe68126eba11)],
    [(1375,0xeda005279a4),(6529,0x391055f9b9)],
    [(5909,0x76433f93e)],
    [(5289,0x7085)]] (by decide +kernel)
private theorem pq86_1 : plan86.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    [(4669,0x1)]] (by decide +kernel)
theorem audit86 : plan86.Audit 0 plan86.stop 13376216048309297972436600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq86_0 pq86_1) (by decide +kernel)

def plan95 : Page := ⟨52000,17068,200861,19,20,41665251,1124,46438,2910,36,6,596,489,10401⟩
private theorem pq95_0 : plan95.DiagAudit 0 11000 9336265526726543945284800 :=
  Page.packT101_ok 1100 [
    [(1100,0xedb60812010938c6bb50)],
    [(1750,0x3b6d902080528bd7b32),(2200,0xedb224841aabcbb31)],
    [(1750,0x76d89201351d18b23b0d),(3300,0x3b66812128b13b0c)],
    [(1750,0x1db6401067fa4a3fade),(4400,0xed912108a2badc)],
    [(1750,0xedb1000291faa1),(5500,0x3b24482903a9f)],
    [(1750,0x1db60090f07afa52),(6600,0xec82078ba4e)],
    [(1750,0x76c40fee5cb9e9),(7700,0x3b0259f9e4)],
    [(1750,0x3b62337957),(8800,0xe42f3950)],
    [(1750,0x1db085),(8269,0x707a)],
    [(7169,0x7000)]] (by decide +kernel)
private theorem pq95_1 : plan95.DiagAudit 11000 13364 0 :=
  Page.packT101_ok 2364 [
    [(6069,0x1)]] (by decide +kernel)
theorem audit95 : plan95.Audit 0 plan95.stop 9336265526726543945284800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq95_0 pq95_1) (by decide +kernel)

def plan99 : Page := ⟨52000,17068,190523,33,40,41607251,1124,46438,2910,50,12,489,723,5774⟩
private theorem pq99_0 : plan99.DiagAudit 0 9020 13568353603202500672534320 :=
  Page.packT101_ok 820 [
    [(820,0x1db202ff82dfc38b77b35)],
    [(1450,0x3b62069f0647a6ae7b1a),(1640,0x76c0c3905246eac7b16)],
    [(1450,0x3b6421b8eae54386a3faf9),(2460,0x1db304210ea17af5)],
    [(1450,0x76c84c720bcbaf2977ad2),(3280,0x76c494943acd)],
    [(1450,0x1db015bc9370887aa1),(4100,0x76c87f7684ba9b)],
    [(1450,0x1db042e31f94ee763a66),(4920,0x1db1071ba5f)],
    [(1450,0x76c14b8e7e5ffa1c),(5740,0x1d98bfe5a3a13)],
    [(1450,0x1db065e43f9be),(6560,0xe43cb9b2)],
    [(7380,0xec15f935)],
    [(8200,0x7088)],
    [(8869,0x800)]] (by decide +kernel)
private theorem pq99_1 : plan99.DiagAudit 9020 11480 0 :=
  Page.packT101_ok 2460 [
    [(8049,0x1)]] (by decide +kernel)
private theorem pq99_2 : plan99.DiagAudit 11480 13120 0 :=
  Page.packT101_ok 820 [
    [],
    []] (by decide +kernel)
private theorem pq99_3 : plan99.DiagAudit 13120 13364 0 :=
  Page.packT101_ok 244 [
    []] (by decide +kernel)
theorem audit99 : plan99.Audit 0 plan99.stop 13568353603202500672534320 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq99_0 pq99_1) (Page.DiagAudit.append pq99_2 pq99_3)) (by decide +kernel)

def plan107 : Page := ⟨52000,17068,271072,79,80,41491251,1124,46438,2910,81,12,349,867,3432⟩
private theorem pq107_0 : plan107.DiagAudit 0 7700 22581112648311148330291200 :=
  Page.packT101_ok 1100 [
    [(1100,0x3b6c880016ce406acbaf3)],
    [(1750,0x3b6c8277208af067f909e3ac2),(2200,0x76d8a20949b7abd)],
    [(1750,0xedb1007af283c1dfe8c3a83),(3300,0x1db3248488fa7d)],
    [(1750,0x76d80199c17be757a32),(4400,0x3b6687c72713a2b)],
    [(5500,0x76d90d2e51f9be)],
    [(6600,0x768277928)],
    [(7700,0x84b)]] (by decide +kernel)
private theorem pq107_1 : plan107.DiagAudit 7700 11000 0 :=
  Page.packT101_ok 3300 [
    [(9369,0x1)]] (by decide +kernel)
private theorem pq107_2 : plan107.DiagAudit 11000 13200 0 :=
  Page.packT101_ok 1100 [
    [],
    []] (by decide +kernel)
private theorem pq107_3 : plan107.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    []] (by decide +kernel)
theorem audit107 : plan107.Audit 0 plan107.stop 22581112648311148330291200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq107_0 pq107_1) (Page.DiagAudit.append pq107_2 pq107_3)) (by decide +kernel)

def plan115 : Page := ⟨37000,12145,210177,11,12,45490007,1124,46438,2910,17,6,475,389,7401⟩
private theorem pq115_0 : plan115.DiagAudit 0 8740 3015689660188418365776480 :=
  Page.packT101_ok 380 [
    [(380,0xed890018a9fb01ed53b9c)],
    [(760,0x1db10016a53af2ed27b95)],
    [(985,0x1d88255fa49ffae1ecf7b8e),(1140,0x3b340269d7adbecebb8d)],
    [(985,0xec50d3e4db929a7ad0ecc3b85),(1520,0x76409497bac9ecb7b84)],
    [(985,0x3b0245397ceeabcec8bb7c),(1900,0x76480691bab5ec7fb7b)],
    [(985,0x762477f06aa7ec4bb73),(2280,0xec8848afa9fec3bb71)],
    [(985,0xec0937e6290ec07b67),(2660,0x1d980a287ebf7b66)],
    [(985,0x762087f30be277ebbbb5b),(3040,0x3b22226deba7b59)],
    [(985,0xec07272bfda5beb63b4d),(3420,0x1d98c4e6251eb4fb4b)],
    [(985,0x1d8026dc23ceb07b3d),(3800,0x7305231eaefb3b)],
    [(985,0x3b0211ca1bea9bb2b),(4180,0x764120eea7fb29)],
    [(985,0x1d80d5e5939f5ea23b16),(4560,0x7416bc9e7ea07b14)],
    [(985,0x71139c997699baff),(4940,0x1c01bbe97bafc)],
    [(985,0x760b9c7df4903ae3),(5320,0x39068dbae0)],
    [(985,0x1c05e70857ac4),(5700,0x384e7682bac0)],
    [(985,0xec1d392ae78fa9f),(6080,0x70275ba9a)],
    [(985,0x380e3e6a3a73),(6066,0xe066ba6d)],
    [(985,0x3b091e59ba40),(5686,0x7071e553a39)],
    [(985,0x702ee45ba02),(5306,0x144079fa)],
    [(985,0x1c2d39b6),(4926,0x1c26b9ac)],
    [(4546,0x1c053949)],
    [(4166,0x70c4)],
    [(3786,0x800)]] (by decide +kernel)
private theorem pq115_1 : plan115.DiagAudit 8740 9509 0 :=
  Page.packT101_ok 769 [
    [(3406,0x1)]] (by decide +kernel)
theorem audit115 : plan115.Audit 0 plan115.stop 3015689660188418365776480 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq115_0 pq115_1) (by decide +kernel)

def plan121 : Page := ⟨37000,12145,138367,41,48,45385607,1124,46438,2910,40,12,468,843,3375⟩
private theorem pq121_0 : plan121.DiagAudit 0 5740 2864853446746253279723040 :=
  Page.packT101_ok 820 [
    [(820,0x76077c57f24bccf78a63b13)],
    [(1450,0x3b0189ca3f0967ae5),(1640,0x1d88892badf)],
    [(1450,0x3b04be377972e833aa9),(2460,0x3b027e3aa2)],
    [(1450,0xec15b8fde6a7a5c),(3280,0x3a0cfe63fa51)],
    [(1450,0x3b064e4a39f4),(4100,0xe24179e6)],
    [(4920,0x1c113950)],
    [(5740,0x706f)]] (by decide +kernel)
private theorem pq121_1 : plan121.DiagAudit 5740 8200 0 :=
  Page.packT101_ok 2460 [
    [(6406,0x1)]] (by decide +kernel)
private theorem pq121_2 : plan121.DiagAudit 8200 9020 0 :=
  Page.packT101_ok 820 [
    []] (by decide +kernel)
private theorem pq121_3 : plan121.DiagAudit 9020 9509 0 :=
  Page.packT101_ok 489 [
    []] (by decide +kernel)
theorem audit121 : plan121.Audit 0 plan121.stop 2864853446746253279723040 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq121_0 pq121_1) (Page.DiagAudit.append pq121_2 pq121_3)) (by decide +kernel)

def plan128 : Page := ⟨88021,28892,580000,1,1,36839341,1124,46614,2847,25,12,1009,827,17605⟩
private theorem pq128_0 : plan128.DiagAudit 0 22000 368088201691806726252365016 :=
  Page.packT101_ok 1100 [
    [(1100,0x3b140111ad2ec8bb6aee9fbd6)],
    [(1750,0x7140046ac5ec5fb62ee8bbd3),(2200,0x38a241784aabfec4fb60ee87bd3)],
    [(1750,0x762402a2b6ec2fb5aee77bd1),(3300,0x3b123a782aab0ec1fb57ee73bd0)],
    [(1750,0x764080a2a6ebfbb50ee5fbce),(4400,0x72032b90a29febebb4eee5bbce)],
    [(1750,0xe44022a95ebc3b46ee43bcb),(5500,0x3b2155c84729a8debb3b43ee3fbca)],
    [(1750,0x762095ee9281eb87b3bee27bc7),(6600,0xe2217905a79eb73b38ee23bc7)],
    [(1750,0xe286ef2126ceb43b2eee07bc3),(7700,0xec177921a63eb2bb2bee03bc3)],
    [(1750,0x3b10038af3b20ede3bbe),(8800,0xe063d106e8a4aeadbb1ceddbbbe)],
    [(1750,0x1c88f8e423aea9fb0fedb7bb9),(9900,0x7620aaa7fb0bedb3bb9)],
    [(1750,0x760016a3bafded87bb3),(11000,0xe441aa1baf8ed7fbb2)],
    [(1750,0x7213dc089cfae7ed4fbab),(12100,0x7643df989a7ae2ed43bab)],
    [(1750,0x7600ad7494baceed0bba3),(13200,0x1cc1491fac8ecffba2)],
    [(1750,0x7114fc93f48b7ab0ecbbb98),(14300,0x1d88287faa9ecabb97)],
    [(1750,0xe03b3975e803a8dec57b8a),(14593,0x39107c3a83ec43b89)],
    [(1750,0x1c452726de261ebd7b79),(13493,0xe42255ebc3b77)],
    [(1750,0x701d3c22aeb37b62),(12393,0xe4121beb1bb60)],
    [(1750,0xe06bc7272963b16),(11293,0x1c09cfea37b3f)],
    [(2600,0x1c10390de793ac6),(10193,0x1c23f965e8f7b0e)],
    [(9093,0x14707abe)],
    [(7993,0x237ba24)]] (by decide +kernel)
private theorem pq128_1 : plan128.DiagAudit 22000 22622 196466226369379218432 :=
  Page.packT101_ok 622 [
    [(6893,0x84c)]] (by decide +kernel)
theorem audit128 : plan128.Audit 0 plan128.stop 368088398158033095631583448 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq128_0 pq128_1) (by decide +kernel)

def plan131 : Page := ⟨88021,28892,525000,4,4,36830641,1124,46614,2847,32,12,1046,858,17605⟩
private theorem pq131_0 : plan131.DiagAudit 0 22000 287823888830466593957250144 :=
  Page.packT101_ok 1100 [
    [(1100,0x3b140109ab1ec03b49ee2bbbf)],
    [(1750,0x3b224009aa0ebcbb3fee0fbbb),(2200,0x3b2239f909a98ebb7b3cee0bbbb)],
    [(1750,0xec80204ab8bb33edefbb6),(3300,0x3b12313909284eb77b30ede7bb6)],
    [(1750,0x766082d5d2ab47b26edcbbb1),(4400,0x76227f905a6feb2fb22edc3bb1)],
    [(1750,0xec48295d1aafbb17eda3bac),(5500,0xecc3bf04aaadfb13ed9bbab)],
    [(1750,0x3982018aa7b07ed77ba5),(6600,0xec12b845d3b8a8bb03ed6fba4)],
    [(1750,0x3b10016a4baf5ed43b9e),(7700,0x380c74098a2baf0ed3bb9d)],
    [(1750,0x7200069e7ae1ed0bb95),(8800,0x7644189c3adbecffb94)],
    [(1750,0x3b2045392973acaecc7b8b),(9900,0xe641494bac4ecbbb8a)],
    [(1750,0x7120ab728f3ab0ec7bb80),(11000,0x766323948c7aa9ec6fb7f)],
    [(1750,0x7642c3926e6a92ec23b72),(12100,0x1c910deaa8aec17b71)],
    [(1750,0xec07872dde270ebbfb62),(13200,0x7222266ebabb61)],
    [(1750,0x390b1e0a47eb43b4f),(14300,0x3b123be23deb2fb4d)],
    [(1750,0x3b01ebca18eaafb37),(14593,0x721afda0bea93b35)],
    [(1750,0x7114dca0fa9f7b18),(13493,0x1c41cee9d7b15)],
    [(1750,0xe089c7674913af1),(12393,0x1d066f88e7aed)],
    [(1750,0x1c06f8dce68fa74),(11293,0x7127afab6)],
    [(2600,0x7024e4239f9),(10193,0x7098e5ffa68)],
    [(9093,0x236f9ee)],
    [(7993,0x911)]] (by decide +kernel)
private theorem pq131_1 : plan131.DiagAudit 22000 22622 0 :=
  Page.packT101_ok 622 [
    [(6893,0x1)]] (by decide +kernel)
theorem audit131 : plan131.Audit 0 plan131.stop 287823888830466593957250144 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq131_0 pq131_1) (by decide +kernel)

def plan157 : Page := ⟨88021,28892,392000,57,60,36668241,1124,46614,2847,114,24,913,1918,6878⟩
private theorem pq157_0 : plan157.DiagAudit 0 14400 315400564007534794301308800 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b6415b91ddc9df315c26b57b26)],
    [(1800,0x1db0121c13ae64794a8fafe),(3600,0x3b002d790ee5a7b6a5fafa)],
    [(1800,0x1db10f9c6cf271ccd72997acc),(5400,0x76c1078a3e41fa495bac6)],
    [(1800,0xed80cbe4db9a5e85fa8b),(7200,0x3b01ce23384813a83)],
    [(2123,0x3b602af927e6a3a2e),(9000,0xed8908e667a2c)],
    [(10800,0x76242f9b5)],
    [(12600,0x1c10790e)],
    [(14400,0x80b)]] (by decide +kernel)
private theorem pq157_1 : plan157.DiagAudit 14400 18000 0 :=
  Page.packT101_ok 3600 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq157_2 : plan157.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq157_3 : plan157.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit157 : plan157.Audit 0 plan157.stop 315400564007534794301308800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq157_0 pq157_1) (Page.DiagAudit.append pq157_2 pq157_3)) (by decide +kernel)

def plan167 : Page := ⟨88021,28892,450769,76,76,36621841,1124,46614,2847,133,24,713,1730,5932⟩
private theorem pq167_0 : plan167.DiagAudit 0 12600 378593181098438639150433600 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b6244af00b0734dc94b33b15)],
    [(1800,0x76d8878e0158e0faf6a67aea),(3600,0x76d8227037b92de5fba6a33ae5)],
    [(1800,0x1db0007cf29bcd270963ab4),(5400,0x76c00c4e47394927aae)],
    [(1800,0x3b6020f8e0e5039a2e81fa6f),(7200,0x1db040e28f827d3a67)],
    [(9000,0x3b6039c46f0617a09)],
    [(10800,0x7643c798a)],
    [(12600,0x206b8d6)]] (by decide +kernel)
private theorem pq167_1 : plan167.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq167_2 : plan167.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq167_3 : plan167.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit167 : plan167.Audit 0 plan167.stop 378593181098438639150433600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq167_0 pq167_1) (Page.DiagAudit.append pq167_2 pq167_3)) (by decide +kernel)

def plan170 : Page := ⟨88021,28892,458846,79,79,36613141,1124,46614,2847,137,24,648,1611,5809⟩
private theorem pq170_0 : plan170.DiagAudit 0 12600 385055600759370374522277600 :=
  Page.packT101_ok 1800 [
    [(1800,0x76c081bbc163e016b27b10)],
    [(1800,0xedb00087f00fa72a53ae5),(3600,0xedb012bc12fe5fb98a23adf)],
    [(1800,0xed905ae47df29bc1fae94faae),(5400,0x76c00c6e47386913aa7)],
    [(1800,0x3b602178e0e4fb99ee807a67),(7200,0xed8217145d17de7b7a5f)],
    [(9000,0x3b602bc42725fb9ff)],
    [(10800,0x76239f97e)],
    [(12600,0x20378c6)]] (by decide +kernel)
private theorem pq170_1 : plan170.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq170_2 : plan170.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq170_3 : plan170.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit170 : plan170.Audit 0 plan170.stop 385055600759370374522277600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq170_0 pq170_1) (Page.DiagAudit.append pq170_2 pq170_3)) (by decide +kernel)

def plan179 : Page := ⟨75000,24618,438816,6,6,38936816,1124,46614,2847,32,12,1032,847,15001⟩
private theorem pq179_0 : plan179.DiagAudit 0 18700 115217111170372529893842432 :=
  Page.packT101_ok 1100 [
    [(1100,0xecc4372028adbb11ed93ba9)],
    [(1750,0x1d8825e79aa83affed5fba2),(2200,0x1d81af241aa63afbed57ba1)],
    [(1750,0x1d891dfc16a1faeced2bb9a),(3300,0x3b144f7a69fbae7ed1fb99)],
    [(1750,0x3b124afa29afad6ecebb90),(4400,0x76408898bad0ecdfb90)],
    [(1750,0x3b123fb84937abdeca3b86),(5500,0xec88490bab7ec97b85)],
    [(1750,0x3b2199c9ff28afaa2ec53b79),(6600,0x1c81487fa9aec43b78)],
    [(1750,0x1c40311e282ebf7b6b),(7700,0x1d8827dfa7aebe3b6a)],
    [(1750,0x1d88d4e1a5eeb87b5a),(8800,0x7222254eb73b58)],
    [(1750,0x388239ca34eb07b45),(9900,0xe21229eaf3b44)],
    [(1750,0x701b3c204ea73b2d),(11000,0xe601f6ea57b2a)],
    [(1750,0x76115c94fa9bbb0e),(12100,0xe24439bae99bb0b)],
    [(1750,0x1c06bf28dbae7),(12519,0x385c788b3ae4)],
    [(1750,0x1c1c392fe7c3ab5),(11419,0x704793ab1)],
    [(1750,0x3b0c0e65ba73),(10319,0x70a0e617a6c)],
    [(9219,0xec40fa0c)],
    [(2600,0x708d),(8119,0x20eb978)],
    [(7019,0x86a)]] (by decide +kernel)
private theorem pq179_1 : plan179.DiagAudit 18700 19275 0 :=
  Page.packT101_ok 575 [
    [(5919,0x1)]] (by decide +kernel)
theorem audit179 : plan179.Audit 0 plan179.stop 115217111170372529893842432 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq179_0 pq179_1) (by decide +kernel)

def plan182 : Page := ⟨75000,24618,430295,9,9,38928116,1124,46614,2847,34,12,1138,933,15001⟩
private theorem pq182_0 : plan182.DiagAudit 0 18720 123431806678162569488225280 :=
  Page.packT101_ok 1440 [
    [(1440,0xec88009ab13b19ed9bba8)],
    [(1600,0xec50d1e088a93b00ed57b9d),(2880,0x1d88b0e498a6fafbed4bb9d)],
    [(1600,0x1d908fe4049ffae3ed03b91),(4320,0x1d906ae1069d7addecf7b90)],
    [(1600,0x3b0245782957ac1ec9fb81),(5760,0x3b018e094927ab9ec8fb80)],
    [(1600,0xec013ee6298ec27b6e),(7200,0xecc8285ba90ec17b6d)],
    [(1600,0xec1e78f2e1a68eb93b57),(8640,0x3b202a5eeb7fb55)],
    [(1600,0x1c44c723bd22eeadfb39),(10080,0x7624a21eac7b37)],
    [(1600,0x380bce5439e6e9ffb13),(11520,0xec49d7e9dbb10)],
    [(1600,0x1c073748dbadf),(12960,0x1d063f68afadc)],
    [(1600,0x1c16f917e75ba99),(11659,0x720723a94)],
    [(1600,0x7074e547a34),(10219,0xe04f3a2c)],
    [(8779,0x1c18f989)],
    [(7339,0x853)]] (by decide +kernel)
private theorem pq182_1 : plan182.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    [(5899,0x1)]] (by decide +kernel)
theorem audit182 : plan182.Audit 0 plan182.stop 123431806678162569488225280 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq182_0 pq182_1) (by decide +kernel)

def plan199 : Page := ⟨75000,24618,352544,65,68,38757016,1124,46614,2847,102,24,680,1540,5424⟩
private theorem pq199_0 : plan199.DiagAudit 0 11520 154706587232077097350963200 :=
  Page.packT101_ok 1440 [
    [(1440,0x1db013dc14de1027ab0bb1e)],
    [(1600,0x1db013dc7ef2bdce0f6a47af8),(2880,0x7601a78cce4cb9aa0baf2)],
    [(1600,0x3b60277906e5cb9e2e953ac8),(4320,0xed83171a3ca1f890fac1)],
    [(1600,0xec0a389ce44b98ce82ba8c),(5760,0x3b60b3c6c727d3a83)],
    [(1937,0x3b005e22f914e687a34),(7200,0x1d90f0e643a32)],
    [(8640,0x76443f9c8)],
    [(10080,0x1c173937)],
    [(11520,0x863)]] (by decide +kernel)
private theorem pq199_1 : plan199.DiagAudit 11520 15840 0 :=
  Page.packT101_ok 4320 [
    [(13099,0x1)]] (by decide +kernel)
private theorem pq199_2 : plan199.DiagAudit 15840 18720 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq199_3 : plan199.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit199 : plan199.Audit 0 plan199.stop 154706587232077097350963200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq199_0 pq199_1) (Page.DiagAudit.append pq199_2 pq199_3)) (by decide +kernel)

def plan205 : Page := ⟨75000,24618,393262,80,80,38722216,1124,46614,2847,118,24,570,1426,4916⟩
private theorem pq205_0 : plan205.DiagAudit 0 11520 159206257111636514440074240 :=
  Page.packT101_ok 1440 [
    [(1440,0x76c40b4e40f954e69f84aafb02)],
    [(1600,0xec82c715bc8272bbcdcf09dfad8),(2880,0x3b601e78d4e4c7a69a3ad1)],
    [(1600,0x1db046e297906e5a79cfe8e3aa3),(4320,0xec01b86ae34384897a9b)],
    [(1600,0xed809be41f976e7aba61),(5760,0x76c15f8074ba57)],
    [(2445,0x76c1938e4e5aba00),(7200,0x3b205aba00)],
    [(8640,0x76438798d)],
    [(10080,0x1c08f8f0)],
    [(11520,0x805)]] (by decide +kernel)
private theorem pq205_1 : plan205.DiagAudit 11520 15840 0 :=
  Page.packT101_ok 4320 [
    [(13099,0x1)]] (by decide +kernel)
private theorem pq205_2 : plan205.DiagAudit 15840 18720 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq205_3 : plan205.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit205 : plan205.Audit 0 plan205.stop 159206257111636514440074240 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq205_0 pq205_1) (Page.DiagAudit.append pq205_2 pq205_3)) (by decide +kernel)

def plan207 : Page := ⟨75000,24618,420070,91,100,48989430,1124,46614,2847,126,24,668,1780,4617⟩
private theorem pq207_0 : plan207.DiagAudit 0 10800 161778800300268380708563200 :=
  Page.packT101_ok 1800 [
    [(1800,0x76c441f1a7c92f2f3ce7f4a07ada)],
    [(1800,0x3b6045cf229cb9f08e3a9d),(3600,0x76c03df1b9ca37489ba96)],
    [(1800,0x76c0bb895e3fb96ae767a4d),(5400,0x76c12f8270fa43)],
    [(2584,0x76c0ff8bde4ff9d3),(7200,0x3b324ff9d3)],
    [(9000,0xec21b937)],
    [(10800,0x84b)]] (by decide +kernel)
private theorem pq207_1 : plan207.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq207_2 : plan207.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq207_3 : plan207.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit207 : plan207.Audit 0 plan207.stop 161778800300268380708563200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq207_0 pq207_1) (Page.DiagAudit.append pq207_2 pq207_3)) (by decide +kernel)

def plan227 : Page := ⟨52000,17068,190523,33,40,40715528,1124,46614,2847,50,12,579,856,5774⟩
private theorem pq227_0 : plan227.DiagAudit 0 8800 15411718045619472121063200 :=
  Page.packT101_ok 1100 [
    [(1100,0xed88048b979e4a88eb8fb39)],
    [(1750,0x76c0024dc08acbb14),(2200,0x1d9a0123ceaa7b10)],
    [(1750,0x3b60b1c607255ccb769d7ae4),(3300,0x3b343f7989a7ae0)],
    [(1750,0x1db0171c97f089faa6),(4400,0xed814863aa0)],
    [(1750,0x3b024e2b3936e70fa54),(5500,0x3b206bfa4c)],
    [(1750,0x1db09ce4fb9e5),(6600,0x3b06ce48b9da)],
    [(7700,0xec16f938)],
    [(8800,0x703d)]] (by decide +kernel)
private theorem pq227_1 : plan227.DiagAudit 8800 12100 0 :=
  Page.packT101_ok 3300 [
    [(8269,0x1)]] (by decide +kernel)
private theorem pq227_2 : plan227.DiagAudit 12100 13200 0 :=
  Page.packT101_ok 1100 [
    []] (by decide +kernel)
private theorem pq227_3 : plan227.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    []] (by decide +kernel)
theorem audit227 : plan227.Audit 0 plan227.stop 15411718045619472121063200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq227_0 pq227_1) (Page.DiagAudit.append pq227_2 pq227_3)) (by decide +kernel)

def plan228 : Page := ⟨52000,17068,194461,41,48,40692328,1124,46614,2847,56,12,595,1067,4743⟩
private theorem pq228_0 : plan228.DiagAudit 0 8640 18716065462143763461515520 :=
  Page.packT101_ok 1440 [
    [(1440,0xed89009ef31bc98b6fb2c)],
    [(1600,0x3b62011de0eb76a5baf5),(2880,0xed984547b6a2faf1)],
    [(1600,0x3b6222b8f2e5739c9e8e3aa9),(4320,0x3b6449b768abaa3)],
    [(1600,0x1db039e2d7934e6dba3c),(5760,0x1db10687a33)],
    [(7200,0x76635b98a)],
    [(8640,0x7072)]] (by decide +kernel)
private theorem pq228_1 : plan228.DiagAudit 8640 11520 0 :=
  Page.packT101_ok 2880 [
    [(8429,0x1)]] (by decide +kernel)
private theorem pq228_2 : plan228.DiagAudit 11520 12960 0 :=
  Page.packT101_ok 1440 [
    []] (by decide +kernel)
private theorem pq228_3 : plan228.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    []] (by decide +kernel)
theorem audit228 : plan228.Audit 0 plan228.stop 18716065462143763461515520 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq228_0 pq228_1) (Page.DiagAudit.append pq228_2 pq228_3)) (by decide +kernel)

def plan242 : Page := ⟨37000,12145,212279,9,10,45026479,1124,46614,2847,17,6,649,532,7401⟩
private theorem pq242_0 : plan242.DiagAudit 0 9020 3222568580624952182208960 :=
  Page.packT101_ok 820 [
    [(820,0x76285ff25e798a5faf4ed2fb96)],
    [(1450,0x764000ead2eccfb87),(1640,0x3b244879898faccecc3b86)],
    [(1450,0x76087a70a2aaec57b74),(2460,0x7644a4768c3aa3ec47b73)],
    [(1450,0x764283914e527aebc7b5d),(3280,0x3b106271ebb3b5b)],
    [(1450,0xec45d7275d240eb0fb3f),(4100,0x7305235eafbb3d)],
    [(1450,0x1d88d9e59f9f8ea2fb18),(4920,0xe609ebea13b16)],
    [(1450,0x760bdc7ef490bae5),(5740,0x390a8e7ae1)],
    [(1450,0xec1cf929e78ba9e),(6406,0x5112e757a9a)],
    [(1450,0x7089e57fa3b),(5586,0x1053ba34)],
    [(1450,0x1c27b9a5),(4766,0x220f99b)],
    [(3946,0x887)]] (by decide +kernel)
private theorem pq242_1 : plan242.DiagAudit 9020 9509 0 :=
  Page.packT101_ok 489 [
    [(3126,0x1)]] (by decide +kernel)
theorem audit242 : plan242.Audit 0 plan242.stop 3222568580624952182208960 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq242_0 pq242_1) (by decide +kernel)

def plan260 : Page := ⟨88021,28892,520000,5,5,36827741,1124,48254,2760,35,24,1875,1537,17605⟩
private theorem pq260_0 : plan260.DiagAudit 0 21600 328397402146547476909465344 :=
  Page.packT101_ok 1440 [
    [(1440,0x1c4697082faaaecffbb6)],
    [(1600,0xe2297947e7afa91ecc3bb0),(2880,0x1c237932e767a86ecafbaf)],
    [(1600,0x1c1d391ce71fa75ec7bba8),(4320,0x1c163905e6d3a6aec67ba7)],
    [(1600,0x711ddea57ec2bba0),(5760,0x701a9e249ec13b9e)],
    [(1600,0xe173d234ebcbb95),(7200,0xe139da25ebb3b94)],
    [(1600,0xe0fdca0deb5fb89),(8640,0xe0bbc9fceb43b87)],
    [(1600,0x703ae42f9e0eae3b7b),(10080,0x813e3b39cceabfb79)],
    [(1600,0x1c32f9acea4fb69),(11520,0x1c29b995ea23b66)],
    [(1600,0x1c1ff970e99fb53),(12960,0x1c14b954e96bb50)],
    [(1600,0x208b927e8cbb37),(14400,0x7106e887b33)],
    [(1600,0x70cee7bfb13),(14493,0x70a4e76fb0d)],
    [(1600,0x85ce66fae2),(13053,0x16603ada)],
    [(1600,0x1c3d7a6f),(11613,0x1c413a92)],
    [(2600,0x71bc),(10173,0x212ba22)],
    [(8733,0x95c)]] (by decide +kernel)
private theorem pq260_1 : plan260.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    [(7293,0x1)]] (by decide +kernel)
theorem audit260 : plan260.Audit 0 plan260.stop 328397402146547476909465344 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq260_0 pq260_1) (by decide +kernel)

def plan274 : Page := ⟨88021,28892,340000,19,20,36784241,1124,48254,2760,61,24,1617,1326,17605⟩
private theorem pq274_0 : plan274.DiagAudit 0 18000 187864061159009535331315968 :=
  Page.packT101_ok 1800 [
    [(1800,0xec07672d5da6febc7b68)],
    [(1800,0xec04cf243c23aeb27b4f),(3600,0x1d836f1f7da27eaffb4c)],
    [(1800,0x1d80cce58b9fcea67b2f),(5400,0x1c00b89ee4f79e4ea37b2c)],
    [(1800,0x760cbc84f4977b08),(7200,0x1c0b39a93bb03)],
    [(1800,0xec277955e853ad5),(9000,0x712807acf)],
    [(1800,0x1c0538e4e6e3a93),(10800,0x3b0b8e683a8b)],
    [(1800,0x7051e50ba3b),(12600,0xe248fa30)],
    [(1800,0x1c2939c4),(14400,0x1c1eb9b5)],
    [(1800,0x3b11d),(14493,0x7106)],
    [(1800,0x7021),(12693,0x800)]] (by decide +kernel)
private theorem pq274_1 : plan274.DiagAudit 18000 22622 0 :=
  Page.packT101_ok 4622 [
    [(10893,0x800)]] (by decide +kernel)
theorem audit274 : plan274.Audit 0 plan274.stop 187864061159009535331315968 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq274_0 pq274_1) (by decide +kernel)

def plan278 : Page := ⟨88021,28892,320000,29,32,36749441,1124,48254,2760,78,24,1437,1881,11035⟩
private theorem pq278_0 : plan278.DiagAudit 0 15000 236170686168526762173619200 :=
  Page.packT101_ok 2500 [
    [(2100,0x3b6231b92ee0a76eb97b4c),(2500,0x762257902e9a64eb6fb49)],
    [(2100,0xec05b725bcd3faa8fb1e),(5000,0x1db07ce0a0dea5fb1a)],
    [(2100,0x3b0143c95f292fade),(7500,0x1d8888ebad7)],
    [(2100,0xec20f927e747a80),(10000,0x1d98fde6e7a77)],
    [(2100,0x3b056e48b9f5),(12500,0xe43fb9e7)],
    [(15000,0x3b0ff)]] (by decide +kernel)
private theorem pq278_1 : plan278.DiagAudit 15000 20000 0 :=
  Page.packT101_ok 5000 [
    [(13893,0x1)]] (by decide +kernel)
private theorem pq278_2 : plan278.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq278_3 : plan278.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit278 : plan278.Audit 0 plan278.stop 236170686168526762173619200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq278_0 pq278_1) (Page.DiagAudit.append pq278_2 pq278_3)) (by decide +kernel)

def plan279 : Page := ⟨88021,28892,322500,33,36,36737841,1124,48254,2760,84,24,1426,2107,9773⟩
private theorem pq279_0 : plan279.DiagAudit 0 15000 247497279627337193584948800 :=
  Page.packT101_ok 2500 [
    [(2100,0xec03c71b5c9f7349d276eb7fb43),(2500,0x3b622ab911e9a64eb5bb40)],
    [(2100,0x76c063726fcd5faa73b12),(5000,0x1d808ce4a0bea3fb0d)],
    [(2100,0xec09f8a9e4b79b5e903acd),(7500,0xec87ef68bfac7)],
    [(2100,0xec20b91fe70ba6a),(10000,0x3b106a7a60)],
    [(2328,0x3b03ae4039cc),(12500,0xec3939c5)],
    [(15000,0x70c9)]] (by decide +kernel)
private theorem pq279_1 : plan279.DiagAudit 15000 20000 0 :=
  Page.packT101_ok 5000 [
    [(13893,0x1)]] (by decide +kernel)
private theorem pq279_2 : plan279.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq279_3 : plan279.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit279 : plan279.Audit 0 plan279.stop 247497279627337193584948800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq279_0 pq279_1) (Page.DiagAudit.append pq279_2 pq279_3)) (by decide +kernel)

def plan290 : Page := ⟨88021,28892,436250,71,71,36636341,1124,48254,2760,127,48,727,1707,6145⟩
private theorem pq290_0 : plan290.DiagAudit 0 14300 398213706367764331881962400 :=
  Page.packT101_ok 1100 [
    [(1100,0x1d829f1b3cb1f4a2bb1f)],
    [(1750,0x1c0578a2e4cf9cae9a3b08),(2200,0x3b074e42f9a7e937afe)],
    [(1750,0x3b064e3f799be90baec),(3300,0x7030e33f974e88fae2)],
    [(1750,0x701fe303967e85facd),(4400,0xec23793be7cfac0)],
    [(1750,0xec1ef92be797aa8),(5500,0x1c1038f9e6f7a9a)],
    [(1750,0x1c0af8e8e6b7a7e),(6600,0x3b0ade5fba6c)],
    [(2206,0x3b088e577a40),(7700,0x7040e4d3a37)],
    [(8800,0xec38b9f6)],
    [(9900,0x1c1cf9a9)],
    [(11000,0x714a)],
    [(12100,0x8d1)],
    [(13200,0x831)],
    [(14300,0x1)]] (by decide +kernel)
private theorem pq290_1 : plan290.DiagAudit 14300 17600 0 :=
  Page.packT101_ok 3300 [
    [(14593,0x1)]] (by decide +kernel)
private theorem pq290_2 : plan290.DiagAudit 17600 22000 0 :=
  Page.packT101_ok 1100 [
    [],
    [],
    [],
    []] (by decide +kernel)
private theorem pq290_3 : plan290.DiagAudit 22000 22622 0 :=
  Page.packT101_ok 622 [
    []] (by decide +kernel)
theorem audit290 : plan290.Audit 0 plan290.stop 398213706367764331881962400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq290_0 pq290_1) (Page.DiagAudit.append pq290_2 pq290_3)) (by decide +kernel)

def plan303 : Page := ⟨75000,24618,472899,2,2,38948416,1124,48254,2760,24,12,1641,1347,15001⟩
private theorem pq303_0 : plan303.DiagAudit 0 18000 156437746548176017194091200 :=
  Page.packT101_ok 1800 [
    [(1800,0xe601355e274eb5fb35ee1fbc7)],
    [(1800,0xec8913e0a50eaefb20edebbc1),(3600,0x1c08f821246ead3b1cede3bc0)],
    [(1800,0x1d90d8e0227ea67b06eda7bb9),(5400,0xe042aa47b02ed9fbb8)],
    [(1800,0x7200bff89c7ae8ed57baf),(7200,0xec41899fae2ed4fbae)],
    [(1800,0x7117bc9e74903ac2ecf3ba2),(9000,0x1cc148d3abbece7ba1)],
    [(1800,0x380eae6a91ec6fb90),(10800,0x38907d3a89ec5fb8f)],
    [(1800,0x3840f235d252ebbbb78),(12600,0xe22a47eba3b77)],
    [(1800,0x709fe5339fceabbb54),(12019,0x1c41ebea9bb52)],
    [(1800,0x38597a937b19),(10219,0x38163e8ffb15)],
    [(2600,0x7064e583a6f),(8419,0x872e623aa0)]] (by decide +kernel)
private theorem pq303_1 : plan303.DiagAudit 18000 19275 26688822845970050251200 :=
  Page.packT101_ok 1275 [
    [(6619,0x957)]] (by decide +kernel)
theorem audit303 : plan303.Audit 0 plan303.stop 156464435371021987244342400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq303_0 pq303_1) (by decide +kernel)

def plan310 : Page := ⟨75000,24618,430295,9,9,38928116,1124,48254,2760,34,12,1597,1311,15001⟩
private theorem pq310_0 : plan310.DiagAudit 0 17500 141805663692841233906897600 :=
  Page.packT101_ok 2500 [
    [(2100,0x766012c7ca8b13b19ed9fba8),(2500,0xec0d3920baaf3b14ed93ba7)],
    [(2100,0x1d90207c86a2baebed1bb94),(5000,0x3b24098a03ae5ed0fb93)],
    [(2100,0x3b203db962eaaafec6bb79),(7500,0xec8128cbaa7ec5bb78)],
    [(2100,0xec071f2bfd25deb73b51),(10000,0x7302252eb5bb50)],
    [(2100,0x380c4e55b9ebea0fb15),(12500,0xec01dbe9ebb12)],
    [(2100,0xec23f942e7e7ab2),(12119,0x7047afaad)],
    [(2100,0x701ce4279fc),(9619,0x1c3bf9f2)]] (by decide +kernel)
private theorem pq310_1 : plan310.DiagAudit 17500 19275 37372701884246438400 :=
  Page.packT101_ok 1775 [
    [(7119,0x804)]] (by decide +kernel)
theorem audit310 : plan310.Audit 0 plan310.stop 141805701065543118153336000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq310_0 pq310_1) (by decide +kernel)

def plan313 : Page := ⟨75000,24618,400473,12,12,38919416,1124,48254,2760,37,24,1641,1347,15001⟩
private theorem pq313_0 : plan313.DiagAudit 0 17280 137854835724685358475878400 :=
  Page.packT101_ok 1440 [
    [(1440,0x1d83cf23bea6eec53ba0)],
    [(1600,0x701c1d245ebe7b94),(2880,0x7017bda33ebc7b92)],
    [(1600,0x709ae55ba16eb63b84),(4320,0xe0e5c201eb3fb82)],
    [(1600,0x7049e44f9e0eacbb72),(5760,0x701ae3b39c8ea9fb6f)],
    [(1600,0x1c3179a2ea17b5b),(7200,0x1c25f985e9dfb57)],
    [(1600,0x1c1a3957e93bb3e),(8640,0x1c0c7935e8f7b3a)],
    [(1600,0xe0833b1a),(10080,0x70d5e7dfb14)],
    [(1600,0x7091e6ebaea),(11520,0x14683ae2)],
    [(1600,0x804e54baaa),(12960,0x1c4c7aa0)],
    [(1600,0x1c32ba54),(11659,0x2277a45)],
    [(1600,0x20279d8),(10219,0x71c3)],
    [(8779,0x8f7)]] (by decide +kernel)
private theorem pq313_1 : plan313.DiagAudit 17280 19275 0 :=
  Page.packT101_ok 1995 [
    [(7339,0x1)]] (by decide +kernel)
theorem audit313 : plan313.Audit 0 plan313.stop 137854835724685358475878400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq313_0 pq313_1) (by decide +kernel)

def plan315 : Page := ⟨75000,24618,349348,14,14,38913616,1124,48254,2760,43,24,1896,1555,15001⟩
private theorem pq315_0 : plan315.DiagAudit 0 15840 102380490313465266208512000 :=
  Page.packT101_ok 1440 [
    [(1440,0x3828f1e9ca42ebafb81)],
    [(1600,0x3b0afe57fa13eb2bb6f),(2880,0xe111c1feeaffb6d)],
    [(1600,0x7061e4779ddea8bb5a),(4320,0x7033e3df9c5ea5bb57)],
    [(1600,0x7004e34399fe9cfb40),(5760,0x1c28f982e997b3c)],
    [(1600,0x383b788f3b20),(7200,0x1c103934e8afb1b)],
    [(1600,0x1c0238fee7e7af7),(8640,0xe6793af1)],
    [(1600,0x7093e69fac3),(10080,0xe263babb)],
    [(1600,0x80de50ba81),(11520,0x1c48ba76)],
    [(1600,0x1c2ffa29),(12960,0x1c257a1b)],
    [(1600,0x203b9b1),(11659,0x719e)],
    [(1600,0x7107),(10219,0x8ea)]] (by decide +kernel)
private theorem pq315_1 : plan315.DiagAudit 15840 19275 0 :=
  Page.packT101_ok 3435 [
    [(8779,0x800)]] (by decide +kernel)
theorem audit315 : plan315.Audit 0 plan315.stop 102380490313465266208512000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq315_0 pq315_1) (by decide +kernel)

def plan323 : Page := ⟨75000,24618,280473,41,48,38815016,1124,48254,2760,80,24,793,1424,6841⟩
private theorem pq323_0 : plan323.DiagAudit 0 11520 121990743853422511476234240 :=
  Page.packT101_ok 1440 [
    [(1440,0x1db015fc8bf305c25feb43b3b)],
    [(1600,0xed80c4e4db86a87b1a),(2880,0x76224b909e613a0aea4bb15)],
    [(1600,0xed83071bbcaef29a3af0),(4320,0x1d811f14dc967a95bae9)],
    [(1600,0x3b070e3f398ce887aba),(5760,0x76059c607682fab1)],
    [(1600,0xec213924e727a75),(7200,0x1d81bf06b3a69)],
    [(1960,0x3b08be51fa0c),(8640,0x7604c7a0a)],
    [(10080,0xec22f989)],
    [(11520,0x70cf)]] (by decide +kernel)
private theorem pq323_1 : plan323.DiagAudit 11520 15840 0 :=
  Page.packT101_ok 4320 [
    [(13099,0x1)]] (by decide +kernel)
private theorem pq323_2 : plan323.DiagAudit 15840 18720 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq323_3 : plan323.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit323 : plan323.Audit 0 plan323.stop 121990743853422511476234240 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq323_0 pq323_1) (Page.DiagAudit.append pq323_2 pq323_3)) (by decide +kernel)

def plan325 : Page := ⟨75000,24618,334011,57,60,38780216,1124,48254,2760,97,24,883,1852,5860⟩
private theorem pq325_0 : plan325.DiagAudit 0 10800 145692342306680375387318400 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b00f3c131e63f88aebb1c)],
    [(1800,0x76c064f261ccdf29ebaeb),(3600,0xec08f88ee3ef8a9abae4)],
    [(1800,0x76c11b8bae4c39aae8a3aaa),(5400,0x76c1d79284faa1)],
    [(1800,0x3b01ee29792fe6f7a52),(7200,0x3b10687a46)],
    [(9000,0x7624139c7)],
    [(10800,0x1c06f90d)]] (by decide +kernel)
private theorem pq325_1 : plan325.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq325_2 : plan325.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq325_3 : plan325.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit325 : plan325.Audit 0 plan325.stop 145692342306680375387318400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq325_0 pq325_1) (Page.DiagAudit.append pq325_2 pq325_3)) (by decide +kernel)

def plan329 : Page := ⟨75000,24618,377204,73,74,38739616,1124,48254,2760,110,24,580,1383,5168⟩
private theorem pq329_0 : plan329.DiagAudit 0 10800 175294336986227505217651200 :=
  Page.packT101_ok 1800 [
    [(1800,0xec430f040f956e6af88ae3b10)],
    [(1800,0x1db012dc78f29dcd7f09dfadd),(3600,0x76c1678b9e46f9899fad6)],
    [(1800,0x3b00ce1cb8dae5179b2e893a99),(5400,0x3b029e25f8483fa90)],
    [(2033,0x3b037e2c792ee6bfa36),(7200,0xed9105e66ba31)],
    [(9000,0x7623e79ab)],
    [(10800,0x20238e6)]] (by decide +kernel)
private theorem pq329_1 : plan329.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq329_2 : plan329.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq329_3 : plan329.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit329 : plan329.Audit 0 plan329.stop 175294336986227505217651200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq329_0 pq329_1) (Page.DiagAudit.append pq329_2 pq329_3)) (by decide +kernel)

def plan330 : Page := ⟨75000,24618,381793,75,76,38733816,1124,48254,2760,112,24,661,1597,5091⟩
private theorem pq330_0 : plan330.DiagAudit 0 10800 178049761655533753313462400 :=
  Page.packT101_ok 1800 [
    [(1800,0xed8816fc83f06bb94adbb0e)],
    [(1800,0x1db0137c7af2a3cd8749dbada),(3600,0x76c17b8bce47788997ad3)],
    [(1800,0x3b011e1db8dde51b9b2e88ba95),(5400,0x1d816f135c86f6837a8c)],
    [(2110,0x3b036e2bf92ae6aba2f),(7200,0xed9104e65fa2c)],
    [(9000,0x7643db9a6)],
    [(10800,0x200b8df)]] (by decide +kernel)
private theorem pq330_1 : plan330.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq330_2 : plan330.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq330_3 : plan330.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit330 : plan330.Audit 0 plan330.stop 178049761655533753313462400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq330_0 pq330_1) (Page.DiagAudit.append pq330_2 pq330_3)) (by decide +kernel)

def plan331 : Page := ⟨75000,24618,386381,77,78,38728016,1124,48254,2760,114,24,627,1540,5018⟩
private theorem pq331_0 : plan331.DiagAudit 0 11520 165020478489975254680558080 :=
  Page.packT101_ok 1440 [
    [(1440,0xed80179c85f06c394ad7b0c)],
    [(1600,0x3b002df90ee59f80a0bae3),(2880,0x1db02ae20f8dee4ef869cbadc)],
    [(1600,0x1db051e2c3911e5d39dae913ab0),(4320,0xec04b81b9ca1f48c7aa8)],
    [(1600,0x76c0f78a7e453984e7e3a70),(5760,0x1db065e36395ae77fa66)],
    [(2343,0x76c1e78f8e5f3a10),(7200,0x1d98e2e5e3a10)],
    [(8640,0x7643cb9a0)],
    [(10080,0x1c0e3907)],
    [(11520,0x823)]] (by decide +kernel)
private theorem pq331_1 : plan331.DiagAudit 11520 15840 0 :=
  Page.packT101_ok 4320 [
    [(13099,0x1)]] (by decide +kernel)
private theorem pq331_2 : plan331.DiagAudit 15840 18720 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq331_3 : plan331.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit331 : plan331.Audit 0 plan331.stop 165020478489975254680558080 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq331_0 pq331_1) (Page.DiagAudit.append pq331_2 pq331_3)) (by decide +kernel)

def plan356 : Page := ⟨52000,17068,194461,41,48,40692328,1124,48254,2760,56,9,686,1234,4743⟩
private theorem pq356_0 : plan356.DiagAudit 0 9000 19918090139620255808504400 :=
  Page.packT101_ok 1800 [
    [(1800,0xedb6408009b7e4a6bbfb2b)],
    [(1800,0x76d88049672e5c82a67ae4),(3600,0x76c9120a6a47ae0)],
    [(1800,0x3b6c08bbe0b3f086ba76),(5400,0x3b66484837a70)],
    [(7200,0xedb204f39bc)],
    [(9000,0x7072)]] (by decide +kernel)
private theorem pq356_1 : plan356.DiagAudit 9000 12600 0 :=
  Page.packT101_ok 3600 [
    [(8069,0x1)]] (by decide +kernel)
private theorem pq356_2 : plan356.DiagAudit 12600 13364 0 :=
  Page.packT101_ok 764 [
    []] (by decide +kernel)
theorem audit356 : plan356.Audit 0 plan356.stop 19918090139620255808504400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq356_0 (Page.DiagAudit.append pq356_1 pq356_2)) (by decide +kernel)

def plan363 : Page := ⟨52000,17068,271072,79,80,40599528,1124,48254,2760,81,24,494,1227,3432⟩
private theorem pq363_0 : plan363.DiagAudit 0 8200 26007449216812190216908800 :=
  Page.packT101_ok 820 [
    [(820,0x7604dc4bf215cc0f49f7afc)],
    [(1450,0xec12f8c6e5139c7e93fada),(1640,0x38017109c84f88dfad1)],
    [(1450,0x3b077e3f7989e86fab1),(2460,0xe055c5cf47fbaa6)],
    [(1450,0x701ae2af940e773a80),(3280,0x1d82cf06eba72)],
    [(1450,0xec1278eae64fa44),(4100,0x3b0a0e5a7a34)],
    [(2119,0x3b053e44b9e7),(4920,0xe441f9e7)],
    [(5740,0x1c22f987)],
    [(6560,0x710a)],
    [(7380,0x862)],
    [(8200,0x1)]] (by decide +kernel)
private theorem pq363_1 : plan363.DiagAudit 8200 10660 0 :=
  Page.packT101_ok 2460 [
    [(8869,0x1)]] (by decide +kernel)
private theorem pq363_2 : plan363.DiagAudit 10660 13120 0 :=
  Page.packT101_ok 820 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq363_3 : plan363.DiagAudit 13120 13364 0 :=
  Page.packT101_ok 244 [
    []] (by decide +kernel)
theorem audit363 : plan363.Audit 0 plan363.stop 26007449216812190216908800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq363_0 pq363_1) (Page.DiagAudit.append pq363_2 pq363_3)) (by decide +kernel)

def plan366 : Page := ⟨37000,12145,243805,1,2,45049679,1124,48254,2760,11,5,819,673,7401⟩
private theorem pq366_0 : plan366.DiagAudit 0 8640 4927050348107177915379300 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b22098cea29aebc7b43ee2fbc4)],
    [(1600,0xe4093be5262eb13b21edd7bb8),(2880,0x1c5127e9259eafbb1eedcfbb8)],
    [(1600,0x3b024ff96a1faf3ed57ba8),(4320,0xe28189ffaeeed4fba7)],
    [(1600,0xe049d748cfab0ec9fb8e),(5760,0x289289faa9ec93b8d)],
    [(1600,0x1d848f243da48eb6fb61),(6386,0x7220fe23deb5bb60)],
    [(1600,0xe043c6c7893bb08),(4946,0x417be90bb04)]] (by decide +kernel)
private theorem pq366_1 : plan366.DiagAudit 8640 9509 3876215110117404109440 :=
  Page.packT101_ok 869 [
    [(3506,0x224b9d8)]] (by decide +kernel)
theorem audit366 : plan366.Audit 0 plan366.stop 4930926563217295319488740 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq366_0 pq366_1) (by decide +kernel)

def plan371 : Page := ⟨37000,12145,210177,11,12,45020679,1124,48254,2760,17,6,935,768,7401⟩
private theorem pq371_0 : plan371.DiagAudit 0 8640 4127328217926554453913360 :=
  Page.packT101_ok 1440 [
    [(1440,0xed900018aabb03ed5bb9d)],
    [(1600,0x1db117dc0296fac4eca3b80),(2880,0xe641693fabcec93b7f)],
    [(1600,0xec80ffe126beb97b55),(4320,0x390dde9a60eb7fb53)],
    [(1600,0xec0ef8c9e5679ebea03b10),(5760,0x1641dbe9dfb0e)],
    [(1600,0xec1c7926e77fa9c),(6386,0x92747a96)],
    [(1600,0x1c3079c0),(4946,0x229b9b5)]] (by decide +kernel)
private theorem pq371_1 : plan371.DiagAudit 8640 9509 0 :=
  Page.packT101_ok 869 [
    [(3506,0x1)]] (by decide +kernel)
theorem audit371 : plan371.Audit 0 plan371.stop 4127328217926554453913360 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq371_0 pq371_1) (by decide +kernel)

def plan372 : Page := ⟨37000,12145,184956,13,16,45009079,1124,48254,2760,19,6,766,629,7401⟩
private theorem pq372_0 : plan372.DiagAudit 0 8800 3302579017944085208392800 :=
  Page.packT101_ok 1100 [
    [(1100,0x3b6425b9281c88a7faf5ed1bb8e)],
    [(1750,0x3b1236380a2bfec7bb73),(2200,0x76441493fab7ec6bb72)],
    [(1750,0x76c012ce5279eba3b4f),(3300,0x3910626eeb8bb4d)],
    [(1750,0xec450f23bc21cea7bb1b),(4400,0xe20a0dea5bb18)],
    [(1750,0x760ebc84728dbacf),(5500,0x1cc74f68afacb)],
    [(1750,0x1d80e9e67fa5b),(6600,0xa063fa55)],
    [(1750,0xec2ef9a6),(5546,0x228799d)],
    [(4446,0x7056)]] (by decide +kernel)
private theorem pq372_1 : plan372.DiagAudit 8800 9509 0 :=
  Page.packT101_ok 709 [
    [(3346,0x1)]] (by decide +kernel)
theorem audit372 : plan372.Audit 0 plan372.stop 3302579017944085208392800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq372_0 pq372_1) (by decide +kernel)

def plan385 : Page := ⟨88021,28892,555000,2,2,36836441,1589,48284,3000,28,24,587,482,17605⟩
private theorem pq385_0 : plan385.DiagAudit 0 20400 461695318154281979120221152 :=
  Page.packT101_ok 3400 [
    [(2100,0x380086bac1ed6bbcc),(3400,0x245bf683babaed5fbcb)],
    [(2100,0x1c1bb921e75ba8eecf3bc1),(6800,0x3827f271fa85ece3bc1)],
    [(2100,0xe171ea4bec4bbb3),(10200,0xe05afa3fec37bb2)],
    [(2100,0x828e42b9efeb5bb9c),(13600,0x389deeb3fb9b)],
    [(2100,0x2177968e9e7b76),(15293,0x494de9b3b73)],
    [(2100,0x87ee747b28),(11893,0x849e6e7b22)]] (by decide +kernel)
private theorem pq385_1 : plan385.DiagAudit 20400 22622 816234916069812639730176 :=
  Page.packT101_ok 2222 [
    [(8493,0xa19)]] (by decide +kernel)
theorem audit385 : plan385.Audit 0 plan385.stop 462511553070351791759951328 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq385_0 pq385_1) (by decide +kernel)

def plan391 : Page := ⟨88021,28892,507500,8,8,36819041,1589,48284,3000,40,24,704,578,17605⟩
private theorem pq391_0 : plan391.DiagAudit 0 20400 381701568040012567271516160 :=
  Page.packT101_ok 3400 [
    [(2100,0x1c074f0847aa7ecdbbaa),(3400,0xe065c64f4803a9decc7ba9)],
    [(2100,0x3836f223e260ec1bb94),(6800,0x7043e2a53ec07b93)],
    [(2100,0x7086e50ba02eb17b74),(10200,0x1c51f1eaf3b72)],
    [(2100,0x1c28b981e99bb42),(13600,0x1c1e3968e96bb3f)],
    [(2100,0x70c0e753aee),(15293,0xe4707ae8)],
    [(2100,0x1c35fa4b),(11893,0x22c7a3f)]] (by decide +kernel)
private theorem pq391_1 : plan391.DiagAudit 20400 22622 24329245173832648038528 :=
  Page.packT101_ok 2222 [
    [(8493,0x869)]] (by decide +kernel)
theorem audit391 : plan391.Audit 0 plan391.stop 381725897285186399919554688 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq391_0 pq391_1) (by decide +kernel)

def plan394 : Page := ⟨88021,28892,500000,11,11,36810341,1589,48284,3000,40,24,704,578,17605⟩
private theorem pq394_0 : plan394.DiagAudit 0 20400 424484103608104162711728624 :=
  Page.packT101_ok 3400 [
    [(2100,0x7312dc8f748dfac4ed23bb3),(3400,0x760e1c7ef4897abaed13bb2)],
    [(2100,0xe227f93be76ba7cec63b9d),(6800,0x383a7070fa6eec4bb9b)],
    [(2100,0x76155c21aeb57b7c),(10200,0x1c1207eb33b7a)],
    [(2100,0x1c2db991e9c7b48),(13600,0x1c22b976e993b44)],
    [(2100,0x70c1e753aed),(15293,0xe46ffae7)],
    [(2100,0x1c303a3b),(11893,0x225ba2d)]] (by decide +kernel)
private theorem pq394_1 : plan394.DiagAudit 20400 22622 2942033258328345054720 :=
  Page.packT101_ok 2222 [
    [(8493,0x826)]] (by decide +kernel)
theorem audit394 : plan394.Audit 0 plan394.stop 424487045641362491056783344 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq394_0 pq394_1) (by decide +kernel)

def plan396 : Page := ⟨88021,28892,440000,13,13,36804541,1589,48284,3000,46,24,881,723,17605⟩
private theorem pq396_0 : plan396.DiagAudit 0 20400 334098512692870565784854832 :=
  Page.packT101_ok 3400 [
    [(2100,0x3b074e3f3986e84baa0eca3b9b),(3400,0x76095c6bf27fba94ec8fb9a)],
    [(2100,0x1d8377217d24cebb7b7c),(6800,0x381ef1c9e23ceb9bb7a)],
    [(2100,0x7065e47b9daea67b4e),(10200,0x1c81c4ea3fb4b)],
    [(2100,0x382b7487bb04),(13600,0x72a837aff)],
    [(2100,0x703be56fa85),(15293,0x12503a7c)],
    [(2100,0x7192),(11893,0x717f)]] (by decide +kernel)
private theorem pq396_1 : plan396.DiagAudit 20400 22622 0 :=
  Page.packT101_ok 2222 [
    [(8493,0x1)]] (by decide +kernel)
theorem audit396 : plan396.Audit 0 plan396.stop 334098512692870565784854832 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq396_0 pq396_1) (by decide +kernel)

def plan403 : Page := ⟨88021,28892,320000,21,22,36778441,1589,48284,3000,65,24,953,903,15239⟩
private theorem pq403_0 : plan403.DiagAudit 0 22250 261462146912250208756968528 :=
  Page.packT101_ok 4450 [
    [(2200,0x76c07472c9ca64eb97b5b),(4450,0xec0df8b8e1a54eb77b58)],
    [(2200,0x7611dc94fa9abb09),(8900,0x76440b9aee973b05)],
    [(2200,0x3b0c7e667a72),(13350,0xe060ba6a)],
    [(2200,0x3b13b),(15543,0x7128)],
    [(11093,0x1)]] (by decide +kernel)
private theorem pq403_1 : plan403.DiagAudit 22250 22622 0 :=
  Page.packT101_ok 372 [
    []] (by decide +kernel)
theorem audit403 : plan403.Audit 0 plan403.stop 261462146912250208756968528 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq403_0 pq403_1) (by decide +kernel)

def plan406 : Page := ⟨88021,28892,320000,29,32,36749441,1589,48284,3000,78,48,690,903,11035⟩
private theorem pq406_0 : plan406.DiagAudit 0 15000 307678007293715737579238400 :=
  Page.packT101_ok 2500 [
    [(2100,0xec32799de9ebb4f),(2500,0x1c263975e993b49)],
    [(2100,0x1c113932e8a7b22),(5000,0x3802f4837b1a)],
    [(2100,0x70a7e6ffae3),(7500,0x7063e66bad7)],
    [(2100,0x1c4c3a88),(10000,0x1c3f7a77)],
    [(2100,0x1c193a00),(12500,0x20539e7)],
    [(15000,0x70ff)]] (by decide +kernel)
private theorem pq406_1 : plan406.DiagAudit 15000 20000 0 :=
  Page.packT101_ok 5000 [
    [(13893,0x1)]] (by decide +kernel)
private theorem pq406_2 : plan406.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq406_3 : plan406.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit406 : plan406.Audit 0 plan406.stop 307678007293715737579238400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq406_0 pq406_1) (Page.DiagAudit.append pq406_2 pq406_3)) (by decide +kernel)

def plan407 : Page := ⟨88021,28892,322500,33,36,36737841,1589,48284,3000,84,48,815,1204,9773⟩
private theorem pq407_0 : plan407.DiagAudit 0 15000 320144908103707869258883200 :=
  Page.packT101_ok 2500 [
    [(2100,0x7019e37b9a8e9ebb46),(2500,0xec2b7980e993b40)],
    [(2100,0x1c16b93ce8a3b16),(5000,0x380df282fb0d)],
    [(2100,0x70b0e6efad3),(7500,0x706ce657ac7)],
    [(2100,0x1c4a7a72),(10000,0x1c3cfa60)],
    [(2328,0x1c1279d9),(12500,0x71c5)],
    [(15000,0x8c9)]] (by decide +kernel)
private theorem pq407_1 : plan407.DiagAudit 15000 20000 0 :=
  Page.packT101_ok 5000 [
    [(13893,0x1)]] (by decide +kernel)
private theorem pq407_2 : plan407.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq407_3 : plan407.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit407 : plan407.Audit 0 plan407.stop 320144908103707869258883200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq407_0 pq407_1) (Page.DiagAudit.append pq407_2 pq407_3)) (by decide +kernel)

def plan422 : Page := ⟨88021,28892,448077,75,75,36624741,1589,48284,3000,132,48,299,723,5975⟩
private theorem pq422_0 : plan422.DiagAudit 0 12500 531725647301761113166879200 :=
  Page.packT101_ok 2500 [
    [(2100,0x1d82bf1b9cb276a1fb19),(2500,0x380f7155c9c769c3b11)],
    [(2100,0x3b054e3b798ce8cbadd),(5000,0x7012e2d395ae853ad2)],
    [(2100,0x1c13f904e707a88),(7500,0x3b0c1e663a79)],
    [(10000,0xec3ab9f8)],
    [(12500,0x7131)]] (by decide +kernel)
private theorem pq422_1 : plan422.DiagAudit 12500 17500 0 :=
  Page.packT101_ok 5000 [
    [(16393,0x1)]] (by decide +kernel)
private theorem pq422_2 : plan422.DiagAudit 17500 22500 0 :=
  Page.packT101_ok 2500 [
    [],
    []] (by decide +kernel)
private theorem pq422_3 : plan422.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit422 : plan422.Audit 0 plan422.stop 531725647301761113166879200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq422_0 pq422_1) (Page.DiagAudit.append pq422_2 pq422_3)) (by decide +kernel)

def plan427 : Page := ⟨88021,28892,461538,80,80,36610241,1589,48284,3000,138,48,241,602,5770⟩
private theorem pq427_0 : plan427.DiagAudit 0 12600 481033225511790603085555200 :=
  Page.packT101_ok 1800 [
    [(1800,0x1d833f1cfcb674a17b13)],
    [(1800,0x3b08ae4679aee92bae9),(3600,0x3b057e3b3987e8bbadf)],
    [(1800,0x7019e2db958e80bab3),(5400,0xec1fb928e783aa6)],
    [(1800,0x1c0eb8ede6a3a6e),(7200,0x3b0b0e5f7a5d)],
    [(9000,0x7026e40b9fe)],
    [(10800,0x1c14397d)],
    [(12600,0x8c4)]] (by decide +kernel)
private theorem pq427_1 : plan427.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq427_2 : plan427.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq427_3 : plan427.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit427 : plan427.Audit 0 plan427.stop 481033225511790603085555200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq427_0 pq427_1) (Page.DiagAudit.append pq427_2 pq427_3)) (by decide +kernel)

def plan435 : Page := ⟨75000,24618,438816,6,6,38936816,1589,48284,3000,32,24,600,492,15001⟩
private theorem pq435_0 : plan435.DiagAudit 0 17000 180739760930769180530630400 :=
  Page.packT101_ok 3400 [
    [(2100,0x380e4e677a5aec4bbaa),(3400,0x20078c3e61fa4dec37ba8)],
    [(2100,0x7058e4ab9ffeb5bb90),(6800,0x251eeeb3bb8f)],
    [(2100,0x1c233982e9fbb69),(10200,0x3816be9cfb67)],
    [(2100,0xe47e7b27),(13600,0x8a5e79fb22)],
    [(2100,0x1c44baa4),(11019,0x23bfa9a)]] (by decide +kernel)
private theorem pq435_1 : plan435.DiagAudit 17000 19275 165961031665874362444800 :=
  Page.packT101_ok 2275 [
    [(2600,0x1),(7619,0x916)]] (by decide +kernel)
theorem audit435 : plan435.Audit 0 plan435.stop 180905721962435054893075200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq435_0 pq435_1) (by decide +kernel)

def plan437 : Page := ⟨75000,24618,432425,8,8,38931016,1589,48284,3000,34,24,682,560,15001⟩
private theorem pq437_0 : plan437.DiagAudit 0 17000 181856124940733061433209600 :=
  Page.packT101_ok 3400 [
    [(2100,0x380fbe6b3a62ec4fba6),(3400,0x380f7265ba54ec37ba4)],
    [(2100,0x7068e4cfa01eb4bb89),(6800,0x1c49efeb2bb87)],
    [(2100,0x1c22f97ce9cfb5d),(10200,0x38963e99fb5a)],
    [(2100,0x70b6e78bb10),(13600,0x1a73bb0b)],
    [(2100,0x1c393a7a),(11019,0x22f7a6e)]] (by decide +kernel)
private theorem pq437_1 : plan437.DiagAudit 17000 19275 67243900530896116372800 :=
  Page.packT101_ok 2275 [
    [(2600,0x1),(7619,0x8b7)]] (by decide +kernel)
theorem audit437 : plan437.Audit 0 plan437.stop 181923368841263957549582400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq437_0 pq437_1) (by decide +kernel)

def plan442 : Page := ⟨75000,24618,374911,13,13,38916516,1589,48284,3000,39,24,750,616,15001⟩
private theorem pq442_0 : plan442.DiagAudit 0 17000 160843908423209809882924800 :=
  Page.packT101_ok 3400 [
    [(2100,0x1d8347219e25eec1bb96),(3400,0x1c0d78e5e667a4febffb94)],
    [(2100,0x7064e49b9edeadfb6f),(6800,0x1c89d7eab3b6c)],
    [(2100,0x382efa8ffb2f),(10200,0x512be8bfb2b)],
    [(2100,0x704ee60babe),(13600,0x1259fab6)],
    [(2100,0x209f9de),(11019,0x71cd)]] (by decide +kernel)
private theorem pq442_1 : plan442.DiagAudit 17000 19275 0 :=
  Page.packT101_ok 2275 [
    [(7619,0x1)]] (by decide +kernel)
theorem audit442 : plan442.Audit 0 plan442.stop 160843908423209809882924800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq442_0 pq442_1) (by decide +kernel)

def plan444 : Page := ⟨75000,24618,323786,15,16,38907816,1589,48284,3000,45,24,682,560,15001⟩
private theorem pq444_0 : plan444.DiagAudit 0 17000 129385428525226384819862400 :=
  Page.packT101_ok 3400 [
    [(2100,0x1d82a71ebd23feb97b7a),(3400,0x380e7193e22deb77b78)],
    [(2100,0x7038e3e79bdea1bb45),(6800,0xec33f9a3e9e7b42)],
    [(2100,0x1c03b8ffe7d3aed),(10200,0xe4783ae7)],
    [(2100,0x1c41fa50),(13600,0x1c397a45)],
    [(2100,0x7119),(11019,0x900)]] (by decide +kernel)
private theorem pq444_1 : plan444.DiagAudit 17000 19275 0 :=
  Page.packT101_ok 2275 [
    [(7619,0x1)]] (by decide +kernel)
theorem audit444 : plan444.Audit 0 plan444.stop 129385428525226384819862400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq444_0 pq444_1) (by decide +kernel)

def plan449 : Page := ⟨75000,24618,272662,29,32,38861416,1589,48284,3000,66,48,784,1026,9403⟩
private theorem pq449_0 : plan449.DiagAudit 0 12600 134200685361010872061900800 :=
  Page.packT101_ok 1800 [
    [(1800,0x3820f8913b48)],
    [(1800,0x70dbe7f3b22),(3600,0x70a5e767b19)],
    [(1800,0x7062e68baf0),(5400,0x81ce5dbae3)],
    [(1800,0x1c4bfaac),(7200,0x1c3dfa9b)],
    [(1800,0x1c267a4f),(9000,0x2133a37)],
    [(1800,0x71cb),(10800,0x71a9)],
    [(12600,0x8d2)]] (by decide +kernel)
private theorem pq449_1 : plan449.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(12019,0x1)]] (by decide +kernel)
private theorem pq449_2 : plan449.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit449 : plan449.Audit 0 plan449.stop 134200685361010872061900800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq449_0 (Page.DiagAudit.append pq449_1 pq449_2)) (by decide +kernel)

def plan459 : Page := ⟨75000,24618,386381,77,78,38728016,1589,48284,3000,114,48,251,616,5018⟩
private theorem pq459_0 : plan459.DiagAudit 0 10800 229691621145100610610374400 :=
  Page.packT101_ok 1800 [
    [(1800,0x760e1c87f298bb10)],
    [(1800,0xec293959e85fadd),(3600,0x1c1a3926e7d3ad0)],
    [(1800,0x1c0738e6e6e7a99),(5400,0x70a5e633a89)],
    [(2183,0x703fe4c7a33),(7200,0xec40fa28)],
    [(9000,0x1c10f9a0)],
    [(10800,0x8d7)]] (by decide +kernel)
private theorem pq459_1 : plan459.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq459_2 : plan459.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq459_3 : plan459.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit459 : plan459.Audit 0 plan459.stop 229691621145100610610374400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq459_0 pq459_1) (Page.DiagAudit.append pq459_2 pq459_3)) (by decide +kernel)

def plan462 : Page := ⟨75000,24618,395557,81,90,49018430,1589,48284,3000,118,48,407,1026,4884⟩
private theorem pq462_0 : plan462.DiagAudit 0 10000 235903206923722930141488000 :=
  Page.packT101_ok 2500 [
    [(2100,0x701fe323976e8b3ae7),(2500,0xec22b941e837add)],
    [(2100,0x1c0778e5e6dba92),(5000,0x709de62fa82)],
    [(2217,0x7013e42fa10),(7500,0x1c3439fc)],
    [(10000,0x712a)]] (by decide +kernel)
private theorem pq462_1 : plan462.DiagAudit 10000 15000 0 :=
  Page.packT101_ok 5000 [
    [(14619,0x1)]] (by decide +kernel)
private theorem pq462_2 : plan462.DiagAudit 15000 17500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq462_3 : plan462.DiagAudit 17500 19275 0 :=
  Page.packT101_ok 1775 [
    []] (by decide +kernel)
theorem audit462 : plan462.Audit 0 plan462.stop 235903206923722930141488000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq462_0 pq462_1) (Page.DiagAudit.append pq462_2 pq462_3)) (by decide +kernel)

def plan470 : Page := ⟨52000,17068,301292,7,7,40811228,1589,48284,3000,24,24,347,284,10401⟩
private theorem pq470_0 : plan470.DiagAudit 0 12960 26249382029798026878896640 :=
  Page.packT101_ok 1440 [
    [(1440,0x1c237998eaa7b99)],
    [(1600,0x20cb953e9ebb87),(2880,0x7136e9b7b85)],
    [(1600,0x7100e907b71),(4320,0x70dde8c7b6e)],
    [(1600,0x709be7ebb54),(5760,0x870e79fb50)],
    [(1600,0x81ae68bb2c),(7200,0x1c623b26)],
    [(1600,0x1c4bbaf4),(8640,0x2433aec)],
    [(1600,0x2237aa1),(8429,0x216fa94)],
    [(1600,0x721b),(6989,0xa05)],
    [(5549,0x8e9)]] (by decide +kernel)
private theorem pq470_1 : plan470.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit470 : plan470.Audit 0 plan470.stop 26249382029798026878896640 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq470_0 pq470_1) (by decide +kernel)

def plan494 : Page := ⟨37000,12145,243805,1,2,45049679,1589,48284,3000,11,12,370,304,7401⟩
private theorem pq494_0 : plan494.DiagAudit 0 8640 6110102217269870416720080 :=
  Page.packT101_ok 1440 [
    [(1440,0x70a7e5efa53ec93bc5)],
    [(1600,0x1083d214ebfbbb9),(2880,0x26a07ebe3bb8)],
    [(1600,0x1c3039c3eb2bba8),(4320,0x49b2eb0bba7)],
    [(1600,0x20c3955ea03b8f),(5760,0x493de9dbb8d)],
    [(1600,0x70b2e843b63),(6386,0x88be7fbb60)],
    [(1600,0x1c53bb0c),(4946,0x24b3b04)]] (by decide +kernel)
private theorem pq494_1 : plan494.DiagAudit 8640 9509 8486327182224608944128 :=
  Page.packT101_ok 869 [
    [(3506,0x9d8)]] (by decide +kernel)
theorem audit494 : plan494.Audit 0 plan494.stop 6118588544452095025664208 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq494_0 pq494_1) (by decide +kernel)

def plan501 : Page := ⟨37000,12145,151328,17,20,44997479,1589,48284,3000,24,12,420,345,7401⟩
private theorem pq501_0 : plan501.DiagAudit 0 7200 3034435837559538403435200 :=
  Page.packT101_ok 1440 [
    [(1440,0x380bae587a0ceae7b59)],
    [(1600,0x1c065f896bb21),(2880,0x1c273973e933b1d)],
    [(1600,0x3b0e2e74faca),(4320,0xe26fbac3)],
    [(1600,0x1c41fa3e),(5760,0x1c39ba32)],
    [(1600,0x7149),(6386,0x933)]] (by decide +kernel)
private theorem pq501_1 : plan501.DiagAudit 7200 9509 0 :=
  Page.packT101_ok 2309 [
    [(4946,0x800)]] (by decide +kernel)
theorem audit501 : plan501.Audit 0 plan501.stop 3034435837559538403435200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq501_0 pq501_1) (by decide +kernel)

def plan511 : Page := ⟨37000,12145,207235,91,100,48989430,1589,48284,3000,62,12,143,380,2278⟩
private theorem pq511_0 : plan511.DiagAudit 0 5760 6374204897309679112312320 :=
  Page.packT101_ok 1440 [
    [(1440,0x1db0032791ce5c7829f7ad8)],
    [(1600,0x76c1738c0e49b98ee7efa6a),(2880,0xed90279ba61)],
    [(4320,0x3b604479ae)],
    [(5760,0x706c)]] (by decide +kernel)
private theorem pq511_1 : plan511.DiagAudit 5760 8640 0 :=
  Page.packT101_ok 2880 [
    [(6386,0x1)]] (by decide +kernel)
private theorem pq511_2 : plan511.DiagAudit 8640 9509 0 :=
  Page.packT101_ok 869 [
    []] (by decide +kernel)
theorem audit511 : plan511.Audit 0 plan511.stop 6374204897309679112312320 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq511_0 (Page.DiagAudit.append pq511_1 pq511_2)) (by decide +kernel)

def plan512 : Page := ⟨88021,28892,580000,1,1,36839341,5516,48752,4404,25,48,3521,2890,17605⟩
private theorem pq512_0 : plan512.DiagAudit 0 16000 1459354875997664298333696000 :=
  Page.packT101_ok 16000 [
    [(16000,0x2173a2dec17bd6)]] (by decide +kernel)
private theorem pq512_1 : plan512.DiagAudit 16000 22622 124362736676527640343759168 :=
  Page.packT101_ok 6622 [
    [(12893,0x2447b70)]] (by decide +kernel)
theorem audit512 : plan512.Audit 0 plan512.stop 1583717612674191938677455168 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq512_0 pq512_1) (by decide +kernel)

def plan520 : Page := ⟨88021,28892,505000,9,9,36816141,5516,48752,4404,40,48,3521,2890,17605⟩
private theorem pq520_0 : plan520.DiagAudit 0 16000 1594670028152593046168448000 :=
  Page.packT101_ok 16000 [
    [(16000,0x1c18f9d5eb1fbae)]] (by decide +kernel)
private theorem pq520_1 : plan520.DiagAudit 16000 22622 51326431817141584085882592 :=
  Page.packT101_ok 6622 [
    [(12893,0x7289)]] (by decide +kernel)
theorem audit520 : plan520.Audit 0 plan520.stop 1645996459969734630254330592 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq520_0 pq520_1) (by decide +kernel)

def plan533 : Page := ⟨88021,28892,320000,25,28,36761041,5516,48752,4404,72,48,2560,2890,12800⟩
private theorem pq533_0 : plan533.DiagAudit 0 12000 1070252228253829182566400000 :=
  Page.packT101_ok 12000 [
    [(12000,0x1c26f983e9cfb57)]] (by decide +kernel)
private theorem pq533_1 : plan533.DiagAudit 12000 22622 55798341698408201168044032 :=
  Page.packT101_ok 10622 [
    [(16893,0x7184)]] (by decide +kernel)
theorem audit533 : plan533.Audit 0 plan533.stop 1126050569952237383734444032 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq533_0 pq533_1) (by decide +kernel)

def plan545 : Page := ⟨88021,28892,428750,69,70,36639241,5516,48752,4404,125,48,1243,2890,6214⟩
private theorem pq545_0 : plan545.DiagAudit 0 16800 1433609309398038770200896000 :=
  Page.packT101_ok 8400 [
    [(8400,0x3b0169ca57aa13b1f)],
    [(16800,0x1c2879cd)]] (by decide +kernel)
private theorem pq545_1 : plan545.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit545 : plan545.Audit 0 plan545.stop 1433609309398038770200896000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq545_0 pq545_1) (by decide +kernel)

def plan552 : Page := ⟨88021,28892,453462,77,77,36618941,5516,48752,4404,134,48,1178,2890,5890⟩
private theorem pq552_0 : plan552.DiagAudit 0 16800 1547147159155835896588272000 :=
  Page.packT101_ok 8400 [
    [(8400,0x1d81cf18dcaaf8a07b16)],
    [(16800,0x1c25f9b7)]] (by decide +kernel)
private theorem pq552_1 : plan552.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit552 : plan552.Audit 0 plan552.stop 1547147159155835896588272000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq552_0 pq552_1) (by decide +kernel)

def plan562 : Page := ⟨75000,24618,443076,5,5,38939716,5516,48752,4404,30,48,3001,2462,15001⟩
private theorem pq562_0 : plan562.DiagAudit 0 12000 523574228792524658677632000 :=
  Page.packT101_ok 12000 [
    [(12000,0x7164eae3bb1)]] (by decide +kernel)
private theorem pq562_1 : plan562.DiagAudit 12000 19275 82659302780811380025002496 :=
  Page.packT101_ok 7275 [
    [(12619,0x2163b0e)]] (by decide +kernel)
theorem audit562 : plan562.Audit 0 plan562.stop 606233531573336038702634496 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq562_0 pq562_1) (by decide +kernel)

def plan569 : Page := ⟨75000,24618,400473,12,12,38919416,5516,48752,4404,37,48,3001,2462,15001⟩
private theorem pq569_0 : plan569.DiagAudit 0 12000 601598451035054646353664000 :=
  Page.packT101_ok 12000 [
    [(12000,0x7140ea4fba0)]] (by decide +kernel)
private theorem pq569_1 : plan569.DiagAudit 12000 19275 53477952607612722776985216 :=
  Page.packT101_ok 7275 [
    [(12619,0x7293)]] (by decide +kernel)
theorem audit569 : plan569.Audit 0 plan569.stop 655076403642667369130649216 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq569_0 pq569_1) (by decide +kernel)

def plan570 : Page := ⟨75000,24618,374911,13,13,38916516,5516,48752,4404,39,48,3001,2462,15001⟩
private theorem pq570_0 : plan570.DiagAudit 0 12000 581020144016709742836480000 :=
  Page.packT101_ok 12000 [
    [(12000,0x7129ea23b96)]] (by decide +kernel)
private theorem pq570_1 : plan570.DiagAudit 12000 19275 42979607114657675488717824 :=
  Page.packT101_ok 7275 [
    [(12619,0x7261)]] (by decide +kernel)
theorem audit570 : plan570.Audit 0 plan570.stop 623999751131367418325197824 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq570_0 pq570_1) (by decide +kernel)

def plan574 : Page := ⟨75000,24618,289704,19,20,38896216,5516,48752,4404,52,48,3001,2462,15001⟩
private theorem pq574_0 : plan574.DiagAudit 0 16800 356302305187098152677869312 :=
  Page.packT101_ok 8400 [
    [(8400,0x70ebe8f3b60)],
    [(16219,0x20b3a65)]] (by decide +kernel)
private theorem pq574_1 : plan574.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    [(7819,0x1)]] (by decide +kernel)
theorem audit574 : plan574.Audit 0 plan574.stop 356302305187098152677869312 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq574_0 pq574_1) (by decide +kernel)

def plan583 : Page := ⟨75000,24618,352544,65,68,38757016,5516,48752,4404,102,48,1085,2462,5424⟩
private theorem pq583_0 : plan583.DiagAudit 0 16800 812826540485571093105899520 :=
  Page.packT101_ok 8400 [
    [(8400,0xe05bc7274983b20)],
    [(16219,0x7153)]] (by decide +kernel)
private theorem pq583_1 : plan583.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit583 : plan583.Audit 0 plan583.stop 812826540485571093105899520 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq583_0 pq583_1) (by decide +kernel)

def plan587 : Page := ⟨75000,24618,386381,77,78,38728016,5516,48752,4404,114,48,1004,2462,5018⟩
private theorem pq587_0 : plan587.DiagAudit 0 16800 897812360867849484104796672 :=
  Page.packT101_ok 8400 [
    [(8400,0x76099c7b74967b0d)],
    [(16219,0x7124)]] (by decide +kernel)
private theorem pq587_1 : plan587.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit587 : plan587.Audit 0 plan587.stop 897812360867849484104796672 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq587_0 pq587_1) (by decide +kernel)

def plan596 : Page := ⟨52000,17068,307199,5,5,40817028,5516,48752,4404,21,48,2081,1707,10401⟩
private theorem pq596_0 : plan596.DiagAudit 0 8400 100207561799955291586329600 :=
  Page.packT101_ok 8400 [
    [(8400,0x1c90fbaa)]] (by decide +kernel)
private theorem pq596_1 : plan596.DiagAudit 8400 13364 17406206979755730243690240 :=
  Page.packT101_ok 4964 [
    [(8669,0xaf9)]] (by decide +kernel)
theorem audit596 : plan596.Audit 0 plan596.stop 117613768779711021830019840 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq596_0 pq596_1) (by decide +kernel)

def plan598 : Page := ⟨52000,17068,301292,7,7,40811228,5516,48752,4404,24,48,2081,1707,10401⟩
private theorem pq598_0 : plan598.DiagAudit 0 8400 102157431030431446740134400 :=
  Page.packT101_ok 8400 [
    [(8400,0x1c8a3b99)]] (by decide +kernel)
private theorem pq598_1 : plan598.DiagAudit 8400 13364 14275838239949749632744960 :=
  Page.packT101_ok 4964 [
    [(8669,0xab6)]] (by decide +kernel)
theorem audit598 : plan598.Audit 0 plan598.stop 116433269270381196372879360 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq598_0 pq598_1) (by decide +kernel)

def plan621 : Page := ⟨52000,17068,291249,91,100,48989430,5516,48752,4404,87,24,641,1707,3201⟩
private theorem pq621_0 : plan621.DiagAudit 0 12400 147918924519310799640432000 :=
  Page.packT101_ok 6200 [
    [(6200,0xed82b71a5ca87295badb)],
    [(10869,0x855)]] (by decide +kernel)
private theorem pq621_1 : plan621.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    []] (by decide +kernel)
theorem audit621 : plan621.Audit 0 plan621.stop 147918924519310799640432000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq621_0 pq621_1) (by decide +kernel)

def plan631 : Page := ⟨37000,12145,134513,25,32,44962679,5516,48752,4404,30,24,1077,1215,5381⟩
private theorem pq631_0 : plan631.DiagAudit 0 8900 12877227710107329776107440 :=
  Page.packT101_ok 4450 [
    [(2200,0xea87fb43),(4450,0x70cce82bb3e)],
    [(2200,0x71c3),(7696,0x9ad)]] (by decide +kernel)
private theorem pq631_1 : plan631.DiagAudit 8900 9509 0 :=
  Page.packT101_ok 609 [
    []] (by decide +kernel)
theorem audit631 : plan631.Audit 0 plan631.stop 12877227710107329776107440 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq631_0 pq631_1) (by decide +kernel)

def plan632 : Page := ⟨37000,12145,135564,33,40,44939479,5516,48752,4404,35,24,822,1215,4108⟩
private theorem pq632_0 : plan632.DiagAudit 0 8900 14126305525227618563452800 :=
  Page.packT101_ok 4450 [
    [(2200,0x3804f487fb2c),(4450,0x70e6e82bb27)],
    [(7696,0x714c)]] (by decide +kernel)
private theorem pq632_1 : plan632.DiagAudit 8900 9509 0 :=
  Page.packT101_ok 609 [
    []] (by decide +kernel)
theorem audit632 : plan632.Audit 0 plan632.stop 14126305525227618563452800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq632_0 pq632_1) (by decide +kernel)

end Iris71.Geo.Radial.Quintic.Grid
end UnitQuinticGrid5
