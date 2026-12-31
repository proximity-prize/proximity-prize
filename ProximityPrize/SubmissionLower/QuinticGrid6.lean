import ProximityPrize.SubmissionLower.Iris7112
import ProximityPrize.SubmissionLower.QuinticCurve
import ProximityPrize.SubmissionLower.QuinticGrid0
import ProximityPrize.SubmissionLower.QuinticGrid2
import ProximityPrize.SubmissionLower.QuinticGrid4

set_option linter.all false
set_option Elab.async false

section UnitQuinticGrid6
set_option maxHeartbeats 39000000
set_option maxRecDepth 54000
namespace Iris71.Geo.Radial.Quintic.Grid
def plan134 : Page := ⟨88021,28892,510000,7,7,36821941,1165,46780,2703,40,12,1004,824,17605⟩
private theorem pq134_0 : plan134.DiagAudit 0 22622 262168007540385583265659872 :=
  Page.packT101_ok 1256 [
[(1256,0x3b644020bab9fb2eedbfba7)],
[(2512,0x3b220946e4aab4fb1eed93ba0)],
[(3768,0x762482e1d18af3b0ced5fb97)],
[(5024,0xed880088a93af9ed23b8e)],
[(6280,0xec4923bc86a23ae2ecdfb83)],
[(3768,0x3b100129a7ac9ec93b76),(7536,0x76409497fac3ec87b75)],
[(8792,0x3b216dc97ce6aacec3bb67)],
[(10048,0x7640149e5a8bebd7b56)],
[(11304,0xec4110e1265eb5fb41)],
[(12560,0xec15f928bca38eacfb28)],
[(13816,0x3b080e3ff8aa27b0a)],
[(15072,0x7215bc9c74957ae4)],
[(13821,0xe037f978e857ab4)],
[(12565,0xec1bb918e713a75)],
[(11309,0x3b097e567a1f)],
[(10053,0x1c28b999)],
[(8797,0x8c8)],
[(7541,0x1)],
[(6285,0x1)]] (by decide +kernel)
theorem audit134 : plan134.Audit 0 plan134.stop 262168007540385583265659872 :=
  Page.DiagAudit.done pq134_0 (by decide +kernel)

def plan140 : Page := ⟨88021,28892,440000,13,13,36804541,1165,46780,2703,46,12,1318,1081,17605⟩
private theorem pq140_0 : plan140.DiagAudit 0 22622 247784516217465659391414168 :=
  Page.packT101_ok 1800 [
[(1800,0x76d8a171c820b6b93b27ed93b9a)],
[(3600,0x76c4820132b0aed3fb8c)],
[(5400,0x1db30480f2687a4a5fae8ecd3b79)],
[(7200,0xec50afe4adf0a2beec53b63)],
[(9000,0x3b620167e528bebb3b46)],
[(10800,0x76c090ce5d7aaae7b21)],
[(12600,0x1d88221cc3769e3af0)],
[(14400,0x1d908fe45399be893aaf)],
[(14493,0xec1f3917e6d3a56)],
[(12693,0x3b05ee4639d5)],
[(10893,0x1c013903)],
[(9093,0x1)],
[(7293,0x1)]] (by decide +kernel)
theorem audit140 : plan140.Audit 0 plan140.stop 247784516217465659391414168 :=
  Page.DiagAudit.done pq140_0 (by decide +kernel)

def plan144 : Page := ⟨88021,28892,360000,17,17,36792941,1165,46780,2703,57,12,1417,1163,17605⟩
private theorem pq144_0 : plan144.DiagAudit 0 22622 184232444710626247293430056 :=
  Page.packT101_ok 2400 [
[(2400,0x1db64082012e2f3eccfb6e)],
[(4800,0xed910098de4cac27b4f)],
[(7200,0x3b640124e428b47b24)],
[(9600,0xed881fdc06a1fae9)],
[(12000,0xed88cbe4ef9ade887a97)],
[(14400,0xed8109e64ba1f)],
[(14493,0x3b010e2ef968)],
[(12093,0x3b034)],
[(9693,0x1)],
[(7293,0x1)]] (by decide +kernel)
theorem audit144 : plan144.Audit 0 plan144.stop 184232444710626247293430056 :=
  Page.DiagAudit.done pq144_0 (by decide +kernel)

def plan158 : Page := ⟨88021,28892,398750,61,64,36656641,1165,46780,2703,116,24,664,1468,6537⟩
private theorem pq158_0 : plan158.DiagAudit 0 22622 409195953881272528880428800 :=
  Page.packT101_ok 2400 [
[(2400,0x3b605dc8bee0a9733dc8ab77b2a)],
[(2400,0xed808ae0997311cf0f6a67af4),(4800,0x3b6085c4d71e9ca6a2faef)],
[(7200,0x1db045e297907e5af9d2e8f3aa9)],
[(9600,0x1db03ae2c792ae6a3a31)],
[(12000,0xe636b989)],
[(14400,0x873)],
[(14493,0x1)],
[(12093,0x1)],
[],
[]] (by decide +kernel)
theorem audit158 : plan158.Audit 0 plan158.stop 409195953881272528880428800 :=
  Page.DiagAudit.done pq158_0 (by decide +kernel)

def plan165 : Page := ⟨88021,28892,445385,74,74,36627641,1165,46780,2703,130,24,611,1468,6019⟩
private theorem pq165_0 : plan165.DiagAudit 0 22622 445843414619774788558982400 :=
  Page.packT101_ok 2400 [
[(2400,0x76c4004778353c24b43b19)],
[(2400,0xed8003bf93de0f074a2badf),(4800,0x1db10b9c56f201c969f3ada)],
[(7200,0x3b600597219cb4f08afa8f)],
[(9600,0x1db028e26390ae633a11)],
[(12000,0xe62f3960)],
[(14400,0x838)],
[(14493,0x1)],
[(12093,0x1)],
[],
[]] (by decide +kernel)
theorem audit165 : plan165.Audit 0 plan165.stop 445843414619774788558982400 :=
  Page.DiagAudit.done pq165_0 (by decide +kernel)

def plan190 : Page := ⟨75000,24618,289704,19,20,38896216,1165,46780,2703,52,12,1349,1106,15001⟩
private theorem pq190_0 : plan190.DiagAudit 0 19275 74987368711563497673916800 :=
  Page.packT101_ok 1800 [
[(1800,0x76c8004c6726acaec5bb5d)],
[(3600,0x1db0238f801a95ebb3b3e)],
[(5400,0x3b64068f063fa8ad7b14)],
[(7200,0x76c45df24bcc8f49bfade)],
[(9000,0x1d889ee463994e84fa94)],
[(10800,0x76c1db906e663a2e)],
[(12600,0x3b03de3b399e)],
[(12019,0x3b0c5)],
[(10219,0x7000)],
[(8419,0x1)],
[(6619,0x1)]] (by decide +kernel)
theorem audit190 : plan190.Audit 0 plan190.stop 74987368711563497673916800 :=
  Page.DiagAudit.done pq190_0 (by decide +kernel)

def plan202 : Page := ⟨75000,24618,381793,75,76,38733816,1165,46780,2703,112,24,613,1482,5091⟩
private theorem pq202_0 : plan202.DiagAudit 0 19275 189653469104595553715923200 :=
  Page.packT101_ok 1800 [
[(1800,0x76c063916dc159e6b794adbb0e)],
[(3600,0x1db0135c7a72a1cd7f09d7ada)],
[(5400,0x3b010e1d78dce5179b2e88ba95)],
[(7200,0x3b035e2bb92ae6aba2f)],
[(9000,0x7643db9a6)],
[(10800,0x200b8df)],
[(12600,0x1)],
[(12019,0x1)],
[(10219,0x1)],
[],
[]] (by decide +kernel)
theorem audit202 : plan202.Audit 0 plan202.stop 189653469104595553715923200 :=
  Page.DiagAudit.done pq202_0 (by decide +kernel)

def plan213 : Page := ⟨52000,17068,304246,6,6,40814128,1165,46780,2703,22,6,838,687,10401⟩
private theorem pq213_0 : plan213.DiagAudit 0 13364 18148255448933101223846400 :=
  Page.packT101_ok 1100 [
[(1100,0x1d9124104c8bdbb36edc7ba4)],
[(2200,0x3b624104a8b6bb20ed83b99)],
[(3300,0x76c490036ae7b05ed33b8b)],
[(4400,0x76c88efe422a4bae6ecd3b7b)],
[(5500,0x1db203eb9262bfec5fb66)],
[(6600,0x7640167e9290ebcbb4c)],
[(7700,0xec402f9d256eb0fb2a)],
[(8800,0x3b2046f98a1bafd)],
[(8269,0x72137c90f08cfabe)],
[(7169,0xec20791ee6f7a60)],
[(6069,0xe43b79bf)],
[(4969,0x87c)],
[(3869,0x1)]] (by decide +kernel)
theorem audit213 : plan213.Audit 0 plan213.stop 18148255448933101223846400 :=
  Page.DiagAudit.done pq213_0 (by decide +kernel)

def plan217 : Page := ⟨52000,17068,296861,10,10,40802528,1165,46780,2703,24,6,862,707,10401⟩
private theorem pq217_0 : plan217.DiagAudit 0 13364 20070556909998308075424048 :=
  Page.packT101_ok 1400 [
[(1400,0x76c510410538c07b3cedcbba1)],
[(2800,0x1db301136e4236b1bed67b90)],
[(4200,0x76c8025cba122f2ecebb7a)],
[(5600,0x3b22000a2beec47b5d)],
[(7000,0x76c48f8e03ab67b35)],
[(8400,0x1db004ff96a37afb)],
[(8669,0x3b1135c8d72887aa6)],
[(7269,0x1d80dae5eba1e)],
[(5869,0x1c0bf919)],
[(4469,0x1)]] (by decide +kernel)
theorem audit217 : plan217.Audit 0 plan217.stop 20070556909998308075424048 :=
  Page.DiagAudit.done pq217_0 (by decide +kernel)

def plan226 : Page := ⟨52000,17068,189046,29,32,40738728,1165,46780,2703,46,10,828,1084,6519⟩
private theorem pq226_0 : plan226.DiagAudit 0 13364 15355439336148844836816000 :=
  Page.packT101_ok 1800 [
[(1800,0x3b62457f253799de8a96eba7b37)],
[(3600,0x3b6245cf05cf94a5baf7)],
[(5400,0x1db018dc9b7087fa96)],
[(7200,0x76c1338d9e5a79fd)],
[(9000,0xec0438ea)],
[(8069,0x1)],
[(6269,0x1)],
[]] (by decide +kernel)
theorem audit226 : plan226.Audit 0 plan226.stop 15355439336148844836816000 :=
  Page.DiagAudit.done pq226_0 (by decide +kernel)

def plan241 : Page := ⟨37000,12145,214381,7,8,45032279,1165,46780,2703,17,6,597,489,7401⟩
private theorem pq241_0 : plan241.DiagAudit 0 9509 2942907094034840193748020 :=
  Page.packT101_ok 650 [
[(650,0x3b10014a0bae4ecffb8f)],
[(1300,0x3b204af8498bacaecb3b83)],
[(1950,0x7620162eaaacec5bb75)],
[(2600,0xec412de5a8aebf7b65)],
[(3250,0x1d80f0e1263eb7fb51)],
[(3900,0x38825bca36eaf3b3a)],
[(4550,0x1d80e5e5cba01ea4bb1d)],
[(5200,0x76121c947a983afa)],
[(5850,0x1c067f088bace)],
[(6296,0x1c183919e757a94)],
[(5646,0x70a1e5cba4a)],
[(4996,0xec3bf9e3)],
[(4346,0x200f93d)],
[(3696,0x822)],
[(3046,0x1)]] (by decide +kernel)
theorem audit241 : plan241.Audit 0 plan241.stop 2942907094034840193748020 :=
  Page.DiagAudit.done pq241_0 (by decide +kernel)

def plan244 : Page := ⟨37000,12145,184956,13,16,45009079,1165,46780,2703,19,6,526,432,7401⟩
private theorem pq244_0 : plan244.DiagAudit 0 9509 2958906950154285591796080 :=
  Page.packT101_ok 650 [
[(650,0x3b624757265b98a7faf5ed1bb8e)],
[(1300,0xed8120bc129e7ad7ecc3b7f)],
[(1950,0x3b6230b806ab4ec57b6d)],
[(2600,0x3b203778363ea8bebd7b58)],
[(3250,0x76223382e1d25aeb3fb3e)],
[(3900,0xec8547247c221ea8bb1e)],
[(4550,0x1d820f191ca8f89abaf5)],
[(5200,0xec07872897ac2)],
[(5850,0xec1df921e73fa80)],
[(6296,0x3b09de583a29)],
[(5646,0xec34f9ba)],
[(4996,0x1c053924)],
[(4346,0x828)],
[(3696,0x1)],
[(3046,0x1)]] (by decide +kernel)
theorem audit244 : plan244.Audit 0 plan244.stop 2958906950154285591796080 :=
  Page.DiagAudit.done pq244_0 (by decide +kernel)

def plan259 : Page := ⟨88021,28892,525000,4,4,36830641,1165,48254,2613,32,12,1771,1453,17605⟩
private theorem pq259_0 : plan259.DiagAudit 0 22622 339318071605564081601772960 :=
  Page.packT101_ok 2400 [
[(2400,0x7624104cac03b4aee2bbbf)],
[(4800,0x3b124185e928aeb83b31ede7bb6)],
[(7200,0xec80267baaae3b12ed93ba9)],
[(9600,0x1d89054f96a1baebed27b99)],
[(12000,0x7200b2f491fab8ec93b83)],
[(14400,0x1c48f9e1a74ebcbb64)],
[(14493,0xec1938f2e60ba14eaa3b35)],
[(12093,0x1c06b728cfae4)],
[(9693,0x104fba38)],
[(7293,0x1)]] (by decide +kernel)
theorem audit259 : plan259.Audit 0 plan259.stop 339318071605564081601772960 :=
  Page.DiagAudit.done pq259_0 (by decide +kernel)

def plan271 : Page := ⟨88021,28892,370000,16,16,36795841,1165,48254,2613,55,24,1674,1373,17605⟩
private theorem pq271_0 : plan271.DiagAudit 0 22622 223549966143820507086206208 :=
  Page.packT101_ok 2400 [
[(2400,0x760b1c6df2c1da73ebf3b76)],
[(2400,0x1d8387205c230eb2bb58),(4800,0x7034e121ceb03b55)],
[(3600,0x3b08ee4cf9dcea2bb31),(7200,0x1c41c3e9f7b2d)],
[(4800,0x1d85a708dbafb),(9600,0x718897af5)],
[(12000,0x1c02f8e7e71faaf)],
[(14400,0x7025e4bfa41)],
[(14493,0x1c13799c)],
[(12093,0x708c)],
[(9693,0x1)],
[(7293,0x1)]] (by decide +kernel)
theorem audit271 : plan271.Audit 0 plan271.stop 223549966143820507086206208 :=
  Page.DiagAudit.done pq271_0 (by decide +kernel)

def plan281 : Page := ⟨88021,28892,329167,41,44,36714641,1165,48254,2613,94,48,1078,1937,8029⟩
private theorem pq281_0 : plan281.DiagAudit 0 22622 331907615820263331726321600 :=
  Page.packT101_ok 1800 [
[(1800,0x7061e43f9c5ea0fb3c)],
[(1800,0xec2e397ce927b19),(3600,0x1c223954e8afb10)],
[(2700,0x1c13b924e813aed),(5400,0x76677bae0)],
[(3600,0x70b8e6bbab3),(7200,0xe25ffaa3)],
[(9000,0x702fe50ba68)],
[(10800,0x1c22b9e6)],
[(12600,0x714f)],
[(14400,0x86b)],
[(14493,0x1)],
[(12693,0x1)],
[(10893,0x1)],
[],
[]] (by decide +kernel)
theorem audit281 : plan281.Audit 0 plan281.stop 331907615820263331726321600 :=
  Page.DiagAudit.done pq281_0 (by decide +kernel)

def plan288 : Page := ⟨88021,28892,421250,67,68,36645041,1165,48254,2613,123,24,761,1749,6288⟩
private theorem pq288_0 : plan288.DiagAudit 0 22622 428722642243045209597696000 :=
  Page.packT101_ok 2400 [
[(2400,0x1db6221f8cbe0acf07b7a4b53b20)],
[(4800,0xed8247239b936e62784a3fae7)],
[(7200,0x1db050e2af908e5a39cbe8c7a99)],
[(9600,0x1db032e293919e64fa1d)],
[(12000,0xe831b970)],
[(14400,0x851)],
[(14493,0x1)],
[(12093,0x1)],
[],
[]] (by decide +kernel)
theorem audit288 : plan288.Audit 0 plan288.stop 428722642243045209597696000 :=
  Page.DiagAudit.done pq288_0 (by decide +kernel)

def plan295 : Page := ⟨88021,28892,450769,76,76,36621841,1165,48254,2613,133,24,742,1807,5932⟩
private theorem pq295_0 : plan295.DiagAudit 0 22622 464428616431709483286220800 :=
  Page.packT101_ok 2400 [
[(2400,0x76c400493967e008b3bb15)],
[(4800,0x76c08abe3d7941e0f072a1bada)],
[(7200,0x1db00c3c5bf21fcb4f089fa89)],
[(9600,0x1db028e257905e617a09)],
[(12000,0xe82cf955)],
[(14400,0x828)],
[(14493,0x1)],
[(12093,0x1)],
[],
[]] (by decide +kernel)
theorem audit295 : plan295.Audit 0 plan295.stop 464428616431709483286220800 :=
  Page.DiagAudit.done pq295_0 (by decide +kernel)

def plan298 : Page := ⟨88021,28892,458846,79,79,36613141,1165,48254,2613,137,24,584,1448,5809⟩
private theorem pq298_0 : plan298.DiagAudit 0 22622 452259930318750704025014400 :=
  Page.packT101_ok 2400 [
[(2400,0x3b60454704a3835dc16b2bb10)],
[(2400,0x76c00afe3e3943e0eff4a0bad4),(4800,0xed886ae2df906e573a69cface)],
[(3600,0xed8865e2e790fe59f9c3e887a82),(7200,0x76c804837a79)],
[(9600,0x3b6043c46f25fb9ff)],
[(12000,0xe82a7949)],
[(14400,0x815)],
[(14493,0x1)],
[(12093,0x1)],
[],
[]] (by decide +kernel)
theorem audit298 : plan298.Audit 0 plan298.stop 452259930318750704025014400 :=
  Page.DiagAudit.done pq298_0 (by decide +kernel)

def plan309 : Page := ⟨75000,24618,432425,8,8,38931016,1165,48254,2613,34,12,1685,1383,15001⟩
private theorem pq309_0 : plan309.DiagAudit 0 19275 140837592002736992936409072 :=
  Page.packT101_ok 2400 [
[(2400,0x76c092a9c28aefb12ed8bba5)],
[(4800,0x1d881f3c86a13ae6ed0bb92)],
[(7200,0x3b203d7961eaaaeec67b79)],
[(9600,0xec076f2d1da64eb87b55)],
[(12000,0xec1478dee5b79feea4bb1f)],
[(12619,0xe030796ce86facc)],
[(10219,0x7080e56ba3a)],
[(7819,0x8e8)],
[(5419,0x1)]] (by decide +kernel)
theorem audit309 : plan309.Audit 0 plan309.stop 140837592002736992936409072 :=
  Page.DiagAudit.done pq309_0 (by decide +kernel)

def plan314 : Page := ⟨75000,24618,374911,13,13,38916516,1165,48254,2613,39,24,1685,1383,15001⟩
private theorem pq314_0 : plan314.DiagAudit 0 19275 128922526398870592873900800 :=
  Page.packT101_ok 1400 [
[(1400,0x1d8387225ea61ec1fb96)],
[(2800,0x3813f1a9d237ebabb88)],
[(4200,0x708de523a07eb23b78)],
[(2800,0x703be40f9cfea87b63),(5600,0x1c35b9b4ea53b60)],
[(3500,0x1c2d398fe9c7b4a),(7000,0x38170e98bb46)],
[(8400,0x382b788e7b2b)],
[(9800,0x70eae7d7b04)],
[(11200,0x707be687ad1)],
[(12600,0x1c4e3a8e)],
[(12019,0x1c2bfa35)],
[(10619,0x71b8)],
[(9219,0x8dd)],
[(7819,0x1)],
[(6419,0x1)]] (by decide +kernel)
theorem audit314 : plan314.Audit 0 plan314.stop 128922526398870592873900800 :=
  Page.DiagAudit.done pq314_0 (by decide +kernel)

def plan316 : Page := ⟨75000,24618,323786,15,16,38907816,1165,48254,2613,45,12,1553,1275,15001⟩
private theorem pq316_0 : plan316.DiagAudit 0 19275 96473562659345037277840896 :=
  Page.packT101_ok 2400 [
[(2400,0x3b6280f6e4cc72eae4eccbb79)],
[(4800,0x1db104977222a4ec03b56)],
[(7200,0x76c452f05df9aaf3b25)],
[(9600,0x1db01c3caef2973add)],
[(12000,0x760283937e747a6f)],
[(12619,0x3b03ae3ef9c1)],
[(10219,0x3b094)],
[(7819,0x1)],
[(5419,0x1)]] (by decide +kernel)
theorem audit316 : plan316.Audit 0 plan316.stop 96473562659345037277840896 :=
  Page.DiagAudit.done pq316_0 (by decide +kernel)

def plan335 : Page := ⟨75000,24618,420070,91,100,48989430,1165,48254,2613,126,24,722,1925,4617⟩
private theorem pq335_0 : plan335.DiagAudit 0 19275 201867623072831697119308800 :=
  Page.packT101_ok 2400 [
[(2400,0x76c047f1bbc96f2ffce9f4a0fadb)],
[(2400,0x1db03ee2678f6e5579b7e877a86),(4800,0x3b607fc12823a7d)],
[(7200,0x1db02ee27b911e623a04)],
[(9600,0xec21b937)],
[(12000,0x1)],
[(12619,0x1)],
[(10219,0x1)],
[],
[]] (by decide +kernel)
theorem audit335 : plan335.Audit 0 plan335.stop 201867623072831697119308800 :=
  Page.DiagAudit.done pq335_0 (by decide +kernel)

def plan337 : Page := ⟨52000,17068,327876,2,2,40825728,1165,48254,2613,17,8,1017,834,10401⟩
private theorem pq337_0 : plan337.DiagAudit 0 13364 25951633508999183357037312 :=
  Page.packT101_ok 1800 [
[(1800,0x1c8801a6deb3fb2cedfbbc0)],
[(3600,0x3911f1c8aa8fb0beda7bb5)],
[(2700,0x71042f949afae0ed33ba6),(5400,0x1c81898badaed27ba5)],
[(7200,0xe248ef288baa6ec93b90)],
[(9000,0x1c44a724fda53eba3b6f)],
[(8069,0x7072e4879d3ea23b35)],
[(6269,0xe06e7ab3)],
[(4469,0x8d4)]] (by decide +kernel)
theorem audit337 : plan337.Audit 0 plan337.stop 25951633508999183357037312 :=
  Page.DiagAudit.done pq337_0 (by decide +kernel)

def plan341 : Page := ⟨52000,17068,304246,6,6,40814128,1165,48254,2613,22,12,1108,909,10401⟩
private theorem pq341_0 : plan341.DiagAudit 0 13364 22248264300387897119031936 :=
  Page.packT101_ok 1400 [
[(1400,0xe208bf48abab4ece3ba4)],
[(2800,0xe233795fe7cfa89ec6bb96)],
[(2100,0x383af227e256ebdbb83),(4200,0xe06a49ebc3b82)],
[(5600,0x390b7e597a16eb27b6b)],
[(7000,0x7043e4139c7ea3fb4b)],
[(8400,0x3843f8907b1e)],
[(8669,0x70d6e75badb)],
[(7269,0x804e4d7a70)],
[(5869,0x7197)],
[(4469,0x1)]] (by decide +kernel)
theorem audit341 : plan341.Audit 0 plan341.stop 22248264300387897119031936 :=
  Page.DiagAudit.done pq341_0 (by decide +kernel)

def plan355 : Page := ⟨52000,17068,190523,33,40,40715528,1165,48254,2613,50,12,722,1067,5774⟩
private theorem pq355_0 : plan355.DiagAudit 0 13364 17928754748967646679592000 :=
  Page.packT101_ok 1400 [
[(1400,0x76c40d4e4a397ee4a8aeb93b39)],
[(2800,0x3b602cf912e5cf86a93b09)],
[(4200,0xec043f1ebcb2f093bac5)],
[(5600,0x1db04be337951e767a66)],
[(7000,0x1db091e4cf9da)],
[(8400,0x3b0eb)],
[(8669,0x1)],
[(7269,0x1)],
[(5869,0x1)],
[]] (by decide +kernel)
theorem audit355 : plan355.Audit 0 plan355.stop 17928754748967646679592000 :=
  Page.DiagAudit.done pq355_0 (by decide +kernel)

def plan376 : Page := ⟨37000,12145,135564,33,40,44939479,1165,48254,2613,35,8,594,878,4108⟩
private theorem pq376_0 : plan376.DiagAudit 0 9509 3326405365889797877056000 :=
  Page.packT101_ok 1400 [
[(1400,0x1db0008ef0727a8b53b2a)],
[(2800,0x1db20d9c67f269ccdf49c7adc)],
[(4200,0x1db05be363957e76ba60)],
[(5600,0x3b030e36b987)],
[(6546,0x800)],
[(5146,0x1)],
[]] (by decide +kernel)
theorem audit376 : plan376.Audit 0 plan376.stop 3326405365889797877056000 :=
  Page.DiagAudit.done pq376_0 (by decide +kernel)

def plan377 : Page := ⟨37000,12145,138367,41,48,44916279,1165,48254,2613,40,12,567,1021,3375⟩
private theorem pq377_0 : plan377.DiagAudit 0 9509 3815655656842883861985600 :=
  Page.packT101_ok 1400 [
[(1400,0x7609dc5ff265cd47aa77b15)],
[(700,0x1db082e42f999e8afac0),(2800,0x7609dc6ef685bab8)],
[(4200,0xec0938d0e607a3a)],
[(5600,0x1c0b793e)],
[(6546,0x1)],
[(5146,0x1)],
[]] (by decide +kernel)
theorem audit377 : plan377.Audit 0 plan377.stop 3815655656842883861985600 :=
  Page.DiagAudit.done pq377_0 (by decide +kernel)

def plan380 : Page := ⟨37000,12145,173922,65,72,44846679,1165,48254,2613,50,9,397,902,2676⟩
private theorem pq380_0 : plan380.DiagAudit 0 9509 4825023981946662606750000 :=
  Page.packT101_ok 1100 [
[(1100,0x76d8000a5f076f96af7b07)],
[(2200,0x76c43cf18fc8bf2d3cdef29afac3)],
[(3300,0x3b601cf8d1e4c7993e7e7a61)],
[(4400,0xed810f24e39c5)],
[(5500,0x1c0878d9)],
[(6600,0x1)],
[(5546,0x1)],
[],
[]] (by decide +kernel)
theorem audit380 : plan380.Audit 0 plan380.stop 4825023981946662606750000 :=
  Page.DiagAudit.done pq380_0 (by decide +kernel)

def plan384 : Page := ⟨88021,28892,580000,1,1,36839341,1643,48284,3000,25,24,587,482,17605⟩
private theorem pq384_0 : plan384.DiagAudit 0 22622 522588314409871363280256000 :=
  Page.packT101_ok 3200 [
[(3200,0x38028b3ad3edabbd6)],
[(6400,0x3846707cfaa9ed4bbce)],
[(9600,0x40e5e6aba72ecc7bc4)],
[(12800,0xe0dfd227ec13bb5)],
[(16000,0x1c3079bdeafbb9d)],
[(12893,0x7114e927b6f)],
[(9693,0x2497aef)],
[(6493,0x1)]] (by decide +kernel)
theorem audit384 : plan384.Audit 0 plan384.stop 522588314409871363280256000 :=
  Page.DiagAudit.done pq384_0 (by decide +kernel)

def plan395 : Page := ⟨88021,28892,470000,12,12,36807441,1643,48284,3000,43,24,800,657,17605⟩
private theorem pq395_0 : plan395.DiagAudit 0 22622 387498152839574995065292800 :=
  Page.packT101_ok 3200 [
[(3200,0x7610bc86f0893ab2ece3ba7)],
[(6400,0x1d8487257e269ec1fb8f)],
[(9600,0x3b09de547a08eb0bb6c)],
[(12800,0x1c2b7983e97fb35)],
[(16000,0x70c1e72fadb)],
[(12893,0x1c35ba39)],
[(9693,0x8b8)],
[(6493,0x1)]] (by decide +kernel)
theorem audit395 : plan395.Audit 0 plan395.stop 387498152839574995065292800 :=
  Page.DiagAudit.done pq395_0 (by decide +kernel)

def plan400 : Page := ⟨88021,28892,360000,17,17,36792941,1643,48284,3000,57,24,1101,903,17605⟩
private theorem pq400_0 : plan400.DiagAudit 0 22622 243717534179774098105420800 :=
  Page.packT101_ok 3200 [
[(3200,0xec06b72b7e26debd7b6f)],
[(6400,0xec0f38d4e5bba0ceab3b43)],
[(9600,0xe03bc697691bb01)],
[(12800,0x3b0cfe6c7a9a)],
[(16000,0x1c3279f0)],
[(12893,0x70bc)],
[(9693,0x1)],
[(6493,0x1)]] (by decide +kernel)
theorem audit400 : plan400.Audit 0 plan400.stop 243717534179774098105420800 :=
  Page.DiagAudit.done pq400_0 (by decide +kernel)

def plan405 : Page := ⟨88021,28892,320000,25,28,36761041,1643,48284,3000,72,48,800,903,12800⟩
private theorem pq405_0 : plan405.DiagAudit 0 22622 356307778974690201629798400 :=
  Page.packT101_ok 3200 [
[(3200,0x1c2c7991e9e7b58)],
[(6400,0x3b103e843b20)],
[(9600,0x703ce5efac8)],
[(12800,0x1c26ba3a)],
[(16000,0x7141)],
[(12893,0x1)],
[(9693,0x1)],
[]] (by decide +kernel)
theorem audit405 : plan405.Audit 0 plan405.stop 356307778974690201629798400 :=
  Page.DiagAudit.done pq405_0 (by decide +kernel)

def plan413 : Page := ⟨88021,28892,392000,57,60,36668241,1643,48284,3000,114,48,430,903,6878⟩
private theorem pq413_0 : plan413.DiagAudit 0 22622 560038962967200080353382400 :=
  Page.packT101_ok 3200 [
[(3200,0x3809f153ca178a1fb29)],
[(6400,0xec27f956e85fade)],
[(9600,0x708ee5d3a67)],
[(12800,0x206f984)],
[(16000,0x1)],
[(12893,0x1)],
[],
[]] (by decide +kernel)
theorem audit413 : plan413.Audit 0 plan413.stop 560038962967200080353382400 :=
  Page.DiagAudit.done pq413_0 (by decide +kernel)

def plan420 : Page := ⟨88021,28892,442692,73,73,36630541,1643,48284,3000,129,48,304,723,6065⟩
private theorem pq420_0 : plan420.DiagAudit 0 22622 651676630480935358959667200 :=
  Page.packT101_ok 3200 [
[(3200,0x1d82971b1cb1f4a27b1d)],
[(6400,0x7023e31396ae867ace)],
[(9600,0x3b098e5aba49)],
[(12800,0x205b962)],
[(16000,0x1)],
[(12893,0x1)],
[],
[]] (by decide +kernel)
theorem audit420 : plan420.Audit 0 plan420.stop 651676630480935358959667200 :=
  Page.DiagAudit.done pq420_0 (by decide +kernel)

def plan428 : Page := ⟨88021,28892,464231,81,90,49018430,1643,48284,3000,139,48,717,1806,5732⟩
private theorem pq428_0 : plan428.DiagAudit 0 22622 531223742908766839689062400 :=
  Page.packT101_ok 3200 [
[(3200,0x3b07ee4439a7e913ae5)],
[(6400,0xec17f90ee717a84)],
[(9600,0x7011e3cb9de)],
[(12800,0x70d7)],
[(16000,0x1)],
[(12893,0x1)],
[],
[]] (by decide +kernel)
theorem audit428 : plan428.Audit 0 plan428.stop 531223742908766839689062400 :=
  Page.DiagAudit.done pq428_0 (by decide +kernel)

def plan433 : Page := ⟨75000,24618,447336,4,4,38942616,1643,48284,3000,27,24,500,410,15001⟩
private theorem pq433_0 : plan433.DiagAudit 0 19275 201623322429710428439347200 :=
  Page.packT101_ok 3200 [
[(3200,0x380e5e69ba6aeca3bbd)],
[(6400,0xe0ddda1febe3bac)],
[(9600,0x1c30f9baeadbb93)],
[(12800,0x202792be94bb6a)],
[(11819,0x845e6bfb1d)],
[(8619,0x206ba52)],
[(5419,0x1)]] (by decide +kernel)
theorem audit433 : plan433.Audit 0 plan433.stop 201623322429710428439347200 :=
  Page.DiagAudit.done pq433_0 (by decide +kernel)

def plan434 : Page := ⟨75000,24618,443076,5,5,38939716,1643,48284,3000,30,24,600,492,15001⟩
private theorem pq434_0 : plan434.DiagAudit 0 19275 189812796745261917241804800 :=
  Page.packT101_ok 3200 [
[(3200,0x388e1e677a5eec67bb1)],
[(6400,0xe0c7c20deb97b9c)],
[(9600,0x1c2b79a1ea6fb7d)],
[(12800,0x7108e8b7b4b)],
[(11819,0x80fe5efaef)],
[(8619,0x7200)],
[(5419,0x1)]] (by decide +kernel)
theorem audit434 : plan434.Audit 0 plan434.stop 189812796745261917241804800 :=
  Page.DiagAudit.done pq434_0 (by decide +kernel)

def plan440 : Page := ⟨75000,24618,426035,11,11,38922316,1643,48284,3000,34,24,682,560,15001⟩
private theorem pq440_0 : plan440.DiagAudit 0 19275 207078333191668431949824000 :=
  Page.packT101_ok 3200 [
[(3200,0xec22b92fe75fa83eca3bae)],
[(6400,0xe147d227ebafb94)],
[(9600,0x1c30f9a7ea4bb6b)],
[(12800,0xe282bb26)],
[(11819,0x1c4a3aa3)],
[(8619,0x959)],
[(5419,0x1)]] (by decide +kernel)
theorem audit440 : plan440.Audit 0 plan440.stop 207078333191668431949824000 :=
  Page.DiagAudit.done pq440_0 (by decide +kernel)

def plan487 : Page := ⟨52000,17068,244430,65,68,40634328,1643,48284,3000,71,24,236,534,3761⟩
private theorem pq487_0 : plan487.DiagAudit 0 13364 42438972277190902747622400 :=
  Page.packT101_ok 2400 [
[(2400,0x1d838f1e3cba74a23b13)],
[(4800,0xec287945e7c7aa3)],
[(7200,0xec2f39c6)],
[(9600,0x1)],
[(7469,0x1)],
[]] (by decide +kernel)
theorem audit487 : plan487.Audit 0 plan487.stop 42438972277190902747622400 :=
  Page.DiagAudit.done pq487_0 (by decide +kernel)

def plan489 : Page := ⟨52000,17068,261528,73,76,40611128,1643,48284,3000,76,24,180,427,3583⟩
private theorem pq489_0 : plan489.DiagAudit 0 13364 47198295450374866336051200 :=
  Page.packT101_ok 2400 [
[(2400,0x76031c47f211cc272a27b0d)],
[(4800,0x3b01de2d394fe7c7a9a)],
[(7200,0xec2eb9b7)],
[(9600,0x1)],
[(7469,0x1)],
[]] (by decide +kernel)
theorem audit489 : plan489.Audit 0 plan489.stop 47198295450374866336051200 :=
  Page.DiagAudit.done pq489_0 (by decide +kernel)

def plan495 : Page := ⟨37000,12145,222788,3,4,45043879,1643,48284,3000,13,12,370,304,7401⟩
private theorem pq495_0 : plan495.DiagAudit 0 9509 6360789824645971136688096 :=
  Page.packT101_ok 2400 [
[(2400,0xe11de234ec1bbb1)],
[(4800,0x1c2cb9aeeab7b90)],
[(7200,0x70d3e853b4f)],
[(4946,0x232faa5)]] (by decide +kernel)
theorem audit495 : plan495.Audit 0 plan495.stop 6360789824645971136688096 :=
  Page.DiagAudit.done pq495_0 (by decide +kernel)

def plan502 : Page := ⟨37000,12145,134513,21,24,44985879,1643,48284,3000,27,12,485,460,6406⟩
private theorem pq502_0 : plan502.DiagAudit 0 9509 3988879049209369604025600 :=
  Page.packT101_ok 2400 [
[(2400,0x380bbe56b9fdea8fb41)],
[(4800,0x1c0ab900e773abe)],
[(7200,0x1c10f996)],
[(4946,0x1)]] (by decide +kernel)
theorem audit502 : plan502.Audit 0 plan502.stop 3988879049209369604025600 :=
  Page.DiagAudit.done pq502_0 (by decide +kernel)

def plan506 : Page := ⟨37000,12145,158946,49,56,44893079,1643,48284,3000,45,24,203,380,3244⟩
private theorem pq506_0 : plan506.DiagAudit 0 9509 6753963464985481744204800 :=
  Page.packT101_ok 1800 [
[(1800,0x1c1d3948e89bb09)],
[(1800,0x705fe5bfa90),(3600,0x1c4fba7f)],
[(5400,0x2037997)],
[(6746,0x1)],
[(4946,0x1)],
[]] (by decide +kernel)
theorem audit506 : plan506.Audit 0 plan506.stop 6753963464985481744204800 :=
  Page.DiagAudit.done pq506_0 (by decide +kernel)

def plan515 : Page := ⟨88021,28892,525000,4,4,36830641,5516,48752,4404,32,48,3521,2890,17605⟩
private theorem pq515_0 : plan515.DiagAudit 0 22622 572259927090226876472524800 :=
  Page.packT101_ok 3200 [
[(3200,0x209fa05eba3bc0)],
[(6400,0x717beac3bb3)],
[(9600,0x8a4e96fba0)],
[(12800,0x80fe753b85)],
[(16000,0x2537b59)],
[(12893,0x21dfb09)],
[(9693,0xa38)],
[(6493,0x1)]] (by decide +kernel)
theorem audit515 : plan515.Audit 0 plan515.stop 572259927090226876472524800 :=
  Page.DiagAudit.done pq515_0 (by decide +kernel)

def plan517 : Page := ⟨88021,28892,515000,6,6,36824841,5516,48752,4404,38,48,3521,2890,17605⟩
private theorem pq517_0 : plan517.DiagAudit 0 22622 520746712649483287436544000 :=
  Page.packT101_ok 3200 [
[(3200,0x20b79e1eb3fbad)],
[(6400,0x713eea47b9b)],
[(9600,0x889e8bfb81)],
[(12800,0x1c68bb5a)],
[(16000,0x2427b1d)],
[(12893,0x2043ab0)],
[(9693,0x9a1)],
[(6493,0x1)]] (by decide +kernel)
theorem audit517 : plan517.Audit 0 plan517.stop 520746712649483287436544000 :=
  Page.DiagAudit.done pq517_0 (by decide +kernel)

def plan526 : Page := ⟨88021,28892,380000,15,15,36798741,5516,48752,4404,53,48,3521,2890,17605⟩
private theorem pq526_0 : plan526.DiagAudit 0 22622 350221130962355062499251200 :=
  Page.packT101_ok 3200 [
[(3200,0x1c103977ea33b7d)],
[(6400,0x70d4e8ebb56)],
[(9600,0x824e6bfb1d)],
[(12800,0x1c3c7ac4)],
[(16000,0x7233)],
[(12893,0x933)],
[(9693,0x1)],
[(6493,0x1)]] (by decide +kernel)
theorem audit526 : plan526.Audit 0 plan526.stop 350221130962355062499251200 :=
  Page.DiagAudit.done pq526_0 (by decide +kernel)

def plan548 : Page := ⟨88021,28892,442692,73,73,36630541,5516,48752,4404,129,48,1213,2890,6065⟩
private theorem pq548_0 : plan548.DiagAudit 0 22622 611180363121382511741107200 :=
  Page.packT101_ok 3200 [
[(3200,0x1d815f179ca7faa0fb1b)],
[(6400,0xec2a7959e83faca)],
[(9600,0x3b07de56fa44)],
[(12800,0x205b962)],
[(16000,0x1)],
[(12893,0x1)],
[],
[]] (by decide +kernel)
theorem audit548 : plan548.Audit 0 plan548.stop 611180363121382511741107200 :=
  Page.DiagAudit.done pq548_0 (by decide +kernel)

def plan553 : Page := ⟨88021,28892,456154,78,78,36616041,5516,48752,4404,135,48,1170,2890,5849⟩
private theorem pq553_0 : plan553.DiagAudit 0 22622 629469541061237866330060800 :=
  Page.packT101_ok 3200 [
[(3200,0x1d81ef193cabf8a07b15)],
[(6400,0x7009e2c795ce837ac2)],
[(9600,0x3b077e543a33)],
[(12800,0x2037951)],
[(16000,0x1)],
[(12893,0x1)],
[],
[]] (by decide +kernel)
theorem audit553 : plan553.Audit 0 plan553.stop 629469541061237866330060800 :=
  Page.DiagAudit.done pq553_0 (by decide +kernel)

def plan556 : Page := ⟨88021,28892,464231,81,90,49018430,5516,48752,4404,139,48,1147,2890,5732⟩
private theorem pq556_0 : plan556.DiagAudit 0 22622 499590655899051258913612800 :=
  Page.packT101_ok 3200 [
[(3200,0x760bfc7d708f7ae2)],
[(6400,0xec1038fae6eba80)],
[(9600,0xec3839db)],
[(12800,0x70d7)],
[(16000,0x1)],
[(12893,0x1)],
[],
[]] (by decide +kernel)
theorem audit556 : plan556.Audit 0 plan556.stop 499590655899051258913612800 :=
  Page.DiagAudit.done pq556_0 (by decide +kernel)

def plan559 : Page := ⟨75000,24618,472899,2,2,38948416,5516,48752,4404,24,48,3001,2462,15001⟩
private theorem pq559_0 : plan559.DiagAudit 0 19275 312282532783950278472806400 :=
  Page.packT101_ok 3200 [
[(3200,0x96deb5bbc8)],
[(6400,0x8adea37bbb)],
[(9600,0x1c83bba9)],
[(12800,0x256bb8b)],
[(11819,0x223fb53)],
[(8619,0xab2)],
[(5419,0x1)]] (by decide +kernel)
theorem audit559 : plan559.Audit 0 plan559.stop 312282532783950278472806400 :=
  Page.DiagAudit.done pq559_0 (by decide +kernel)

def plan576 : Page := ⟨75000,24618,272662,25,28,38873016,5516,48752,4404,61,48,2182,2462,10907⟩
private theorem pq576_0 : plan576.DiagAudit 0 19275 171632678450222082446131200 :=
  Page.packT101_ok 3200 [
[(3200,0x1c00f91ae8e7b4f)],
[(6400,0x7055e6abb07)],
[(9600,0x1c34fa8d)],
[(12800,0x71b2)],
[(11819,0x800)],
[(8619,0x1)],
[]] (by decide +kernel)
theorem audit576 : plan576.Audit 0 plan576.stop 171632678450222082446131200 :=
  Page.DiagAudit.done pq576_0 (by decide +kernel)

def plan577 : Page := ⟨75000,24618,272662,29,32,38861416,5516,48752,4404,66,48,1881,2462,9403⟩
private theorem pq577_0 : plan577.DiagAudit 0 19275 178945925366900069817753600 :=
  Page.packT101_ok 3200 [
[(3200,0x1c08f92ce8f3b46)],
[(6400,0x7066e6afaf9)],
[(9600,0x1c337a76)],
[(12800,0x717d)],
[(11819,0x1)],
[(8619,0x1)],
[]] (by decide +kernel)
theorem audit577 : plan577.Audit 0 plan577.stop 178945925366900069817753600 :=
  Page.DiagAudit.done pq577_0 (by decide +kernel)

def plan584 : Page := ⟨75000,24618,365325,69,72,38745416,5516,48752,4404,107,48,1059,2462,5295⟩
private theorem pq584_0 : plan584.DiagAudit 0 19275 300242336730719405418393600 :=
  Page.packT101_ok 3200 [
[(3200,0xe073c75f8977b17)],
[(6400,0x1c02b8e6e723ab3)],
[(9600,0x1c2a79f6)],
[(12800,0x89b)],
[(11819,0x1)],
[],
[]] (by decide +kernel)
theorem audit584 : plan584.Audit 0 plan584.stop 300242336730719405418393600 :=
  Page.DiagAudit.done pq584_0 (by decide +kernel)

def plan590 : Page := ⟨75000,24618,395557,81,90,49018430,5516,48752,4404,118,48,977,2462,4884⟩
private theorem pq590_0 : plan590.DiagAudit 0 19275 272638960496181841033113600 :=
  Page.packT101_ok 3200 [
[(3200,0xec2b7964e88fae4)],
[(6400,0x3b099e5ffa6e)],
[(9600,0x1c0f7993)],
[(12800,0x800)],
[(11819,0x1)],
[],
[]] (by decide +kernel)
theorem audit590 : plan590.Audit 0 plan590.stop 272638960496181841033113600 :=
  Page.DiagAudit.done pq590_0 (by decide +kernel)

def plan597 : Page := ⟨52000,17068,304246,6,6,40814128,5516,48752,4404,22,48,2081,1707,10401⟩
private theorem pq597_0 : plan597.DiagAudit 0 13364 61405159857827972517888000 :=
  Page.packT101_ok 3200 [
[(3200,0x1c8e7ba6)],
[(6400,0x2517b7f)],
[(9600,0x7338)],
[(7469,0xa8f)],
[(4269,0x1)]] (by decide +kernel)
theorem audit597 : plan597.Audit 0 plan597.stop 61405159857827972517888000 :=
  Page.DiagAudit.done pq597_0 (by decide +kernel)

def plan624 : Page := ⟨37000,12145,218584,5,6,45038079,5516,48752,4404,15,24,1481,1215,7401⟩
private theorem pq624_0 : plan624.DiagAudit 0 9509 10735899357301701670709760 :=
  Page.packT101_ok 3200 [
[(3200,0x8f8eab7ba1)],
[(6400,0x1c6bfb60)],
[(5746,0x72ad)]] (by decide +kernel)
theorem audit624 : plan624.Audit 0 plan624.stop 10735899357301701670709760 :=
  Page.DiagAudit.done pq624_0 (by decide +kernel)

def plan629 : Page := ⟨37000,12145,151328,17,20,44997479,5516,48752,4404,24,12,1481,1215,7401⟩
private theorem pq629_0 : plan629.DiagAudit 0 9509 5944397856545629884499584 :=
  Page.packT101_ok 3200 [
[(3200,0x3b0abe657a42eb1fb59)],
[(6400,0x70a4e797abf)],
[(5746,0x7096)]] (by decide +kernel)
theorem audit629 : plan629.Audit 0 plan629.stop 5944397856545629884499584 :=
  Page.DiagAudit.done pq629_0 (by decide +kernel)

def plan633 : Page := ⟨37000,12145,138367,41,48,44916279,5516,48752,4404,40,24,675,1215,3375⟩
private theorem pq633_0 : plan633.DiagAudit 0 9509 10539492135023984030668800 :=
  Page.packT101_ok 3200 [
[(3200,0x3817f2873b16)],
[(6400,0x1c1dfa08)],
[(5746,0x1)]] (by decide +kernel)
theorem audit633 : plan633.Audit 0 plan633.stop 10539492135023984030668800 :=
  Page.DiagAudit.done pq633_0 (by decide +kernel)

def plan636 : Page := ⟨37000,12145,173922,65,72,44846679,5516,48752,4404,50,48,536,1215,2676⟩
private theorem pq636_0 : plan636.DiagAudit 0 9509 22775017380963389255884800 :=
  Page.packT101_ok 3200 [
[(3200,0x1c5ebb10)],
[(6400,0x71d5)],
[(5746,0x1)]] (by decide +kernel)
theorem audit636 : plan636.Audit 0 plan636.stop 22775017380963389255884800 :=
  Page.DiagAudit.done pq636_0 (by decide +kernel)

def plan639 : Page := ⟨37000,12145,207235,91,100,48989430,5516,48752,4404,62,48,456,1215,2278⟩
private theorem pq639_0 : plan639.DiagAudit 0 9509 25741010660562089002598400 :=
  Page.packT101_ok 3200 [
[(3200,0x81de5dbae1)],
[(6400,0x7177)],
[(5746,0x1)]] (by decide +kernel)
theorem audit639 : plan639.Audit 0 plan639.stop 25741010660562089002598400 :=
  Page.DiagAudit.done pq639_0 (by decide +kernel)

def plan142 : Page := ⟨88021,28892,380000,15,15,36798741,1165,46780,2703,53,12,1252,1028,17605⟩
private theorem pq142_0 : plan142.DiagAudit 0 22622 182417961408710935231852992 :=
  Page.packT101_ok 1800 [
[(1800,0x1db140917e48322ffed03b7b)],
[(3600,0x76d890010e2dcec93b67)],
[(5400,0x1db0408bf04cac0bb4e)],
[(7200,0xed89045f9393da7feb67b2e)],
[(9000,0x76c4117e5e39aa97b06)],
[(10800,0xed90abe45b9298fad3)],
[(12600,0x3b022e48b70843a90)],
[(14400,0x76c21f914e68fa36)],
[(14493,0x3b06ae4479bb)],
[(12693,0xec0f790a)],
[(10893,0x7000)],
[(9093,0x1)],
[(7293,0x1)]] (by decide +kernel)
theorem audit142 : plan142.Audit 0 plan142.stop 182417961408710935231852992 :=
  Page.DiagAudit.done pq142_0 (by decide +kernel)

def plan161 : Page := ⟨88021,28892,428750,69,70,36639241,1165,46780,2703,125,24,777,1807,6214⟩
private theorem pq161_0 : plan161.DiagAudit 0 22622 427975907604945592633747200 :=
  Page.packT101_ok 2400 [
[(2400,0x3b6c444f044f95ae018b53b1e)],
[(2400,0xedb0039f937e0eff4a3bae6),(4800,0x3b60a3c5271f5c26a03ae0)],
[(7200,0x1db050e2af908e5a39cae8bfa97)],
[(9600,0x1db02de27f914e64ba1b)],
[(12000,0xe831796d)],
[(14400,0x84b)],
[(14493,0x1)],
[(12093,0x1)],
[],
[]] (by decide +kernel)
theorem audit161 : plan161.Audit 0 plan161.stop 427975907604945592633747200 :=
  Page.DiagAudit.done pq161_0 (by decide +kernel)

def plan163 : Page := ⟨88021,28892,440000,72,72,36633441,1165,46780,2703,128,24,765,1807,6112⟩
private theorem pq163_0 : plan163.DiagAudit 0 22622 443566330232480432064000000 :=
  Page.packT101_ok 2400 [
[(2400,0x3b62447f045f834bc18b47b1a)],
[(4800,0xed8003ab939e0ef72a2bae1)],
[(7200,0xedb053e2b7909e59f9c8e8afa91)],
[(9600,0x1db029e26b90de637a14)],
[(12000,0xe62fb964)],
[(14400,0x83f)],
[(14493,0x1)],
[(12093,0x1)],
[],
[]] (by decide +kernel)
theorem audit163 : plan163.Audit 0 plan163.stop 443566330232480432064000000 :=
  Page.DiagAudit.done pq163_0 (by decide +kernel)

def plan166 : Page := ⟨88021,28892,448077,75,75,36624741,1165,46780,2703,132,24,599,1448,5975⟩
private theorem pq166_0 : plan166.DiagAudit 0 22622 434070368804058037181942400 :=
  Page.packT101_ok 2400 [
[(2400,0x3b6040d9e0b0f07bfa4b37b16)],
[(2400,0x76c033903bb93be62f82a1badb),(4800,0x3b6005671fdc269e3ad5)],
[(3600,0x1db602c3909e5979c4e89ba8a),(7200,0x76c88284fa82)],
[(9600,0x3b6045c48f061ba0a)],
[(12000,0xe82d3957)],
[(14400,0x82c)],
[(14493,0x1)],
[(12093,0x1)],
[],
[]] (by decide +kernel)
theorem audit166 : plan166.Audit 0 plan166.stop 434070368804058037181942400 :=
  Page.DiagAudit.done pq166_0 (by decide +kernel)

def plan177 : Page := ⟨75000,24618,447336,4,4,38942616,1165,46780,2703,27,6,1032,847,15001⟩
private theorem pq177_0 : plan177.DiagAudit 0 19275 125492279346182433184272000 :=
  Page.packT101_ok 1400 [
[(1400,0x3b6c9024201125a96379ee77bbc)],
[(2800,0xed8a24124144c56b6dee53bb5)],
[(4200,0xed892490420d38cbfb5eee23bad)],
[(5600,0x1db12492020938c6bb4dedefba4)],
[(7000,0xed8844024a56b38edafb99)],
[(8400,0x1db22100496eb1fed63b8b)],
[(9800,0x3b24022c7c94e301ed07b7a)],
[(11200,0xed8200846adcec8fb64)],
[(12600,0x3b2201062acebf3b47)],
[(12019,0xed8800a8b23b20)],
[(10619,0xec88e2e0d778a03ae7)],
[(9219,0x76017c04827a8a)],
[(7819,0xe25139e8)],
[(6419,0x84c)]] (by decide +kernel)
theorem audit177 : plan177.Audit 0 plan177.stop 125492279346182433184272000 :=
  Page.DiagAudit.done pq177_0 (by decide +kernel)

def plan184 : Page := ⟨75000,24618,426035,11,11,38922316,1165,46780,2703,34,12,1067,875,15001⟩
private theorem pq184_0 : plan184.DiagAudit 0 19275 138160554021971201701478400 :=
  Page.packT101_ok 1400 [
[(1400,0x3b64092ee11ab5bb27edc3bae)],
[(2800,0x76c80f5e418adfb0fed7fba3)],
[(4200,0xed81227c16a4faf2ed2fb97)],
[(5600,0xec88d0e0cd769abad1eccfb88)],
[(7000,0x762015be62a9ec5bb76)],
[(8400,0xec8111e1a7aebcbb60)],
[(9800,0xec45cf273ca41eb1bb43)],
[(11200,0x1d80dbe5ab9fbea3fb1e)],
[(12600,0x760cbc81f4927aed)],
[(12019,0xec1ff934e7b7aaa)],
[(10619,0x3b09ce5c7a4c)],
[(9219,0x1c2679b2)],
[(7819,0x8b5)],
[(6419,0x1)]] (by decide +kernel)
theorem audit184 : plan184.Audit 0 plan184.stop 138160554021971201701478400 :=
  Page.DiagAudit.done pq184_0 (by decide +kernel)

def plan188 : Page := ⟨75000,24618,323786,15,16,38907816,1165,46780,2703,45,12,1036,849,15001⟩
private theorem pq188_0 : plan188.DiagAudit 0 19275 81903557924509611053232000 :=
  Page.packT101_ok 1400 [
[(1400,0x76c421e9c02e2e3eccbb79)],
[(2800,0x1d91001b3edac0ec5fb66)],
[(4200,0x3b6208bf05a97ebdbb4f)],
[(5600,0x3b623238329d266eb3fb33)],
[(7000,0xed88d9e52396a7fb10)],
[(8400,0x1db01dbcb474997ae4)],
[(9800,0x1db07de417990e877aac)],
[(11200,0xec22b925e70ba63)],
[(12600,0x3b09be537a04)],
[(12019,0xec2c3984)],
[(10619,0x3b0d4)],
[(9219,0x800)],
[(7819,0x1)],
[(6419,0x1)]] (by decide +kernel)
theorem audit188 : plan188.Audit 0 plan188.stop 81903557924509611053232000 :=
  Page.DiagAudit.done pq188_0 (by decide +kernel)

def plan196 : Page := ⟨75000,24618,322189,49,56,38791816,1165,46780,2703,92,24,699,1309,6576⟩
private theorem pq196_0 : plan196.DiagAudit 0 19275 146535099235599472772544000 :=
  Page.packT101_ok 1800 [
[(1800,0x3b00323928e62b98affb24)],
[(1800,0x76c1578bfe4af82a03af4),(3600,0xec053884e3dba89c3aee)],
[(2700,0x1d80b4e4bb9ade8c3ab6),(5400,0x1d88486faad)],
[(7200,0x3b018e293933e71fa60)],
[(9000,0x3b06ce46f9da)],
[(10800,0x1c0bb926)],
[(12600,0x800)],
[(12019,0x1)],
[(10219,0x1)],
[],
[]] (by decide +kernel)
theorem audit196 : plan196.Audit 0 plan196.stop 146535099235599472772544000 :=
  Page.DiagAudit.done pq196_0 (by decide +kernel)

def plan203 : Page := ⟨75000,24618,386381,77,78,38728016,1165,46780,2703,114,24,584,1426,5018⟩
private theorem pq203_0 : plan203.DiagAudit 0 19275 192330818942413884083107200 :=
  Page.packT101_ok 1800 [
[(1800,0xed88177c15ce102f6ad7b0c)],
[(3600,0x1db013dc7bf2a5cd8729d3ad7)],
[(5400,0x7601e78dee51b9b1e883a92)],
[(7200,0x1db034e2af926e697a29)],
[(9000,0x7643cb9a0)],
[(10800,0x70d7)],
[(12600,0x1)],
[(12019,0x1)],
[(10219,0x1)],
[],
[]] (by decide +kernel)
theorem audit203 : plan203.Audit 0 plan203.stop 192330818942413884083107200 :=
  Page.DiagAudit.done pq203_0 (by decide +kernel)

def plan204 : Page := ⟨75000,24618,390969,79,79,38725116,1165,46780,2703,117,24,596,1482,4949⟩
private theorem pq204_0 : plan204.DiagAudit 0 19275 185592900512710151642304000 :=
  Page.packT101_ok 1800 [
[(1800,0x3b621a78b6e417956e6a792ab3b03)],
[(3600,0x1db041e078f297cd4709abacd)],
[(5400,0x3b00ee1c78d6e4f79a7e857a86)],
[(7200,0x3b027e27b918e657a1a)],
[(9000,0x76438f990)],
[(10800,0x70c2)],
[(12600,0x1)],
[(12019,0x1)],
[(10219,0x1)],
[],
[]] (by decide +kernel)
theorem audit204 : plan204.Audit 0 plan204.stop 185592900512710151642304000 :=
  Page.DiagAudit.done pq204_0 (by decide +kernel)

def plan215 : Page := ⟨52000,17068,299815,8,8,40808328,1165,46780,2703,24,6,814,667,10401⟩
private theorem pq215_0 : plan215.DiagAudit 0 13364 18304724022182592478063440 :=
  Page.packT101_ok 1400 [
[(1400,0x76c909ee802138bc7b2feda3b9b)],
[(1400,0x3b628004a6b27b0fed43b8a),(2800,0x764492128b0fb0bed3bb89)],
[(2100,0xed910082eae6ecc3b74),(4200,0x1d912114a43ae2ecbbb73)],
[(2800,0x1db0209abea2b3ec23b57),(5600,0x72289ef46aadec17b56)],
[(7000,0x3b2115c8357da71eb4fb30)],
[(8400,0x3b004e796a2baf9)],
[(8669,0x76008ef088faa8)],
[(7269,0xec12b8e7e61ba28)],
[(5869,0x1c143933)],
[(4469,0x1)]] (by decide +kernel)
theorem audit215 : plan215.Audit 0 plan215.stop 18304724022182592478063440 :=
  Page.DiagAudit.done pq215_0 (by decide +kernel)

def plan224 : Page := ⟨52000,17068,189046,21,24,40761928,1165,46780,2703,38,12,810,767,9003⟩
private theorem pq224_0 : plan224.DiagAudit 0 13364 12470149568879706065419200 :=
  Page.packT101_ok 1100 [
[(1100,0x3b6032b8343da7febb7b54)],
[(2200,0x3b60ddc70f2adca47eb07b36)],
[(1650,0xed83ef1fbcbff8a2fb0f),(3300,0x76441efea03b0b)],
[(4400,0x3b1121c8ff4923ade)],
[(5500,0x3b007e2a394be7cba9d)],
[(6600,0x1c0378c8e617a48)],
[(7700,0x7016e3cf9d4)],
[(8800,0x1c08f931)],
[(8269,0x703a)],
[(7169,0x800)],
[(6069,0x1)],
[(4969,0x1)],
[]] (by decide +kernel)
theorem audit224 : plan224.Audit 0 plan224.stop 12470149568879706065419200 :=
  Page.DiagAudit.done pq224_0 (by decide +kernel)

def plan252 : Page := ⟨37000,12145,173922,65,72,44846679,1165,46780,2703,50,12,385,874,2676⟩
private theorem pq252_0 : plan252.DiagAudit 0 9509 5041296958873187264788800 :=
  Page.packT101_ok 1100 [
[(1100,0x3b102fb91ae5e784a93b08)],
[(1100,0x3b028e2478fce5a79dae93bac4),(2200,0x3b040e49c768f3abd)],
[(3300,0x1db053e347952e763a63)],
[(4400,0x7624279c5)],
[(5500,0x70d9)],
[(6600,0x1)],
[(5546,0x1)],
[],
[]] (by decide +kernel)
theorem audit252 : plan252.Audit 0 plan252.stop 5041296958873187264788800 :=
  Page.DiagAudit.done pq252_0 (by decide +kernel)

def plan265 : Page := ⟨88021,28892,502500,10,10,36813241,1165,48254,2613,40,24,1926,1580,17605⟩
private theorem pq265_0 : plan265.DiagAudit 0 22622 352132768259085606797203584 :=
  Page.packT101_ok 1400 [
[(1400,0xec089f28b7abced0fbb0)],
[(2800,0xe038f975e82baa1ecc7ba8)],
[(4200,0xe02bb948e793a83ec77b9f)],
[(5600,0x3839f22be261ec1bb94)],
[(7000,0x701b9ca3aebafb87)],
[(8400,0x709be54ba0eeb33b77)],
[(9800,0x7051e4539dceaa3b65)],
[(11200,0x1c3339a2e9f7b4e)],
[(12600,0x1c1e395de92bb31)],
[(14000,0x204790ce833b0e)],
[(14893,0x70a8e703ae0)],
[(13493,0x829e587aa3)],
[(12093,0x1c38fa51)],
[(10693,0x71c5)],
[(9293,0x8fd)],
[(7893,0x1)],
[(6493,0x1)]] (by decide +kernel)
theorem audit265 : plan265.Audit 0 plan265.stop 352132768259085606797203584 :=
  Page.DiagAudit.done pq265_0 (by decide +kernel)

def plan267 : Page := ⟨88021,28892,470000,12,12,36807441,1165,48254,2613,43,24,1978,1622,17605⟩
private theorem pq267_0 : plan267.DiagAudit 0 22622 331775448796738589607926784 :=
  Page.packT101_ok 1800 [
[(1800,0xe2089f089fab4ece7ba7)],
[(3600,0x380d1e2a8dec7fb9b)],
[(2700,0x1d842f241e261ec03b8c),(5400,0x390f6e68ba50ebe7b8a)],
[(3600,0x381671a9c22ceb6fb79),(7200,0x1c5218eb4bb76)],
[(9000,0x707ae4cb9eeeabbb61)],
[(10800,0x700ce35b9a3e9dfb42)],
[(12600,0x3833748c7b19)],
[(14400,0x70d6e767ae3)],
[(14493,0x703ee59ba98)],
[(12693,0x1c31fa2d)],
[(10893,0x7170)],
[(9093,0x833)],
[(7293,0x1)]] (by decide +kernel)
theorem audit267 : plan267.Audit 0 plan267.stop 331775448796738589607926784 :=
  Page.DiagAudit.done pq267_0 (by decide +kernel)

def plan270 : Page := ⟨88021,28892,380000,15,15,36798741,1165,48254,2613,53,24,2029,1664,17605⟩
private theorem pq270_0 : plan270.DiagAudit 0 22622 219802047070424911535589696 :=
  Page.packT101_ok 1800 [
[(1800,0x760abc6d72c3e278ec0bb7c)],
[(3600,0x1d846f23dca48eb7fb68)],
[(5400,0x1c0cf8cfe5bba10ead7b4f)],
[(7200,0x3b072e47b9ceea0bb30)],
[(9000,0xe003c5ff6917b09)],
[(10800,0x1c12b91fe7e3ad7)],
[(12600,0x70a6e667a94)],
[(14400,0x7008e47ba3c)],
[(14493,0x1c1df9c4)],
[(12693,0x7117)],
[(10893,0x800)],
[(9093,0x1)],
[(7293,0x1)]] (by decide +kernel)
theorem audit270 : plan270.Audit 0 plan270.stop 219802047070424911535589696 :=
  Page.DiagAudit.done pq270_0 (by decide +kernel)

def plan275 : Page := ⟨88021,28892,320000,21,22,36778441,1165,48254,2613,65,24,1686,1599,15239⟩
private theorem pq275_0 : plan275.DiagAudit 0 22622 207092335707382574922293088 :=
  Page.packT101_ok 2400 [
[(2400,0x76c077f2d3da67eb9bb5b)],
[(4800,0xec1ef903e637a1beaafb35)],
[(7200,0x76103c8e7697fb01)],
[(9600,0xec22b93fe7ebab9)],
[(12000,0x3b095e5bfa51)],
[(14400,0xec29f9b8)],
[(14493,0x70c3)],
[(12093,0x800)],
[(9693,0x1)],
[(7293,0x1)]] (by decide +kernel)
theorem audit275 : plan275.Audit 0 plan275.stop 207092335707382574922293088 :=
  Page.DiagAudit.done pq275_0 (by decide +kernel)

def plan280 : Page := ⟨88021,28892,325833,37,40,36726241,1165,48254,2613,89,48,1353,2219,8807⟩
private theorem pq280_0 : plan280.DiagAudit 0 22622 311318609945374420242907200 :=
  Page.packT101_ok 1400 [
[(1400,0xe08fc7ef8a03b42)],
[(2800,0x1d85d72957b28)],
[(4200,0x1c1b3942e88fb09)],
[(5600,0x1c0478f8e7a3ae4)],
[(7000,0x70a0e68fab6)],
[(8400,0x7036e547a7e)],
[(9800,0x1c3b7a38)],
[(11200,0x1c0f39bf)],
[(12600,0x7141)],
[(14000,0x893)],
[(14893,0x1)],
[(13493,0x1)],
[(12093,0x1)],
[(10693,0x1)],
[],
[],
[]] (by decide +kernel)
theorem audit280 : plan280.Audit 0 plan280.stop 311318609945374420242907200 :=
  Page.DiagAudit.done pq280_0 (by decide +kernel)

def plan285 : Page := ⟨88021,28892,392000,57,60,36668241,1165,48254,2613,114,24,994,2088,6878⟩
private theorem pq285_0 : plan285.DiagAudit 0 22622 387199032611421466523865600 :=
  Page.packT101_ok 2400 [
[(2400,0x3b6045671edca170783a6b5bb26)],
[(4800,0x76c43cf19bc91f2f7ceb74a4baf0)],
[(7200,0x3b6025b8f9e57f9c9e8d7aa4)],
[(9600,0x1db03be2cb92de6afa2f)],
[(12000,0xe8347984)],
[(14400,0x871)],
[(14493,0x1)],
[(12093,0x1)],
[],
[]] (by decide +kernel)
theorem audit285 : plan285.Audit 0 plan285.stop 387199032611421466523865600 :=
  Page.DiagAudit.done pq285_0 (by decide +kernel)

def plan297 : Page := ⟨88021,28892,456154,78,78,36616041,1165,48254,2613,135,24,587,1448,5849⟩
private theorem pq297_0 : plan297.DiagAudit 0 22622 465674763906427367842329600 :=
  Page.packT101_ok 2400 [
[(2400,0x3b6200253cb5f07d7a4b37b14)],
[(2400,0x76c434703eb945e64b82a1bad9),(4800,0x3b6005cf211d069dfad3)],
[(7200,0xed8066e2ef912e5af9c7e89ba87)],
[(9600,0x3b604fc49f2613a06)],
[(12000,0xea2c7951)],
[(14400,0x821)],
[(14493,0x1)],
[(12093,0x1)],
[],
[]] (by decide +kernel)
theorem audit297 : plan297.Audit 0 plan297.stop 465674763906427367842329600 :=
  Page.DiagAudit.done pq297_0 (by decide +kernel)

def plan311 : Page := ⟨75000,24618,428165,10,10,38925216,1165,48254,2613,34,12,1597,1311,15001⟩
private theorem pq311_0 : plan311.DiagAudit 0 19275 152173647979156559254556160 :=
  Page.packT101_ok 2400 [
[(2400,0x7624920e0aab3bb20edb3bab)],
[(4800,0xecc005dba4a5baf5ed33b98)],
[(7200,0x3b2043b977eaabbec8fb7e)],
[(9600,0x1c80ffe126eeba7b5a)],
[(12000,0x1d88e8e5d3a04ea5bb22)],
[(12619,0x1c4607286baca)],
[(10219,0x7070e533a2f)],
[(7819,0x8c7)],
[(5419,0x1)]] (by decide +kernel)
theorem audit311 : plan311.Audit 0 plan311.stop 152173647979156559254556160 :=
  Page.DiagAudit.done pq311_0 (by decide +kernel)

def plan326 : Page := ⟨75000,24618,339763,61,64,38768616,1165,48254,2613,99,24,807,1780,5570⟩
private theorem pq326_0 : plan326.DiagAudit 0 19275 172494973489528670557852800 :=
  Page.packT101_ok 1800 [
[(1800,0xed8096e3b7946e68798b07b1f)],
[(3600,0x3b10ffc707289cd5f4a0baee)],
[(5400,0x76c1878d0e5079b7e8c7aae)],
[(7200,0x3b038e2e793de71fa56)],
[(9000,0x7604339cb)],
[(10800,0x1c08b90f)],
[(12600,0x1)],
[(12019,0x1)],
[(10219,0x1)],
[],
[]] (by decide +kernel)
theorem audit326 : plan326.Audit 0 plan326.stop 172494973489528670557852800 :=
  Page.DiagAudit.done pq326_0 (by decide +kernel)

def plan348 : Page := ⟨52000,17068,259938,13,14,40790928,1165,48254,2613,27,12,1192,979,10401⟩
private theorem pq348_0 : plan348.DiagAudit 0 13364 20101511664621655664892288 :=
  Page.packT101_ok 1400 [
[(1400,0x3b11a5ca4708f3ab8ecb7b92)],
[(2800,0xec07872e7e281ec1bb7c)],
[(4200,0x1d841f229ca3eeb57b5f)],
[(5600,0x3b09ee50b9e9ea53b38)],
[(7000,0x1c05ff48ffb01)],
[(8400,0x1c03b8ebe733ab3)],
[(8669,0x701be4a3a3d)],
[(7269,0x1c0bb987)],
[(5869,0x816)],
[(4469,0x1)]] (by decide +kernel)
theorem audit348 : plan348.Audit 0 plan348.stop 20101511664621655664892288 :=
  Page.DiagAudit.done pq348_0 (by decide +kernel)

def plan360 : Page := ⟨52000,17068,253292,69,72,40622728,1165,48254,2613,74,24,546,1267,3671⟩
private theorem pq360_0 : plan360.DiagAudit 0 13364 30581365552237795803110400 :=
  Page.packT101_ok 1400 [
[(1400,0xe02dc46720bcc0f4a27b0e)],
[(700,0x1c00f88ae4539a3e8e7ad3),(2800,0x3b068e3db989e88fac9)],
[(1050,0xec21f928e747a83),(4200,0x1c1278f2e6afa74)],
[(5600,0x3b05ce4939fc)],
[(7000,0x1c08f94b)],
[(8400,0x824)],
[(8669,0x1)],
[(7269,0x1)],
[],
[]] (by decide +kernel)
theorem audit360 : plan360.Audit 0 plan360.stop 30581365552237795803110400 :=
  Page.DiagAudit.done pq360_0 (by decide +kernel)

def plan375 : Page := ⟨37000,12145,134513,25,32,44962679,1165,48254,2613,30,6,621,700,5381⟩
private theorem pq375_0 : plan375.DiagAudit 0 9509 2845641558332390599436760 :=
  Page.packT101_ok 1400 [
[(1400,0x76d890018ee4babf3b40)],
[(1400,0x1db6047af291c08a97afb),(2800,0xecd1243d26a73af8)],
[(4200,0xed811c5c1b4e883a8e)],
[(5600,0x76c0ef8c2e52f9d7)],
[(6546,0x1db06d)],
[(5146,0x1)],
[(3746,0x1)]] (by decide +kernel)
theorem audit375 : plan375.Audit 0 plan375.stop 2845641558332390599436760 :=
  Page.DiagAudit.done pq375_0 (by decide +kernel)

def plan397 : Page := ⟨88021,28892,410000,14,14,36801641,1643,48284,3000,50,24,880,722,17605⟩
private theorem pq397_0 : plan397.DiagAudit 0 22622 295191978025583711064268800 :=
  Page.packT101_ok 3200 [
[(3200,0xec072f2ddea88ec4bb8a)],
[(6400,0x1d82c71e9ca33eb53b68)],
[(9600,0x7051e4239c1e9ffb35)],
[(12800,0x1c11f923e813ae8)],
[(16000,0x7033e52ba69)],
[(12893,0x202f988)],
[(9693,0x800)],
[(6493,0x1)]] (by decide +kernel)
theorem audit397 : plan397.Audit 0 plan397.stop 295191978025583711064268800 :=
  Page.DiagAudit.done pq397_0 (by decide +kernel)

def plan398 : Page := ⟨88021,28892,380000,15,15,36798741,1643,48284,3000,53,24,1000,820,17605⟩
private theorem pq398_0 : plan398.DiagAudit 0 22622 259985077877944335021312000 :=
  Page.packT101_ok 3200 [
[(3200,0xec06a72bbe276ec07b7c)],
[(6400,0x3b01b9c21beafbb55)],
[(9600,0x702ee39b9a0e983b1b)],
[(12800,0x1c0538f4e763ac2)],
[(16000,0xec427a2f)],
[(12893,0x712b)],
[(9693,0x1)],
[(6493,0x1)]] (by decide +kernel)
theorem audit398 : plan398.Audit 0 plan398.stop 259985077877944335021312000 :=
  Page.DiagAudit.done pq398_0 (by decide +kernel)

def plan399 : Page := ⟨88021,28892,370000,16,16,36795841,1643,48284,3000,55,24,1000,820,17605⟩
private theorem pq399_0 : plan399.DiagAudit 0 22622 251678124079754351074713600 :=
  Page.packT101_ok 3200 [
[(3200,0xec06af2b9da71ebefb76)],
[(6400,0xec0fb8d8e5d3a13ead7b4c)],
[(9600,0xe04bc6e7894fb0e)],
[(12800,0x1c00b8e1e717aae)],
[(16000,0x1c3a7a10)],
[(12893,0x70f5)],
[(9693,0x1)],
[(6493,0x1)]] (by decide +kernel)
theorem audit399 : plan399.Audit 0 plan399.stop 251678124079754351074713600 :=
  Page.DiagAudit.done pq399_0 (by decide +kernel)

def plan402 : Page := ⟨88021,28892,340000,19,20,36784241,1643,48284,3000,61,24,1000,820,17605⟩
private theorem pq402_0 : plan402.DiagAudit 0 22622 243083050146598758560102400 :=
  Page.packT101_ok 3200 [
[(3200,0xec07472cfe26eebc3b67)],
[(6400,0xec1278dce5c7a09ea8fb37)],
[(9600,0xe039c66708d7aed)],
[(12800,0x3b0b4e64ba78)],
[(16000,0x1c2339b3)],
[(12893,0x7041)],
[(9693,0x1)],
[(6493,0x1)]] (by decide +kernel)
theorem audit402 : plan402.Audit 0 plan402.stop 243083050146598758560102400 :=
  Page.DiagAudit.done pq402_0 (by decide +kernel)

def plan404 : Page := ⟨88021,28892,320000,23,24,36772641,1643,48284,3000,68,48,1054,1094,13914⟩
private theorem pq404_0 : plan404.DiagAudit 0 22622 321896044511671024606617600 :=
  Page.packT101_ok 3200 [
[(3200,0x1c223975e9b3b59)],
[(6400,0x70e7e80fb22)],
[(9600,0x821e5c3ace)],
[(12800,0x1c25fa48)],
[(16000,0x7163)],
[(12893,0x800)],
[(9693,0x1)],
[]] (by decide +kernel)
theorem audit404 : plan404.Audit 0 plan404.stop 321896044511671024606617600 :=
  Page.DiagAudit.done pq404_0 (by decide +kernel)

def plan411 : Page := ⟨88021,28892,378125,49,52,36691441,1643,48284,3000,108,48,644,1204,7717⟩
private theorem pq411_0 : plan411.DiagAudit 0 22622 474170612523894933633331200 :=
  Page.packT101_ok 3200 [
[(3200,0x760f3c8ef89e3b26)],
[(6400,0x1c1d7939e81fadb)],
[(9600,0x706ee58fa66)],
[(12800,0x1c033988)],
[(16000,0x800)],
[(12893,0x1)],
[],
[]] (by decide +kernel)
theorem audit411 : plan411.Audit 0 plan411.stop 474170612523894933633331200 :=
  Page.DiagAudit.done pq411_0 (by decide +kernel)

def plan414 : Page := ⟨88021,28892,398750,61,64,36656641,1643,48284,3000,116,48,409,903,6537⟩
private theorem pq414_0 : plan414.DiagAudit 0 22622 614624805735505114653235200 :=
  Page.packT101_ok 3200 [
[(3200,0x3817f183caafaa47b2e)],
[(6400,0x7007e2d3967e88bae3)],
[(9600,0x3b0a1e603a6d)],
[(12800,0x20a7989)],
[(16000,0x1)],
[(12893,0x1)],
[],
[]] (by decide +kernel)
theorem audit414 : plan414.Audit 0 plan414.stop 614624805735505114653235200 :=
  Page.DiagAudit.done pq414_0 (by decide +kernel)

def plan416 : Page := ⟨88021,28892,421250,67,68,36645041,1643,48284,3000,123,48,393,903,6288⟩
private theorem pq416_0 : plan416.DiagAudit 0 22622 623408205148334176741324800 :=
  Page.packT101_ok 3200 [
[(3200,0x1d81e7193cac78a2bb23)],
[(6400,0x7010e2e3965e86bad5)],
[(9600,0x3b09ae5cba58)],
[(12800,0x2067970)],
[(16000,0x1)],
[(12893,0x1)],
[],
[]] (by decide +kernel)
theorem audit416 : plan416.Audit 0 plan416.stop 623408205148334176741324800 :=
  Page.DiagAudit.done pq416_0 (by decide +kernel)

def plan446 : Page := ⟨75000,24618,289704,19,20,38896216,1643,48284,3000,52,24,852,700,15001⟩
private theorem pq446_0 : plan446.DiagAudit 0 19275 116143391265819494822092800 :=
  Page.packT101_ok 3200 [
[(3200,0x1d82df1e7c22ceb33b5f)],
[(6400,0xe06dc7678997b21)],
[(9600,0x3b0e3e733abb)],
[(12800,0x1c34fa0a)],
[(11819,0x70b4)],
[(8619,0x1)],
[(5419,0x1)]] (by decide +kernel)
theorem audit446 : plan446.Audit 0 plan446.stop 116143391265819494822092800 :=
  Page.DiagAudit.done pq446_0 (by decide +kernel)

def plan451 : Page := ⟨75000,24618,280473,41,48,38815016,1643,48284,3000,80,48,343,616,6841⟩
private theorem pq451_0 : plan451.DiagAudit 0 19275 212402960978804536650163200 :=
  Page.packT101_ok 2400 [
[(2400,0x1d859f6993b3f)],
[(4800,0x1c04b903e803b04)],
[(7200,0x7050e5d7aac)],
[(9600,0x1c26ba19)],
[(12000,0x916)],
[(12619,0x1)],
[(10219,0x1)],
[],
[]] (by decide +kernel)
theorem audit451 : plan451.Audit 0 plan451.stop 212402960978804536650163200 :=
  Page.DiagAudit.done pq451_0 (by decide +kernel)

def plan453 : Page := ⟨75000,24618,334011,57,60,38780216,1643,48284,3000,97,48,367,770,5860⟩
private theorem pq453_0 : plan453.DiagAudit 0 19275 271975665909632233046630400 :=
  Page.packT101_ok 3200 [
[(3200,0xe045c6c7296bb20)],
[(6400,0x3b0dee727ac0)],
[(9600,0x1c337a0d)],
[(12800,0x8b9)],
[(11819,0x1)],
[],
[]] (by decide +kernel)
theorem audit453 : plan453.Audit 0 plan453.stop 271975665909632233046630400 :=
  Page.DiagAudit.done pq453_0 (by decide +kernel)

def plan464 : Page := ⟨52000,17068,342646,1,1,40828628,1643,48284,3000,15,12,520,427,10401⟩
private theorem pq464_0 : plan464.DiagAudit 0 13364 38902238228948641431627264 :=
  Page.packT101_ok 3200 [
[(3200,0x1c09378947ae5edabbcd)],
[(6400,0x384b707b3a99ecf7bbc)],
[(9600,0xe0ffca1cebb3b9d)],
[(7469,0x2033921e8efb4d)],
[(4269,0x8d5)]] (by decide +kernel)
theorem audit464 : plan464.Audit 0 plan464.stop 38902238228948641431627264 :=
  Page.DiagAudit.done pq464_0 (by decide +kernel)

def plan472 : Page := ⟨52000,17068,298338,9,9,40805428,1643,48284,3000,24,24,416,341,10401⟩
private theorem pq472_0 : plan472.DiagAudit 0 13364 34643195630259714081897984 :=
  Page.packT101_ok 2400 [
[(2400,0x1c2df9b7eaf7ba0)],
[(4800,0x204b939e99fb80)],
[(7200,0x1a7bbb4e)],
[(9600,0x1c4d3af7)],
[(7469,0x7248)],
[(5069,0x808)]] (by decide +kernel)
theorem audit472 : plan472.Audit 0 plan472.stop 34643195630259714081897984 :=
  Page.DiagAudit.done pq472_0 (by decide +kernel)

def plan475 : Page := ⟨52000,17068,277661,12,12,40796728,1643,48284,3000,25,24,416,341,10401⟩
private theorem pq475_0 : plan475.DiagAudit 0 13364 34317680110310133164620800 :=
  Page.packT101_ok 2400 [
[(2400,0x1c34f9c9eb17b9f)],
[(4800,0x208f942e9a7b7c)],
[(7200,0xe078bb42)],
[(9600,0x1c447adb)],
[(7469,0x720b)],
[(5069,0x1)]] (by decide +kernel)
theorem audit475 : plan475.Audit 0 plan475.stop 34317680110310133164620800 :=
  Page.DiagAudit.done pq475_0 (by decide +kernel)

def plan482 : Page := ⟨52000,17068,189046,29,32,40738728,1643,48284,3000,46,24,544,712,6519⟩
private theorem pq482_0 : plan482.DiagAudit 0 13364 24317113872920179484390400 :=
  Page.packT101_ok 2400 [
[(2400,0x7037e3cb9b2e9e7b3a)],
[(4800,0x1c03b8f8e7a3ae0)],
[(7200,0x1c403a42)],
[(9600,0x70ea)],
[(7469,0x1)],
[]] (by decide +kernel)
theorem audit482 : plan482.Audit 0 plan482.stop 24317113872920179484390400 :=
  Page.DiagAudit.done pq482_0 (by decide +kernel)

def plan484 : Page := ⟨52000,17068,194461,41,48,40692328,1643,48284,3000,56,24,238,427,4743⟩
private theorem pq484_0 : plan484.DiagAudit 0 13364 33114598536005862715929600 :=
  Page.packT101_ok 2400 [
[(2400,0x3806714dca1faa33b2f)],
[(4800,0xec19f92be7dfaca)],
[(7200,0xec3f7a13)],
[(9600,0x872)],
[(7469,0x1)],
[]] (by decide +kernel)
theorem audit484 : plan484.Audit 0 plan484.stop 33114598536005862715929600 :=
  Page.DiagAudit.done pq484_0 (by decide +kernel)

def plan491 : Page := ⟨52000,17068,271072,79,80,40599528,1643,48284,3000,81,24,172,427,3432⟩
private theorem pq491_0 : plan491.DiagAudit 0 13364 46165639756161020208537600 :=
  Page.packT101_ok 2400 [
[(2400,0xec047f209cbef29efafc)],
[(4800,0x3b017e2af941e77fa83)],
[(7200,0xec27f996)],
[(9600,0x1)],
[(7469,0x1)],
[]] (by decide +kernel)
theorem audit491 : plan491.Audit 0 plan491.stop 46165639756161020208537600 :=
  Page.DiagAudit.done pq491_0 (by decide +kernel)

def plan492 : Page := ⟨52000,17068,274253,81,90,49018430,1643,48284,3000,82,24,283,712,3386⟩
private theorem pq492_0 : plan492.DiagAudit 0 13364 42551856527393762701632000 :=
  Page.packT101_ok 2400 [
[(2400,0xec1638d3e5479d3e967ae1)],
[(4800,0xec1c790fe6cfa5e)],
[(7200,0x1c16b95f)],
[(9600,0x1)],
[(7469,0x1)],
[]] (by decide +kernel)
theorem audit492 : plan492.Audit 0 plan492.stop 42551856527393762701632000 :=
  Page.DiagAudit.done pq492_0 (by decide +kernel)

def plan507 : Page := ⟨37000,12145,164779,57,64,44869879,1643,48284,3000,48,24,181,380,2891⟩
private theorem pq507_0 : plan507.DiagAudit 0 9509 6791011186123784473459200 :=
  Page.packT101_ok 1400 [
[(1400,0xec26b961e8cbb07)],
[(2800,0x70b9e6b3aad)],
[(4200,0x1c39fa20)],
[(5600,0x7107)],
[(6546,0x1)],
[(5146,0x1)],
[]] (by decide +kernel)
theorem audit507 : plan507.Audit 0 plan507.stop 6791011186123784473459200 :=
  Page.DiagAudit.done pq507_0 (by decide +kernel)

def plan510 : Page := ⟨37000,12145,195141,81,90,49018430,1643,48284,3000,58,24,151,380,2410⟩
private theorem pq510_0 : plan510.DiagAudit 0 9509 7697112070019046508512000 :=
  Page.packT101_ok 1400 [
[(1400,0x7014e2ff96fe89fae5)],
[(2800,0x3b0c6e677a81)],
[(4200,0x1c2af9c9)],
[(5600,0x8a8)],
[(6546,0x1)],
[(5146,0x1)],
[]] (by decide +kernel)
theorem audit510 : plan510.Audit 0 plan510.stop 7697112070019046508512000 :=
  Page.DiagAudit.done pq510_0 (by decide +kernel)

def plan522 : Page := ⟨88021,28892,500000,11,11,36810341,5516,48752,4404,40,48,3521,2890,17605⟩
private theorem pq522_0 : plan522.DiagAudit 0 22622 560847714234754560117811200 :=
  Page.packT101_ok 3200 [
[(3200,0x1c22f9d4eb1bbb3)],
[(6400,0x713dea1bb9f)],
[(9600,0x70b6e89bb81)],
[(12800,0x1c6afb54)],
[(16000,0x23e3b0a)],
[(12893,0x7282)],
[(9693,0x934)],
[(6493,0x1)]] (by decide +kernel)
theorem audit522 : plan522.Audit 0 plan522.stop 560847714234754560117811200 :=
  Page.DiagAudit.done pq522_0 (by decide +kernel)

def plan530 : Page := ⟨88021,28892,340000,19,20,36784241,5516,48752,4404,61,48,3521,2890,17605⟩
private theorem pq530_0 : plan530.DiagAudit 0 22622 317728307980545634929408000 :=
  Page.packT101_ok 3200 [
[(3200,0x1c177961e9b3b68)],
[(6400,0xe681fb38)],
[(9600,0x810e5f3aef)],
[(12800,0x1c2c3a7b)],
[(16000,0x71b9)],
[(12893,0x84d)],
[(9693,0x1)],
[(6493,0x1)]] (by decide +kernel)
theorem audit530 : plan530.Audit 0 plan530.stop 317728307980545634929408000 :=
  Page.DiagAudit.done pq530_0 (by decide +kernel)

def plan539 : Page := ⟨88021,28892,378125,49,52,36691441,5516,48752,4404,108,48,1544,2890,7717⟩
private theorem pq539_0 : plan539.DiagAudit 0 22622 448163650616664596999347200 :=
  Page.packT101_ok 3200 [
[(3200,0x760b7c847a9c7b24)],
[(6400,0x1c163927e7f7ad7)],
[(9600,0x7052e553a60)],
[(12800,0x1c033988)],
[(16000,0x800)],
[(12893,0x1)],
[],
[]] (by decide +kernel)
theorem audit539 : plan539.Audit 0 plan539.stop 448163650616664596999347200 :=
  Page.DiagAudit.done pq539_0 (by decide +kernel)

def plan540 : Page := ⟨88021,28892,388000,53,56,36679841,5516,48752,4404,112,48,1465,2890,7321⟩
private theorem pq540_0 : plan540.DiagAudit 0 22622 481449904275210900507033600 :=
  Page.packT101_ok 3200 [
[(3200,0x760e5c8cfa9dbb23)],
[(6400,0xec1af933e80bad5)],
[(9600,0x705fe567a5c)],
[(12800,0x1c03b980)],
[(16000,0x1)],
[(12893,0x1)],
[],
[]] (by decide +kernel)
theorem audit540 : plan540.Audit 0 plan540.stop 481449904275210900507033600 :=
  Page.DiagAudit.done pq540_0 (by decide +kernel)

def plan546 : Page := ⟨88021,28892,436250,71,71,36636341,5516,48752,4404,127,48,1229,2890,6145⟩
private theorem pq546_0 : plan546.DiagAudit 0 22622 598358415875302017835545600 :=
  Page.packT101_ok 3200 [
[(3200,0x1d811716bca57aa0bb1c)],
[(6400,0xec28f955e83bacc)],
[(9600,0x3b07ce577a48)],
[(12800,0x205b966)],
[(16000,0x1)],
[(12893,0x1)],
[],
[]] (by decide +kernel)
theorem audit546 : plan546.Audit 0 plan546.stop 598358415875302017835545600 :=
  Page.DiagAudit.done pq546_0 (by decide +kernel)

def plan554 : Page := ⟨88021,28892,458846,79,79,36613141,5516,48752,4404,137,48,1162,2890,5809⟩
private theorem pq554_0 : plan554.DiagAudit 0 22622 625387311697489697945088000 :=
  Page.packT101_ok 3200 [
[(3200,0x3b0193cab789fbb11)],
[(6400,0x7009e2c3959e827abd)],
[(9600,0x3b072e52ba2d)],
[(12800,0x201b949)],
[(16000,0x1)],
[(12893,0x1)],
[],
[]] (by decide +kernel)
theorem audit554 : plan554.Audit 0 plan554.stop 625387311697489697945088000 :=
  Page.DiagAudit.done pq554_0 (by decide +kernel)

def plan563 : Page := ⟨75000,24618,438816,6,6,38936816,5516,48752,4404,32,48,3001,2462,15001⟩
private theorem pq563_0 : plan563.DiagAudit 0 19275 263419197960793802026598400 :=
  Page.packT101_ok 3200 [
[(3200,0x7167eab7baa)],
[(6400,0x85ae95bb93)],
[(9600,0x1c6d7b70)],
[(12800,0x23bfb37)],
[(11819,0x72d0)],
[(8619,0x9c4)],
[(5419,0x1)]] (by decide +kernel)
theorem audit563 : plan563.Audit 0 plan563.stop 263419197960793802026598400 :=
  Page.DiagAudit.done pq563_0 (by decide +kernel)

def plan568 : Page := ⟨75000,24618,426035,11,11,38922316,5516,48752,4404,34,48,3001,2462,15001⟩
private theorem pq568_0 : plan568.DiagAudit 0 19275 281621393112235245506764800 :=
  Page.packT101_ok 3200 [
[(3200,0x715eea8fbaf)],
[(6400,0x89be91fb95)],
[(9600,0x1c697b6c)],
[(12800,0x23afb28)],
[(11819,0x72a7)],
[(8619,0x959)],
[(5419,0x1)]] (by decide +kernel)
theorem audit568 : plan568.Audit 0 plan568.stop 281621393112235245506764800 :=
  Page.DiagAudit.done pq568_0 (by decide +kernel)

def plan572 : Page := ⟨75000,24618,323786,15,16,38907816,5516,48752,4404,45,48,3001,2462,15001⟩
private theorem pq572_0 : plan572.DiagAudit 0 19275 184950342538726597085798400 :=
  Page.packT101_ok 3200 [
[(3200,0x70ede99bb7b)],
[(6400,0x83be7c3b4a)],
[(9600,0x1c45fafc)],
[(12800,0x201fa77)],
[(11819,0x97f)],
[(8619,0x800)],
[(5419,0x1)]] (by decide +kernel)
theorem audit572 : plan572.Audit 0 plan572.stop 184950342538726597085798400 :=
  Page.DiagAudit.done pq572_0 (by decide +kernel)

def plan578 : Page := ⟨75000,24618,274792,33,40,38838216,5516,48752,4404,72,48,1666,2462,8328⟩
private theorem pq578_0 : plan578.DiagAudit 0 19275 212835956585620669715251200 :=
  Page.packT101_ok 3200 [
[(3200,0x1c1af95ce953b46)],
[(6400,0x709ae713af6)],
[(9600,0x1c38fa6c)],
[(12800,0x714b)],
[(11819,0x1)],
[(8619,0x1)],
[]] (by decide +kernel)
theorem audit578 : plan578.Audit 0 plan578.stop 212835956585620669715251200 :=
  Page.DiagAudit.done pq578_0 (by decide +kernel)

def plan581 : Page := ⟨75000,24618,334011,57,60,38780216,5516,48752,4404,97,48,1172,2462,5860⟩
private theorem pq581_0 : plan581.DiagAudit 0 19275 255531362002376852184883200 :=
  Page.packT101_ok 3200 [
[(3200,0x1d85f74947b1d)],
[(6400,0x3b0c5e6f3abc)],
[(9600,0x1c2dfa05)],
[(12800,0x8b9)],
[(11819,0x1)],
[],
[]] (by decide +kernel)
theorem audit581 : plan581.Audit 0 plan581.stop 255531362002376852184883200 :=
  Page.DiagAudit.done pq581_0 (by decide +kernel)

def plan594 : Page := ⟨52000,17068,313107,3,3,40822828,5516,48752,4404,18,48,2081,1707,10401⟩
private theorem pq594_0 : plan594.DiagAudit 0 13364 66323622109178772161126400 :=
  Page.packT101_ok 3200 [
[(3200,0x1c953bba)],
[(6400,0x263bba1)],
[(9600,0x20afb71)],
[(7469,0xafe)],
[(4269,0x1)]] (by decide +kernel)
theorem audit594 : plan594.Audit 0 plan594.stop 66323622109178772161126400 :=
  Page.DiagAudit.done pq594_0 (by decide +kernel)

def plan603 : Page := ⟨52000,17068,277661,12,12,40796728,5516,48752,4404,25,48,2081,1707,10401⟩
private theorem pq603_0 : plan603.DiagAudit 0 13364 60093634440878503611801600 :=
  Page.packT101_ok 3200 [
[(3200,0x1c87bb9f)],
[(6400,0x241fb6d)],
[(9600,0x7308)],
[(7469,0xa13)],
[(4269,0x1)]] (by decide +kernel)
theorem audit603 : plan603.Audit 0 plan603.stop 60093634440878503611801600 :=
  Page.DiagAudit.done pq603_0 (by decide +kernel)

def plan605 : Page := ⟨52000,17068,224492,15,16,40785128,5516,48752,4404,31,48,2081,1707,10401⟩
private theorem pq605_0 : plan605.DiagAudit 0 13364 45133333509531306399129600 :=
  Page.packT101_ok 3200 [
[(3200,0x1c78bb75)],
[(6400,0x22bfb25)],
[(9600,0x7289)],
[(7469,0x8f5)],
[(4269,0x1)]] (by decide +kernel)
theorem audit605 : plan605.Audit 0 plan605.stop 45133333509531306399129600 :=
  Page.DiagAudit.done pq605_0 (by decide +kernel)

def plan619 : Page := ⟨52000,17068,271072,79,80,40599528,5516,48752,4404,81,24,687,1707,3432⟩
private theorem pq619_0 : plan619.DiagAudit 0 13364 57820124760499629676953600 :=
  Page.packT101_ok 3200 [
[(3200,0xed83871dbcb6769d7af9)],
[(6400,0xec0b38dae633a45)],
[(9600,0x888)],
[(7469,0x1)],
[]] (by decide +kernel)
theorem audit619 : plan619.Audit 0 plan619.stop 57820124760499629676953600 :=
  Page.DiagAudit.done pq619_0 (by decide +kernel)

def plan623 : Page := ⟨37000,12145,222788,3,4,45043879,5516,48752,4404,13,24,1481,1215,7401⟩
private theorem pq623_0 : plan623.DiagAudit 0 9509 11280041159341660502536704 :=
  Page.packT101_ok 3200 [
[(3200,0x8f1eb0bbb1)],
[(6400,0x1c77bb80)],
[(5746,0x72f7)]] (by decide +kernel)
theorem audit623 : plan623.Audit 0 plan623.stop 11280041159341660502536704 :=
  Page.DiagAudit.done pq623_0 (by decide +kernel)
end Iris71.Geo.Radial.Quintic.Grid
end UnitQuinticGrid6

section UnitQuinticBooks1
set_option maxHeartbeats 6500000
set_option maxRecDepth 34000
namespace Iris71.Geo.Radial.Quintic.Catalog
open Atlas71.Physical.Mixed.Numeric
theorem tail75000 : depthTail 75000 24618 = 233863991549338920 := by decide +kernel
theorem drift46 : drift 75000 24618 2019925433 494200 5 901 1 15001 = 265642368307605701249768818785984 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift47 : drift 75000 24618 2019925433 472899 5 901 2 15001 = 252135600577974685264338202521318 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift48 : drift 75000 24618 2019925433 451597 5 901 3 15001 = 238628291337976012888876848781002 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift49 : drift 75000 24618 2019925433 447336 5 901 4 15001 = 234348860273209883027212817592336 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift50 : drift 75000 24618 2019925433 443076 5 901 5 15001 = 230069970718811409555579523879320 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift51 : drift 75000 24618 2019925433 438816 5 901 6 15001 = 225791081164412936083946230166304 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift52 : drift 75000 24618 2019925433 434555 5 901 7 15001 = 221511650099646806222282198977638 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift53 : drift 75000 24618 2019925433 432425 5 901 8 15001 = 218386177628356443516119728399122 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift54 : drift 75000 24618 2019925433 430295 5 901 9 15001 = 215260705157066080809957257820606 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift55 : drift 75000 24618 2019925433 428165 5 901 10 15001 = 212135232685775718103794787242090 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift56 : drift 75000 24618 2019925433 426035 5 901 11 15001 = 209009760214485355397632316663574 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift57 : drift 75000 24618 2019925433 400473 5 901 12 15001 = 193195616808270461491229316654258 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift58 : drift 75000 24618 2019925433 374911 5 901 13 15001 = 177381473402055567584826316644942 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift59 : drift 75000 24618 2019925433 349348 5 901 14 15001 = 161566788485473017288392579159976 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift60 : drift 75000 24618 2019925433 323786 5 901 15 15001 = 145752645079258123381989579150660 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift61 : drift 75000 24618 2019925433 306745 5 901 17 15001 = 132580656127661076986808961710978 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift62 : drift 75000 24618 2019925433 289704 5 901 19 15001 = 119408667176064030591628344271296 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift63 : drift 75000 24618 2019925433 272662 5 901 21 12984 = 106244628561792699364224830524596 := part850_75000_12983.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift64 : drift 75000 24618 2019925433 272662 5 901 25 10907 = 98595140444998643058061373635956 := part850_75000_10906.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift65 : drift 75000 24618 2019925433 272662 5 901 29 9403 = 91512037526551268237188379465892 := part850_75000_9402.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift66 : drift 75000 24618 2019925433 274792 5 901 33 8328 = 86170221647538851816630591793828 := part850_75000_8327.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift67 : drift 75000 24618 2019925433 280473 5 901 41 6841 = 77860549081838250703148041242432 := part850_75000_6840.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift68 : drift 75000 24618 2019925433 322189 5 901 49 6576 = 87131758711792584836079593091504 := part850_75000_6575.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift69 : drift 75000 24618 2019925433 334011 5 901 57 5860 = 83474365479157694960442072415566 := part850_75000_5859.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift70 : drift 75000 24618 2019925433 339763 5 901 61 5570 = 81908538805836013171607007183696 := part850_75000_5569.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift71 : drift 75000 24618 2019925433 352544 5 901 65 5424 = 83377466632168443228755278914984 := part850_75000_5423.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift72 : drift 75000 24618 2019925433 365325 5 901 69 5295 = 84898657398070543421801539096488 := part850_75000_5294.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift73 : drift 75000 24618 2019925433 377204 5 901 73 5168 = 86106922293526234266683443438728 := part850_75000_5167.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift74 : drift 75000 24618 2019925433 381793 5 901 75 5091 = 86198112269271094493790342764298 := part850_75000_5090.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift75 : drift 75000 24618 2019925433 386381 5 901 77 5018 = 86308046637391207662903638500512 := part850_75000_5017.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift76 : drift 75000 24618 2019925433 390969 5 901 79 4949 = 86435948041979622617690376914970 := part850_75000_4948.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift77 : drift 75000 24618 2019925433 393262 5 901 80 4916 = 86505909966411915490119441435924 := part850_75000_4915.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift78 : drift 75000 24618 2019925433 395557 5 901 81 4884 = 86580733570193553990817427825082 := part850_75000_4883.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift79 : drift 75000 24618 2019925433 420070 5 901 91 4617 = 88106875394966505975417714018804 := part850_75000_4616.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
def b174 : Book := ⟨Grid.plan174,x75000_54946,4105,2019925433,901,3000,970,737,69,830,265642368307605701249768818785984,233863991549338920,158762667120152474235610000⟩
theorem c174 : b174.Checked := ⟨valid75000_54946,Grid.audit174,drift46,tail75000,by decide +kernel⟩
def b175 : Book := ⟨Grid.plan175,x75000_54946,4105,2019925433,901,3000,970,737,69,830,252135600577974685264338202521318,233863991549338920,140817383465189846682891600⟩
theorem c175 : b175.Checked := ⟨valid75000_54946,Grid.audit175,drift47,tail75000,by decide +kernel⟩
def b176 : Book := ⟨Grid.plan176,x75000_54946,4105,2019925433,901,3000,970,737,69,830,238628291337976012888876848781002,233863991549338920,126394937617723082929880400⟩
theorem c176 : b176.Checked := ⟨valid75000_54946,Grid.audit176,drift48,tail75000,by decide +kernel⟩
def b177 : Book := ⟨Grid.plan177,x75000_54946,4105,2019925433,901,3000,970,737,69,830,234348860273209883027212817592336,233863991549338920,125492279346182433184272000⟩
theorem c177 : b177.Checked := ⟨valid75000_54946,Grid.audit177,drift49,tail75000,by decide +kernel⟩
def b178 : Book := ⟨Grid.plan178,x75000_54946,4105,2019925433,901,3000,970,737,69,830,230069970718811409555579523879320,233863991549338920,121025047143953216951399664⟩
theorem c178 : b178.Checked := ⟨valid75000_54946,Grid.audit178,drift50,tail75000,by decide +kernel⟩
def b179 : Book := ⟨Grid.plan179,x75000_54946,4105,2019925433,901,3000,970,737,69,830,225791081164412936083946230166304,233863991549338920,116482902233574444818108928⟩
theorem c179 : b179.Checked := ⟨valid75000_54946,Grid.audit179,drift51,tail75000,by decide +kernel⟩
def b180 : Book := ⟨Grid.plan180,x75000_54946,4105,2019925433,901,3000,970,737,69,830,221511650099646806222282198977638,233863991549338920,114452883028091444150373840⟩
theorem c180 : b180.Checked := ⟨valid75000_54946,Grid.audit180,drift52,tail75000,by decide +kernel⟩
def b181 : Book := ⟨Grid.plan181,x75000_54946,4105,2019925433,901,3000,970,737,69,830,218386177628356443516119728399122,233863991549338920,119430079757078087232979920⟩
theorem c181 : b181.Checked := ⟨valid75000_54946,Grid.audit181,drift53,tail75000,by decide +kernel⟩
def b182 : Book := ⟨Grid.plan182,x75000_54946,4105,2019925433,901,3000,970,737,69,830,215260705157066080809957257820606,233863991549338920,126608361515485153681372800⟩
theorem c182 : b182.Checked := ⟨valid75000_54946,Grid.audit182,drift54,tail75000,by decide +kernel⟩
def b183 : Book := ⟨Grid.plan183,x75000_54946,4105,2019925433,901,3000,970,737,69,830,212135232685775718103794787242090,233863991549338920,132206035235472173504390400⟩
theorem c183 : b183.Checked := ⟨valid75000_54946,Grid.audit183,drift55,tail75000,by decide +kernel⟩
def b184 : Book := ⟨Grid.plan184,x75000_54946,4105,2019925433,901,3000,970,737,69,830,209009760214485355397632316663574,233863991549338920,138160554021971201701478400⟩
theorem c184 : b184.Checked := ⟨valid75000_54946,Grid.audit184,drift56,tail75000,by decide +kernel⟩
def b185 : Book := ⟨Grid.plan185,x75000_54946,4105,2019925433,901,3000,970,737,69,830,193195616808270461491229316654258,233863991549338920,119222302696329386501505600⟩
theorem c185 : b185.Checked := ⟨valid75000_54946,Grid.audit185,drift57,tail75000,by decide +kernel⟩
def b186 : Book := ⟨Grid.plan186,x75000_54946,4105,2019925433,901,3000,970,737,69,830,177381473402055567584826316644942,233863991549338920,105967515877921290425750400⟩
theorem c186 : b186.Checked := ⟨valid75000_54946,Grid.audit186,drift58,tail75000,by decide +kernel⟩
def b187 : Book := ⟨Grid.plan187,x75000_54946,4105,2019925433,901,3000,970,737,69,830,161566788485473017288392579159976,233863991549338920,92308436291751977251814400⟩
theorem c187 : b187.Checked := ⟨valid75000_54946,Grid.audit187,drift59,tail75000,by decide +kernel⟩
def b188 : Book := ⟨Grid.plan188,x75000_54946,4105,2019925433,901,3000,970,737,69,830,145752645079258123381989579150660,233863991549338920,81903557924509611053232000⟩
theorem c188 : b188.Checked := ⟨valid75000_54946,Grid.audit188,drift60,tail75000,by decide +kernel⟩
def b189 : Book := ⟨Grid.plan189,x75000_54946,4105,2019925433,901,3000,970,737,69,830,132580656127661076986808961710978,233863991549338920,78692591550828061084420800⟩
theorem c189 : b189.Checked := ⟨valid75000_54946,Grid.audit189,drift61,tail75000,by decide +kernel⟩
def b190 : Book := ⟨Grid.plan190,x75000_54946,4105,2019925433,901,3000,970,737,69,830,119408667176064030591628344271296,233863991549338920,74987368711563497673916800⟩
theorem c190 : b190.Checked := ⟨valid75000_54946,Grid.audit190,drift62,tail75000,by decide +kernel⟩
def b191 : Book := ⟨Grid.plan191,x75000_54946,4105,2019925433,901,3000,970,737,69,830,106244628561792699364224830524596,233863991549338920,80142749484449319340272000⟩
theorem c191 : b191.Checked := ⟨valid75000_54946,Grid.audit191,drift63,tail75000,by decide +kernel⟩
def b192 : Book := ⟨Grid.plan192,x75000_54946,4105,2019925433,901,3000,970,737,69,830,98595140444998643058061373635956,233863991549338920,92025034020678698863795200⟩
theorem c192 : b192.Checked := ⟨valid75000_54946,Grid.audit192,drift64,tail75000,by decide +kernel⟩
def b193 : Book := ⟨Grid.plan193,x75000_54946,4105,2019925433,901,3000,970,737,69,830,91512037526551268237188379465892,233863991549338920,104849133414756862217472000⟩
theorem c193 : b193.Checked := ⟨valid75000_54946,Grid.audit193,drift65,tail75000,by decide +kernel⟩
def b194 : Book := ⟨Grid.plan194,x75000_54946,4105,2019925433,901,3000,970,737,69,830,86170221647538851816630591793828,233863991549338920,113514874458788086369075200⟩
theorem c194 : b194.Checked := ⟨valid75000_54946,Grid.audit194,drift66,tail75000,by decide +kernel⟩
def b195 : Book := ⟨Grid.plan195,x75000_54946,4105,2019925433,901,3000,970,737,69,830,77860549081838250703148041242432,233863991549338920,134225568192498361190899200⟩
theorem c195 : b195.Checked := ⟨valid75000_54946,Grid.audit195,drift67,tail75000,by decide +kernel⟩
def b196 : Book := ⟨Grid.plan196,x75000_54946,4105,2019925433,901,3000,970,737,69,830,87131758711792584836079593091504,233863991549338920,146535099235599472772544000⟩
theorem c196 : b196.Checked := ⟨valid75000_54946,Grid.audit196,drift68,tail75000,by decide +kernel⟩
def b197 : Book := ⟨Grid.plan197,x75000_54946,4105,2019925433,901,3000,970,737,69,830,83474365479157694960442072415566,233863991549338920,167736948529102732928102400⟩
theorem c197 : b197.Checked := ⟨valid75000_54946,Grid.audit197,drift69,tail75000,by decide +kernel⟩
def b198 : Book := ⟨Grid.plan198,x75000_54946,4105,2019925433,901,3000,970,737,69,830,81908538805836013171607007183696,233863991549338920,170376391703305176244243200⟩
theorem c198 : b198.Checked := ⟨valid75000_54946,Grid.audit198,drift70,tail75000,by decide +kernel⟩
def b199 : Book := ⟨Grid.plan199,x75000_54946,4105,2019925433,901,3000,970,737,69,830,83377466632168443228755278914984,233863991549338920,183552389038453072191206400⟩
theorem c199 : b199.Checked := ⟨valid75000_54946,Grid.audit199,drift71,tail75000,by decide +kernel⟩
def b200 : Book := ⟨Grid.plan200,x75000_54946,4105,2019925433,901,3000,970,737,69,830,84898657398070543421801539096488,233863991549338920,186995929337178297664204800⟩
theorem c200 : b200.Checked := ⟨valid75000_54946,Grid.audit200,drift72,tail75000,by decide +kernel⟩
def b201 : Book := ⟨Grid.plan201,x75000_54946,4105,2019925433,901,3000,970,737,69,830,86106922293526234266683443438728,233863991549338920,186966304227655575585984000⟩
theorem c201 : b201.Checked := ⟨valid75000_54946,Grid.audit201,drift73,tail75000,by decide +kernel⟩
def b202 : Book := ⟨Grid.plan202,x75000_54946,4105,2019925433,901,3000,970,737,69,830,86198112269271094493790342764298,233863991549338920,189653469104595553715923200⟩
theorem c202 : b202.Checked := ⟨valid75000_54946,Grid.audit202,drift74,tail75000,by decide +kernel⟩
def b203 : Book := ⟨Grid.plan203,x75000_54946,4105,2019925433,901,3000,970,737,69,830,86308046637391207662903638500512,233863991549338920,192330818942413884083107200⟩
theorem c203 : b203.Checked := ⟨valid75000_54946,Grid.audit203,drift75,tail75000,by decide +kernel⟩
def b204 : Book := ⟨Grid.plan204,x75000_54946,4105,2019925433,901,3000,970,737,69,830,86435948041979622617690376914970,233863991549338920,185592900512710151642304000⟩
theorem c204 : b204.Checked := ⟨valid75000_54946,Grid.audit204,drift76,tail75000,by decide +kernel⟩
def b205 : Book := ⟨Grid.plan205,x75000_54946,4105,2019925433,901,3000,970,737,69,830,86505909966411915490119441435924,233863991549338920,187005633635605314218918400⟩
theorem c205 : b205.Checked := ⟨valid75000_54946,Grid.audit205,drift77,tail75000,by decide +kernel⟩
def b206 : Book := ⟨Grid.plan206,x75000_54946,4105,2019925433,901,3000,970,737,69,1050,86580733570193553990817427825082,233863991549338920,189536083896616811062732800⟩
theorem c206 : b206.Checked := ⟨valid75000_54946,Grid.audit206,drift78,tail75000,by decide +kernel⟩
def b207 : Book := ⟨Grid.plan207,x75000_54946,4105,2019925433,901,3000,970,737,69,1050,88106875394966505975417714018804,233863991549338920,195832036583136055227801600⟩
theorem c207 : b207.Checked := ⟨valid75000_54946,Grid.audit207,drift79,tail75000,by decide +kernel⟩
theorem col1_1 : Column 970 1165 737 69 830 901 3000 :=
  ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c174) (Row.single c175)) (Row.extend 3 (Row.single c176) (Row.single c177))) (Row.extend 6 (Row.extend 5 (Row.single c178) (Row.single c179)) (Row.extend 7 (Row.single c180) (Row.single c181)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c182) (Row.single c183)) (Row.extend 11 (Row.single c184) (Row.single c185))) (Row.extend 14 (Row.extend 13 (Row.single c186) (Row.single c187)) (Row.extend 16 (Row.single c188) (Row.single c189))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single c190) (Row.single c191)) (Row.extend 28 (Row.single c192) (Row.single c193))) (Row.extend 48 (Row.extend 40 (Row.single c194) (Row.single c195)) (Row.extend 56 (Row.single c196) (Row.single c197)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single c198) (Row.single c199)) (Row.extend 72 (Row.single c200) (Row.single c201))) (Row.extend 78 (Row.extend 76 (Row.single c202) (Row.single c203)) (Row.extend 79 (Row.single c204) (Row.single c205)))))),
   (Row.extend 90 (Row.single c206) (Row.single c207))⟩
def b302 : Book := ⟨Grid.plan302,x75000_54946,4105,2019925433,901,3000,970,0,99,830,265642368307605701249768818785984,233863991549338920,184816564035678053797752000⟩
theorem c302 : b302.Checked := ⟨valid75000_54946,Grid.audit302,drift46,tail75000,by decide +kernel⟩
def b303 : Book := ⟨Grid.plan303,x75000_54946,4105,2019925433,901,3000,970,0,99,830,252135600577974685264338202521318,233863991549338920,162509312430256617565747200⟩
theorem c303 : b303.Checked := ⟨valid75000_54946,Grid.audit303,drift47,tail75000,by decide +kernel⟩
def b304 : Book := ⟨Grid.plan304,x75000_54946,4105,2019925433,901,3000,970,0,99,830,238628291337976012888876848781002,233863991549338920,146672364740918217612811200⟩
theorem c304 : b304.Checked := ⟨valid75000_54946,Grid.audit304,drift48,tail75000,by decide +kernel⟩
def b305 : Book := ⟨Grid.plan305,x75000_54946,4105,2019925433,901,3000,970,0,99,830,234348860273209883027212817592336,233863991549338920,150830065177917973925601600⟩
theorem c305 : b305.Checked := ⟨valid75000_54946,Grid.audit305,drift49,tail75000,by decide +kernel⟩
def b306 : Book := ⟨Grid.plan306,x75000_54946,4105,2019925433,901,3000,970,0,99,830,230069970718811409555579523879320,233863991549338920,145517673222956030929272576⟩
theorem c306 : b306.Checked := ⟨valid75000_54946,Grid.audit306,drift50,tail75000,by decide +kernel⟩
def b307 : Book := ⟨Grid.plan307,x75000_54946,4105,2019925433,901,3000,970,0,99,830,225791081164412936083946230166304,233863991549338920,140330224284594260296448736⟩
theorem c307 : b307.Checked := ⟨valid75000_54946,Grid.audit307,drift51,tail75000,by decide +kernel⟩
def b308 : Book := ⟨Grid.plan308,x75000_54946,4105,2019925433,901,3000,970,0,99,830,221511650099646806222282198977638,233863991549338920,135361284759166489763424768⟩
theorem c308 : b308.Checked := ⟨valid75000_54946,Grid.audit308,drift52,tail75000,by decide +kernel⟩
def b309 : Book := ⟨Grid.plan309,x75000_54946,4105,2019925433,901,3000,970,0,99,830,218386177628356443516119728399122,233863991549338920,140837592002736992936409072⟩
theorem c309 : b309.Checked := ⟨valid75000_54946,Grid.audit309,drift53,tail75000,by decide +kernel⟩
def b310 : Book := ⟨Grid.plan310,x75000_54946,4105,2019925433,901,3000,970,0,99,830,215260705157066080809957257820606,233863991549338920,146486483496591775714183968⟩
theorem c310 : b310.Checked := ⟨valid75000_54946,Grid.audit310,drift54,tail75000,by decide +kernel⟩
def b311 : Book := ⟨Grid.plan311,x75000_54946,4105,2019925433,901,3000,970,0,99,830,212135232685775718103794787242090,233863991549338920,152173647979156559254556160⟩
theorem c311 : b311.Checked := ⟨valid75000_54946,Grid.audit311,drift55,tail75000,by decide +kernel⟩
def b312 : Book := ⟨Grid.plan312,x75000_54946,4105,2019925433,901,3000,970,0,99,830,209009760214485355397632316663574,233863991549338920,158092454851487299822560192⟩
theorem c312 : b312.Checked := ⟨valid75000_54946,Grid.audit312,drift56,tail75000,by decide +kernel⟩
def b313 : Book := ⟨Grid.plan313,x75000_54946,4105,2019925433,901,3000,970,0,99,830,193195616808270461491229316654258,233863991549338920,140434719025510464603911808⟩
theorem c313 : b313.Checked := ⟨valid75000_54946,Grid.audit313,drift57,tail75000,by decide +kernel⟩
def b314 : Book := ⟨Grid.plan314,x75000_54946,4105,2019925433,901,3000,970,0,99,830,177381473402055567584826316644942,233863991549338920,128922526398870592873900800⟩
theorem c314 : b314.Checked := ⟨valid75000_54946,Grid.audit314,drift58,tail75000,by decide +kernel⟩
def b315 : Book := ⟨Grid.plan315,x75000_54946,4105,2019925433,901,3000,970,0,99,830,161566788485473017288392579159976,233863991549338920,108619444767004623594777600⟩
theorem c315 : b315.Checked := ⟨valid75000_54946,Grid.audit315,drift59,tail75000,by decide +kernel⟩
def b316 : Book := ⟨Grid.plan316,x75000_54946,4105,2019925433,901,3000,970,0,99,830,145752645079258123381989579150660,233863991549338920,96473562659345037277840896⟩
theorem c316 : b316.Checked := ⟨valid75000_54946,Grid.audit316,drift60,tail75000,by decide +kernel⟩
def b317 : Book := ⟨Grid.plan317,x75000_54946,4105,2019925433,901,3000,970,0,99,830,132580656127661076986808961710978,233863991549338920,92457920413348907480515200⟩
theorem c317 : b317.Checked := ⟨valid75000_54946,Grid.audit317,drift61,tail75000,by decide +kernel⟩
def b318 : Book := ⟨Grid.plan318,x75000_54946,4105,2019925433,901,3000,970,0,99,830,119408667176064030591628344271296,233863991549338920,93300457379673634771910400⟩
theorem c318 : b318.Checked := ⟨valid75000_54946,Grid.audit318,drift62,tail75000,by decide +kernel⟩
def b319 : Book := ⟨Grid.plan319,x75000_54946,4105,2019925433,901,3000,970,0,99,830,106244628561792699364224830524596,233863991549338920,92266032098169557604345600⟩
theorem c319 : b319.Checked := ⟨valid75000_54946,Grid.audit319,drift63,tail75000,by decide +kernel⟩
def b320 : Book := ⟨Grid.plan320,x75000_54946,4105,2019925433,901,3000,970,0,99,830,98595140444998643058061373635956,233863991549338920,101147128056478165094380800⟩
theorem c320 : b320.Checked := ⟨valid75000_54946,Grid.audit320,drift64,tail75000,by decide +kernel⟩
def b321 : Book := ⟨Grid.plan321,x75000_54946,4105,2019925433,901,3000,970,0,99,830,91512037526551268237188379465892,233863991549338920,115067688492242761405286400⟩
theorem c321 : b321.Checked := ⟨valid75000_54946,Grid.audit321,drift65,tail75000,by decide +kernel⟩
def b322 : Book := ⟨Grid.plan322,x75000_54946,4105,2019925433,901,3000,970,0,99,830,86170221647538851816630591793828,233863991549338920,118692936542510835651686400⟩
theorem c322 : b322.Checked := ⟨valid75000_54946,Grid.audit322,drift66,tail75000,by decide +kernel⟩
def b323 : Book := ⟨Grid.plan323,x75000_54946,4105,2019925433,901,3000,970,0,99,830,77860549081838250703148041242432,233863991549338920,142627301447209670342880000⟩
theorem c323 : b323.Checked := ⟨valid75000_54946,Grid.audit323,drift67,tail75000,by decide +kernel⟩
def b324 : Book := ⟨Grid.plan324,x75000_54946,4105,2019925433,901,3000,970,0,99,830,87131758711792584836079593091504,233863991549338920,153201013291566304101504000⟩
theorem c324 : b324.Checked := ⟨valid75000_54946,Grid.audit324,drift68,tail75000,by decide +kernel⟩
def b325 : Book := ⟨Grid.plan325,x75000_54946,4105,2019925433,901,3000,970,0,99,830,83474365479157694960442072415566,233863991549338920,175214064750845765937408000⟩
theorem c325 : b325.Checked := ⟨valid75000_54946,Grid.audit325,drift69,tail75000,by decide +kernel⟩
def b326 : Book := ⟨Grid.plan326,x75000_54946,4105,2019925433,901,3000,970,0,99,830,81908538805836013171607007183696,233863991549338920,172494973489528670557852800⟩
theorem c326 : b326.Checked := ⟨valid75000_54946,Grid.audit326,drift70,tail75000,by decide +kernel⟩
def b327 : Book := ⟨Grid.plan327,x75000_54946,4105,2019925433,901,3000,970,0,99,830,83377466632168443228755278914984,233863991549338920,186078529127891231140032000⟩
theorem c327 : b327.Checked := ⟨valid75000_54946,Grid.audit327,drift71,tail75000,by decide +kernel⟩
def b328 : Book := ⟨Grid.plan328,x75000_54946,4105,2019925433,901,3000,970,0,99,830,84898657398070543421801539096488,233863991549338920,189469469025689628796963200⟩
theorem c328 : b328.Checked := ⟨valid75000_54946,Grid.audit328,drift72,tail75000,by decide +kernel⟩
def b329 : Book := ⟨Grid.plan329,x75000_54946,4105,2019925433,901,3000,970,0,99,830,86106922293526234266683443438728,233863991549338920,189542620113642528507417600⟩
theorem c329 : b329.Checked := ⟨valid75000_54946,Grid.audit329,drift73,tail75000,by decide +kernel⟩
def b330 : Book := ⟨Grid.plan330,x75000_54946,4105,2019925433,901,3000,970,0,99,830,86198112269271094493790342764298,233863991549338920,192259042580887263994320000⟩
theorem c330 : b330.Checked := ⟨valid75000_54946,Grid.audit330,drift74,tail75000,by decide +kernel⟩
def b331 : Book := ⟨Grid.plan331,x75000_54946,4105,2019925433,901,3000,970,0,99,830,86308046637391207662903638500512,233863991549338920,194973062905898798338886400⟩
theorem c331 : b331.Checked := ⟨valid75000_54946,Grid.audit331,drift75,tail75000,by decide +kernel⟩
def b332 : Book := ⟨Grid.plan332,x75000_54946,4105,2019925433,901,3000,970,0,99,830,86435948041979622617690376914970,233863991549338920,188247522783847168731456000⟩
theorem c332 : b332.Checked := ⟨valid75000_54946,Grid.audit332,drift76,tail75000,by decide +kernel⟩
def b333 : Book := ⟨Grid.plan333,x75000_54946,4105,2019925433,901,3000,970,0,99,830,86505909966411915490119441435924,233863991549338920,189633021145033628553638400⟩
theorem c333 : b333.Checked := ⟨valid75000_54946,Grid.audit333,drift77,tail75000,by decide +kernel⟩
def b334 : Book := ⟨Grid.plan334,x75000_54946,4105,2019925433,901,3000,970,0,99,1050,86580733570193553990817427825082,233863991549338920,196801316260474608610502400⟩
theorem c334 : b334.Checked := ⟨valid75000_54946,Grid.audit334,drift78,tail75000,by decide +kernel⟩
def b335 : Book := ⟨Grid.plan335,x75000_54946,4105,2019925433,901,3000,970,0,99,1050,88106875394966505975417714018804,233863991549338920,201867623072831697119308800⟩
theorem c335 : b335.Checked := ⟨valid75000_54946,Grid.audit335,drift79,tail75000,by decide +kernel⟩
theorem col1_2 : Column 970 1165 0 99 830 901 3000 :=
  ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c302) (Row.single c303)) (Row.extend 3 (Row.single c304) (Row.single c305))) (Row.extend 6 (Row.extend 5 (Row.single c306) (Row.single c307)) (Row.extend 7 (Row.single c308) (Row.single c309)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c310) (Row.single c311)) (Row.extend 11 (Row.single c312) (Row.single c313))) (Row.extend 14 (Row.extend 13 (Row.single c314) (Row.single c315)) (Row.extend 16 (Row.single c316) (Row.single c317))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single c318) (Row.single c319)) (Row.extend 28 (Row.single c320) (Row.single c321))) (Row.extend 48 (Row.extend 40 (Row.single c322) (Row.single c323)) (Row.extend 56 (Row.single c324) (Row.single c325)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single c326) (Row.single c327)) (Row.extend 72 (Row.single c328) (Row.single c329))) (Row.extend 78 (Row.extend 76 (Row.single c330) (Row.single c331)) (Row.extend 79 (Row.single c332) (Row.single c333)))))),
   (Row.extend 90 (Row.single c334) (Row.single c335))⟩
def b430 : Book := ⟨Grid.plan430,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,265642368307605701249768818785984,233863991549338920,247768595055234369726873600⟩
theorem c430 : b430.Checked := ⟨valid75000_54947,Grid.audit430,drift46,tail75000,by decide +kernel⟩
def b431 : Book := ⟨Grid.plan431,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,252135600577974685264338202521318,233863991549338920,220946855905000930275532800⟩
theorem c431 : b431.Checked := ⟨valid75000_54947,Grid.audit431,drift47,tail75000,by decide +kernel⟩
def b432 : Book := ⟨Grid.plan432,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,238628291337976012888876848781002,233863991549338920,201821819083414305232896000⟩
theorem c432 : b432.Checked := ⟨valid75000_54947,Grid.audit432,drift48,tail75000,by decide +kernel⟩
def b433 : Book := ⟨Grid.plan433,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,234348860273209883027212817592336,233863991549338920,201623322429710428439347200⟩
theorem c433 : b433.Checked := ⟨valid75000_54947,Grid.audit433,drift49,tail75000,by decide +kernel⟩
def b434 : Book := ⟨Grid.plan434,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,230069970718811409555579523879320,233863991549338920,189812796745261917241804800⟩
theorem c434 : b434.Checked := ⟨valid75000_54947,Grid.audit434,drift50,tail75000,by decide +kernel⟩
def b435 : Book := ⟨Grid.plan435,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,225791081164412936083946230166304,233863991549338920,184097324369139833700249600⟩
theorem c435 : b435.Checked := ⟨valid75000_54947,Grid.audit435,drift51,tail75000,by decide +kernel⟩
def b436 : Book := ⟨Grid.plan436,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,221511650099646806222282198977638,233863991549338920,178450293923142686381260800⟩
theorem c436 : b436.Checked := ⟨valid75000_54947,Grid.audit436,drift52,tail75000,by decide +kernel⟩
def b437 : Book := ⟨Grid.plan437,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,218386177628356443516119728399122,233863991549338920,185464903529315672481792000⟩
theorem c437 : b437.Checked := ⟨valid75000_54947,Grid.audit437,drift53,tail75000,by decide +kernel⟩
def b438 : Book := ⟨Grid.plan438,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,215260705157066080809957257820606,233863991549338920,192548340912380894298624000⟩
theorem c438 : b438.Checked := ⟨valid75000_54947,Grid.audit438,drift54,tail75000,by decide +kernel⟩
def b439 : Book := ⟨Grid.plan439,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,212135232685775718103794787242090,233863991549338920,199723449492241312381132800⟩
theorem c439 : b439.Checked := ⟨valid75000_54947,Grid.audit439,drift55,tail75000,by decide +kernel⟩
def b440 : Book := ⟨Grid.plan440,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,209009760214485355397632316663574,233863991549338920,207078333191668431949824000⟩
theorem c440 : b440.Checked := ⟨valid75000_54947,Grid.audit440,drift56,tail75000,by decide +kernel⟩
def b441 : Book := ⟨Grid.plan441,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,193195616808270461491229316654258,233863991549338920,181945074873742188810700800⟩
theorem c441 : b441.Checked := ⟨valid75000_54947,Grid.audit441,drift57,tail75000,by decide +kernel⟩
def b442 : Book := ⟨Grid.plan442,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,177381473402055567584826316644942,233863991549338920,164046269118880654205337600⟩
theorem c442 : b442.Checked := ⟨valid75000_54947,Grid.audit442,drift58,tail75000,by decide +kernel⟩
def b443 : Book := ⟨Grid.plan443,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,161566788485473017288392579159976,233863991549338920,138569289981470473690214400⟩
theorem c443 : b443.Checked := ⟨valid75000_54947,Grid.audit443,drift59,tail75000,by decide +kernel⟩
def b444 : Book := ⟨Grid.plan444,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,145752645079258123381989579150660,233863991549338920,131767368987844271862067200⟩
theorem c444 : b444.Checked := ⟨valid75000_54947,Grid.audit444,drift60,tail75000,by decide +kernel⟩
def b445 : Book := ⟨Grid.plan445,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,132580656127661076986808961710978,233863991549338920,121620939791999669619302400⟩
theorem c445 : b445.Checked := ⟨valid75000_54947,Grid.audit445,drift61,tail75000,by decide +kernel⟩
def b446 : Book := ⟨Grid.plan446,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,119408667176064030591628344271296,233863991549338920,116143391265819494822092800⟩
theorem c446 : b446.Checked := ⟨valid75000_54947,Grid.audit446,drift62,tail75000,by decide +kernel⟩
def b447 : Book := ⟨Grid.plan447,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,106244628561792699364224830524596,233863991549338920,124464395896066610992435200⟩
theorem c447 : b447.Checked := ⟨valid75000_54947,Grid.audit447,drift63,tail75000,by decide +kernel⟩
def b448 : Book := ⟨Grid.plan448,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,98595140444998643058061373635956,233863991549338920,156334284308572528932864000⟩
theorem c448 : b448.Checked := ⟨valid75000_54947,Grid.audit448,drift64,tail75000,by decide +kernel⟩
def b449 : Book := ⟨Grid.plan449,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,91512037526551268237188379465892,233863991549338920,179766122982593859106713600⟩
theorem c449 : b449.Checked := ⟨valid75000_54947,Grid.audit449,drift65,tail75000,by decide +kernel⟩
def b450 : Book := ⟨Grid.plan450,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,86170221647538851816630591793828,233863991549338920,189911554921463840969932800⟩
theorem c450 : b450.Checked := ⟨valid75000_54947,Grid.audit450,drift66,tail75000,by decide +kernel⟩
def b451 : Book := ⟨Grid.plan451,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,77860549081838250703148041242432,233863991549338920,212402960978804536650163200⟩
theorem c451 : b451.Checked := ⟨valid75000_54947,Grid.audit451,drift67,tail75000,by decide +kernel⟩
def b452 : Book := ⟨Grid.plan452,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,87131758711792584836079593091504,233863991549338920,225763344574735979426457600⟩
theorem c452 : b452.Checked := ⟨valid75000_54947,Grid.audit452,drift68,tail75000,by decide +kernel⟩
def b453 : Book := ⟨Grid.plan453,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,83474365479157694960442072415566,233863991549338920,271975665909632233046630400⟩
theorem c453 : b453.Checked := ⟨valid75000_54947,Grid.audit453,drift69,tail75000,by decide +kernel⟩
def b454 : Book := ⟨Grid.plan454,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,81908538805836013171607007183696,233863991549338920,283466575469169911956992000⟩
theorem c454 : b454.Checked := ⟨valid75000_54947,Grid.audit454,drift70,tail75000,by decide +kernel⟩
def b455 : Book := ⟨Grid.plan455,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,83377466632168443228755278914984,233863991549338920,298612221972717171480576000⟩
theorem c455 : b455.Checked := ⟨valid75000_54947,Grid.audit455,drift71,tail75000,by decide +kernel⟩
def b456 : Book := ⟨Grid.plan456,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,84898657398070543421801539096488,233863991549338920,305286054843043915466649600⟩
theorem c456 : b456.Checked := ⟨valid75000_54947,Grid.audit456,drift72,tail75000,by decide +kernel⟩
def b457 : Book := ⟨Grid.plan457,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,86106922293526234266683443438728,233863991549338920,311970986633056311811276800⟩
theorem c457 : b457.Checked := ⟨valid75000_54947,Grid.audit457,drift73,tail75000,by decide +kernel⟩
def b458 : Book := ⟨Grid.plan458,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,86198112269271094493790342764298,233863991549338920,316926167128911031064064000⟩
theorem c458 : b458.Checked := ⟨valid75000_54947,Grid.audit458,drift74,tail75000,by decide +kernel⟩
def b459 : Book := ⟨Grid.plan459,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,86308046637391207662903638500512,233863991549338920,317334583199675054379110400⟩
theorem c459 : b459.Checked := ⟨valid75000_54947,Grid.audit459,drift75,tail75000,by decide +kernel⟩
def b460 : Book := ⟨Grid.plan460,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,86435948041979622617690376914970,233863991549338920,313356579416874440301772800⟩
theorem c460 : b460.Checked := ⟨valid75000_54947,Grid.audit460,drift76,tail75000,by decide +kernel⟩
def b461 : Book := ⟨Grid.plan461,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,86505909966411915490119441435924,233863991549338920,315919474180236020875468800⟩
theorem c461 : b461.Checked := ⟨valid75000_54947,Grid.audit461,drift77,tail75000,by decide +kernel⟩
def b462 : Book := ⟨Grid.plan462,x75000_54947,4079,2019925433,901,3000,1000,0,0,1050,86580733570193553990817427825082,233863991549338920,289434409295354300452761600⟩
theorem c462 : b462.Checked := ⟨valid75000_54947,Grid.audit462,drift78,tail75000,by decide +kernel⟩
def b463 : Book := ⟨Grid.plan463,x75000_54947,4079,2019925433,901,3000,1000,0,0,1050,88106875394966505975417714018804,233863991549338920,316199867171906339385139200⟩
theorem c463 : b463.Checked := ⟨valid75000_54947,Grid.audit463,drift79,tail75000,by decide +kernel⟩
theorem col1_3 : Column 1000 1643 0 0 830 901 3000 :=
  ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c430) (Row.single c431)) (Row.extend 3 (Row.single c432) (Row.single c433))) (Row.extend 6 (Row.extend 5 (Row.single c434) (Row.single c435)) (Row.extend 7 (Row.single c436) (Row.single c437)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c438) (Row.single c439)) (Row.extend 11 (Row.single c440) (Row.single c441))) (Row.extend 14 (Row.extend 13 (Row.single c442) (Row.single c443)) (Row.extend 16 (Row.single c444) (Row.single c445))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single c446) (Row.single c447)) (Row.extend 28 (Row.single c448) (Row.single c449))) (Row.extend 48 (Row.extend 40 (Row.single c450) (Row.single c451)) (Row.extend 56 (Row.single c452) (Row.single c453)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single c454) (Row.single c455)) (Row.extend 72 (Row.single c456) (Row.single c457))) (Row.extend 78 (Row.extend 76 (Row.single c458) (Row.single c459)) (Row.extend 79 (Row.single c460) (Row.single c461)))))),
   (Row.extend 90 (Row.single c462) (Row.single c463))⟩
def b558 : Book := ⟨Grid.plan558,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,265642368307605701249768818785984,233863991549338920,343594854247663981040947200⟩
theorem c558 : b558.Checked := ⟨valid75000_54962,Grid.audit558,drift46,tail75000,by decide +kernel⟩
def b559 : Book := ⟨Grid.plan559,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,252135600577974685264338202521318,233863991549338920,312282532783950278472806400⟩
theorem c559 : b559.Checked := ⟨valid75000_54962,Grid.audit559,drift47,tail75000,by decide +kernel⟩
def b560 : Book := ⟨Grid.plan560,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,238628291337976012888876848781002,233863991549338920,288866172981019270270771200⟩
theorem c560 : b560.Checked := ⟨valid75000_54962,Grid.audit560,drift48,tail75000,by decide +kernel⟩
def b561 : Book := ⟨Grid.plan561,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,234348860273209883027212817592336,233863991549338920,287236213182536398605926400⟩
theorem c561 : b561.Checked := ⟨valid75000_54962,Grid.audit561,drift49,tail75000,by decide +kernel⟩
def b562 : Book := ⟨Grid.plan562,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,230069970718811409555579523879320,233863991549338920,271822297473074262258892800⟩
theorem c562 : b562.Checked := ⟨valid75000_54962,Grid.audit562,drift50,tail75000,by decide +kernel⟩
def b563 : Book := ⟨Grid.plan563,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,225791081164412936083946230166304,233863991549338920,263419197960793802026598400⟩
theorem c563 : b563.Checked := ⟨valid75000_54962,Grid.audit563,drift51,tail75000,by decide +kernel⟩
def b564 : Book := ⟨Grid.plan564,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,221511650099646806222282198977638,233863991549338920,254816666243233078262784000⟩
theorem c564 : b564.Checked := ⟨valid75000_54962,Grid.audit564,drift52,tail75000,by decide +kernel⟩
def b565 : Book := ⟨Grid.plan565,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,218386177628356443516119728399122,233863991549338920,261177321712751491814707200⟩
theorem c565 : b565.Checked := ⟨valid75000_54962,Grid.audit565,drift53,tail75000,by decide +kernel⟩
def b566 : Book := ⟨Grid.plan566,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,215260705157066080809957257820606,233863991549338920,267743337788610373918924800⟩
theorem c566 : b566.Checked := ⟨valid75000_54962,Grid.audit566,drift54,tail75000,by decide +kernel⟩
def b567 : Book := ⟨Grid.plan567,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,212135232685775718103794787242090,233863991549338920,274383864097645845348556800⟩
theorem c567 : b567.Checked := ⟨valid75000_54962,Grid.audit567,drift55,tail75000,by decide +kernel⟩
def b568 : Book := ⟨Grid.plan568,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,209009760214485355397632316663574,233863991549338920,281621393112235245506764800⟩
theorem c568 : b568.Checked := ⟨valid75000_54962,Grid.audit568,drift56,tail75000,by decide +kernel⟩
def b569 : Book := ⟨Grid.plan569,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,193195616808270461491229316654258,233863991549338920,250676037001768926179942400⟩
theorem c569 : b569.Checked := ⟨valid75000_54962,Grid.audit569,drift57,tail75000,by decide +kernel⟩
def b570 : Book := ⟨Grid.plan570,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,177381473402055567584826316644942,233863991549338920,228317275918787000242176000⟩
theorem c570 : b570.Checked := ⟨valid75000_54962,Grid.audit570,drift58,tail75000,by decide +kernel⟩
def b571 : Book := ⟨Grid.plan571,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,161566788485473017288392579159976,233863991549338920,195768834083490291919257600⟩
theorem c571 : b571.Checked := ⟨valid75000_54962,Grid.audit571,drift59,tail75000,by decide +kernel⟩
def b572 : Book := ⟨Grid.plan572,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,145752645079258123381989579150660,233863991549338920,184950342538726597085798400⟩
theorem c572 : b572.Checked := ⟨valid75000_54962,Grid.audit572,drift60,tail75000,by decide +kernel⟩
def b573 : Book := ⟨Grid.plan573,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,132580656127661076986808961710978,233863991549338920,170203872518496263744409600⟩
theorem c573 : b573.Checked := ⟨valid75000_54962,Grid.audit573,drift61,tail75000,by decide +kernel⟩
def b574 : Book := ⟨Grid.plan574,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,119408667176064030591628344271296,233863991549338920,161132269303886682388070400⟩
theorem c574 : b574.Checked := ⟨valid75000_54962,Grid.audit574,drift62,tail75000,by decide +kernel⟩
def b575 : Book := ⟨Grid.plan575,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,106244628561792699364224830524596,233863991549338920,168262296968564308904755200⟩
theorem c575 : b575.Checked := ⟨valid75000_54962,Grid.audit575,drift63,tail75000,by decide +kernel⟩
def b576 : Book := ⟨Grid.plan576,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,98595140444998643058061373635956,233863991549338920,171632678450222082446131200⟩
theorem c576 : b576.Checked := ⟨valid75000_54962,Grid.audit576,drift64,tail75000,by decide +kernel⟩
def b577 : Book := ⟨Grid.plan577,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,91512037526551268237188379465892,233863991549338920,178945925366900069817753600⟩
theorem c577 : b577.Checked := ⟨valid75000_54962,Grid.audit577,drift65,tail75000,by decide +kernel⟩
def b578 : Book := ⟨Grid.plan578,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,86170221647538851816630591793828,233863991549338920,212835956585620669715251200⟩
theorem c578 : b578.Checked := ⟨valid75000_54962,Grid.audit578,drift66,tail75000,by decide +kernel⟩
def b579 : Book := ⟨Grid.plan579,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,77860549081838250703148041242432,233863991549338920,238426767783299123234918400⟩
theorem c579 : b579.Checked := ⟨valid75000_54962,Grid.audit579,drift67,tail75000,by decide +kernel⟩
def b580 : Book := ⟨Grid.plan580,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,87131758711792584836079593091504,233863991549338920,256269405795451466373427200⟩
theorem c580 : b580.Checked := ⟨valid75000_54962,Grid.audit580,drift68,tail75000,by decide +kernel⟩
def b581 : Book := ⟨Grid.plan581,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,83474365479157694960442072415566,233863991549338920,255531362002376852184883200⟩
theorem c581 : b581.Checked := ⟨valid75000_54962,Grid.audit581,drift69,tail75000,by decide +kernel⟩
def b582 : Book := ⟨Grid.plan582,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,81908538805836013171607007183696,233863991549338920,275327046651745674043084800⟩
theorem c582 : b582.Checked := ⟨valid75000_54962,Grid.audit582,drift70,tail75000,by decide +kernel⟩
def b583 : Book := ⟨Grid.plan583,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,83377466632168443228755278914984,233863991549338920,294046508359601787832320000⟩
theorem c583 : b583.Checked := ⟨valid75000_54962,Grid.audit583,drift71,tail75000,by decide +kernel⟩
def b584 : Book := ⟨Grid.plan584,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,84898657398070543421801539096488,233863991549338920,300242336730719405418393600⟩
theorem c584 : b584.Checked := ⟨valid75000_54962,Grid.audit584,drift72,tail75000,by decide +kernel⟩
def b585 : Book := ⟨Grid.plan585,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,86106922293526234266683443438728,233863991549338920,302657272698950796650496000⟩
theorem c585 : b585.Checked := ⟨valid75000_54962,Grid.audit585,drift73,tail75000,by decide +kernel⟩
def b586 : Book := ⟨Grid.plan586,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,86198112269271094493790342764298,233863991549338920,307669711798812079326412800⟩
theorem c586 : b586.Checked := ⟨valid75000_54962,Grid.audit586,drift74,tail75000,by decide +kernel⟩
def b587 : Book := ⟨Grid.plan587,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,86308046637391207662903638500512,233863991549338920,312562035289282363513958400⟩
theorem c587 : b587.Checked := ⟨valid75000_54962,Grid.audit587,drift75,tail75000,by decide +kernel⟩
def b588 : Book := ⟨Grid.plan588,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,86435948041979622617690376914970,233863991549338920,304189324528675222458777600⟩
theorem c588 : b588.Checked := ⟨valid75000_54962,Grid.audit588,drift76,tail75000,by decide +kernel⟩
def b589 : Book := ⟨Grid.plan589,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,86505909966411915490119441435924,233863991549338920,306350670047699743532851200⟩
theorem c589 : b589.Checked := ⟨valid75000_54962,Grid.audit589,drift77,tail75000,by decide +kernel⟩
def b590 : Book := ⟨Grid.plan590,x75000_54962,3671,2019925433,901,3000,1468,0,0,1050,86580733570193553990817427825082,233863991549338920,272638960496181841033113600⟩
theorem c590 : b590.Checked := ⟨valid75000_54962,Grid.audit590,drift78,tail75000,by decide +kernel⟩
def b591 : Book := ⟨Grid.plan591,x75000_54962,3671,2019925433,901,3000,1468,0,0,1050,88106875394966505975417714018804,233863991549338920,296601519837790215234355200⟩
theorem c591 : b591.Checked := ⟨valid75000_54962,Grid.audit591,drift79,tail75000,by decide +kernel⟩
theorem col1_4 : Column 1468 5516 0 0 830 901 3000 :=
  ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c558) (Row.single c559)) (Row.extend 3 (Row.single c560) (Row.single c561))) (Row.extend 6 (Row.extend 5 (Row.single c562) (Row.single c563)) (Row.extend 7 (Row.single c564) (Row.single c565)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c566) (Row.single c567)) (Row.extend 11 (Row.single c568) (Row.single c569))) (Row.extend 14 (Row.extend 13 (Row.single c570) (Row.single c571)) (Row.extend 16 (Row.single c572) (Row.single c573))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single c574) (Row.single c575)) (Row.extend 28 (Row.single c576) (Row.single c577))) (Row.extend 48 (Row.extend 40 (Row.single c578) (Row.single c579)) (Row.extend 56 (Row.single c580) (Row.single c581)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single c582) (Row.single c583)) (Row.extend 72 (Row.single c584) (Row.single c585))) (Row.extend 78 (Row.extend 76 (Row.single c586) (Row.single c587)) (Row.extend 79 (Row.single c588) (Row.single c589)))))),
   (Row.extend 90 (Row.single c590) (Row.single c591))⟩
end Iris71.Geo.Radial.Quintic.Catalog
end UnitQuinticBooks1
