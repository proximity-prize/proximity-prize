import ProximityPrize.SubmissionLower.DiagonalGrid
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 44000
namespace Iris71.Geo.Radial.Quintic.Grid
def plan431 : Page := ⟨75000,24618,472899,2,2,38948416,1626,48275,3000,24,16,1500,820,15001⟩
private theorem pd431_0 : plan431.DiagStamped 0 19275 236418358658166635651681760 :=
  Page.DiagStamped.packT101 4698 [[(4698,0x7060e69ffea1bb04edcfbc9)],
[(9396,0xe075c97ce87bab9ed17bb5)],
[(13608,0xe45c7a37ebcbb90),(14094,0x14567a2aebb7b8f)],
[(10525,0x203391de8c7b31)],
[(5827,0x1)]] (by decide +kernel)
theorem audit431 : plan431.DStamp 0 plan431.stop 237823084857861037179840000 :=
  Page.DStamp.diag pd431_0 (by decide +kernel)
def plan458 : Page := ⟨75000,24618,381793,75,76,38733816,1626,48275,3000,112,16,765,1232,5091⟩
private theorem pd458_0 : plan458.DiagStamped 0 19275 251765760626875536248620800 :=
  Page.DiagStamped.packT101 3240 [[(3240,0xedb6008cde4128a6b83b18)],
[(6480,0x1db6019b800949a3ab2)],
[(9720,0x76d88660f9f4)],
[(12960,0x872)],
[(11659,0x1)],
[]] (by decide +kernel)
theorem audit458 : plan458.DStamp 0 plan458.stop 279381073357831048198070784 :=
  Page.DStamp.diag pd458_0 (by decide +kernel)
def plan486 : Page := ⟨52000,17068,231581,57,64,40645928,1626,48275,3000,67,8,408,854,4063⟩
private theorem pd486_0 : plan486.DiagStamped 0 13364 34393321322131966215841568 :=
  Page.DiagStamped.packT101 2443 [[(2443,0x1db6c4100908144c2be3b25)],
[(4886,0x3b6d8856e4021149f3ab9)],
[(7329,0x3b6c0966139e3)],
[(9740,0x1)],
[(7297,0x1)],
[]] (by decide +kernel)
theorem audit486 : plan486.DStamp 0 plan486.stop 35611117651789265521921440 :=
  Page.DStamp.diag pd486_0 (by decide +kernel)
def plan509 : Page := ⟨37000,12145,186087,73,80,44823479,1626,48275,3000,54,8,256,608,2550⟩
private theorem pd509_0 : plan509.DiagStamped 0 9509 6620602912577310300683840 :=
  Page.DiagStamped.packT101 1598 [[(1598,0x3b6c02a720108a8b2fb07)],
[(3196,0x3b6c0978001492fa9b)],
[(4794,0xedb0455f9d1)],
[(6392,0x836)],
[(5754,0x1)],
[]] (by decide +kernel)
theorem audit509 : plan509.DStamp 0 plan509.stop 7147751675241688692713472 :=
  Page.DStamp.diag pd509_0 (by decide +kernel)
def plan455 : Page := ⟨75000,24618,352544,65,68,38757016,1626,48275,3000,102,8,678,1540,5424⟩
private theorem pd455_0 : plan455.DiagStamped 0 19275 232068443871367950683357184 :=
  Page.DiagStamped.packT101 3524 [[(3524,0x1db6db620921008824940a0c94c27b26)],
[(7048,0x3b6db6c082410812512a4baba)],
[(10572,0x1db6db205046a39e7)],
[(14047,0x1)],
[(10523,0x1)],
[]] (by decide +kernel)
theorem audit455 : plan455.DStamp 0 plan455.stop 257446678888653565204776960 :=
  Page.DStamp.diag pd455_0 (by decide +kernel)
def plan418 : Page := ⟨88021,28892,436250,71,71,36636341,1626,48275,3000,127,16,770,1806,6145⟩
private theorem pd418_0 : plan418.DiagStamped 0 22622 597320227934192888312765760 :=
  Page.DiagStamped.packT101 4135 [[(4135,0x3b6d880410492534bd7b24)],
[(8270,0x3b6d81d722d3824229e3ab9)],
[(12405,0x76d8945f39e2)],
[(16488,0x1)],
[(12353,0x1)],
[]] (by decide +kernel)
theorem audit418 : plan418.DStamp 0 plan418.stop 646369346147552494924148160 :=
  Page.DStamp.diag pd418_0 (by decide +kernel)
def plan478 : Page := ⟨52000,17068,212677,17,18,40779328,1626,48275,3000,34,8,1042,854,10401⟩
private theorem pd478_0 : plan478.DiagStamped 0 13364 19820554379262432854472032 :=
  Page.DiagStamped.packT101 3257 [[(3257,0xedb1011562d8ec8bb65)],
[(6514,0x76c08f82623bea93b07)],
[(9435,0x1d8337467fa3c),(9771,0x88643a36)],
[(7298,0x7008)],
[(4041,0x1)]] (by decide +kernel)
theorem audit478 : plan478.DStamp 0 plan478.stop 20591836097178432313105760 :=
  Page.DStamp.diag pd478_0 (by decide +kernel)
def plan521 : Page := ⟨88021,28892,502500,10,10,36813241,5505,48743,4404,40,24,10563,8670,17605⟩
private theorem pq521_0 : plan521.Stamped 0 17605 1708476983655908590572731136 :=
  Page.Stamped.gather [
    [0x3b0c0e653a45eb57b48ee7bbd9,0x2597a6fecbfbae],
    [0x1c393a1eec0bb9c,0x9e3]] (by decide +kernel)
theorem audit521 : plan521.Stamped 0 plan521.stop 1708476983655908590572731136 :=
  pq521_0
def plan523 : Page := ⟨88021,28892,470000,12,12,36807441,5505,48743,4404,43,24,10563,8670,17605⟩
private theorem pq523_0 : plan523.Stamped 0 17605 1696003755780253385375683200 :=
  Page.Stamped.gather [
    [0x3b0c2e64fa41eb3fb41ee63bd5,0x24cba4bec5fba0],
    [0x1c26f9ebeb87b89,0x926]] (by decide +kernel)
theorem audit523 : plan523.Stamped 0 plan523.stop 1696003755780253385375683200 :=
  pq523_0
def plan563 : Page := ⟨75000,24618,438816,6,6,38936816,5505,48743,4404,32,24,9003,7386,15001⟩
private theorem pq563_0 : plan563.Stamped 0 15001 642684986283272346044061888 :=
  Page.Stamped.gather [
    [0x1c0bb961e927afeee07bd6,0x21bb9f9ec1fbaf],
    [0x719eeb67b9e,0xa3f]] (by decide +kernel)
theorem audit563 : plan563.Stamped 0 plan563.stop 642684986283272346044061888 :=
  pq563_0
def plan535 : Page := ⟨88021,28892,322500,33,36,36737841,5505,48743,4404,84,16,5865,8670,9773⟩
private theorem pq535_0 : plan535.Stamped 0 9773 1362154731363963260850895680 :=
  Page.Stamped.gather [
    [0x1db6c1638cde4e399ae7d3a47ea4bad5ec4bb47eddbb9e,0x80ee3cb9b0e93fad2],
    [0xedb084e4839abe89ba92ebbfb3e,0x1]] (by decide +kernel)
theorem audit535 : plan535.Stamped 0 plan535.stop 1362154731363963260850895680 :=
  pq535_0
def plan592 : Page := ⟨52000,17068,342646,1,1,40828628,5505,48743,4404,15,24,8324,6828,10401⟩
private theorem pq592_0 : plan592.Stamped 0 10401 146783926436877112422250560 :=
  Page.Stamped.gather [
    [0x1c3e3a70ed9bbe8,0x85aeab3bcc],
    [0x1c937bbc]] (by decide +kernel)
theorem audit592 : plan592.Stamped 0 plan592.stop 146783926436877112422250560 :=
  pq592_0
def plan583 : Page := ⟨75000,24618,352544,65,68,38757016,5505,48743,4404,102,16,3255,7386,5424⟩
private theorem pq583_0 : plan583.Stamped 0 5424 869028983651019861615891456 :=
  Page.Stamped.gather [
    [0x76db036e27f901e5779b2e807a4aea37acaec0bb34ed87b88,0x21af935e783a6f],
    [0x76db061e37f954e6fba1ee9d7ac4ec27b46,0x1]] (by decide +kernel)
theorem audit583 : plan583.Stamped 0 plan583.stop 869028983651019861615891456 :=
  pq583_0
def plan572 : Page := ⟨75000,24618,323786,15,16,38907816,5505,48743,4404,45,16,9003,7386,15001⟩
private theorem pq572_0 : plan572.Stamped 0 15001 610554255474176563553687808 :=
  Page.Stamped.gather [
    [0x3b008e31f96ee7ffa7beb9bb3eee1bbbd,0x246fa10eb3bb5a],
    [0x1c15f989e9dfb29,0x1]] (by decide +kernel)
theorem audit572 : plan572.Stamped 0 plan572.stop 610554255474176563553687808 :=
  pq572_0
def plan540 : Page := ⟨88021,28892,388000,53,56,36679841,5505,48743,4404,112,24,4395,8670,7321⟩
private theorem pq540_0 : plan540.Stamped 0 7321 1800690143205746881193754240 :=
  Page.Stamped.gather [
    [0x76c07f8b0e4cf9a9e853a74eb27b14ed53b8b,0x8cce6ffa80],
    [0x1db00de31b96ae7eba77eb8fb3d,0x1]] (by decide +kernel)
theorem audit540 : plan540.Stamped 0 plan540.stop 1800690143205746881193754240 :=
  pq540_0
def plan552 : Page := ⟨88021,28892,453462,77,77,36618941,5505,48743,4404,134,24,3534,8670,5890⟩
private theorem pq552_0 : plan552.Stamped 0 5890 2225020104767002794065579808 :=
  Page.Stamped.gather [
    [0xedb04fe31b934e6679f6e92fa98eb7bb1ced4fb82,0x8d1e6a7a59],
    [0x3b6c1778ece5bb9e4e937aabebf7b44,0x1]] (by decide +kernel)
theorem audit552 : plan552.Stamped 0 plan552.stop 2225020104767002794065579808 :=
  pq552_0
def plan575 : Page := ⟨75000,24618,272662,21,24,38884616,5505,48743,4404,55,16,7791,4924,12984⟩
private theorem pq575_0 : plan575.Stamped 0 12984 491003829286541055377173440 :=
  Page.Stamped.gather [
    [0x1db062e417994e84fa82eb8bb33eddfbad,0x20138fee72fa74ebefb64,0x258fa78],
    [0xec21798de983b05,0x86b]] (by decide +kernel)
theorem audit575 : plan575.Stamped 0 plan575.stop 491003829286541055377173440 :=
  pq575_0
def plan604 : Page := ⟨52000,17068,259938,13,14,40790928,5505,48743,4404,27,16,6243,3414,10401⟩
private theorem pq604_0 : plan604.Stamped 0 10401 94896037866703780764066816 :=
  Page.Stamped.gather [
    [0xec2e39a9e9b7b06edebbca,0x1c4b7a4dec73ba5,0x867e8afb48],
    [0x7111e9dbb62,0xa43]] (by decide +kernel)
theorem audit604 : plan604.Stamped 0 plan604.stop 94896037866703780764066816 :=
  pq604_0
def plan605 : Page := ⟨52000,17068,224492,15,16,40785128,5505,48743,4404,31,16,6243,3414,10401⟩
private theorem pq605_0 : plan605.Stamped 0 10401 81775227847356130372443072 :=
  Page.Stamped.gather [
    [0xec1cb970e8ffae3ed83bb9,0x22d39f8eb93b84,0x2637af5],
    [0x704ce7f3b1e,0x929]] (by decide +kernel)
theorem audit605 : plan605.Stamped 0 plan605.stop 81775227847356130372443072 :=
  pq605_0
def plan626 : Page := ⟨37000,12145,212279,9,10,45026479,5505,48743,4404,17,16,4443,3645,7401⟩
private theorem pq626_0 : plan626.Stamped 0 7401 21157302610517573855769696 :=
  Page.Stamped.gather [
    [0x1c4c3a69ed1bbcc,0x85fe9b7b93],
    [0x1c86bb7b,0x932]] (by decide +kernel)
theorem audit626 : plan626.Stamped 0 plan626.stop 21157302610517573855769696 :=
  pq626_0
end Iris71.Geo.Radial.Quintic.Grid
