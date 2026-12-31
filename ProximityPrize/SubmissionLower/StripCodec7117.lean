import ProximityPrize.SubmissionLower.CornerJet16
import ProximityPrize.SubmissionLower.CornerBase7117
import ProximityPrize.SubmissionLower.NarrowFull
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 150000000
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Ribbon.Store Iris71.Dual

namespace Roll
open Ribbon.Store
def bits (x b k : Nat) := Nat.mod (Nat.shiftRight x b) (Nat.shiftLeft 1 k)
def shapes : Nat := 0x9f624d88761ed86f618d857612d83f60cd827606d80f600cb952be49d624628071c9866795e24660e9a2d707de10501952a4fc11ec41c8e2e31acb0b26b480a1b3054c0f3422b0327449b5a4168569e1a6b5185656692543f68c9e2388498064c291c942acf4d36b8be92b3492f1d1c66c13b036d07200c98125948c5a0567661a9460794624040e1a2b6879e0f48192e24ac508b3cc4d092fa8aab25347a91a2c52c0eb420a032504925a1d67c59c5865516d650690d03b68b9e1f803d2064a0925140aced23234ae9272888c1c1864b13b036d07200c90521927d59c9c64715904e491543b38d16296075a105019202473900b3ab4d092fa8aab25347a71b2c56d0f3c1e90323d48549f16715999a59494184468dca32589da1a583d206468916b402ceab3528c0a2b2c96d1f1870c16383d007200c8a520107859b5662695544b510583530bd226606960f48191024324fa93a2cd2c2ea0aa9262c8271d345af0f401c80321547b41cd6685975a50491d43d60c442f489981a583d206420904c3b2cd6d2f24aa826a886c1b9464b13b036e069c0c84120a072599e2564934e4648f543328b9424586580d381906240acecb35acc092ba49cd20b8665172c46b0c2c1a70320147639bd0675971a4f491943c58c442f489981a583d2063f88fa83aa0dab3124b2828a490b1e9470c163c3b0069c0c7e11f147241a965f495904e491563a28d562a7071e0d3818faa3994dc8332cb6d271c8e720246e618a84ed0d2c1e9031ec47959b9663596124f411d23e58cca2e588d6186030c063d08f0c362cc2d2a24967221c7a81a985eb122c32c069c0c7711d5869517dc51511ce4040e122f10b5423605d80b2818ec23a2cd2b2f2ca69251c8691d2c5e415a842b0b2c165031d847449ad660515924d491143a60b862b5085616582ca063a28d45329cbcc29308c71fa06ea168856911302cb05940c7311c5865516dc4d4114c3f38e103020b1422585d60c3018e423828cca2e28a4825208491cac5c315a842b0b2c165031c446f419d45d5949249390923958b862b5085616582ca0638a8ce6309cb4b27b48471d9c689158c5090fb026b04080c6d11ace645169052412924150dd62c18a5220585540b2818d823524c292c30988221c7a61ba05e3162844b0bac186031a8468497d057513504538f903648b462a5081615502ca063508d0730a0b2a27a08e7202070a170c56a10ac2cb05940c69119d25e49558494104a3c38d502d10ad421585980a2018d023318c092b9ca0824247e91b2c56214a440b0aac1440319c4653979255413504538f903650b06294881615502ca063388ca62fa0ae628a49091fa46cb1588529103426b04080c65118ce5c415104c4110e3d38d922d18a9221585960b2818c82311cb672a2894821187881a2456214a440b0aa8165031904623171054313904640f923558a8627407d81350246063188c272d24a28249c8481d2064a140c4a80eac24a04080c631184c5b414ce4c391503d40d542b209d01f585140a2018c423014b6829989a524287ca1a3050312a03ab09281020318445f3960e51511d03f28e8c3440b06294881615502ca063088be82b9ca0a23207c61c14667160854a102c2aa05940c601178a59314d04b410cc3d38d922d18a9221605560a2018c022f1cae827a08e7201c7271924523131c3eb0a281440318045e31610503924e4240e903250a0227407d61450288062f88ba52c1ca2625a48471d9c6891588529103426b04080c5e1170c564138c48290d03b48c9428109901e584d4091818b622ca0a2725288081c10685179c50213203cb09a41440316c459314ce4c510903a20d8a3138a8627407d61450288062d88b232b209c8231c7e71c1c629140c4a70f2c26a048c0c5b1164a54313904638fce3838c52281894e1e584d4091818b422c14a6626a08a81e94706191c56214a440b0aac14403168458294cc4d411503d30dcc3140a4626387d61450288062c88ae22a989e624a08261d9c6891588529103028b048c0c571154a50312904230f0c3630c10281894e1e584d4091818a822908a0625208461e186c61820503129c3cb09a8123031484501138c484100c3a30d0c2e409822538796135024606
def correction (s x j a b : Nat) : Nat :=
  let m := bits s (Nat.mul j 14) 14
  let w := Nat.shiftRight m 9
  let v := bits x (Nat.mod m 512) w
  Nat.sub (Nat.add a v) (Nat.add b (Nat.shiftLeft 1 (Nat.sub w 1)))
def next (t x p q : Nat) : Nat :=
  let pg00 := bits p 0 20
  let pu00 := bits p 20 20
  let pw00 := bits p 40 19
  let pg01 := bits p 59 20
  let pu01 := bits p 79 20
  let pw01 := bits p 99 19
  let pg10 := bits p 118 20
  let pu10 := bits p 138 20
  let pw10 := bits p 158 19
  let pg11 := bits p 177 20
  let pu11 := bits p 197 20
  let pw11 := bits p 217 19
  let pk0 := bits p 236 17
  let qk0 := bits q 236 17
  let pb0 := bits p 253 22
  let qb0 := bits q 253 22
  let pk1 := bits p 275 17
  let pb1 := bits p 292 22
  let prt := bits p 314 14
  let qrt := bits q 314 14

  let w00 := correction t x 0 pw01 0
  let g01 := correction t x 1 (Nat.mul 2 pg01) pg00
  let u01 := correction t x 2 (Nat.mul 2 pu01) pu00
  let w01 := correction t x 3 (Nat.add w00 pw01) pw00
  let w10 := correction t x 4 (Nat.add pw11 w00) pw01
  let g11 := correction t x 5 (Nat.add g01 pg11) pg01
  let u11 := correction t x 6 (Nat.add u01 pu11) pu01
  let w11 := correction t x 7 (Nat.add w10 w01) w00
  let k0 := correction t x 8 (Nat.mul 2 pk0) qk0
  let b0 := correction t x 9 (Nat.mul 2 pb0) qb0
  let k1 := correction t x 10 (Nat.add k0 pk1) pk0
  let b1 := correction t x 11 (Nat.add b0 pb1) pb0
  let rt := correction t x 12 (Nat.mul 2 prt) qrt
  SwiftCornerBook.mkStrip pg01 pu01 w00 g01 u01 w01 pg11 pu11 w10 g11 u11 w11 k0 b0 k1 b1 rt

def more : Nat → Nat → Nat → Nat → List Nat × Nat
 | 0, _, _, x => ([],x)
 | k+1, p, q, x =>
    let t := bits shapes (Nat.mul 191 (Nat.mod x 64)) 191
    let r := next t x p q
    let z := more k r p (Nat.shiftRight x (Nat.shiftRight t 182))
    (r :: z.1,z.2)
def tape : Nat → Nat → List Nat × Nat
 | 0,x => ([],x)
 | k+1,x =>
    let p := bits x 0 328
    let v := more k p p (Nat.shiftRight x 328)
    (p :: v.1,v.2)
def block : Nat → Nat → List (Card × Nat)
 | 0,_ => []
 | k+1,x =>
    let n := Nat.mod x 128
    let x := Nat.shiftRight x 7
    let r0 := Nat.mod x 8388608
    let x := Nat.shiftRight x 23
    let r1 := Nat.mod x 67108864
    let x := Nat.shiftRight x 26
    let r2 := Nat.mod x 33554432
    let x := Nat.shiftRight x 25
    let r3 := Nat.mod x 8388608
    let x := Nat.shiftRight x 23
    let r4 := Nat.mod x 67108864
    let x := Nat.shiftRight x 26
    let r5 := Nat.mod x 33554432
    let x := Nat.shiftRight x 25
    let w := if Nat.beq (Nat.mod x 2) 0 then 27 else 60
    let r6 := bits x 1 w
    let x := Nat.shiftRight x (Nat.add w 1)
    let r7 := Nat.mod x 134217728
    let x := Nat.shiftRight x 27
    let r8 := Nat.mod x 67108864
    let x := Nat.shiftRight x 26
    let r9 := Nat.mod x 16384
    let x := Nat.shiftRight x 14
    let w := if Nat.beq (Nat.mod x 2) 0 then 27 else 60
    let r10 := bits x 1 w
    let x := Nat.shiftRight x (Nat.add w 1)
    let r11 := Nat.mod x 134217728
    let x := Nat.shiftRight x 27
    let r12 := Nat.mod x 67108864
    let x := Nat.shiftRight x 26
    let r13 := Nat.mod x 16384
    let x := Nat.shiftRight x 14
    let r14 := Nat.mod x 16384
    let x := Nat.shiftRight x 14
    let r15 := Nat.mod x 16384
    let x := Nat.shiftRight x 14
    let r16 := Nat.mod x 16384
    let x := Nat.shiftRight x 14
    let r17 := Nat.mod x 16384
    let x := Nat.shiftRight x 14
    let r18 := Nat.mod x 16384
    let x := Nat.shiftRight x 14
    let r19 := Nat.mod x 64
    let x := Nat.shiftRight x 6

    let v := tape n x
    let c : Card := ⟨both ⟨r0,r1,r2⟩ ⟨r3,r4,r5⟩,both ⟨r6,r7,r8,r9⟩ ⟨r10,r11,r12,r13⟩,
      r14,r15,r16,r17,r18,v.1⟩
    (c,r19) :: block k v.2
def list : List Nat → List (Card × Nat)
 | [] => []
 | x :: rest => block (Nat.mod x 32) (Nat.shiftRight x 5) ++ list rest
def read (s : List Nat) : MultiTable := ⟨list s⟩
end Roll
namespace Roll
open Ribbon.Store

private def firstTemplates : Nat := 0x11d4c5130b73f58f183862d092faaa9627628ca9de266994ea3e98ae618a0120ca7e25e6c73b5b5164a97ea5ab550b4ec51953bc4cd329d47d315cc314024016f553ad8df6b4a0c25ade4a5a245c8391c4270818224f88fa42ca0628047fa9eaa75b9bac68c580d59b54cf4bc10f23a84e9131cca121f4c5730c5008fe6bc58e56365ccb82edaae8a7668a61fa26d09b1c5e813a03e90b2818a011fad782dcab6d399905e3160e514124c4330f4e3638bd027407d21650314023c9ae55b696cf7b020b0529969b623d68459e5a6c717a04e80fa42ca06280478adcca6e2da2d624168b54ad3cd48b50923904e3030c4a121f485940c5008ef4b990de6b45ac48acd0ab4a89697523548361de266994ea3e98ae618a011dad7035a6b643d72f552542b4b3114f3dc4d4134b8b6f263c7b11650314023adade63498c672e20a85279693621d87b89a8269716de4c78f622ca06280474b5b8a692d8ed5d4154a502d2ac44acfd13684d8e2f409d01f485940c5008e86b6d8cf5b11eb5829509d4a5148a520127759b1c5e813a03e90b2818a011d0d6db19ec61b96b052a13a94a2914c3f44da13638bd027407d21650314023912db3b516c96af22ab428d09b52452884201675899265198fa62b9862804
private def firstRaw (t x j : Nat) : Nat :=
  let v := bits t (Nat.mul j 14) 14
  bits x (Nat.mod v 512) (Nat.shiftRight v 9)
def first (x : Nat) : Nat × Nat :=
  let i := Nat.mod x 16
  if Nat.beq i 15 then (bits x 4 328,Nat.shiftRight x 332) else
  let t := bits firstTemplates (Nat.mul i 247) 247
  let g := firstRaw t x 0
  let u := firstRaw t x 1
  let w := firstRaw t x 2
  let h := correction t x 3 g 0
  let v := correction t x 4 u 0
  let k := correction t x 5 w 0
  let r := correction t x 6 g 0
  let r := if Nat.beq r g then 1000000 else if Nat.ble r g then r else Nat.sub r 1
  let e := correction t x 7 u 0
  let f := correction t x 8 w 0
  let z := correction t x 9 h 0
  let j := correction t x 10 v 0
  let m := correction t x 11 k 0
  let a := firstRaw t x 12
  let b := firstRaw t x 13
  let c := correction t x 14 a 0
  let d := correction t x 15 b 0
  let y := firstRaw t x 16
  (SwiftCornerBook.mkStrip g u w h v k r e f z j m a b c d y,Nat.shiftRight x (Nat.shiftRight t 238))

def hdz : Nat := 0x10e14a9ff7998f6ec31ce1b46837b8c524d251432428744850e88eb989753002e2bee6187fcbfb4991ab3f227fa644ff4c86a3390d46720d1f658f2b8b01a758ed283167914c65d49700ad2514324657d47d6d68eb989916a931ae5e6335acc30ff97f6932f164e55c82ca834f91b77423567e64bf3ac7f1f928a0664daad42fc298512d52143a23eb6b475cc48e3a951c752a36ee85e2c9cb8fdd971fbb2d689e5ad13cb24719648e32bbaee5775dcab90595069f293666526ccca17e3942fc72788b64f116c9ac779358ef25db064bb60c9410b928217242d56485aac8dbba119d356305ed45a2df8a73c90f869e1b774436ee885f853991577301b95abdb4b3b06d7eb96af9a245cd1eeb8afb98fe3f31826c44546687c34f5e69eeb93de660372cb830f232bea4287449bf1e928a1991706f1fc7e625ed4c2c1d941ba2e7fde64d4b5299b1273197525f98ac60bda8b45bf2e015a586cbe5c187caff396ba69ad37ca60a27ec050d914e79226392cf890d9e2c9d73edbee44585a4af5b3b06d6760dacb2bbd80d3aaf34f77eafa6f9c9556423eab9eff573dfeaae605ba332b57b690dbba20d1f65eba36bc804977184aea6004b2d5495668528e4c24df8f5971acaeebb994896725f9d64bf3ac8b8371b774233a6ac85d1d8fd4bd6e8ccad9839d23987a38d91794eb2ef076d9015eb10e996034eabc9944d159c9937153085e25d3b36196a2c239218a2b1b1085a658578ca44b37ce4aaf6335cbf3159700ad75b8bae7db7dc15f1b746657222c2dd1995de0edbadc5d455026870a55bddcab6c77167d60acbdb8543caaa785312e9d9a596aa658578cab11926d56a4a14de01ea8bf57d350120e9c8e25c88b0b82be351dd0aa0241d0e14aa0dd17557302a7500d1c6c8a2a81392687b1da505530cea96d794580fa873164efde49d07a53827026c7d74c9b8a9842f12acd0a51c985e4024bb8c258472430513f49932c8f2eb91e5d7236ee84dbe119a96a52c365e54d6c58f2b8b0fff338c3426df08d391c4a63e0b1dde7e3827061e9a4c2084d909d7f1da50571916ad3e095893caad570534886a59ce949518a8ed285d4c00b9a3dd6d8ee2d74d3557a0ca6fc798fe3f31085a52ac46a4730f6cc1ced5eda587ff9b01a7584109b048b3cffbcc9f121b89718f0f4d24f77f69dfbc9363eba68ace50e62ca0d8357cd122f5d1b51826c9f0d394c7c169562349429b919fb953a806a3ba14ea38f9c61a1715f72deee55a6f94b3eb0565edc2c80af53c298a6910d4769428b01f654293c9a96d80a1b2fd72d4d8acc971df98c13631085a6341e1c59e451c138236ee865b070caff3994337724d0f506c1a9fe41196c1c32ac464ff2089eefed5dd772abd064b8efc93265933624e632ea5abdb4b495eb6595dec795c5727bcad69fb85db97082134e83d29c13815e4ca2b8c8b569f04ac49e556ab82a986752ce74a4a8c59352db2336ce466d9c7f1f98842d30cb515ec66bbca7593c593a751c7e10426c03d518ed2831a0f0d8874cb01a759615e31fc7e4a9ad8945033233f7242e8ed6b4fdac847d87a6930bb72de53acbadc5d52daf2a1e55601ea8be725575b8bae44586304d8c5158d82459f00f545f392abca7598b3c8b12e31e68748cc8abb92687b213afe57f9cca19bb3e1a726c56662cf22c3d3498dfbab1826c537e3ca304d91fa97a3bbcfdb6d7cb2e3598ed2830f4d24539e486ddd18583b2fb28e5d694cb6daf98d72f30b07663f8fcc6fdd50e30d20d1f646ddd08a73c97d9472eb4a646ddd08ae8f915d1f21c61a65b070ca85272a6b62467ee60286cbc804969be52c43a65c57dcb4df29621d32b4f826210b4c050d95a7c12a5b5e61e9a4c03d514398b277ef25e4024b8afb952daf29673a52ce74a1cc591d731236ee84efde49a2b39345672596aa51c6c89ff79938c342632ea555cc0a72389233f72382704b2d54928a192514323ae624c65d49535b163cae2b93de601ea8bca759794eb2e44585c88b0b57b693fef32718685abdb4b1e5714e47128e3645727bcaab981
def hda : Nat := 0x66e30299d960e6765839a3641968dc831ab96ea7867401e4170963bdacd90228b6408a2d91bbf3646efcd935a83773d9b1dcf66c63b889d8ee2275deb83d77ae0f7d3a04df4e8137709671dc259c5dfcd4177f3508160482058120643243590c90d
def hdb : Nat := 0x7000050000400003000020000100c708147503cf901072818780208701c7f0086d82ca8030b20289c038e38248e834c9004530000000400008800
def hdm : Nat := 0x200070c1bd08001c306e820007f405308001c306fc200070c1c208001c30700200071400008001f501b6200073c07f08001cf0720200074405308001fb014c200079807f08001f701fc20007fc08708001cf0738200079800008001f4000020007ec00008001fe000020007e405308001fc01b620007a007808001eb01b620007b006d88001ee014c20007c405308001f001fc20007f007f08001fe01fc20007fc07f08001e8014c20007a805308001f0014c20007f4000080015f0558200057c157080015f0570003000c00300040010004200058815f080016502001f70620188080016f05b420005c417007a417105c41f005e817a07c017c05f01ef060c18307781a7069c20006c81ae08001b706d020006f01b908001bc06e0200070c1bb08001d8014c20007d805308001cf0270200073c08e88001cf072c200073c1c908001cf014c200074c05308001fc014c20007a408e88001fa014c07501d407501e007801e020005881610800165058c1e5069c1a708001bc06ec200070c1be08001cf01e0200073c06d88001e801fc20007f805308001e5014c20007f000001ca07281ca09c027009c03240c90324200070c1c108001f7014c087021c08708001bc06d4002000800208001cf021c20007fc00008001cf073c07f01fc07f08001ff014c06d81b606d823a08e823a200059416508001620588200070c1c3080015f057c053014c053080017105c4000000000008001bc06f020006dc1b708001b206c820005bc16f08001af06bc20006b01ac080017c05f0200064019008001880620200063418d080017205c8200060c183080017e05f820005e817a08001a906a42000598166080016b05ac200069c1a7080017705dc20006901a4080019a0668200067419d08001a20688200067c19f0800196065808002000800
def hdU (d a t u : Nat) : Nat :=
  let w := Nat.mul t (Nat.sub (Nat.mul (Nat.add d 1) 10000000000000000)
    (Nat.mul (Nat.sub d 1) (Nat.mul u u)))
  let den := Nat.mul 2 (Nat.sub (Nat.mul (Nat.mul d a) 100000000)
    (Nat.mul (Nat.mul (Nat.sub d 1) t) u))
  Nat.add 1 (Nat.div (Nat.sub w 1) den)
def hdC (d q c : Nat) : Nat :=
  let square := Nat.mul c c
  let e := if Nat.beq d 2 then square else Nat.mul square c
  Nat.div (Nat.add (Nat.mul d c) (Nat.div q e)) (Nat.add d 1)
def hdFan (mode a t y : Nat) : Nat × Nat × Nat × Nat :=
  if Nat.beq mode 2 then (bits y 0 60,bits y 60 27,bits y 87 26,bits y 113 14)
  else
    let d := Nat.add mode 2
    let z := Nat.shiftLeft (bits y 0 11) 16
    let u := hdU d a t (hdU d a t z)
    let v := Nat.shiftLeft (Nat.add (bits y 11 11) 1) 16
    let m := if Nat.beq d 2 then 100000000 else 10000000000000000
    let q := Nat.mul (Nat.sub 10000000000000000 (Nat.mul u u)) m
    let c := hdC d q (hdC d q v)
    let g := Nat.div (Nat.mul (Nat.mul (Nat.add d 1) t) c) (Nat.mul (Nat.mul 2 d) u)
    (u,c,if Nat.ble a g then a else g,bits y 22 13)
def hdTape : Nat → Nat → List Nat × Nat
 | 0,x => ([],x)
 | n+1,x =>
    let v := first x
    let r := more n v.1 v.1 v.2
    (v.1 :: r.1,r.2)
def hdBlock : Nat → Nat → List (Card × Nat)
 | 0,_ => []
 | k+1,x =>
    let n := Nat.mod x 128
    let x := Nat.shiftRight x 7
    let key := Nat.mod x 256
    let x := Nat.shiftRight x 8
    let row := if Nat.beq key 255 then Nat.mod x 70368744177664 else bits hdz (Nat.mul key 46) 46
    let x := Nat.shiftRight x (if Nat.beq key 255 then 46 else 0)
    let r0 := bits row 0 23
    let r3 := bits row 23 23
    let key := Nat.mod x 16
    let x := Nat.shiftRight x 4
    let row := if Nat.beq key 15 then Nat.mod x 4503599627370496 else bits hda (Nat.mul key 52) 52
    let x := Nat.shiftRight x (if Nat.beq key 15 then 52 else 0)
    let r1 := bits row 0 26
    let r4 := bits row 26 26
    let key := Nat.mod x 32
    let x := Nat.shiftRight x 5
    let row := if Nat.beq key 31 then Nat.mod x 1048576 else bits hdb (Nat.mul key 20) 20
    let x := Nat.shiftRight x (if Nat.beq key 31 then 20 else 0)
    let r14 := bits row 0 14
    let r19 := bits row 14 6
    let key := Nat.mod x 128
    let x := Nat.shiftRight x 7
    let row := if Nat.beq key 127 then Nat.mod x 4398046511104 else bits hdm (Nat.mul key 42) 42
    let x := Nat.shiftRight x (if Nat.beq key 127 then 42 else 0)
    let r16 := bits row 0 14
    let r17 := bits row 14 14
    let r18 := bits row 28 14
    let same := Nat.beq (Nat.mod x 2) 0
    let r15 := if same then r14 else bits x 1 14
    let x := Nat.shiftRight x (if same then 1 else 15)
    let r2 := bits x 0 25
    let r5 := bits x 25 25
    let mode := bits x 50 2
    let w := if Nat.beq mode 2 then 127 else 35
    let x := Nat.shiftRight x 52
    let f := hdFan mode r1 r2 x
    let x := Nat.shiftRight x w
    let g := hdFan mode r4 r5 x
    let v := hdTape n (Nat.shiftRight x w)
    let c : Card := ⟨both ⟨r0,r1,r2⟩ ⟨r3,r4,r5⟩,
      both ⟨f.1,f.2.1,f.2.2.1,f.2.2.2⟩ ⟨g.1,g.2.1,g.2.2.1,g.2.2.2⟩,
      r14,r15,r16,r17,r18,v.1⟩
    (c,r19) :: hdBlock k v.2
def hdList : List Nat → List (Card × Nat)
 | [] => []
 | x :: rest => hdBlock (Nat.mod x 32) (Nat.shiftRight x 5) ++ hdList rest
def compact (s : List Nat) : MultiTable := ⟨hdList s⟩
end Roll

end Iris71.Certificate.Corridor.Auction.Peak
end
