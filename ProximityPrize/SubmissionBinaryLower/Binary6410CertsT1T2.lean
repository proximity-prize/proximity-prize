import ProximityPrize.SubmissionBinaryLower.CertifiedPoint681
import ProximityPrize.SubmissionBinaryLower.CertifiedPoint682
import ProximityPrize.SubmissionBinaryLower.PointExtension68
import ProximityPrize.SubmissionBinaryLower.TiltedT36410
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uxT
open uke ukI
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
private abbrev oO:udo.AQc:=⟨false,0,0,0,0,0,0,0,0,0⟩
private def LC (m:ℕ) (xs:List ℕ):ℕ×ℕ×ℕ×ℕ×ℕ×ℕ:=
 let p (b:ℕ) (l:List ℕ):ℕ×List ℕ:=match b with | 0=>(0,l) | _=>match l with | a::t=>(a,t) | []=>(0,[])
 let (v0,xs):=p (m&&&1) xs;let (v1,xs):=p (m&&&2) xs;let (v2,xs):=p (m&&&4) xs
 let (v3,xs):=p (m&&&8) xs;let (v4,xs):=p (m&&&16) xs;let (v5,_):=p (m&&&32) xs
 (v0,v1,v2,v3,v4,v5)
private def K7 (p clo cld chi chd vx:ℕ) (xs:List ℕ) (u:ℤ) (dn dd:ℕ) (c1:udo.AQc) (hc:Bool) (c2:udo.AQc):DEz:=
 let (a,b,c,d,_,_):=LC (p&&&15) xs
 ⟨p>>>28,(p>>>22)&&&63,clo,cld,chi,chd,(p>>>12)&&&1023,(p>>>4)&&&255,a,b,c,d,vx,u,dn,dd,c1,hc,c2⟩
private def K3 (p clo cld vx:ℕ) (xs:List ℕ) (u:ℤ) (dn dd:ℕ):DEz:=
 K7 p clo cld 1979 100 vx xs u dn dd oO true oO
private def K4 (p clo cld chi chd vx:ℕ) (xs:List ℕ) (u:ℤ) (dn dd:ℕ) (c:udo.AQc):BQm:=
 let (a,b,c1,d,e,f):=LC (p&&&63) xs
 ⟨p>>>30,(p>>>24)&&&63,clo,cld,chi,chd,(p>>>14)&&&1023,(p>>>6)&&&255,a,b,c1,d,e,f,vx,u,dn,dd,c⟩
private def K2 (p clo vx:ℕ) (xs:List ℕ) (u:ℤ) (dn dd:ℕ):BQm:=
 K4 p clo 1048575 1979 100 vx xs u dn dd oO
def MuP:List DEz:=[
 K3 4890820 1048574 1048575 1000000000 [92413189] 28269258837900 106276450719993 2515593852197273600,
 K3 8511535 2 1 1000000000 [2,2,59503424,2] 906446918400 76777037743 75602478838579200,
 K3 16834580 4 1 1000 [33] 203596 73598885295 417483772141764608,
 K3 25206804 6 1 1000 [34] 110200 8902702733 67294567281459200,
 K3 33595412 8 1 1000 [31] 112300 8902702733 67294567281459200,
 K3 41984020 10 1 1000 [29] 113900 8902702733 67294567281459200,
 K3 50364516 12 1 1000000000 [213213108] 172189249792 80366834633 29139209277145088,
 K3 58753044 14 1 10000000 [258895] 790876480 11074358755 96771251195871232,
 K3 67141652 16 1 1000 [16] 85736 11074358755 96771251195871232,
 K3 75530260 18 1 1000 [16] 85736 11074358755 96771251195871232,
 K3 549863628 3145724 1048575 1000000000 [84964302,13613570] 0xa1001b391e0 4547770869191 161201910710272000,
 K3 554344648 4 1 1000000000 [12019503] 30592636363300 106276450719993 2515593852197273600,
 K3 562151464 6 1 1000000000 [6138393] 852624998432 132010679541 138558731632771072,
 K3 570466351 8 1 1000000000 [2,2,2,8892696] 139200901400 22395437651 47471345585356800,
 K3 578854936 10 1 10000 [24] 1184000 8902702733 67294567281459200,
 K3 587243544 12 1 1000 [2] 119200 8902702733 67294567281459200,
 K3 595632152 14 1 10000 [15] 1225000 8902702733 67294567281459200,
 K3 604020760 16 1 1000 [1] 128600 8902702733 67294567281459200,
 K3 612409368 18 1 1000 [1] 126400 8902702733 67294567281459200,
 K3 1094967608 28 5 23064 [683] 135058940 18539567679321 443712767466143744,
 K3 1099195144 6 1 1000000000 [54408164] 0xa0606c9b560 102726055876233 546205065229107200,
 K3 1107353640 8 1 1000 [7] 253096 13918296015 24138067107381248,
 K3 1115717736 10 1 1000000000 [18298319] 192392270208 80366834633 29139209277145088,
 K3 1124237416 12 1 1000000000 [7656250] 2216000000000 106831023921 18184925609984000
]
theorem RmP:MuP.all ukI.u1l=true:=by decide+kernel
def MuQ:List DEz:=[
 K3 1132503064 14 1 10000 [13] 1260200 8902702733 67294567281459200,
 K3 1140891672 16 1 1000 [1] 129000 8902702733 67294567281459200,
 K3 1149280280 18 1 1000 [1] 127600 8902702733 67294567281459200,
 K3 1640063176 7340024 1048575 0xe8d4a51000 [40057129195] 996758134618980 82405583793 6465710368882688,
 K7 1644208299 8 1 99 8 978670000 [1084884390,216976878,31806775] 335683810000 96260973507 21792783912140800 oO true oO,
 K7 1644208264 99 8 67 4 1000000000 [22500001] 329999994400 10302040869 2493394390220800 oO true oO,
 K3 1644208152 67 4 10000 [15] 1282000 8902702733 67294567281459200,
 K3 1652719720 10 1 1000000000 [7656250] 2338500000000 106831023921 18184925609984000,
 K3 1660977192 12 1 10000000000 [45921416] 1137858820096 28094022487 65869486527348736,
 K3 1669373999 14 1 1000000000 [2,2,2,3321349] 172836843200 22395437651 47471345585356800,
 K3 1677762584 16 1 100000000000 [113636364] 0xb9de1df25c0 8902702733 67294567281459200,
 K3 1686151192 18 1 10000 [8] 1322000 8902702733 67294567281459200,
 K7 2185273480 9437174 1048575 72351673 4194300 1000000000 [25666667] 314833332500 20633736027 4860139549491200 oO true oO,
 K3 2185265256 72351673 4194300 1000000000 [6023598] 268582236544 80366834633 29139209277145088,
 K7 2189459560 10 1 71 4 100000000 [1657011] 20773369986 20058145791 7998417913511936 oO true oO,
 K3 2189467672 71 4 10000000000 [13888889] 1274999999000 8902702733 67294567281459200,
 K3 2197848168 12 1 1000000000 [10660656] 232230057472 80366834633 29139209277145088,
 K3 2206245000 14 1 1000000000 [14318182] 384409090000 83015518643 17250061700300800,
 K3 2214633608 16 1 1000000000 [10416667] 418999996800 83015518643 17250061700300800,
 K3 2223022216 18 1 1000000000 [7307693] 459384605000 83015518643 17250061700300800,
 K7 2730524776 11534324 1048575 76545973 4194300 1000000000 [11718750] 228250000000 40137918429 15614440225374208 oO true oO,
 K3 2730524776 76545973 4194300 1000000000 [4836310] 275452376960 80366834633 29139209277145088,
 K3 2734727304 12 1 100000000 [1615385] 37684613500 83015518643 17250061700300800,
 K3 2743115912 14 1 1000000000 [10416667] 429416663800 83015518643 17250061700300800,
 K3 2751496296 16 1 1000000000 [4926717] 273117855232 80366834633 29139209277145088
]
theorem RmQ:MuQ.all ukI.u1l=true:=by decide+kernel
def MuR:List DEz:=[
⟨10,18,18,1,1979,100,8,2,0,0,0,13950893,10000000000,1376785713024,28094022487,65869486527348736,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 K3 3275792523 13631474 1048575 100000000000 [80918009352,8990889928,1000000000] 43800000000000 83015518643 17250061700300800,
 K3 3279986824 14 1 1000 [9] 452000 83015518643 17250061700300800,
 K3 3288367176 16 1 1000000000 [3904855] 209011427840 56899338647 40613785068634112,
 K3 3296763967 18 1 1000000000 [2,2,2,2634833] 257992106000 187658109 198213322670080,
 K3 3821052043 15728624 1048575 1000 [140,13,7] 482900 83015518643 17250061700300800,
 K3 3825238123 16 1 1000000000 [279917002,25447001,3442797] 289338980032 80366834633 29139209277145088,
 K3 3833634952 18 1 1000000000 [6666667] 488333329300 83015518643 17250061700300800,
 K3 4366311560 17825774 1048575 1000000000 [7307693] 480576914700 83015518643 17250061700300800,
 K3 4370497608 18 1 1000 [1] 239120 56899338647 40613785068634112,
 K3 4911571083 19922924 1048575 1000000000 [878765802,67597370,4354839] 533403220900 83015518643 17250061700300800
]
theorem RmR:MuR.all ukI.u1l=true:=by decide+kernel
def u95:List DEz:=MuP++MuQ++MuR
theorem RmT:u95.all ukI.u1l=true:=by
 simp only[u95,List.all_append,RmP,RmQ,RmR,Bool.true_and]
noncomputable def uls (c:BQm):Bool:=
 uje.HTr c || ukI.G1D c
def MuS:List BQm:=[
 K2 164040 2097148 100000000000 [13214739702] 18978526029800 20482333289 211652056816025600,
 K4 1083185675 2097148 1048575 1135 500 100000000000 [34006980613,34006980613,16972595968] 66890800332017664 16069662627007 99517979619753984 oO,
 K4 1073741824 1135 500 2911 1000 0 [] 0 0 1 oO,
 K4 1082776008 2911 1000 3 1 100000000000 [17539303230] 61245500303738540 13616453255144007 86993688994821177344 oO,
 K4 1074758344 3 1 2179 200 3844 [557] 29764092 9066139087857 3954064046377926656 oO,
 K4 1073873032 2179 200 1979 100 1000000000 [39062500] 132000000000 10938441153 369738851779870720 oO
]
theorem RmU:MuS.all uls=true:=by decide+kernel
def MuT:List BQm:=[
 K2 2149122840 3145723 1000000000 [77576102,62411950] 20066000000000 60208288232571 11844849636474880000,
 K2 4296606488 5242873 1000000000 [38263051,101200000] 20066000000000 60208288232571 11844849636474880000,
 K2 6442614928 7340023 1000 [33] 205200 9130953519 253748606559846400,
 K2 8590065808 9437173 1000000000 [35997261] 133177051776 10938441153 369738851779870720,
 K2 10737549712 11534323 1000000000 [209343913] 194611937408 59674235849 195310524135636992,
 K2 12885033104 13631473 1000 [18] 142480 10938441153 369738851779870720
]
theorem RmV:MuT.all uls=true:=by decide+kernel
def MuU:List BQm:=[
 K2 15032516752 15728623 1000 [16] 143760 10938441153 369738851779870720,
 K2 17180000400 17825773 1000 [16] 143760 10938441153 369738851779870720,
 K2 19327484048 19922923 1000 [16] 143760 10938441153 369738851779870720,
 K2 33718408 4194298 100000000000 [4326680823] 19701995753100 9130953519 253748606559846400,
 K2 1110082312 4194298 1000000000 [60449827] 57866000000000 33371270717341 3779950129184768000,
 K2 2182677288 4194298 1000000000 [14376653,31337225] 20066000000000 60208288232571 11844849636474880000
]
theorem RmW:MuU.all uls=true:=by decide+kernel
def MuV:List BQm:=[
 K4 3256419107 4194298 1048575 1979 100 100000000000 [11774627102,3924875701,2003000000] 2088820010000000 60208288232571 11844849636474880000 oO,
 K4 4336999331 5242873 1048575 513 100 100000000000 [29828107404,9942702468,3300703234] 59372450267227504 794089897642743 4713256050220072960 oO,
 K4 4328521728 513 100 526 100 0 [] 0 0 1 oO,
 K4 4335310112 526 100 1979 100 0xe8d4a51000 [31397562760] 0x541864aeab2d340 3544709125488467 20576128496861970432 oO,
 K2 6478791464 7340023 1000000000 [23861676,7510814] 60057624852400 33371270717341 3779950129184768000,
 K2 8623653032 9437173 100000000000 [202062293,350000000] 20890000000000 9130953519 253748606559846400,
 K2 10771104160 11534323 1000000000 [17452605] 214683797120 59674235849 195310524135636992,
 K2 12920095528 13631473 1000000000 [39313051,7003572] 21732785360000 60208288232571 11844849636474880000
]
theorem RmX:MuV.all uls=true:=by decide+kernel
def MuW:List BQm:=[
 K2 15066071200 15728623 1000 [1] 145424 10938441153 369738851779870720,
 K2 17213554848 17825773 1000 [1] 144400 10938441153 369738851779870720,
 K2 19361038496 19922923 10000 [4] 1507264 10938441153 369738851779870720,
 K2 67272840 6291448 1000 [34] 201200 9130953519 253748606559846400
]
theorem RmY:MuW.all uls=true:=by decide+kernel
def JjT:List BQm:=MuS++MuT++MuU++MuV++MuW
theorem RmZ:JjT.all uls=true:=by
 simp only[JjT,List.all_append,RmU,RmV,RmW,RmX,RmY,Bool.true_and]
def MuX:List BQm:=[
 K2 1141014664 6291448 100000000000 [4074392002] 20185121599600 9130953519 253748606559846400,
 K2 2214756576 6291448 1000000000 [19166667] 213666666400 20482333289 211652056816025600,
 K2 3289973536 6291448 1000000000 [14307143] 21231571420000 60208288232571 11844849636474880000,
 K2 4363551920 6291448 100000000000 [4259203351,2440917108] 0x6622772bdca20 68221998890171 9002289538164326400,
 K2 5437457192 6291448 1000000000 [10436266,14307143] 21231571420000 60208288232571 11844849636474880000,
 K2 6511199011 7340023 3218706300000 [167151312835,33430262567,41274739054] 0xf62dedab4a6560 60208288232571 11844849636474880000
]
theorem Rma:MuX.all uls=true:=by decide+kernel
def MuY:List BQm:=[
 K2 8658682664 9437173 1000000000 [39313051,8258334] 22441333200000 60208288232571 11844849636474880000,
 K2 10806166312 11534323 1000000000 [38788051,7078572] 22677285600000 60208288232571 11844849636474880000,
 K4 12952174760 13631473 1048575 1979 100 100000000000 [199208355,187500000] 21525000100000 9130953519 253748606559846400 oO,
 K2 15099625632 15728623 1000000000 [1348806] 143058230272 10938441153 369738851779870720,
 K2 17248617256 17825773 1000000000 [39313051,4850000] 23186000000000 60208288232571 11844849636474880000,
 K2 19394592928 19922923 100000000000 [71022728] 0xd60ba236000 10938441153 369738851779870720
]
theorem Rmb:MuY.all uls=true:=by decide+kernel
def MuZ:List BQm:=[
 K2 102302472 8388598 1000000000 [100150000] 19085500000000 60208288232571 11844849636474880000,
 K2 1174569096 8388598 1000 [31] 206400 9130953519 253748606559846400,
 K2 2248310944 8388598 79121288000 [377429497] 0xecb7c272b98 9130953519 253748606559846400,
 K2 3323527968 8388598 1000000000 [11127778] 21422333320000 60208288232571 11844849636474880000,
 K2 4397269792 8388598 1000000000 [12518750] 21338875000000 60208288232571 11844849636474880000,
 K4 5476032307 8388598 1048575 1979 100 100000000000 [50687156821,10137431364,1924448256,2515778769] 43755881982632140 9339981492963369 33706919737218301952 oO
]
theorem Rmc:MuZ.all uls=true:=by decide+kernel
def Mua:List BQm:=[
 K2 6544885155 8388598 4229824056480 [1173492338495,234698467699,67500348825] 0x1a7025311e2f2c0 7575976000339 670640209995497472,
 K4 7623679907 8388598 1048575 1979 100 100000000000 [34876328565,6975265713,2497536268] 45846527445155840 9981535704634433 34677344978279071744 oO,
 K2 8692237096 9437173 9956431100000 [119162954247,89698392910] 0x3147dd074909960 60208288232571 11844849636474880000,
 K2 10838245864 11534323 0xe8d4a51000 [48591097054,15937500000] 373062500000000 57054523493 127934503741030400,
 K2 12987204392 13631473 1000000000 [39313051,5447223] 23787166340000 60208288232571 11844849636474880000,
 K2 15134688040 15728623 1000000000 [39838051,4850000] 24059000000000 60208288232571 11844849636474880000
]
theorem Rmd:Mua.all uls=true:=by decide+kernel
def JjU:List BQm:=MuX++MuY++MuZ++Mua
theorem Rme:JjU.all uls=true:=by
 simp only[JjU,List.all_append,Rma,Rmb,Rmc,Rmd,Bool.true_and]
def Mub:List BQm:=[
 K2 17280663776 17825773 1000000000 [1116618] 193565341952 25219379017 301479362685829120,
 K2 19429655336 19922923 1000000000 [39838051,3997917] 24458874540000 60208288232571 11844849636474880000,
 K2 134348936 10485748 1000 [23] 137808 10938441153 369738851779870720,
 K2 1209598752 10485748 1000000000 [11127778] 20086999960000 60208288232571 11844849636474880000,
 K2 2283340576 10485748 1000000000 [9910000] 20921800000000 60208288232571 11844849636474880000,
 K2 3355607200 10485748 2200 [7] 460000 9130953519 253748606559846400
]
theorem Rmf:Mub.all uls=true:=by decide+kernel
def Muc:List BQm:=[
 K2 4429316512 10485748 1000000000 [18933870] 216835151360 59674235849 195310524135636992,
 K2 5503058336 10485748 1000000000 [17477419] 223546478464 59674235849 195310524135636992,
 K2 6578307872 10485748 1000000000 [8258334] 22441333200000 60208288232571 11844849636474880000,
 K4 7657122096 10485748 1048575 1979 100 100000000000 [2930030855,3226661073] 47844518348230740 11876407000448699 29428219503714500608 oO,
 K2 8725808035 10485748 0xe8d4a51000 [109918158066,15702594009,9141865223] 0x54702e03ea90c1 5874252012029 956349117910482944,
 K4 9799484387 10485748 1048575 1979 100 100000000000 [24807886363,3543983766,857335176] 2295700009237081 68521846600935 10637294293615640576 oO
]
theorem Rmg:Muc.all uls=true:=by decide+kernel
def Mud:List BQm:=[
 K2 10877046248 11534323 100000000000 [3402096541,1023905724] 0x6126015ab503a0 1013819544286181 11754955922944819200,
 K2 13021086760 13631473 2460611952000 [19418505028,18562810999] 84419659093996800 386461220033 45952276107362304,
 K2 15168242472 15728623 1000000000 [39838051,4409091] 24861454480000 60208288232571 11844849636474880000,
 K2 17314218400 17825773 1000000000 [4349167] 285598397440 59674235849 195310524135636992,
 K2 19461701856 19922923 1000000000 [548928] 199990042624 25219379017 301479362685829120,
 K2 167903368 12582898 1000 [20] 139920 10938441153 369738851779870720
]
theorem Rmh:Mud.all uls=true:=by decide+kernel
def Mue:List BQm:=[
 K2 1241645192 12582898 1000 [20] 141200 10938441153 369738851779870720,
 K2 2316895008 12582898 1000000000 [8258334] 20954833080000 60208288232571 11844849636474880000,
 K2 3389128928 12582898 100000000000 [630983714] 0xe77d4a61e00 25219379017 301479362685829120,
 K2 4462903456 12582898 1000 [2] 214600 9130953519 253748606559846400,
 K2 5536645296 12582898 100000000000 [324392002,200000000] 21500000000000 9130953519 253748606559846400,
 K2 6611862304 12582898 1000000000 [6128125] 23256062500000 60208288232571 11844849636474880000
]
theorem Rmi:Mue.all uls=true:=by decide+kernel
def JjV:List BQm:=Mub++Muc++Mud++Mue
theorem Rmj:JjV.all uls=true:=by
 simp only[JjV,List.all_append,Rmf,Rmg,Rmh,Rmi,Bool.true_and]
def Muf:List BQm:=[
 K2 7684096416 12582898 1000000000 [11290736] 246081860096 59674235849 195310524135636992,
 K2 8759345952 12582898 1000000000 [6128125] 23501187500000 60208288232571 11844849636474880000,
 K2 9833087792 12582898 100000000000 [1323642288,653666667] 0x849d094111d20 60208288232571 11844849636474880000,
 K2 10906829600 12582898 1000000000 [6536667] 23329599860000 60208288232571 11844849636474880000,
 K2 11980571432 12582898 0x9184e72a000 [472157052,65366666667] 0x33cd579d782dd20 60208288232571 11844849636474880000,
 K2 13058084323 13631473 100000000000 [13849645931,1538849548,921315755] 0x64019765d53484 1013819544286181 11754955922944819200
]
theorem Rmk:Muf.all uls=true:=by decide+kernel
def Mug:List BQm:=[
 K2 15201796904 15728623 7634467900000 [106872272659,38975967700] 0x294b951ba6f9f80 60208288232571 11844849636474880000,
 K2 17347969320 17825773 100000000000 [3434417148,322115385] 0x61b447969b20 69687238113 251662971070054400,
 K2 19496764200 19922923 1000000000 [39838051,3426786] 26206535400000 60208288232571 11844849636474880000,
 K2 201457800 14680048 1000 [16] 142736 10938441153 369738851779870720,
 K2 1275199624 14680048 1000 [16] 143760 10938441153 369738851779870720,
 K2 2350449440 14680048 1000000000 [7003572] 21032428160000 60208288232571 11844849636474880000
]
theorem Rml:Mug.all uls=true:=by decide+kernel
def Muh:List BQm:=[
 K2 3424191264 14680048 1000000000 [6536667] 21760799780000 60208288232571 11844849636474880000,
 K2 4497933088 14680048 1000000000 [6128125] 22398125000000 60208288232571 11844849636474880000,
 K2 5570167008 14680048 100000000000 [413078247] 0xf6ff6050e00 25219379017 301479362685829120,
 K2 6643941552 14680048 100000000000 [74392002,166666667] 21699999998400 9130953519 253748606559846400,
 K2 7717650848 14680048 1000000000 [8244637] 258787458560 59674235849 195310524135636992,
 K2 8792900384 14680048 1000000000 [4850000] 24350000000000 60208288232571 11844849636474880000
]
theorem Rmm:Muh.all uls=true:=by decide+kernel
def Mui:List BQm:=[
 K2 9865134496 14680048 1000000000 [6696429] 270142855168 59674235849 195310524135636992,
 K2 10938876320 14680048 1000000000 [7031250] 268600000000 59674235849 195310524135636992,
 K2 12014142384 14680048 0xe8d4a51000 [22984736684,5990124808] 0x5b0fa442e4dfc0 5874252012029 956349117910482944,
 K2 13086359968 14680048 1000000000 [6541851] 272945368960 59674235849 195310524135636992,
 K2 14161626024 14680048 0xe8d4a51000 [11004487069,5990124808] 0x5b0fa442e4dfc0 5874252012029 956349117910482944,
 K2 15235351336 15728623 7634467900000 [28920337259,38975967700] 0x294b951ba6f9f80 60208288232571 11844849636474880000
]
theorem Rmn:Mui.all uls=true:=by decide+kernel
def JjW:List BQm:=Muf++Mug++Muh++Mui
theorem Rmo:JjW.all uls=true:=by
 simp only[JjW,List.all_append,Rmk,Rml,Rmm,Rmn,Bool.true_and]
def Muj:List BQm:=[
 K2 17381327264 17825773 1000000000 [3718335] 292876143360 59674235849 195310524135636992,
 K2 19528859947 19922923 0xe8d4a51000 [481680440771,37052341597,8402203857,2341597797] 410799999989614 75436160115 419422475857690624,
 K2 235012232 16777198 1000 [16] 142736 10938441153 369738851779870720,
 K2 1308754056 16777198 1000 [16] 143760 10938441153 369738851779870720,
 K2 2382495904 16777198 1000 [1] 144656 10938441153 369738851779870720,
 K2 3456237728 16777198 1000 [1] 144912 10938441153 369738851779870720
]
theorem Rmp:Muj.all uls=true:=by decide+kernel
def Muk:List BQm:=[
 K2 4529979808 16777198 1000000000 [6756480] 259326768640 59674235849 195310524135636992,
 K2 5603721376 16777198 1000000000 [1175020] 143923028480 10938441153 369738851779870720,
 K2 6677463200 16777198 10000000000 [11172259] 1447046805120 10938441153 369738851779870720,
 K2 7751237808 16777198 100000000000 [311435951,119047620] 22099999992000 9130953519 253748606559846400,
 K2 8824947104 16777198 1000000000 [5521853] 275885371776 59674235849 195310524135636992,
 K2 9900196640 16777198 1000000000 [4217392] 24999477760000 60208288232571 11844849636474880000
]
theorem Rmq:Muk.all uls=true:=by decide+kernel
def Mum:List BQm:=[
 K2 10973938464 16777198 1000000000 [4619048] 24710285440000 60208288232571 11844849636474880000,
 K2 12046254371 16777198 100000000000 [23660531571,2150957416,462936218] 49294015707380 18105098157 90150005262254080,
 K2 13119914403 16777198 1000000000 [315693540,28699413,3580730] 293791660800 59674235849 195310524135636992,
 K2 14193656227 16777198 1000000000 [231562086,21051099,3736414] 292695645440 59674235849 195310524135636992,
 K2 15267398051 16777198 1000000000 [191464222,17405839,3736414] 292695645440 59674235849 195310524135636992,
 K2 16341139811 16777198 100000000000 [21243294533,1931208594,305706522] 26147826085120 49382804045 220181538761867264
]
theorem Rmr:Mum.all uls=true:=by decide+kernel
def Mun:List BQm:=[
 K2 17416389480 17825773 0xe8d4a51000 [11988115307,4556521740] 0x5bfb91b3cc2580 12918938301717 2315230960943104000,
 K2 19562414379 19922923 0xe8d4a51000 [403887358432,31068258340,1377410469,2601775330] 405888888877432 75436160115 419422475857690624,
 K2 268566664 18874348 1000 [16] 142736 10938441153 369738851779870720,
 K2 1342308488 18874348 1000 [16] 143760 10938441153 369738851779870720,
 K2 2416050336 18874348 10000 [5] 1496000 10938441153 369738851779870720,
 K2 3489792416 18874348 1000000000 [7401316] 244157893120 59674235849 195310524135636992
]
theorem Rms:Mun.all uls=true:=by decide+kernel
def JjX:List BQm:=Muj++Muk++Mum++Mun
theorem Rmt:JjX.all uls=true:=by
 simp only[JjX,List.all_append,Rmp,Rmq,Rmr,Rms,Bool.true_and]
def Muo:List BQm:=[
 K2 4563534240 18874348 1000000000 [4338437] 276795684864 59674235849 195310524135636992,
 K2 5637276064 18874348 1000000000 [4145545] 280264027520 59674235849 195310524135636992,
 K2 6712525600 18874348 1000000000 [4409091] 23803272640000 60208288232571 11844849636474880000,
 K2 7786267424 18874348 1000000000 [4171740] 24385868400000 60208288232571 11844849636474880000,
 K2 8858534048 18874348 1200 [1] 270400 9130953519 253748606559846400,
 K2 9932243168 18874348 640 [1] 120832 25219379017 301479362685829120
]
theorem RmD:Muo.all uls=true:=by decide+kernel
def Mup:List BQm:=[
 K2 11007492896 18874348 1000000000 [3690385] 25695153400000 60208288232571 11844849636474880000,
 K2 12081234720 18874348 1000000000 [3553704] 26066925600000 60208288232571 11844849636474880000,
 K2 13153501424 18874348 1000000000 [10472267,2200000] 278800000000 20482333289 211652056816025600,
 K2 14227423536 18874348 100000000000 [1073326221,354924579] 0x68aac2027fc6 621298411841 2149014850435547136,
 K2 15301165360 18874348 100000000000 [718401642,354924579] 0x68aac2027fc6 621298411841 2149014850435547136,
 K2 16374694307 18874348 1000000000 [545572965,41967152,1446760] 315555548160 59674235849 195310524135636992
]
theorem RmE:Mup.all uls=true:=by decide+kernel
def Muq:List BQm:=[
 K2 17448436131 18874348 1000000000 [529881852,40760143,1446760] 315555548160 59674235849 195310524135636992,
 K2 18522210723 18874348 1000000000 [120673990,9282615,5248582] 424122120800 49031386399 141318429868032000,
 K2 19596017955 19922923 100000000000 [31140941979,2395457075,302343159] 60255555575560 19653526677 92636838048563200
]
theorem RmF:Muq.all uls=true:=by decide+kernel
def JjY:List BQm:=Muo++Mup++Muq
theorem RmG:JjY.all uls=true:=by
 simp only[JjY,List.all_append,RmD,RmE,RmF,Bool.true_and]
def G1A:List BQm:=JjT++JjU++JjV++JjW++JjX++JjY
theorem RmH:G1A.all uls=true:=by
 simp only[G1A,List.all_append,RmZ,Rme,Rmj,Rmo,Rmt,RmG,Bool.true_and]
open ubl
open utP (GSs Mxv)
def EVu {α:Type*} (p:α ->Bool):List α ->List α × List α
 | []=>([],[])
 | x::xs=>
   if p x then
    let pr:=EVu p xs
    (x::pr.1,pr.2)
   else ([],x::xs)
lemma Jr3 {α:Type*} (p:α ->Bool) (L:List α):
  (∀ x∈(EVu p L).1,x∈L/\p x=true)/\
  (∀ x∈(EVu p L).2,x∈L):=by
 induction L with
 | nil=>simp[EVu]
 | cons a t ih=>
   unfold EVu
   by_cases hp:p a=true
   .simp only[hp,↓reduceIte]
    refine ⟨?_,fun x hx=>List.mem_cons_of_mem a (ih.2 x hx)⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    .exact ⟨List.mem_cons_self,hp⟩
    .exact ⟨List.mem_cons_of_mem a (ih.1 x hx').1,(ih.1 x hx').2⟩
   .simp only[hp,↓reduceIte]
    exact ⟨fun _ h=>(List.not_mem_nil h).elim,fun _ hx=>hx⟩
abbrev CeM:ℚ:=1979/100
def u6T {α:Type*} (lo hi:α ->ℕ × ℕ)
  (DoC DFF CfA CIx:ℕ) (rows:List α):Bool:=
 if CfA*DFF<DoC*CIx then true
 else GSs lo hi DoC DFF CfA CIx rows
theorem G2P {α:Type*} (lo hi:α ->ℕ × ℕ)
  (DoC DFF CfA CIx:ℕ) (HXC:0<DFF) (Fr3:0<CIx)
  (L:List α) (AM9:u6T lo hi DoC DFF CfA CIx L=true)
  (x:ℚ) (hlo:(DoC:ℚ)/(DFF:ℚ)<=x) (hhi:x<=(CfA:ℚ)/(CIx:ℚ)):
  ∃ c∈L,((lo c).1:ℚ)/((lo c).2:ℚ)<=x/\x<=((hi c).1:ℚ)/((hi c).2:ℚ):=by
 have AFX:=(div_le_div_iff₀ (by exact_mod_cast HXC:(0:ℚ)<DFF)
  (by exact_mod_cast Fr3:(0:ℚ)<CIx)).mp (hlo.trans hhi)
 have hn:¬ CfA*DFF<DoC*CIx:=not_lt_of_ge (by exact_mod_cast AFX)
 exact Mxv lo hi DoC DFF CfA CIx HXC Fr3 L
  (by simpa only [u6T,if_neg hn] using AM9) x hlo hhi
noncomputable abbrev RoX:=ukI.u1l
theorem RmS:
  u95.all DEz.IiO=true:=by decide+kernel
def ID4:List (ℕ × ℕ):=
 ((List.range 13).map (2*·)).flatMap fun d1=>
  ((d1+1)::((List.range 13).map (2*·)).filter (d1+1<·)).map fun ApO=>(d1,ApO)
def uzY (d1 ApO:ℕ):ℕ × ℕ:=
 if d1==4 && ApO==5 then (28,5)
 else if ApO==d1+1 then (ApO*wY-1,wY)
 else (ApO,1)
def G4I {α:Type*} (K5:ℕ × ℕ ->α ->Bool)
    (test:ℕ × ℕ ->List α ->Bool):List (ℕ × ℕ) ->List α ->Bool
  | [],_=>true
  | key::keys,rows=>
    let part:=EVu (K5 key) rows
    test key part.1 && G4I K5 test keys part.2
theorem M4l {α:Type*} {K5:ℕ × ℕ ->α ->Bool}
    {test:ℕ × ℕ ->List α ->Bool} {keys:List (ℕ × ℕ)} {rows:List α}
    (ok:G4I K5 test keys rows=true):
    ∀ k∈keys,∃ run:List α,
      (∀ c∈run,c∈rows/\ K5 k c=true)/\ test k run=true:=by
  induction keys generalizing rows with
  | nil=>simp
  | cons key keys ih=>
    intro k hk
    have hs:=Jr3 (K5 key) rows
    rw [G4I,Bool.and_eq_true] at ok
    rcases List.mem_cons.mp hk with rfl | h
    . exact ⟨_,hs.1,ok.1⟩
    . obtain ⟨run,good,checked⟩:=ih ok.2 k h
      exact ⟨run,fun c hc=>⟨hs.2 c (good c hc).1,(good c hc).2⟩,checked⟩
def JqB (k:ℕ × ℕ) (c:DEz):Bool:=
 c.d1==k.1 && c.ApO==k.2
def JqD (k:ℕ × ℕ) (run:List DEz):Bool:=
 u6T (fun c=>(c.AP8,c.ANo)) (fun c=>(c.AIs,c.AGM))
  (uzY k.1 k.2).1 (uzY k.1 k.2).2 1979 100 run
def RoV:Bool:=
 G4I JqB JqD ID4 u95
theorem S1q:RoV=true:=by decide+kernel
theorem SCY (d1 ApO:ℕ) (Ilm:d1<=24) (Onj:d1 % 2=0)
  (hd0:ApO=d1+1\/(d1+1<ApO/\ApO<=24/\ApO % 2=0))
  (AZp:ℚ)
  (hlo:((uzY d1 ApO).1:ℚ)/((uzY d1 ApO).2:ℚ)<=AZp)
  (hhi:AZp<=CeM):
  ∃ c∈u95,c.d1=d1/\c.ApO=ApO/\RoX c=true/\
   (c.AP8:ℚ)/(c.ANo:ℚ)<=AZp/\AZp<=(c.AIs:ℚ)/(c.AGM:ℚ):=by
 have L5:(d1,ApO)∈ID4:=by
  unfold ID4
  rw[List.mem_flatMap]
  refine ⟨d1,List.mem_map.mpr ⟨d1/2,List.mem_range.mpr (by omega),by omega⟩,?_⟩
  rw[List.mem_map]
  rcases hd0 with rfl | ⟨hgt,hle,hev⟩
  .exact ⟨d1+1,by simp,rfl⟩
  .refine ⟨ApO,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨?_,by simp;omega⟩),rfl⟩
   exact List.mem_map.mpr ⟨ApO/2,List.mem_range.mpr (by omega),by omega⟩
 obtain ⟨run,hrun,DSx⟩:=M4l (K5:=JqB) (test:=JqD)
  (keys:=ID4) (rows:=u95) S1q (d1,ApO) L5
 unfold JqD at DSx
 have MT:0<(uzY d1 ApO).2:=by
  unfold uzY;split_ifs<;>norm_num[wY]
 obtain ⟨c,hc_filt,hclo,hchi⟩:=G2P
  (fun c:DEz=>(c.AP8,c.ANo)) (fun c:DEz=>(c.AIs,c.AGM))
  (uzY d1 ApO).1 (uzY d1 ApO).2 1979 100 MT (by norm_num) _ DSx AZp hlo hhi
 have ⟨hc_mem,BLB⟩:=hrun c hc_filt
 simp only[JqB,Bool.and_eq_true,beq_iff_eq] at BLB
 exact ⟨c,hc_mem,BLB.1,BLB.2,List.all_eq_true.mp RmT c hc_mem,hclo,hchi⟩
def ID5:List (ℕ × ℕ):=
 ((List.range 12).map (2*·)).flatMap fun d2=>
  ((List.range 25).filter fun d1=>d1<=d2+1 || d1 % 2==0).map fun d1=>(d1,d2)
def JqC (k:ℕ × ℕ) (c:BQm):Bool:=
 c.d1==k.1 && c.d2==k.2
def JqE (k:ℕ × ℕ) (run:List BQm):Bool:=
 u6T (fun c=>(c.AP8,c.ANo)) (fun c=>(c.AIs,c.AGM))
  (max (k.2+2) (k.1+1)*wY-2) wY 1979 100 run
def RoY:Bool:=
 G4I JqC JqE ID5 G1A
theorem S1r:RoY=true:=by decide+kernel
theorem SCZ (d1 d2:ℕ) (O1f:d2<=22) (Md:d2 % 2=0)
  (Ilm:d1<=24) (FnJ:d1<=d2+1\/d1 % 2=0)
  (AZp:ℚ) (hlo:((max (d2+2) (d1+1)*wY-2:ℕ):ℚ)/(wY:ℚ)<=AZp) (hhi:AZp<=CeM):
  ∃ c∈G1A,c.d1=d1/\c.d2=d2/\uls c=true/\
   (c.AP8:ℚ)/(c.ANo:ℚ)<=AZp/\AZp<=(c.AIs:ℚ)/(c.AGM:ℚ):=by
 have L5:(d1,d2)∈ID5:=by
  unfold ID5
  rw[List.mem_flatMap]
  refine ⟨d2,List.mem_map.mpr ⟨d2/2,List.mem_range.mpr (by omega),by omega⟩,?_⟩
  rw[List.mem_map]
  refine ⟨d1,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,rfl⟩
  simp only[Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq];exact FnJ
 obtain ⟨run,hrun,DSx⟩:=M4l (K5:=JqC) (test:=JqE)
  (keys:=ID5) (rows:=G1A) S1r (d1,d2) L5
 unfold JqE at DSx
 obtain ⟨c,hc_filt,hclo,hchi⟩:=G2P
  (fun c:BQm=>(c.AP8,c.ANo)) (fun c:BQm=>(c.AIs,c.AGM))
  (max (d2+2) (d1+1)*wY-2) wY 1979 100 (by norm_num[wY]) (by norm_num) _ DSx AZp hlo hhi
 have ⟨hc_mem,BLB⟩:=hrun c hc_filt
 simp only[JqC,Bool.and_eq_true,beq_iff_eq] at BLB
 exact ⟨c,hc_mem,BLB.1,BLB.2,List.all_eq_true.mp RmH c hc_mem,hclo,hchi⟩
open Polynomial ubi ubw umb
open ucn ukp udo
open utP (AiB)
open u3V hiding AiB
open ucq u1P ukA
open uAnm
open ukM (A)
open ubx (ufs Tg udz)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary BCHKSSubstitutionVanish uiw ucV
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
open udD (uxs u3t uvk
 uqg uxR u5x uu2)
private lemma M9 {F:Type*} [Field F]
  (f g:Nd F) (df dg:ℕ) (hf:f.natDegree<=df) (hg:g.natDegree<=dg)
  (P:Polynomial F) (MN:f.eval P=0) (MP:g.eval P=0) (AGG:0<df+dg):
  Polynomial.resultant f g df dg=0:=by
 let ψ:Polynomial F→+*RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 have hψ:Function.Injective ψ:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 apply hψ;rw[map_zero,<-Polynomial.resultant_map_map]
 have L6:(f.map ψ).IsRoot (ψ P):=by
  rw[Polynomial.IsRoot.def,Polynomial.eval_map_apply,MN,map_zero]
 have L7:(g.map ψ).IsRoot (ψ P):=by
  rw[Polynomial.IsRoot.def,Polynomial.eval_map_apply,MP,map_zero]
 have hdf:(f.map ψ).natDegree<=df:=Polynomial.natDegree_map_le.trans hf
 have hdg:(g.map ψ).natDegree<=dg:=Polynomial.natDegree_map_le.trans hg
 by_cases hfn:f.map ψ=0
 .rw[hfn,Polynomial.resultant_zero_left]
  by_cases EMw:dg=0
  .subst EMw
   have hgn:g.map ψ=0:=by
    have I8J:(g.map ψ).natDegree=0:=Nat.eq_zero_of_le_zero hdg
    have hC:=Polynomial.eq_C_of_natDegree_eq_zero I8J
    rw[hC,Polynomial.IsRoot.def,Polynomial.eval_C] at L7
    rw[hC,L7,map_zero]
   rw[hgn,Polynomial.coeff_zero,zero_pow (by omega:df≠0),mul_zero]
  .rw[zero_pow EMw,zero_mul]
 .by_cases hgn:g.map ψ=0
  .rw[hgn,Polynomial.resultant_zero_right]
   by_cases hdf0:df=0
   .subst hdf0
    have M8:f.map ψ=0:=by
     have M5:(f.map ψ).natDegree=0:=Nat.eq_zero_of_le_zero hdf
     have hC:=Polynomial.eq_C_of_natDegree_eq_zero M5
     rw[hC,Polynomial.IsRoot.def,Polynomial.eval_C] at L6
     rw[hC,L6,map_zero]
    exact absurd M8 hfn
   .rw[zero_pow hdf0,zero_mul]
  .rcases Polynomial.dvd_iff_isRoot.mpr L6 with ⟨f',hf'⟩
   have Ln:f'≠0:=fun h0=>hfn (by rw[hf',h0,mul_zero])
   have Lg:(f.map ψ).natDegree=1+f'.natDegree:=by
    rw[hf',Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) Ln,Polynomial.natDegree_X_sub_C]
   have LP:Polynomial.resultant (f.map ψ) (g.map ψ) (f.map ψ).natDegree (g.map ψ).natDegree=0:=by
    rw[Lg,hf']
    have h1:=Polynomial.resultant_mul_left (Polynomial.X-Polynomial.C (ψ P)) f' (g.map ψ)
     (g.map ψ).natDegree le_rfl
    rw[Polynomial.natDegree_X_sub_C] at h1
    rw[h1]
    have ASi:=Polynomial.resultant_X_sub_C_left (g.map ψ) (g.map ψ).natDegree (ψ P) le_rfl
    rw[ASi,Polynomial.IsRoot.def.mp L7,zero_mul]
   rw[show df=(f.map ψ).natDegree+(df-(f.map ψ).natDegree) by omega,
    Polynomial.resultant_add_left_deg _ _ _ _ _ le_rfl,
    show dg=(g.map ψ).natDegree+(dg-(g.map ψ).natDegree) by omega,
    Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl,LP]
   ring
private lemma MM (d0 d1 k:ℕ) (hd0:d0<=max d0 (d1+1)):
  upu d1 (max d0 (d1+1)) k<=utu d0 d1 k:=by
 unfold upu
 by_cases hle:d0<=d1+1
 .have CfF:max d0 (d1+1)=d1+1:=Nat.max_eq_right hle
  rw[CfF];simp only[beq_self_eq_true,↓reduceIte]
  unfold JrM
  exact MyM (fun d=>utu d d1 k) (List.range (d1+2))
   (utu 0 d1 k) d0 (List.mem_range.mpr (by omega))
 .have CfF:max d0 (d1+1)=d0:=Nat.max_eq_left (by omega)
  rw[CfF]
  have UA:(d0==d1+1)=false:=beq_false_of_ne (by omega)
  simp only[UA,Bool.false_eq_true,↓reduceIte]
  exact le_rfl
theorem M6A {Mg:ℕ} (WZ:UK wY Mg 1 ->Fld)
  (y:Idx ->Fld) (k:Idx ->ℕ)
  (Amv:∀ i:Idx,AHM (∑ e:UK wY Mg 1,YS (WZ e)*udF (BinaryIRSProfile.domain i) (y i) e.1) (k i))
  (P:Polynomial Fld) (Azg:P.natDegree<=wY)
  (Az:Finset Idx) (hAz:A<=Az.card)
  (BSG:∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=y i)
  (A1m:ABm (∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1) P=0)
  (A92:(∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1).coeff 1≠0)
  (ByD:(Mg:ℚ)/(wY:ℚ)<=CeM)
  (FnF:2<=((∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1).coeff 1).natDegree ->
   Polynomial.resultant
    ((∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1).coeff 0)
    ((∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1).coeff 1)
    ((∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1).coeff 0).natDegree
    ((∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1).coeff 1).natDegree≠0)
  (Lq:¬ (((∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1).coeff 1).natDegree=4/\
   ((∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1).coeff 0).natDegree<=5/\
   (Mg:ℚ)/(wY:ℚ)<28/5)):
  ∃ c:DEz,0<c.m/\1<=c.s/\0<c.AGM/\0<c.Agy/\0<c.AYm/\
   (Mg:ℚ)/(wY:ℚ)<=(c.AIs:ℚ)/(c.AGM:ℚ)/\
   (c.Agy:ℚ)/(c.AYm:ℚ)<
    ukI.BF0 1 c.m c.s ((Mg:ℚ)/(wY:ℚ))-(∑ i:Idx,A1f 1 c.m c.s (k i))/(N:ℚ)/\
   Cwu 1 c.m c.s c.AIs c.AGM c.Agy c.AYm 1=true/\
   Cwu 1 c.m c.s c.AIs c.AGM c.Agy c.AYm 2=true:=by
 set XB:Wa Fld:=∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1
 set f0:Nd Fld:=XB.coeff 0
 set f1:Nd Fld:=XB.coeff 1
 set d0:ℕ:=f0.natDegree
 set d1:ℕ:=f1.natDegree
 set ApO:ℕ:=max d0 (d1+1)
 have AsN:0<wY:=by norm_num[wY]
 have BMh:(0:ℚ)<(wY:ℚ):=by exact_mod_cast AsN
 have Dod:ADM XB=0/\XB.natDegree<=1/\AAE wY XB<=Mg:=
  (upr (by norm_num[wY]) XB).mpr ⟨WZ,rfl,fun c' hc'=>by
   funext ⟨⟨k',r',b',a'⟩,he⟩
   have hr:=((uew wY Mg 1 AsN k' r' b' a').mp he).1
   rcases (show r'=0\/r'=1 by omega) with rfl | rfl
   .have h:=congrArg (fun Q:Wa Fld=>((Q.coeff k').coeff (2*b')).coeff (2*a')) hc'
    dsimp only[XB] at h;rw[uha AsN,uha AsN] at h
    simpa [he] using h.symm
   .have h:=congrArg (fun Q:Wa Fld=>((Q.coeff k').coeff (2*b'+1)).coeff (2*a')) hc'
    dsimp only[XB] at h;rw[uha AsN,uha AsN] at h
    have h1:(2*b'+1) % 2=1:=by omega
    have h2:(2*a') % 2=0:=by omega
    have h3:(2*b'+1)/2=b':=by omega
    have h4:(2*a')/2=a':=by omega
    simpa [h1,h2,h3,h4,he] using h.symm⟩
 have ⟨_,hd1_ev,_,hd0_par⟩:=SNg Dod.1 Dod.2.1
 have I79:Arr wY f1+(wY-1)<=Mg:=by
  simpa only [one_mul] using u3Q Dod.2.2 1 A92
 have EzW:Arr wY f0<=Mg:=by simpa using GA4 Dod.2.2 0
 have Iln:d1*wY<=Arr wY f1:=by
  have hlc:=Polynomial.leadingCoeff_ne_zero.mpr A92
  have hle:=(uoe wY (Arr wY f1) f1).mp le_rfl d1 _ (Polynomial.leadingCoeff_ne_zero.mpr hlc)
  omega
 have Ib4:2*Mg<=51*wY:=by
  have:2*(Mg:ℚ)<=51*(wY:ℚ):=by
   have DEj:(Mg:ℚ)/(wY:ℚ)<=51/2:=ByD.trans (by norm_num[CeM])
   have:=(div_le_div_iff₀ BMh (by norm_num:(0:ℚ)<2)).mp DEj;linarith
  exact_mod_cast this
 have O9O:Arr wY f1+1048574<=Mg:=I79
 have Osf:d1*1048575<=Arr wY f1:=Iln
 have Ose:2*Mg<=51*1048575:=Ib4
 have FFd:d1<=24:=by omega
 have LI:ApO=d1+1\/(d1+1<ApO/\ApO<=24/\ApO % 2=0):=by
  by_cases hle:d0<=d1+1
  .exact Or.inl (Nat.max_eq_right hle)
  .right
   have heq:ApO=d0:=Nat.max_eq_left (by omega)
   have hev:d0 % 2=0:=hd0_par.resolve_left hle
   have B9L:f0≠0:=by intro h0;simp[d0,h0] at hle
   have Ill:d0*1048575<=Mg:=by
    have hlc:=Polynomial.leadingCoeff_ne_zero.mpr B9L
    have L9:=(uoe wY Mg f0).mp EzW d0 _ (Polynomial.leadingCoeff_ne_zero.mpr hlc)
    exact (Nat.le_add_left (d0*wY) _).trans L9
   refine ⟨by omega,by omega,by omega⟩
 have Lo:((uzY d1 ApO).1:ℚ)/((uzY d1 ApO).2:ℚ)<=(Mg:ℚ)/(wY:ℚ):=by
  unfold uzY
  by_cases h45:d1=4/\ApO=5
  .have hb:(d1==4 && ApO==5)=true:=by simp[h45.1,h45.2]
   rw[if_pos hb]
   by_contra hlt;push Not at hlt
   exact Lq ⟨h45.1,by omega,hlt⟩
  .have hb:(d1==4 && ApO==5)=false:=by
    rw[Bool.and_eq_false_iff,beq_eq_false_iff_ne,beq_eq_false_iff_ne]
    by_cases h1:d1=4
    .exact Or.inr fun h2=>h45 ⟨h1,h2⟩
    .exact Or.inl h1
   rw[if_neg (by simp[hb])]
   by_cases heq:ApO=d1+1
   .simp only[heq,beq_self_eq_true,↓reduceIte]
    apply div_le_div_of_nonneg_right _ BMh.le
    have h1:(d1+1)*wY-1<=Mg:=by change (d1+1)*1048575-1<=Mg;omega
    exact_mod_cast h1
   .have UA:(ApO==d1+1)=false:=beq_false_of_ne heq
    simp only[UA,Bool.false_eq_true,↓reduceIte,Nat.cast_one,div_one]
    have LR:d1+1<d0:=by omega
    have B9L:f0≠0:=by intro h0;simp[d0,h0] at LR
    have Ill:d0*wY<=Mg:=by
     have hlc:=Polynomial.leadingCoeff_ne_zero.mpr B9L
     have L9:=(uoe wY Mg f0).mp EzW d0 _ (Polynomial.leadingCoeff_ne_zero.mpr hlc)
     omega
    rw[le_div_iff₀ BMh]
    have:ApO=d0:=Nat.max_eq_left (by omega)
    rw[this];exact_mod_cast Ill
 obtain ⟨c,hc_mem,APH,hcd0,hc_entry,A0O,Av9⟩:=
  SCY d1 ApO FFd hd1_ev LI ((Mg:ℚ)/(wY:ℚ)) Lo ByD
 have AM9:ukI.u1l c=true:=hc_entry
 have GU6:f1.eval P≠0:=by
  intro h0
  by_cases hd1_0:d1=0
  .have hC:=Polynomial.eq_C_of_natDegree_eq_zero hd1_0
   rw[hC,Polynomial.eval_C] at h0
   exact A92 (by rw[hC,h0,map_zero])
  .have K8:2<=d1:=by change d1 % 2=0 at hd1_ev;omega
   have Lw:f0.eval P=0:=by
    have EZq:XB=Polynomial.C f0+Polynomial.C f1*Polynomial.X:=by
     rw[Polynomial.ext_iff];intro r;cases r with
     | zero=>simp[f0]
     | succ r'=>cases r' with
      | zero=>simp[f1]
      | succ r''=>
        rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:XB.natDegree<r''.succ.succ)]
        simp[Polynomial.coeff_C,Polynomial.coeff_mul_X]
    have hev:=A1m
    change ABm XB P=0 at hev
    rw[EZq] at hev;unfold ABm at hev
    simpa [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,h0] using hev
   exact FnF K8 (M9 f0 f1 d0 d1 le_rfl le_rfl P Lw h0 (by omega))
 have EeE:∀ i:Idx,BR8 (BinaryIRSProfile.domain i) (y i) f1 (2*k i-1):=
  fun i=>(G2T AsN (BinaryIRSProfile.domain i) (y i) WZ (Amv i)).2
 have EHR:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=((Mg:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1:=by
  have BHX:∑ i∈Az,(2*k i-1)<=Mg-(wY-1):=
   u8v BinaryIRSProfile.domain Az wY (Mg-(wY-1)) f1 P (fun i=>2*k i-1)
    Azg (by omega) GU6 (fun i hi=>by rw[BSG i hi];exact EeE i)
  have hQ:((∑ i∈Az,(2*k i-1):ℕ):ℚ)<=((Mg-(wY-1):ℕ):ℚ):=by exact_mod_cast BHX
  rw[Nat.cast_sum] at hQ
  have h1:wY-1<=Mg:=by omega
  have h2:1<=wY:=by norm_num[wY]
  rw[Nat.cast_sub h1,Nat.cast_sub h2,Nat.cast_one] at hQ
  have heq:((Mg:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1=(Mg:ℚ)-((wY:ℚ)-1):=by
   field_simp[BMh.ne'];ring
  linarith
 have FFe:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ))<=
   ((Mg:ℚ)/(wY:ℚ)-1-(c.d1:ℚ))*(wY:ℚ)+1:=by
  rw[APH]
  have AuL:∀ i∈(Finset.univ:Finset Idx),
    (X-C (BinaryIRSProfile.domain i)) ^ (2*k i-1-d1)∣f1.leadingCoeff:=fun i _=>
   u8C (BinaryIRSProfile.domain i) (y i) f1 d1 (2*k i-1) rfl (EeE i)
  have EXf:f1.leadingCoeff.natDegree<=Mg-(wY-1)-d1*wY:=by
   have hnz:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr A92)
   have hle:=(uoe wY (Mg-(wY-1)) f1).mp (by omega) d1 _ hnz
   omega
  have BHX:=(uxL BinaryIRSProfile.domain Finset.univ f1.leadingCoeff
   (Polynomial.leadingCoeff_ne_zero.mpr A92) _ AuL).trans EXf
  have hQ:((∑ i:Idx,(2*k i-1-d1):ℕ):ℚ)<=((Mg-(wY-1)-d1*wY:ℕ):ℚ):=by
   exact_mod_cast BHX
  rw[Nat.cast_sum] at hQ
  have h1:wY-1+d1*wY<=Mg:=by omega
  have h2:1<=wY:=by norm_num[wY]
  rw[Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub h2,Nat.cast_mul,Nat.cast_one] at hQ
  have heq:((Mg:ℚ)/(wY:ℚ)-1-(d1:ℚ))*(wY:ℚ)+1=
    (Mg:ℚ)-((wY:ℚ)-1)-(d1:ℚ)*(wY:ℚ):=by
   field_simp[BMh.ne'];ring
  linarith
 have Fl4:2<=c.d1 ->
   (∑ i:Idx,(upu c.d1 c.ApO (k i):ℚ))<=
    ((c.d1:ℚ)*((Mg:ℚ)/(wY:ℚ))+
     ((max c.ApO (c.d1+1):ℕ):ℚ)*((Mg:ℚ)/(wY:ℚ)-1-(c.d1:ℚ)))*(wY:ℚ)+
     ((max c.ApO (c.d1+1):ℕ):ℚ):=by
  rw[APH,hcd0];intro K8
  have HaC:max ApO (d1+1)=ApO:=Nat.max_eq_left (by omega)
  rw[HaC]
  set R:Polynomial Fld:=f1.leadingCoeff ^ (ApO-d0)*Polynomial.resultant f0 f1 d0 d1
  have Ed8:R≠0:=mul_ne_zero (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr A92)) (FnF K8)
  have AuL:∀ i∈(Finset.univ:Finset Idx),
    (X-C (BinaryIRSProfile.domain i)) ^ upu d1 ApO (k i)∣R:=fun i _=>
   (pow_dvd_pow _ (MM d0 d1 (k i) (le_max_left _ _))).trans
    (SNh AsN (BinaryIRSProfile.domain i) (y i) WZ (Amv i) K8)
  have EXf:f1.leadingCoeff.natDegree<=Mg-(wY-1)-d1*wY:=by
   have hnz:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr A92)
   have hle:=(uoe wY (Mg-(wY-1)) f1).mp (by omega) d1 _ hnz;omega
  have LJ8:(Polynomial.resultant f0 f1 d0 d1).natDegree<=
    d1*Mg+d0*(Mg-(wY-1))-d0*d1*wY:=
   urX wY Mg (Mg-(wY-1)) d0 d1 f0 f1 EzW (by omega) le_rfl le_rfl
  have FHw:R.natDegree<=d1*Mg+ApO*(Mg-(wY-1)-d1*wY):=by
   have h1:R.natDegree<=(ApO-d0)*f1.leadingCoeff.natDegree+(Polynomial.resultant f0 f1 d0 d1).natDegree:=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_pow_le _)
   have h2:(ApO-d0)*f1.leadingCoeff.natDegree<=(ApO-d0)*(Mg-(wY-1)-d1*wY):=
    Nat.mul_le_mul_left _ EXf
   have LL:d0<=ApO:=le_max_left _ _
   have LRl:d0*d1*wY<=d0*(Mg-(wY-1)):=by
    rw[mul_assoc];exact Nat.mul_le_mul_left d0 (by omega)
   have FnL:d0*(Mg-(wY-1))-d0*d1*wY=d0*(Mg-(wY-1)-d1*wY):=by
    rw[mul_assoc d0 d1 wY,<-Nat.mul_sub]
   have DnY:(ApO-d0)*(Mg-(wY-1)-d1*wY)+d0*(Mg-(wY-1)-d1*wY)=
     ApO*(Mg-(wY-1)-d1*wY):=by
    rw[<-add_mul,Nat.sub_add_cancel LL]
   omega
  have BHX:=(uxL BinaryIRSProfile.domain Finset.univ R Ed8 _ AuL).trans FHw
  have hQ:((∑ i:Idx,upu d1 ApO (k i):ℕ):ℚ)<=
    ((d1*Mg+ApO*(Mg-(wY-1)-d1*wY):ℕ):ℚ):=by exact_mod_cast BHX
  rw[Nat.cast_sum] at hQ
  have h1:wY-1+d1*wY<=Mg:=by omega
  have h2:1<=wY:=by norm_num[wY]
  rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega),
   Nat.cast_sub h2,Nat.cast_mul,Nat.cast_one] at hQ
  have heq:((d1:ℚ)*((Mg:ℚ)/(wY:ℚ))+(ApO:ℚ)*((Mg:ℚ)/(wY:ℚ)-1-(d1:ℚ)))*(wY:ℚ)+
    (ApO:ℚ)=(d1:ℚ)*(Mg:ℚ)+(ApO:ℚ)*((Mg:ℚ)-((wY:ℚ)-1)-(d1:ℚ)*(wY:ℚ)):=by
   field_simp[BMh.ne'];ring
  linarith
 have ⟨hm0,hsurp_fn⟩:=ukI.RoW c AM9 ((Mg:ℚ)/(wY:ℚ)) A0O Av9 Az hAz k EHR FFe Fl4
 have BF6:0<c.m:=Nat.pos_of_ne_zero hm0
 have ⟨A5i,FKE,hcap2_fn⟩:=hsurp_fn BF6
 have DQV:1<=c.s/\0<c.AGM/\0<c.Agy/\0<c.AYm:=by
  unfold ukI.u1l at AM9
  have BZW:(c.m !=0)=true:=bne_iff_ne.mpr hm0
  by_contra Ar4
  push Not at Ar4
  have A01:(c.ANo==0 || c.AGM==0)=true \/
    (c.m !=0 && (c.s<1 || c.vx==0 || c.Agy==0 || c.AYm==0))=true:=by
   rcases lt_or_ge c.s 1 with hs | hs
   .exact Or.inr (by simp[BZW,hs])
   .rcases Nat.eq_zero_or_pos c.AGM with hd | hd
    .exact Or.inl (by simp[hd])
    .rcases Nat.eq_zero_or_pos c.Agy with hdn | hdn
     .exact Or.inr (by simp[BZW,hdn])
     .rcases Nat.eq_zero_or_pos c.AYm with hdd | hdd
      .exact Or.inr (by simp[BZW,hdd])
      .have:=Ar4 hs hd hdn;omega
  rcases A01 with hf | hf
  .simp[hf] at AM9
  .split_ifs at AM9<;>simp_all
 refine ⟨c,BF6,DQV.1,DQV.2.1,DQV.2.2.1,DQV.2.2.2,Av9,A5i,FKE,?_⟩
 exact hcap2_fn (List.all_eq_true.mp RmS c hc_mem)
theorem Sxi
  (Kc Kl:Idx ->Fld) {Mg AXI q₀:ℕ} (B9X:q₀=1\/q₀=2)
  (ByD:(Mg:ℚ)/(wY:ℚ)<=CeM)
  (hDZ:AXI<=468)
  (WZ:UK wY Mg 1 ->Polynomial Fld)
  (ADE:Irreducible (AZy (∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1)))
  (Bhf:(∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1).natDegree=1)
  (ByB:AAE wY (∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1)=Mg)
  (CC3:wYZ q₀ (∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1)<=AXI)
  (S:Finset Fld) (P:Fld ->Polynomial Fld) (Az:Fld ->Finset Idx)
  (hP:∀ z∈S,(P z).natDegree<=wY)
  (A1m:∀ z∈S,ABm (ZG (∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1) z) (P z)=0)
  (AeP:∀ z∈S,A<=(Az z).card)
  (AV1:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z ^ q₀*Kl i)
  (Ar4:∀ z∈S,ufs Kc Kl (Az z))
  (AOM: let F:=∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1
        ¬((F.coeff 1).natDegree=4/\(F.coeff 0).natDegree<=5/\(Mg:ℚ)/wY<28/5)):
  (S.card:ℚ)<=1200000000000000000:=by
 classical
 let XB:Wa (Polynomial Fld):=∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1
 have Bp2:XB≠0:=fun h0=>ADE.ne_zero (by change AZy XB=0;rw[h0,map_zero])
 have A92:XB.coeff 1≠0:=by
  rw[<-Bhf,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr Bp2
 have ARc:1*(wY-1)<=Mg:=by
  have h1:=uxR (le_of_eq ByB) 1 A92;omega
 have EeB:∀ k' j' i',(((XB.coeff k').coeff j').coeff i').natDegree<=AXI:=
  unG CC3
 have Mo:∀ e:UK wY Mg 1,(WZ e).natDegree<=AXI:=by
  intro e
  by_cases he:WZ e=0
  .simp[he]
  .have h1:=F9W (by norm_num[wY]) WZ CC3 e he
   omega
 let Loc (i:Idx):AHu (Polynomial Fld):=
  ∑ e:UK wY Mg 1,YS (WZ e)*udF (Polynomial.C (BinaryIRSProfile.domain i)) (Tg Kc Kl q₀ i) e.1
 have Cxm:∀ i:Idx,Loc i≠0:=fun i=>
  u4m (Polynomial.C (BinaryIRSProfile.domain i)) (Tg Kc Kl q₀ i) WZ Bp2
 let k:Idx ->ℕ:=fun i=>C57 (Loc i)
 have Bxx:∀ i:Idx,AHM (Loc i) (k i)/\(∀ m,k i<m ->∃ p q,p+q=k i/\AVm (Loc i) p q≠0):=
  fun i=>⟨u5r (Cxm i),fun _ _=>uyc (Cxm i)⟩
 have Ls:∀ (z:Fld) (i:Idx),
   AHM (∑ e:UK wY Mg 1,
    YS ((WZ e).eval z)*udF (BinaryIRSProfile.domain i) (Kc i+z ^ q₀*Kl i) e.1) (k i):=by
  intro z i
  have h1:=u1H (BinaryIRSProfile.domain i) (Tg Kc Kl q₀ i) WZ z (Bxx i).1
  simpa only [udz] using h1
 let f0:=XB.coeff 0
 let f1:=XB.coeff 1
 have K9:∀ j a,((f0.coeff j).coeff a).natDegree<=AXI:=fun j a=>EeB 0 j a
 have Kj:∀ j a,((f1.coeff j).coeff a).natDegree<=AXI:=fun j a=>EeB 1 j a
 have MZ:f0.natDegree<=20:=by
  by_cases h0:f0=0
  .simp[h0]
  .have hw0:AiB wY f0<=Mg:=by
    simpa only [Nat.zero_mul,Nat.sub_zero] using u5x (le_of_eq ByB) 0
   have h1:=uu2 wY f0 h0
   have hwY:wY=1048575:=rfl
   have L8:2*Mg<=41*wY:=by
    have hwQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
    have DEj:(Mg:ℚ)/(wY:ℚ)<=41/2:=ByD.trans (by norm_num[CeM])
    have:=(div_le_div_iff₀ hwQ (by norm_num:(0:ℚ)<2)).mp DEj
    exact_mod_cast (show (2:ℚ)*(Mg:ℚ)<=41*(wY:ℚ) by linarith)
   rw[hwY] at hw0 h1 L8
   omega
 have Mc:f1.natDegree<=20:=by
  have hw1:AiB wY f1+(wY-1)<=Mg:=by
   simpa only [one_mul] using uxR (le_of_eq ByB) 1 A92
  have h1:=uu2 wY f1 A92
  have hwY:wY=1048575:=rfl
  have L8:2*Mg<=41*wY:=by
   have hwQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
   have DEj:(Mg:ℚ)/(wY:ℚ)<=41/2:=ByD.trans (by norm_num[CeM])
   have:=(div_le_div_iff₀ hwQ (by norm_num:(0:ℚ)<2)).mp DEj
   exact_mod_cast (show (2:ℚ)*(Mg:ℚ)<=41*(wY:ℚ) by linarith)
  rw[hwY] at hw1 h1 L8
  omega
 have hT4:¬(f1.natDegree=4/\f0.natDegree<=5/\(Mg:ℚ)/wY<28/5):=AOM
 let CL4:Finset Fld:=
  if hd1:2<=f1.natDegree then
   S.filter fun z=>
    (uep f0 z).natDegree=f0.natDegree/\
    (uep f1 z≠0/\(uep f1 z).natDegree=f1.natDegree)/\
    (Polynomial.resultant f0 f1 f0.natDegree f1.natDegree).map (Polynomial.evalRingHom z)≠0
  else
   S.filter fun z=>
    (uep f0 z).natDegree=f0.natDegree/\
    (uep f1 z≠0/\(uep f1 z).natDegree=f1.natDegree)
 have Iew:S.card<=CL4.card+42*AXI:=by
  dsimp only[CL4]
  split_ifs with hd1
  .have ⟨B9L,_,hres_ne⟩:=u06 XB ADE Bhf (by change 1<=f1.natDegree;omega)
   let B0:=S.filter fun z=>(uep f0 z).natDegree≠f0.natDegree
   let B1:=S.filter fun z=>¬ (uep f1 z≠0/\(uep f1 z).natDegree=f1.natDegree)
   let B2:=S.filter fun z=>(Polynomial.resultant f0 f1 f0.natDegree f1.natDegree).map (Polynomial.evalRingHom z)=0
   have hB0:B0.card<=AXI:=uxs f0 B9L K9 S
   have hB1:B1.card<=AXI:=u3t f1 A92 Kj S
   have hB2:B2.card<=(f0.natDegree+f1.natDegree)*AXI:=
    uqg _ hres_ne (udD.uvk f0 f1 f0.natDegree f1.natDegree AXI K9 Kj) S
   have AQ2:S ⊆ (S.filter fun z=>(uep f0 z).natDegree=f0.natDegree/\
     (uep f1 z≠0/\(uep f1 z).natDegree=f1.natDegree)/\
     (Polynomial.resultant f0 f1 f0.natDegree f1.natDegree).map (Polynomial.evalRingHom z)≠0) ∪ (B0 ∪ (B1 ∪ B2)):=by
    intro z hz;simp only[Finset.mem_union,B0,B1,B2,Finset.mem_filter]
    by_cases h0:(uep f0 z).natDegree=f0.natDegree
    .by_cases h1:uep f1 z≠0/\(uep f1 z).natDegree=f1.natDegree
     .by_cases h2:(Polynomial.resultant f0 f1 f0.natDegree f1.natDegree).map (Polynomial.evalRingHom z)=0
      .exact Or.inr (Or.inr (Or.inr ⟨hz,h2⟩))
      .exact Or.inl ⟨hz,h0,h1,h2⟩
     .exact Or.inr (Or.inr (Or.inl ⟨hz,h1⟩))
    .exact Or.inr (Or.inl ⟨hz,h0⟩)
   have hle:=(Finset.card_le_card AQ2).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
   have:(f0.natDegree+f1.natDegree)*AXI<=40*AXI:=Nat.mul_le_mul_right AXI (by omega)
   omega
  .let B0:=S.filter fun z=>(uep f0 z).natDegree≠f0.natDegree
   let B1:=S.filter fun z=>¬ (uep f1 z≠0/\(uep f1 z).natDegree=f1.natDegree)
   have hB0:B0.card<=AXI:=by
    by_cases B9L:f0=0
    .dsimp only[B0];rw[B9L];simp[uep]
    .exact uxs f0 B9L K9 S
   have hB1:B1.card<=AXI:=u3t f1 A92 Kj S
   have AQ2:S ⊆ (S.filter fun z=>(uep f0 z).natDegree=f0.natDegree/\
     (uep f1 z≠0/\(uep f1 z).natDegree=f1.natDegree)) ∪ (B0 ∪ B1):=by
    intro z hz;simp only[Finset.mem_union,B0,B1,Finset.mem_filter]
    by_cases h0:(uep f0 z).natDegree=f0.natDegree
    .by_cases h1:uep f1 z≠0/\(uep f1 z).natDegree=f1.natDegree
     .exact Or.inl ⟨hz,h0,h1⟩
     .exact Or.inr (Or.inr ⟨hz,h1⟩)
    .exact Or.inr (Or.inl ⟨hz,h0⟩)
   have hle:=(Finset.card_le_card AQ2).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
   omega
 have K6:CL4 ⊆ S:=by dsimp only[CL4];split_ifs<;>exact Finset.filter_subset _ _
 have hcl:(CL4.card:ℚ)<=(EV6 1:ℚ):=by
  by_cases DeR:CL4.Nonempty
  .obtain ⟨z0,hz0⟩:=DeR
   have Ezd:z0∈S:=K6 hz0
   have FRd:ZG XB z0=∑ e:UK wY Mg 1,cC ((WZ e).eval z0)*ucS e.1:=
    usp WZ z0
   have Hr0:(∑ e:UK wY Mg 1,cC ((WZ e).eval z0)*ucS e.1).coeff 0=uep f0 z0:=by
    rw[<-FRd];simp only[ZG,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f0]
   have EMx:(∑ e:UK wY Mg 1,cC ((WZ e).eval z0)*ucS e.1).coeff 1=uep f1 z0:=by
    rw[<-FRd];simp only[ZG,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f1]
   have ⟨hd0z,IiS,I8E,hresz⟩:
     (uep f0 z0).natDegree=f0.natDegree/\
     uep f1 z0≠0/\
     (uep f1 z0).natDegree=f1.natDegree/\
     (2<=(uep f1 z0).natDegree ->
      Polynomial.resultant (uep f0 z0) (uep f1 z0)
       (uep f0 z0).natDegree (uep f1 z0).natDegree≠0):=by
    dsimp only[CL4] at hz0
    split_ifs at hz0 with hd1
    .obtain ⟨_,h0,⟨hne1,h1⟩,h2⟩:=Finset.mem_filter.mp hz0
     refine ⟨h0,hne1,h1,fun _=>?_⟩
     rw[h0,h1]
     have hm:=Polynomial.resultant_map_map f0 f1 f0.natDegree f1.natDegree
      (Polynomial.mapRingHom (Polynomial.evalRingHom z0))
     rw[<-Polynomial.coe_mapRingHom,<-hm] at h2
     exact h2
    .obtain ⟨_,h0,⟨hne1,h1⟩⟩:=Finset.mem_filter.mp hz0
     exact ⟨h0,hne1,h1,fun hge=>by omega⟩
   obtain ⟨c,BF6,hs,Bu3,hδN,DIi,hcHi,A5i,FKE,hcap2_fn⟩:=
    M6A (fun e=>(WZ e).eval z0) (fun i=>Kc i+z0 ^ q₀*Kl i) k
     (Ls z0) (P z0) (hP z0 Ezd) (Az z0) (AeP z0 Ezd)
     (fun i hi=>(AV1 z0 Ezd i).mp hi) (by rw[<-FRd];exact A1m z0 Ezd)
     (by rw[EMx];exact IiS) ByD
     (fun h2=>by rw[Hr0,EMx];exact hresz (by rw[<-EMx];exact h2))
     (by rw[Hr0,EMx,hd0z,I8E];exact hT4)
   have HaD:Cwu 1 c.m c.s c.AIs c.AGM c.Agy c.AYm q₀=true:=by
    rcases B9X with rfl | rfl
    .exact FKE
    .exact hcap2_fn
   exact ukI.MuL Kc Kl HaD B9X le_rfl hs BF6
    Bu3 hδN DIi ARc hcHi WZ ADE Bhf ByB CC3 k
    (fun i=>⟨(Bxx i).1,(Bxx i).2 c.m⟩) A5i CL4 P Az
    (fun z hz=>hP z (K6 hz)) (fun z hz=>A1m z (K6 hz))
    (fun z hz=>AeP z (K6 hz)) (fun z hz=>AV1 z (K6 hz))
    (fun z hz=>Ar4 z (K6 hz)) hDZ
  .rw[Finset.not_nonempty_iff_eq_empty.mp DeR,Finset.card_empty,Nat.cast_zero]
   positivity
 have Bko:(S.card:ℚ)<=(CL4.card:ℚ)+42*(AXI:ℚ):=by exact_mod_cast Iew
 have hz:(AXI:ℚ)<=468:=by exact_mod_cast hDZ
 dsimp only[EV6] at hcl;norm_num at hcl
 have Lx:(CL4.card:ℚ)<=1199999999999979000:=by exact_mod_cast hcl
 linarith only[Bko,Lx,hz]
