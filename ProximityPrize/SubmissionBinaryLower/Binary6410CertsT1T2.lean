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
private abbrev _zC:udo.CapWitness:=⟨false,0,0,0,0,0,0,0,0,0⟩
private def _u6 (m:ℕ) (xs:List ℕ):ℕ×ℕ×ℕ×ℕ×ℕ×ℕ:=
 let p (b:ℕ) (l:List ℕ):ℕ×List ℕ:=match b with | 0=>(0,l) | _=>match l with | a::t=>(a,t) | []=>(0,[])
 let (v0,xs):=p (m&&&1) xs; let (v1,xs):=p (m&&&2) xs; let (v2,xs):=p (m&&&4) xs
 let (v3,xs):=p (m&&&8) xs; let (v4,xs):=p (m&&&16) xs; let (v5,_):=p (m&&&32) xs
 (v0,v1,v2,v3,v4,v5)
private def _1f (p clo cld chi chd vx:ℕ) (xs:List ℕ) (u:ℤ) (dn dd:ℕ) (c1:udo.CapWitness) (hc:Bool) (c2:udo.CapWitness):T1Cert:=
 let (a,b,c,d,_,_):=_u6 (p&&&15) xs
 ⟨p>>>28,(p>>>22)&&&63,clo,cld,chi,chd,(p>>>12)&&&1023,(p>>>4)&&&255,a,b,c,d,vx,u,dn,dd,c1,hc,c2⟩
private def _1a (p clo cld vx:ℕ) (xs:List ℕ) (u:ℤ) (dn dd:ℕ):T1Cert:=
 _1f p clo cld 1979 100 vx xs u dn dd _zC true _zC
private def _2f (p clo cld chi chd vx:ℕ) (xs:List ℕ) (u:ℤ) (dn dd:ℕ) (c:udo.CapWitness):T2Cert:=
 let (a,b,c1,d,e,f):=_u6 (p&&&63) xs
 ⟨p>>>30,(p>>>24)&&&63,clo,cld,chi,chd,(p>>>14)&&&1023,(p>>>6)&&&255,a,b,c1,d,e,f,vx,u,dn,dd,c⟩
private def _2a (p clo vx:ℕ) (xs:List ℕ) (u:ℤ) (dn dd:ℕ):T2Cert:=
 _2f p clo 1048575 1979 100 vx xs u dn dd _zC
def uAqK:List T1Cert:=[
 _1a 4890820 1048574 1048575 1000000000 [92413189] 28269258837900 6316867 687454958,
 _1a 8511535 2 1 1000000000 [2,2,59503424,2] 906446918400 1 1024,
 _1a 16834580 4 1 1000 [33] 203596 1 1024,
 _1a 25206804 6 1 1000 [34] 110200 6436100 7683221477,
 _1a 33595412 8 1 1000 [31] 112300 1022380 138789391,
 _1a 41984020 10 1 1000 [29] 113900 3819809 280328627,
 _1a 50364516 12 1 1000000000 [213213108] 172189249792 280905587 999548636,
 _1a 58753044 14 1 10000000 [258895] 790876480 1 32,
 _1a 67141652 16 1 1000 [16] 85736 10154656 985352471,
 _1a 75530260 18 1 1000 [16] 85736 6281090 415132349,
 _1a 549863628 3145724 1048575 1000000000 [84964302,13613570] 0xa1001b391e0 1 512,
 _1a 554344648 4 1 1000000000 [12019503] 30592636363300 967339 277770084,
 _1a 562151464 6 1 1000000000 [6138393] 852624998432 1408022 318891151,
 _1a 570466351 8 1 1000000000 [2,2,2,8892696] 139200901400 5371002 555691807,
 _1a 578854936 10 1 10000 [24] 1184000 1 1024,
 _1a 587243544 12 1 1000 [2] 119200 3602997 394375955,
 _1a 595632152 14 1 10000 [15] 1225000 9239015 867862672,
 _1a 604020760 16 1 1000 [1] 128600 1483496 241004525,
 _1a 612409368 18 1 1000 [1] 126400 15732017 988486798,
 _1a 1094967608 28 5 23064 [683] 135058940 1 2048,
 _1a 1099195144 6 1 1000000000 [54408164] 0xa0606c9b560 12380356 5550109427,
 _1a 1107353640 8 1 1000 [7] 253096 1 512,
 _1a 1115717736 10 1 1000000000 [18298319] 192392270208 36366739 422569931,
 _1a 1124237416 12 1 1000000000 [7656250] 2216000000000 10775462 211674181
]
theorem uBaV:uAqK.all ukI.u1l=true:=by decide +kernel
def uAqL:List T1Cert:=[
 _1a 1132503064 14 1 10000 [13] 1260200 2240683 2247549820,
 _1a 1140891672 16 1 1000 [1] 129000 4034629 970920136,
 _1a 1149280280 18 1 1000 [1] 127600 6544192 660012641,
 _1a 1640063176 7340024 1048575 0xe8d4a51000 [40057129195] 996758134618980 1 512,
 _1f 1644208299 8 1 99 8 978670000 [1084884390,216976878,31806775] 335683810000 1 512 _zC true _zC,
 _1f 1644208264 99 8 67 4 1000000000 [22500001] 329999994400 129683787 625597318 _zC true _zC,
 _1a 1644208152 67 4 10000 [15] 1282000 5799289 801742240,
 _1a 1652719720 10 1 1000000000 [7656250] 2338500000000 6256775 895312431,
 _1a 1660977192 12 1 10000000000 [45921416] 1137858820096 4660101 760211408,
 _1a 1669373999 14 1 1000000000 [2,2,2,3321349] 172836843200 5635765 461949004,
 _1a 1677762584 16 1 100000000000 [113636364] 0xb9de1df25c0 1 1024,
 _1a 1686151192 18 1 10000 [8] 1322000 4665415 4658040232,
 _1f 2185273480 9437174 1048575 72351673 4194300 1000000000 [25666667] 314833332500 6551983 512234190 _zC true _zC,
 _1a 2185265256 72351673 4194300 1000000000 [6023598] 268582236544 80812909 557798415,
 _1f 2189459560 10 1 71 4 100000000 [1657011] 20773369986 1 512 _zC true _zC,
 _1a 2189467672 71 4 10000000000 [13888889] 1274999999000 1 32768,
 _1a 2197848168 12 1 1000000000 [10660656] 232230057472 31634425 680342444,
 _1a 2206245000 14 1 1000000000 [14318182] 384409090000 39321930 301342309,
 _1a 2214633608 16 1 1000000000 [10416667] 418999996800 171569957 951007854,
 _1a 2223022216 18 1 1000000000 [7307693] 459384605000 168688311 829572712,
 _1f 2730524776 11534324 1048575 76545973 4194300 1000000000 [11718750] 228250000000 1 256 _zC true _zC,
 _1a 2730524776 76545973 4194300 1000000000 [4836310] 275452376960 2943611 24596685,
 _1a 2734727304 12 1 100000000 [1615385] 37684613500 1 16,
 _1a 2743115912 14 1 1000000000 [10416667] 429416663800 81210439 978791024,
 _1a 2751496296 16 1 1000000000 [4926717] 273117855232 55889129 724674673
]
theorem uBaW:uAqL.all ukI.u1l=true:=by decide +kernel
def uAqM:List T1Cert:=[
⟨10,18,18,1,1979,100,8,2,0,0,0,13950893,10000000000,1376785713024,1,512,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 _1a 3275792523 13631474 1048575 100000000000 [80918009352,8990889928,1000000000] 43800000000000 219282631 9201786795,
 _1a 3279986824 14 1 1000 [9] 452000 34265109 992853083,
 _1a 3288367176 16 1 1000000000 [3904855] 209011427840 15794559 807147512,
 _1a 3296763967 18 1 1000000000 [2,2,2,2634833] 257992106000 1 256,
 _1a 3821052043 15728624 1048575 1000 [140,13,7] 482900 11283851 392329348,
 _1a 3825238123 16 1 1000000000 [279917002,25447001,3442797] 289338980032 40445410 960706807,
 _1a 3833634952 18 1 1000000000 [6666667] 488333329300 85491302 794245125,
 _1a 4366311560 17825774 1048575 1000000000 [7307693] 480576914700 23076850 272336429,
 _1a 4370497608 18 1 1000 [1] 239120 253635 26559991,
 _1a 4911571083 19922924 1048575 1000000000 [878765802,67597370,4354839] 533403220900 26663377 293483102
]
theorem uBaX:uAqM.all ukI.u1l=true:=by decide +kernel
def u95:List T1Cert:=uAqK ++ uAqL ++ uAqM
theorem uBaZ:u95.all ukI.u1l=true:=by
 simp only[u95,List.all_append,uBaV,uBaW,uBaX,Bool.true_and]
noncomputable def uls (c:T2Cert):Bool :=
 uje.recover77 c || ukI.uAD5 c
def uAqN:List T2Cert:=[
 _2a 164040 2097148 100000000000 [13214739702] 18978526029800 101928074 9271253103,
 _2f 1083152651 2097148 1048575 2272 1000 0x2386f26fc10000 [0xbab87360f33df,0xbab87360f33df,0x5d30b893ef451] 0x167e6e92af6e9de0000 1 4096 _zC,
 _2f 1073741824 1136 500 291 100 0 [] 0 0 1 _zC,
 _2f 1080267336 291 100 3 1 316808 [54215] 101199880288 1 6443 _zC,
 _2f 1074758344 3 1 2179 200 3844 [557] 29764092 1 2048 _zC,
 _2f 1073873032 2179 200 1979 100 1000000000 [39062500] 132000000000 8712749 858681616 _zC
]
theorem uBaa:uAqN.all uls=true:=by decide +kernel
def uAqO:List T2Cert:=[
 _2a 2149122840 3145723 1000000000 [77576102,62411950] 20066000000000 3509722 308496517,
 _2a 4296606488 5242873 1000000000 [38263051,101200000] 20066000000000 22625842 983089171,
 _2a 6442614928 7340023 1000 [33] 205200 1 512,
 _2a 8590065808 9437173 1000000000 [35997261] 133177051776 9570951 656283089,
 _2a 10737549712 11534323 1000000000 [209343913] 194611937408 138037107 777164798,
 _2a 12885033104 13631473 1000 [18] 142480 1 512
]
theorem uBab:uAqO.all uls=true:=by decide +kernel
def uAqP:List T2Cert:=[
 _2a 15032516752 15728623 1000 [16] 143760 10531210 945816869,
 _2a 17180000400 17825773 1000 [16] 143760 9424067 526120805,
 _2a 19327484048 19922923 1000 [16] 143760 11255255 541535439,
 _2a 33718408 4194298 100000000000 [4326680823] 19701995753100 29110493 3486902550,
 _2a 1110082312 4194298 1000000000 [60449827] 57866000000000 5663297 921500324,
 _2a 2182677288 4194298 1000000000 [14376653,31337225] 20066000000000 10601117 854028301
]
theorem uBac:uAqP.all uls=true:=by decide +kernel
def uAqQ:List T2Cert:=[
 _2a 3256419107 4194298 1000000000 [118726653,39575551,20030000] 20888200000000 1 4096,
 _2f 4336720547 5242873 1048575 516 100 500000 [148560,49520,16437] 277542500000 1 5527 _zC,
 _2f 4328521728 516 100 526 100 0 [] 0 0 1 _zC,
 _2f 4335310112 526 100 1979 100 0xe8d4a51000 [31397562760] 0x541864aeab2d340 1 1024 _zC,
 _2a 6478791464 7340023 1000000000 [23861676,7510814] 60057624852400 1 256,
 _2a 8623653032 9437173 100000000000 [202062293,350000000] 20890000000000 1 512,
 _2a 10771104160 11534323 1000000000 [17452605] 214683797120 76570059 773801993,
 _2a 12920095528 13631473 1000000000 [39313051,7003572] 21732785360000 2491459 37214492
]
theorem uBad:uAqQ.all uls=true:=by decide +kernel
def uAqR:List T2Cert:=[
 _2a 15066071200 15728623 1000 [1] 145424 1 512,
 _2a 17213554848 17825773 1000 [1] 144400 9340107 723346024,
 _2a 19361038496 19922923 10000 [4] 1507264 1 2048,
 _2a 67272840 6291448 1000 [34] 201200 8381437 917997929
]
theorem uBae:uAqR.all uls=true:=by decide +kernel
def uAaK:List T2Cert:=uAqN ++ uAqO ++ uAqP ++ uAqQ ++ uAqR
theorem uBaf:uAaK.all uls=true:=by
 simp only[uAaK,List.all_append,uBaa,uBab,uBac,uBad,uBae,Bool.true_and]
def uAqS:List T2Cert:=[
 _2a 1141014664 6291448 100000000000 [4074392002] 20185121599600 53730019 8625149283,
 _2a 2214756576 6291448 1000000000 [19166667] 213666666400 7722887 533509689,
 _2a 3289973536 6291448 1000000000 [14307143] 21231571420000 1 256,
 _2a 4363551920 6291448 100000000000 [4259203351,2440917108] 0x6622772bdca20 31910149 3614220659,
 _2a 5437457192 6291448 1000000000 [10436266,14307143] 21231571420000 1 512,
 _2a 6511199011 7340023 3218706300000 [167151312835,33430262567,41274739054] 0xf62dedab4a6560 1 1024
]
theorem uBag:uAqS.all uls=true:=by decide +kernel
def uAqT:List T2Cert:=[
 _2a 8658682664 9437173 1000000000 [39313051,8258334] 22441333200000 1 256,
 _2a 10806166312 11534323 1000000000 [38788051,7078572] 22677285600000 8670701 398865625,
 _2a 12952174752 13631473 10000 [16] 2175600 1 32768,
 _2a 15099625632 15728623 1000000000 [1348806] 143058230272 2807259 398733665,
 _2a 17248617256 17825773 1000000000 [39313051,4850000] 23186000000000 61637752 850162593,
 _2a 19394592928 19922923 100000000000 [71022728] 0xd60ba236000 59754409 8982113757
]
theorem uBah:uAqT.all uls=true:=by decide +kernel
def uAqU:List T2Cert:=[
 _2a 102302472 8388598 1000000000 [100150000] 19085500000000 19865385 248617066,
 _2a 1174569096 8388598 1000 [31] 206400 5460395 792523089,
 _2a 2248310944 8388598 79121288000 [377429497] 0xecb7c272b98 1 128,
 _2a 3323527968 8388598 1000000000 [11127778] 21422333320000 21061766 980408343,
 _2a 4397269792 8388598 1000000000 [12518750] 21338875000000 10817677 978942288,
 _2a 5470848163 8388598 0x38d7ea4c68000 [317143658810325,63428731762065,0xdf57789ffea] 0x10db9404c5e351058 1 8192
]
theorem uBai:uAqU.all uls=true:=by decide +kernel
def uAqV:List T2Cert:=[
 _2a 6544885155 8388598 4229824056480 [1173492338495,234698467699,67500348825] 0x1a7025311e2f2c0 1 2048,
 _2a 7617840099 8388598 3916503756000 [829648623915,165929724783,71604765640] 0x7cbff33a97e2c0 1 16384,
 _2a 8692237096 9437173 9956431100000 [119162954247,89698392910] 0x3147dd074909960 1 1024,
 _2a 10838245864 11534323 0xe8d4a51000 [48591097054,15937500000] 373062500000000 1 512,
 _2a 12987204392 13631473 1000000000 [39313051,5447223] 23787166340000 15009612 962831287,
 _2a 15134688040 15728623 1000000000 [39838051,4850000] 24059000000000 19159319 630429022
]
theorem uBaj:uAqV.all uls=true:=by decide +kernel
def uAaL:List T2Cert:=uAqS ++ uAqT ++ uAqU ++ uAqV
theorem uBak:uAaL.all uls=true:=by
 simp only[uAaL,List.all_append,uBag,uBah,uBai,uBaj,Bool.true_and]
def uAqW:List T2Cert:=[
 _2a 17280663776 17825773 1000000000 [1116618] 193565341952 1 2048,
 _2a 19429655336 19922923 1000000000 [39838051,3997917] 24458874540000 32131591 515947029,
 _2a 134348936 10485748 1000 [23] 137808 1 1024,
 _2a 1209598752 10485748 1000000000 [11127778] 20086999960000 69592065 923442719,
 _2a 2283340576 10485748 1000000000 [9910000] 20921800000000 48619437 875371046,
 _2a 3355607200 10485748 2200 [7] 460000 1 128
]
theorem uBal:uAqW.all uls=true:=by decide +kernel
def uAqX:List T2Cert:=[
 _2a 4429316512 10485748 1000000000 [18933870] 216835151360 4822790 126393223,
 _2a 5503058336 10485748 1000000000 [17477419] 223546478464 1 256,
 _2a 6578307872 10485748 1000000000 [8258334] 22441333200000 761245 81899964,
 _2a 7652033312 10485748 215622 [1961] 4715711946 1 16384,
 _2a 8725808035 10485748 0xe8d4a51000 [109918158066,15702594009,9141865223] 0x54702e03ea90c1 1 2048,
 _2a 9799484387 10485748 0xe8d4a51000 [248306629710,35472375672,8573351756] 0x518f451619200e 1 4096
]
theorem uBam:uAqX.all uls=true:=by decide +kernel
def uAqY:List T2Cert:=[
 _2a 10877046248 11534323 100000000000 [3402096541,1023905724] 0x6126015ab503a0 1 512,
 _2a 13021086760 13631473 2460611952000 [19418505028,18562810999] 84419659093996800 1 2048,
 _2a 15168242472 15728623 1000000000 [39838051,4409091] 24861454480000 5644377 546430780,
 _2a 17314218400 17825773 1000000000 [4349167] 285598397440 50271107 784431844,
 _2a 19461701856 19922923 1000000000 [548928] 199990042624 1 256,
 _2a 167903368 12582898 1000 [20] 139920 3840473 444316924
]
theorem uBan:uAqY.all uls=true:=by decide +kernel
def uAqZ:List T2Cert:=[
 _2a 1241645192 12582898 1000 [20] 141200 1 1024,
 _2a 2316895008 12582898 1000000000 [8258334] 20954833080000 52341943 695932807,
 _2a 3389128928 12582898 100000000000 [630983714] 0xe77d4a61e00 81705300 1931053363,
 _2a 4462903456 12582898 1000 [2] 214600 1 256,
 _2a 5536645296 12582898 100000000000 [324392002,200000000] 21500000000000 1 4096,
 _2a 6611862304 12582898 1000000000 [6128125] 23256062500000 10200396 544589885
]
theorem uBao:uAqZ.all uls=true:=by decide +kernel
def uAaM:List T2Cert:=uAqW ++ uAqX ++ uAqY ++ uAqZ
theorem uBap:uAaM.all uls=true:=by
 simp only[uAaM,List.all_append,uBal,uBam,uBan,uBao,Bool.true_and]
def uAqa:List T2Cert:=[
 _2a 7684096416 12582898 1000000000 [11290736] 246081860096 15292235 686949911,
 _2a 8759345952 12582898 1000000000 [6128125] 23501187500000 1 256,
 _2a 9833087792 12582898 100000000000 [1323642288,653666667] 0x849d094111d20 1 4096,
 _2a 10906829600 12582898 1000000000 [6536667] 23329599860000 1 2048,
 _2a 11980571432 12582898 0x9184e72a000 [472157052,65366666667] 0x33cd579d782dd20 1 2048,
 _2a 13058084323 13631473 100000000000 [13849645931,1538849548,921315755] 0x64019765d53484 42095584 9181005791
]
theorem uBaq:uAqa.all uls=true:=by decide +kernel
def uAqb:List T2Cert:=[
 _2a 15201796904 15728623 7634467900000 [106872272659,38975967700] 0x294b951ba6f9f80 1 2048,
 _2a 17347969320 17825773 100000000000 [3434417148,322115385] 0x61b447969b20 1 256,
 _2a 19496764200 19922923 1000000000 [39838051,3426786] 26206535400000 18260266 982508185,
 _2a 201457800 14680048 1000 [16] 142736 5960540 579776611,
 _2a 1275199624 14680048 1000 [16] 143760 1 256,
 _2a 2350449440 14680048 1000000000 [7003572] 21032428160000 66563382 702020635
]
theorem uBar:uAqb.all uls=true:=by decide +kernel
def uAqc:List T2Cert:=[
 _2a 3424191264 14680048 1000000000 [6536667] 21760799780000 31293242 408487751,
 _2a 4497933088 14680048 1000000000 [6128125] 22398125000000 51875564 854982709,
 _2a 5570167008 14680048 100000000000 [413078247] 0xf6ff6050e00 205546193 6936884804,
 _2a 6643941552 14680048 100000000000 [74392002,166666667] 21699999998400 1 2048,
 _2a 7717650848 14680048 1000000000 [8244637] 258787458560 54644136 925971403,
 _2a 8792900384 14680048 1000000000 [4850000] 24350000000000 9519790 736399793
]
theorem uBas:uAqc.all uls=true:=by decide +kernel
def uAqd:List T2Cert:=[
 _2a 9865134496 14680048 1000000000 [6696429] 270142855168 6125883 198843577,
 _2a 10938876320 14680048 1000000000 [7031250] 268600000000 18657463 626024277,
 _2a 12014142384 14680048 0xe8d4a51000 [22984736684,5990124808] 0x5b0fa442e4dfc0 1 2048,
 _2a 13086359968 14680048 1000000000 [6541851] 272945368960 1 128,
 _2a 14161626024 14680048 0xe8d4a51000 [11004487069,5990124808] 0x5b0fa442e4dfc0 1 2048,
 _2a 15235351336 15728623 7634467900000 [28920337259,38975967700] 0x294b951ba6f9f80 1 2048
]
theorem uBat:uAqd.all uls=true:=by decide +kernel
def uAaN:List T2Cert:=uAqa ++ uAqb ++ uAqc ++ uAqd
theorem uBau:uAaN.all uls=true:=by
 simp only[uAaN,List.all_append,uBaq,uBar,uBas,uBat,Bool.true_and]
def uAqe:List T2Cert:=[
 _2a 17381327264 17825773 1000000000 [3718335] 292876143360 44670931 986887108,
 _2a 19528859947 19922923 0xe8d4a51000 [481680440771,37052341597,8402203857,2341597797] 410799999989614 1 64,
 _2a 235012232 16777198 1000 [16] 142736 2135372 112318679,
 _2a 1308754056 16777198 1000 [16] 143760 4533502 301997453,
 _2a 2382495904 16777198 1000 [1] 144656 10946275 950881026,
 _2a 3456237728 16777198 1000 [1] 144912 8772260 922258129
]
theorem uBav:uAqe.all uls=true:=by decide +kernel
def uAqf:List T2Cert:=[
 _2a 4529979808 16777198 1000000000 [6756480] 259326768640 20771713 156012480,
 _2a 5603721376 16777198 1000000000 [1175020] 143923028480 7122639 903139157,
 _2a 6677463200 16777198 10000000000 [11172259] 1447046805120 1 512,
 _2a 7751237808 16777198 100000000000 [311435951,119047620] 22099999992000 1 1024,
 _2a 8824947104 16777198 1000000000 [5521853] 275885371776 8931631 129964047,
 _2a 9900196640 16777198 1000000000 [4217392] 24999477760000 15305149 890558361
]
theorem uBaw:uAqf.all uls=true:=by decide +kernel
def uAqg:List T2Cert:=[
 _2a 10973938464 16777198 1000000000 [4619048] 24710285440000 10222769 968183330,
 _2a 12046254371 16777198 100000000000 [23660531571,2150957416,462936218] 49294015707380 28393775 5872165428,
 _2a 13119914403 16777198 1000000000 [315693540,28699413,3580730] 293791660800 17219002 504527955,
 _2a 14193656227 16777198 1000000000 [231562086,21051099,3736414] 292695645440 9015722 269883203,
 _2a 15267398051 16777198 1000000000 [191464222,17405839,3736414] 292695645440 14602069 444494561,
 _2a 16341139811 16777198 100000000000 [21243294533,1931208594,305706522] 26147826085120 189051676 9285146105
]
theorem uBax:uAqg.all uls=true:=by decide +kernel
def uAqh:List T2Cert:=[
 _2a 17416389480 17825773 0xe8d4a51000 [11988115307,4556521740] 0x5bfb91b3cc2580 1 2048,
 _2a 19562414379 19922923 0xe8d4a51000 [403887358432,31068258340,1377410469,2601775330] 405888888877432 1 64,
 _2a 268566664 18874348 1000 [16] 142736 3655335 153350621,
 _2a 1342308488 18874348 1000 [16] 143760 17128809 863501734,
 _2a 2416050336 18874348 10000 [5] 1496000 1 1024,
 _2a 3489792416 18874348 1000000000 [7401316] 244157893120 42538641 273778583
]
theorem uBay:uAqh.all uls=true:=by decide +kernel
def uAaO:List T2Cert:=uAqe ++ uAqf ++ uAqg ++ uAqh
theorem uBaz:uAaO.all uls=true:=by
 simp only[uAaO,List.all_append,uBav,uBaw,uBax,uBay,Bool.true_and]
def uAqi:List T2Cert:=[
 _2a 4563534240 18874348 1000000000 [4338437] 276795684864 131422771 989856138,
 _2a 5637276064 18874348 1000000000 [4145545] 280264027520 103560662 872743627,
 _2a 6712525600 18874348 1000000000 [4409091] 23803272640000 55678377 830255761,
 _2a 7786267424 18874348 1000000000 [4171740] 24385868400000 22963542 424686253,
 _2a 8858534048 18874348 1200 [1] 270400 1 4096,
 _2a 9932243168 18874348 640 [1] 120832 1 64
]
theorem uBa0:uAqi.all uls=true:=by decide +kernel
def uAqj:List T2Cert:=[
 _2a 11007492896 18874348 1000000000 [3690385] 25695153400000 7459059 349540094,
 _2a 12081234720 18874348 1000000000 [3553704] 26066925600000 8277017 687155891,
 _2a 13153501424 18874348 1000000000 [10472267,2200000] 278800000000 1 4096,
 _2a 14227423536 18874348 100000000000 [1073326221,354924579] 0x68aac2027fc6 1 1024,
 _2a 15301165360 18874348 100000000000 [718401642,354924579] 0x68aac2027fc6 1 1024,
 _2a 16374694307 18874348 1000000000 [545572965,41967152,1446760] 315555548160 16056297 395690302
]
theorem uBa1:uAqj.all uls=true:=by decide +kernel
def uAqk:List T2Cert:=[
 _2a 17448436131 18874348 1000000000 [529881852,40760143,1446760] 315555548160 12445252 310604927,
 _2a 18522210723 18874348 1000000000 [120673990,9282615,5248582] 424122120800 39264291 820397113,
 _2a 19596017955 19922923 100000000000 [31140941979,2395457075,302343159] 60255555575560 39947846 6365301117
]
theorem uBa2:uAqk.all uls=true:=by decide +kernel
def uAaP:List T2Cert:=uAqi ++ uAqj ++ uAqk
theorem uBa3:uAaP.all uls=true:=by
 simp only[uAaP,List.all_append,uBa0,uBa1,uBa2,Bool.true_and]
def uAD2:List T2Cert:=uAaK ++ uAaL ++ uAaM ++ uAaN ++ uAaO ++ uAaP
theorem uBa4:uAD2.all uls=true:=by
 simp only[uAD2,List.all_append,uBaf,uBak,uBap,uBau,uBaz,uBa3,Bool.true_and]
open ubl
open utP (checkCover uAuc)
def splitLeading {α:Type*} (p:α -> Bool):List α -> List α × List α
 | [] => ([],[])
 | x :: xs =>
   if p x then
    let pr:=splitLeading p xs
    (x :: pr.1,pr.2)
   else ([],x :: xs)
lemma uAmR {α:Type*} (p:α -> Bool) (L:List α) :
  (∀ x∈(splitLeading p L).1,x∈L/\p x=true) /\
  (∀ x∈(splitLeading p L).2,x∈L):=by
 induction L with
 | nil => simp[splitLeading]
 | cons a t ih =>
   unfold splitLeading
   by_cases hp:p a=true
   .simp only[hp, ↓reduceIte]
    refine ⟨?_,fun x hx => List.mem_cons_of_mem a (ih.2 x hx)⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    .exact ⟨List.mem_cons_self,hp⟩
    .exact ⟨List.mem_cons_of_mem a (ih.1 x hx').1,(ih.1 x hx').2⟩
   .simp only[hp, ↓reduceIte]
    exact ⟨fun _ h => (List.not_mem_nil h).elim,fun _ hx => hx⟩
abbrev cMax:ℚ:=1979/100
def u6T {α:Type*} (lo hi:α -> ℕ × ℕ)
  (startN startD endN endD:ℕ) (rows:List α):Bool :=
 if endN*startD<startN*endD then true
 else checkCover lo hi startN startD endN endD rows
theorem uAEu {α:Type*} (lo hi:α -> ℕ × ℕ)
  (startN startD endN endD:ℕ) (hstartD:0<startD) (hendD:0<endD)
  (L:List α) (hchk:u6T lo hi startN startD endN endD L=true)
  (x:ℚ) (hlo:(startN:ℚ)/(startD:ℚ)<=x) (hhi:x<=(endN:ℚ)/(endD:ℚ)) :
  ∃ c∈L,((lo c).1:ℚ)/((lo c).2:ℚ)<=x/\x<=((hi c).1:ℚ)/((hi c).2:ℚ):=by
 have cross:=(div_le_div_iff₀ (by exact_mod_cast hstartD:(0:ℚ)< startD)
  (by exact_mod_cast hendD:(0:ℚ)< endD)).mp (hlo.trans hhi)
 have hn:¬ endN*startD<startN*endD:=not_lt_of_ge (by exact_mod_cast cross)
 exact uAuc lo hi startN startD endN endD hstartD hendD L
  (by simpa only [u6T,if_neg hn] using hchk) x hlo hhi
noncomputable abbrev uBcx:=ukI.u1l
theorem uBaY :
  u95.all T1Cert.hasCap2=true:=by decide +kernel
def uAXc:List (ℕ × ℕ) :=
 ((List.range 13).map (2 * ·)).flatMap fun d1 =>
  ((d1+1) :: ((List.range 13).map (2 * ·)).filter (d1+1 < ·)).map fun d0Eff => (d1,d0Eff)
def uzY (d1 d0Eff:ℕ):ℕ × ℕ :=
 if d1 == 4 && d0Eff == 5 then (28,5)
 else if d0Eff == d1+1 then (d0Eff*wY-1,wY)
 else (d0Eff,1)
def uAHs {α : Type*} (matchesKey : ℕ × ℕ -> α -> Bool)
    (test : ℕ × ℕ -> List α -> Bool) : List (ℕ × ℕ) -> List α -> Bool
  | [], _ => true
  | key :: keys, rows =>
    let part := splitLeading (matchesKey key) rows
    test key part.1 && uAHs matchesKey test keys part.2
theorem uBFO {α : Type*} {matchesKey : ℕ × ℕ -> α -> Bool}
    {test : ℕ × ℕ -> List α -> Bool} {keys : List (ℕ × ℕ)} {rows : List α}
    (ok : uAHs matchesKey test keys rows = true) :
    ∀ k ∈ keys, ∃ run : List α,
      (∀ c ∈ run, c ∈ rows /\ matchesKey k c = true) /\ test k run = true := by
  induction keys generalizing rows with
  | nil => simp
  | cons key keys ih =>
    intro k hk
    have hs := uAmR (matchesKey key) rows
    rw [uAHs, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp hk with rfl | h
    . exact ⟨_, hs.1, ok.1⟩
    . obtain ⟨run, good, checked⟩ := ih ok.2 k h
      exact ⟨run, fun c hc => ⟨hs.2 c (good c hc).1, (good c hc).2⟩, checked⟩
def uAjR (k : ℕ × ℕ) (c : T1Cert) : Bool :=
 c.d1 == k.1 && c.d0Eff == k.2
def uAjT (k : ℕ × ℕ) (run : List T1Cert) : Bool :=
 u6T (fun c => (c.cLoNum,c.cLoDen)) (fun c => (c.cHiNum,c.cHiDen))
  (uzY k.1 k.2).1 (uzY k.1 k.2).2 1979 100 run
def uBcv : Bool :=
 uAHs uAjR uAjT uAXc u95
theorem uDhV:uBcv=true:=by decide +kernel
theorem uCBp (d1 d0Eff:ℕ) (hd1_le:d1<=24) (hd1_even:d1 % 2=0)
  (hd0:d0Eff=d1+1\/(d1+1<d0Eff/\d0Eff<=24/\d0Eff % 2=0))
  (cVal:ℚ)
  (hlo:((uzY d1 d0Eff).1:ℚ)/((uzY d1 d0Eff).2:ℚ) <= cVal)
  (hhi:cVal <= cMax) :
  ∃ c∈u95,c.d1=d1/\c.d0Eff=d0Eff/\uBcx c=true /\
   (c.cLoNum:ℚ)/(c.cLoDen:ℚ) <= cVal/\cVal<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ):=by
 have hmem_key:(d1,d0Eff)∈uAXc:=by
  unfold uAXc
  rw[List.mem_flatMap]
  refine ⟨d1,List.mem_map.mpr ⟨d1/2,List.mem_range.mpr (by omega),by omega⟩, ?_⟩
  rw[List.mem_map]
  rcases hd0 with rfl | ⟨hgt,hle,hev⟩
  .exact ⟨d1+1,by simp,rfl⟩
  .refine ⟨d0Eff,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨?_,by simp; omega⟩),rfl⟩
   exact List.mem_map.mpr ⟨d0Eff/2,List.mem_range.mpr (by omega),by omega⟩
 obtain ⟨run,hrun,hcov⟩:=uBFO (matchesKey := uAjR) (test := uAjT)
  (keys := uAXc) (rows := u95) uDhV (d1,d0Eff) hmem_key
 unfold uAjT at hcov
 have hsD:0<(uzY d1 d0Eff).2:=by
  unfold uzY; split_ifs<;>norm_num[wY]
 obtain ⟨c,hc_filt,hclo,hchi⟩:=uAEu
  (fun c:T1Cert => (c.cLoNum,c.cLoDen)) (fun c:T1Cert => (c.cHiNum,c.cHiDen))
  (uzY d1 d0Eff).1 (uzY d1 d0Eff).2 1979 100 hsD (by norm_num) _ hcov cVal hlo hhi
 have ⟨hc_mem,hc_eq⟩:=hrun c hc_filt
 simp only[uAjR,Bool.and_eq_true,beq_iff_eq] at hc_eq
 exact ⟨c,hc_mem,hc_eq.1,hc_eq.2,List.all_eq_true.mp uBaZ c hc_mem,hclo,hchi⟩
def uAXd:List (ℕ × ℕ) :=
 ((List.range 12).map (2 * ·)).flatMap fun d2 =>
  ((List.range 25).filter fun d1 => d1<=d2+1 || d1 % 2 == 0).map fun d1 => (d1,d2)
def uAjS (k : ℕ × ℕ) (c : T2Cert) : Bool :=
 c.d1 == k.1 && c.d2 == k.2
def uAjU (k : ℕ × ℕ) (run : List T2Cert) : Bool :=
 u6T (fun c => (c.cLoNum,c.cLoDen)) (fun c => (c.cHiNum,c.cHiDen))
  (max (k.2+2) (k.1+1)*wY-2) wY 1979 100 run
def uBcy : Bool :=
 uAHs uAjS uAjU uAXd uAD2
theorem uDhW:uBcy=true:=by decide +kernel
theorem uCBq (d1 d2:ℕ) (hd2_le:d2<=22) (hd2_even:d2 % 2=0)
  (hd1_le:d1<=24) (hd1_par:d1<=d2+1\/d1 % 2=0)
  (cVal:ℚ) (hlo:((max (d2+2) (d1+1)*wY-2:ℕ):ℚ)/(wY:ℚ) <= cVal) (hhi:cVal <= cMax) :
  ∃ c∈uAD2,c.d1=d1/\c.d2=d2/\uls c=true /\
   (c.cLoNum:ℚ)/(c.cLoDen:ℚ) <= cVal/\cVal<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ):=by
 have hmem_key:(d1,d2)∈uAXd:=by
  unfold uAXd
  rw[List.mem_flatMap]
  refine ⟨d2,List.mem_map.mpr ⟨d2/2,List.mem_range.mpr (by omega),by omega⟩, ?_⟩
  rw[List.mem_map]
  refine ⟨d1,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩,rfl⟩
  simp only[Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]; exact hd1_par
 obtain ⟨run,hrun,hcov⟩:=uBFO (matchesKey := uAjS) (test := uAjU)
  (keys := uAXd) (rows := uAD2) uDhW (d1,d2) hmem_key
 unfold uAjU at hcov
 obtain ⟨c,hc_filt,hclo,hchi⟩:=uAEu
  (fun c:T2Cert => (c.cLoNum,c.cLoDen)) (fun c:T2Cert => (c.cHiNum,c.cHiDen))
  (max (d2+2) (d1+1)*wY-2) wY 1979 100 (by norm_num[wY]) (by norm_num) _ hcov cVal hlo hhi
 have ⟨hc_mem,hc_eq⟩:=hrun c hc_filt
 simp only[uAjS,Bool.and_eq_true,beq_iff_eq] at hc_eq
 exact ⟨c,hc_mem,hc_eq.1,hc_eq.2,List.all_eq_true.mp uBa4 c hc_mem,hclo,hchi⟩
open Polynomial ubi ubw umb
open ucn ukp udo
open utP (wdegBiDom)
open u3V hiding wdegBiDom
open ucq u1P ukA
open uAnm
open ukM (A)
open ubx (ufs linePow udz)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary BCHKSSubstitutionVanish uiw ucV
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
open udD (uxs u3t uvk
 uqg uxR u5x uu2)
private lemma uCA3 {F:Type*} [Field F]
  (f g:BiPoly F) (df dg:ℕ) (hf:f.natDegree<=df) (hg:g.natDegree<=dg)
  (P:Polynomial F) (hPf:f.eval P=0) (hPg:g.eval P=0) (hpos:0<df+dg) :
  Polynomial.resultant f g df dg=0:=by
 let ψ:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 have hψ:Function.Injective ψ:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 apply hψ; rw[map_zero,<- Polynomial.resultant_map_map]
 have hroot_f:(f.map ψ).IsRoot (ψ P):=by
  rw[Polynomial.IsRoot.def,Polynomial.eval_map_apply,hPf,map_zero]
 have hroot_g:(g.map ψ).IsRoot (ψ P):=by
  rw[Polynomial.IsRoot.def,Polynomial.eval_map_apply,hPg,map_zero]
 have hdf:(f.map ψ).natDegree<=df:=Polynomial.natDegree_map_le.trans hf
 have hdg:(g.map ψ).natDegree<=dg:=Polynomial.natDegree_map_le.trans hg
 by_cases hfn:f.map ψ=0
 .rw[hfn,Polynomial.resultant_zero_left]
  by_cases hdg0:dg=0
  .subst hdg0
   have hgn:g.map ψ=0:=by
    have hgd0:(g.map ψ).natDegree=0:=Nat.eq_zero_of_le_zero hdg
    have hC:=Polynomial.eq_C_of_natDegree_eq_zero hgd0
    rw[hC,Polynomial.IsRoot.def,Polynomial.eval_C] at hroot_g
    rw[hC,hroot_g,map_zero]
   rw[hgn,Polynomial.coeff_zero,zero_pow (by omega:df≠0),mul_zero]
  .rw[zero_pow hdg0,zero_mul]
 .by_cases hgn:g.map ψ=0
  .rw[hgn,Polynomial.resultant_zero_right]
   by_cases hdf0:df=0
   .subst hdf0
    have hfn':f.map ψ=0:=by
     have hfd0:(f.map ψ).natDegree=0:=Nat.eq_zero_of_le_zero hdf
     have hC:=Polynomial.eq_C_of_natDegree_eq_zero hfd0
     rw[hC,Polynomial.IsRoot.def,Polynomial.eval_C] at hroot_f
     rw[hC,hroot_f,map_zero]
    exact absurd hfn' hfn
   .rw[zero_pow hdf0,zero_mul]
  .rcases Polynomial.dvd_iff_isRoot.mpr hroot_f with ⟨f',hf'⟩
   have hf'_ne:f'≠0:=fun h0 => hfn (by rw[hf',h0,mul_zero])
   have hdf_eq:(f.map ψ).natDegree=1+f'.natDegree:=by
    rw[hf',Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hf'_ne,Polynomial.natDegree_X_sub_C]
   have hres_nat:Polynomial.resultant (f.map ψ) (g.map ψ) (f.map ψ).natDegree (g.map ψ).natDegree=0:=by
    rw[hdf_eq,hf']
    have h1:=Polynomial.resultant_mul_left (Polynomial.X-Polynomial.C (ψ P)) f' (g.map ψ)
     (g.map ψ).natDegree le_rfl
    rw[Polynomial.natDegree_X_sub_C] at h1
    rw[h1]
    have hlin:=Polynomial.resultant_X_sub_C_left (g.map ψ) (g.map ψ).natDegree (ψ P) le_rfl
    rw[hlin,Polynomial.IsRoot.def.mp hroot_g,zero_mul]
   rw[show df=(f.map ψ).natDegree+(df-(f.map ψ).natDegree) by omega,
    Polynomial.resultant_add_left_deg _ _ _ _ _ le_rfl,
    show dg=(g.map ψ).natDegree+(dg-(g.map ψ).natDegree) by omega,
    Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl,hres_nat]
   ring
private lemma uDHW (d0 d1 k:ℕ) (hd0:d0 <= max d0 (d1+1)) :
  upu d1 (max d0 (d1+1)) k <= utu d0 d1 k:=by
 unfold upu
 by_cases hle:d0<=d1+1
 .have hmax:max d0 (d1+1)=d1+1:=Nat.max_eq_right hle
  rw[hmax]; simp only[beq_self_eq_true, ↓reduceIte]
  unfold uAlF
  exact uAvM (fun d => utu d d1 k) (List.range (d1+2))
   (utu 0 d1 k) d0 (List.mem_range.mpr (by omega))
 .have hmax:max d0 (d1+1)=d0:=Nat.max_eq_left (by omega)
  rw[hmax]
  have hne:(d0 == d1+1)=false:=beq_false_of_ne (by omega)
  simp only[hne,Bool.false_eq_true, ↓reduceIte]
  exact le_rfl
theorem uBOv {W_F:ℕ} (f_coord:KerDIdx wY W_F 1 -> Fld)
  (y:Idx -> Fld) (k:Idx -> ℕ)
  (hvan:∀ i:Idx,twOrdGE (∑ e:KerDIdx wY W_F 1,locC (f_coord e)*udF (BinaryIRSProfile.domain i) (y i) e.1) (k i))
  (P:Polynomial Fld) (hPdeg:P.natDegree<=wY)
  (Az:Finset Idx) (hAz:A<=Az.card)
  (hagree:∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=y i)
  (hFvan:evalContact (∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1) P=0)
  (hf1_ne:(∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1≠0)
  (hWF_hi:(W_F:ℚ)/(wY:ℚ) <= cMax)
  (hRes_ne:2<=((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1).natDegree ->
   Polynomial.resultant
    ((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 0)
    ((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1)
    ((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 0).natDegree
    ((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1).natDegree≠0)
  (hnotT4:¬ (((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1).natDegree=4 /\
   ((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 0).natDegree<=5 /\
   (W_F:ℚ)/(wY:ℚ)<28/5)) :
  ∃ c:T1Cert,0<c.m/\1 <= c.s/\0<c.cHiDen/\0<c.δNum/\0<c.δDen /\
   (W_F:ℚ)/(wY:ℚ)<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ) /\
   (c.δNum:ℚ)/(c.δDen:ℚ) <
    ukI.vquotLbQ 1 c.m c.s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,rankDiffQ 1 c.m c.s (k i))/(N:ℚ) /\
   checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1=true /\
   checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 2=true:=by
 set Fpoly:ContactPoly Fld := ∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1
 set f0:BiPoly Fld:=Fpoly.coeff 0
 set f1:BiPoly Fld:=Fpoly.coeff 1
 set d0:ℕ:=f0.natDegree
 set d1:ℕ:=f1.natDegree
 set d0Eff:ℕ:=max d0 (d1+1)
 have hwYpos:0<wY:=by norm_num[wY]
 have hwYQ:(0:ℚ)<(wY:ℚ):=by exact_mod_cast hwYpos
 have hFmem:contactDeriv Fpoly=0/\Fpoly.natDegree<=1/\wdeg wY Fpoly<=W_F :=
  (upr (by norm_num[wY]) Fpoly).mpr ⟨f_coord,rfl,fun c' hc' => by
   funext ⟨⟨k',r',b',a'⟩,he⟩
   have hr:=((uew wY W_F 1 hwYpos k' r' b' a').mp he).1
   rcases (show r'=0\/r'=1 by omega) with rfl | rfl
   .have h:=congrArg (fun Q:ContactPoly Fld => ((Q.coeff k').coeff (2*b')).coeff (2*a')) hc'
    dsimp only[Fpoly] at h; rw[uha hwYpos,uha hwYpos] at h
    simpa [he] using h.symm
   .have h:=congrArg (fun Q:ContactPoly Fld => ((Q.coeff k').coeff (2*b'+1)).coeff (2*a')) hc'
    dsimp only[Fpoly] at h; rw[uha hwYpos,uha hwYpos] at h
    have h1:(2*b'+1) % 2=1:=by omega
    have h2:(2*a') % 2=0:=by omega
    have h3:(2*b'+1)/2=b':=by omega
    have h4:(2*a')/2=a':=by omega
    simpa [h1,h2,h3,h4,he] using h.symm⟩
 have ⟨_,hd1_ev,_,hd0_par⟩:=uCRl hFmem.1 hFmem.2.1
 have hWf1:wdegBi wY f1+(wY-1)<=W_F:=by
  simpa only [one_mul] using u3Q hFmem.2.2 1 hf1_ne
 have hWf0:wdegBi wY f0<=W_F:=by simpa using uACg hFmem.2.2 0
 have hd1_wY:d1*wY<=wdegBi wY f1:=by
  have hlc:=Polynomial.leadingCoeff_ne_zero.mpr hf1_ne
  have hle:=(uoe wY (wdegBi wY f1) f1).mp le_rfl d1 _ (Polynomial.leadingCoeff_ne_zero.mpr hlc)
  omega
 have hWF_le_nat:2*W_F<=51*wY:=by
  have:2*(W_F:ℚ)<=51*(wY:ℚ):=by
   have hlegacy:(W_F:ℚ)/(wY:ℚ)<=51/2:=hWF_hi.trans (by norm_num[cMax])
   have:=(div_le_div_iff₀ hwYQ (by norm_num:(0:ℚ)<2)).mp hlegacy; linarith
  exact_mod_cast this
 have hWf1':wdegBi wY f1+1048574<=W_F:=hWf1
 have hd1_wY':d1*1048575<=wdegBi wY f1:=hd1_wY
 have hWF_le':2*W_F<=51*1048575:=hWF_le_nat
 have hd1_le24:d1<=24:=by omega
 have hd0_eff_spec:d0Eff=d1+1\/(d1+1<d0Eff/\d0Eff<=24/\d0Eff % 2=0):=by
  by_cases hle:d0<=d1+1
  .exact Or.inl (Nat.max_eq_right hle)
  .right
   have heq:d0Eff=d0:=Nat.max_eq_left (by omega)
   have hev:d0 % 2=0:=hd0_par.resolve_left hle
   have hf0_ne:f0≠0:=by intro h0; simp[d0,h0] at hle
   have hd0_wY:d0*1048575<=W_F:=by
    have hlc:=Polynomial.leadingCoeff_ne_zero.mpr hf0_ne
    have hle':=(uoe wY W_F f0).mp hWf0 d0 _ (Polynomial.leadingCoeff_ne_zero.mpr hlc)
    exact (Nat.le_add_left (d0*wY) _).trans hle'
   refine ⟨by omega,by omega,by omega⟩
 have hlo_t1:((uzY d1 d0Eff).1:ℚ)/((uzY d1 d0Eff).2:ℚ)<=(W_F:ℚ)/(wY:ℚ):=by
  unfold uzY
  by_cases h45:d1=4/\d0Eff=5
  .have hb:(d1 == 4 && d0Eff == 5)=true:=by simp[h45.1,h45.2]
   rw[if_pos hb]
   by_contra hlt; push Not at hlt
   exact hnotT4 ⟨h45.1,by omega,hlt⟩
  .have hb:(d1 == 4 && d0Eff == 5)=false:=by
    rw[Bool.and_eq_false_iff,beq_eq_false_iff_ne,beq_eq_false_iff_ne]
    by_cases h1:d1=4
    .exact Or.inr fun h2 => h45 ⟨h1,h2⟩
    .exact Or.inl h1
   rw[if_neg (by simp[hb])]
   by_cases heq:d0Eff=d1+1
   .simp only[heq,beq_self_eq_true, ↓reduceIte]
    apply div_le_div_of_nonneg_right _ hwYQ.le
    have h1:(d1+1)*wY-1<=W_F:=by change (d1+1)*1048575-1<=W_F; omega
    exact_mod_cast h1
   .have hne:(d0Eff == d1+1)=false:=beq_false_of_ne heq
    simp only[hne,Bool.false_eq_true, ↓reduceIte,Nat.cast_one,div_one]
    have hd0_gt:d1+1<d0:=by omega
    have hf0_ne:f0≠0:=by intro h0; simp[d0,h0] at hd0_gt
    have hd0_wY:d0*wY<=W_F:=by
     have hlc:=Polynomial.leadingCoeff_ne_zero.mpr hf0_ne
     have hle':=(uoe wY W_F f0).mp hWf0 d0 _ (Polynomial.leadingCoeff_ne_zero.mpr hlc)
     omega
    rw[le_div_iff₀ hwYQ]
    have:d0Eff=d0:=Nat.max_eq_left (by omega)
    rw[this]; exact_mod_cast hd0_wY
 obtain ⟨c,hc_mem,hcd1,hcd0,hc_entry,hc_lo,hc_hi⟩ :=
  uCBp d1 d0Eff hd1_le24 hd1_ev hd0_eff_spec ((W_F:ℚ)/(wY:ℚ)) hlo_t1 hWF_hi
 have hchk:ukI.u1l c=true:=hc_entry
 have hf1_P_ne:f1.eval P≠0:=by
  intro h0
  by_cases hd1_0:d1=0
  .have hC:=Polynomial.eq_C_of_natDegree_eq_zero hd1_0
   rw[hC,Polynomial.eval_C] at h0
   exact hf1_ne (by rw[hC,h0,map_zero])
  .have hd1_2:2<=d1:=by change d1 % 2=0 at hd1_ev; omega
   have hf0_P:f0.eval P=0:=by
    have hFexp:Fpoly=Polynomial.C f0+Polynomial.C f1*Polynomial.X:=by
     rw[Polynomial.ext_iff]; intro r; cases r with
     | zero => simp[f0]
     | succ r' => cases r' with
      | zero => simp[f1]
      | succ r'' =>
        rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:Fpoly.natDegree < r''.succ.succ)]
        simp[Polynomial.coeff_C,Polynomial.coeff_mul_X]
    have hev:=hFvan
    change evalContact Fpoly P=0 at hev
    rw[hFexp] at hev; unfold evalContact at hev
    simpa [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,h0] using hev
   exact hRes_ne hd1_2 (uCA3 f0 f1 d0 d1 le_rfl le_rfl P hf0_P h0 (by omega))
 have hbm1:∀ i:Idx,biMultGE (BinaryIRSProfile.domain i) (y i) f1 (2*k i-1) :=
  fun i => (uAF0 hwYpos (BinaryIRSProfile.domain i) (y i) f_coord (hvan i)).2
 have hf1_sum:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1:=by
  have hnat : ∑ i∈Az,(2*k i-1)<=W_F-(wY-1) :=
   u8v BinaryIRSProfile.domain Az wY (W_F-(wY-1)) f1 P (fun i => 2*k i-1)
    hPdeg (by omega) hf1_P_ne (fun i hi => by rw[hagree i hi]; exact hbm1 i)
  have hQ:((∑ i∈Az,(2*k i-1):ℕ):ℚ)<=((W_F-(wY-1):ℕ):ℚ):=by exact_mod_cast hnat
  rw[Nat.cast_sum] at hQ
  have h1:wY-1<=W_F:=by omega
  have h2:1<=wY:=by norm_num[wY]
  rw[Nat.cast_sub h1,Nat.cast_sub h2,Nat.cast_one] at hQ
  have heq:((W_F:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1=(W_F:ℚ)-((wY:ℚ)-1):=by
   field_simp[hwYQ.ne']; ring
  linarith
 have hlc1_sum:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ)) <=
   ((W_F:ℚ)/(wY:ℚ)-1-(c.d1:ℚ))*(wY:ℚ)+1:=by
  rw[hcd1]
  have hdvd:∀ i∈(Finset.univ:Finset Idx),
    (X-C (BinaryIRSProfile.domain i)) ^ (2*k i-1-d1)∣f1.leadingCoeff:=fun i _ =>
   u8C (BinaryIRSProfile.domain i) (y i) f1 d1 (2*k i-1) rfl (hbm1 i)
  have hdeg_lc:f1.leadingCoeff.natDegree<=W_F-(wY-1)-d1*wY:=by
   have hnz:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf1_ne)
   have hle:=(uoe wY (W_F-(wY-1)) f1).mp (by omega) d1 _ hnz
   omega
  have hnat:=(uxL BinaryIRSProfile.domain Finset.univ f1.leadingCoeff
   (Polynomial.leadingCoeff_ne_zero.mpr hf1_ne) _ hdvd).trans hdeg_lc
  have hQ:((∑ i:Idx,(2*k i-1-d1):ℕ):ℚ)<=((W_F-(wY-1)-d1*wY:ℕ):ℚ):=by
   exact_mod_cast hnat
  rw[Nat.cast_sum] at hQ
  have h1:wY-1+d1*wY<=W_F:=by omega
  have h2:1<=wY:=by norm_num[wY]
  rw[Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub h2,Nat.cast_mul,Nat.cast_one] at hQ
  have heq:((W_F:ℚ)/(wY:ℚ)-1-(d1:ℚ))*(wY:ℚ)+1 =
    (W_F:ℚ)-((wY:ℚ)-1)-(d1:ℚ)*(wY:ℚ):=by
   field_simp[hwYQ.ne']; ring
  linarith
 have hres_sum:2 <= c.d1 ->
   (∑ i:Idx,(upu c.d1 c.d0Eff (k i):ℚ)) <=
    ((c.d1:ℚ)*((W_F:ℚ)/(wY:ℚ)) +
     ((max c.d0Eff (c.d1+1):ℕ):ℚ)*((W_F:ℚ)/(wY:ℚ)-1-(c.d1:ℚ)))*(wY:ℚ) +
     ((max c.d0Eff (c.d1+1):ℕ):ℚ):=by
  rw[hcd1,hcd0]; intro hd1_2
  have hdp_eq:max d0Eff (d1+1)=d0Eff:=Nat.max_eq_left (by omega)
  rw[hdp_eq]
  set R:Polynomial Fld:=f1.leadingCoeff ^ (d0Eff-d0)*Polynomial.resultant f0 f1 d0 d1
  have hRne:R≠0:=mul_ne_zero (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hf1_ne)) (hRes_ne hd1_2)
  have hdvd:∀ i∈(Finset.univ:Finset Idx),
    (X-C (BinaryIRSProfile.domain i)) ^ upu d1 d0Eff (k i)∣R:=fun i _ =>
   (pow_dvd_pow _ (uDHW d0 d1 (k i) (le_max_left _ _))).trans
    (uCRm hwYpos (BinaryIRSProfile.domain i) (y i) f_coord (hvan i) hd1_2)
  have hdeg_lc:f1.leadingCoeff.natDegree<=W_F-(wY-1)-d1*wY:=by
   have hnz:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf1_ne)
   have hle:=(uoe wY (W_F-(wY-1)) f1).mp (by omega) d1 _ hnz; omega
  have hdeg_res:(Polynomial.resultant f0 f1 d0 d1).natDegree <=
    d1*W_F+d0*(W_F-(wY-1))-d0*d1*wY :=
   urX wY W_F (W_F-(wY-1)) d0 d1 f0 f1 hWf0 (by omega) le_rfl le_rfl
  have hdeg_R:R.natDegree<=d1*W_F+d0Eff*(W_F-(wY-1)-d1*wY):=by
   have h1:R.natDegree<=(d0Eff-d0)*f1.leadingCoeff.natDegree+(Polynomial.resultant f0 f1 d0 d1).natDegree :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_pow_le _)
   have h2:(d0Eff-d0)*f1.leadingCoeff.natDegree<=(d0Eff-d0)*(W_F-(wY-1)-d1*wY) :=
    Nat.mul_le_mul_left _ hdeg_lc
   have hd0_le_eff:d0<=d0Eff:=le_max_left _ _
   have hmul_le:d0*d1*wY<=d0*(W_F-(wY-1)):=by
    rw[mul_assoc]; exact Nat.mul_le_mul_left d0 (by omega)
   have hsub_eq:d0*(W_F-(wY-1))-d0*d1*wY=d0*(W_F-(wY-1)-d1*wY):=by
    rw[mul_assoc d0 d1 wY,<- Nat.mul_sub]
   have hsum_eq:(d0Eff-d0)*(W_F-(wY-1)-d1*wY)+d0*(W_F-(wY-1)-d1*wY) =
     d0Eff*(W_F-(wY-1)-d1*wY):=by
    rw[<- add_mul,Nat.sub_add_cancel hd0_le_eff]
   omega
  have hnat:=(uxL BinaryIRSProfile.domain Finset.univ R hRne _ hdvd).trans hdeg_R
  have hQ:((∑ i:Idx,upu d1 d0Eff (k i):ℕ):ℚ) <=
    ((d1*W_F+d0Eff*(W_F-(wY-1)-d1*wY):ℕ):ℚ):=by exact_mod_cast hnat
  rw[Nat.cast_sum] at hQ
  have h1:wY-1+d1*wY<=W_F:=by omega
  have h2:1<=wY:=by norm_num[wY]
  rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega),
   Nat.cast_sub h2,Nat.cast_mul,Nat.cast_one] at hQ
  have heq:((d1:ℚ)*((W_F:ℚ)/(wY:ℚ))+(d0Eff:ℚ)*((W_F:ℚ)/(wY:ℚ)-1-(d1:ℚ)))*(wY:ℚ) +
    (d0Eff:ℚ)=(d1:ℚ)*(W_F:ℚ)+(d0Eff:ℚ)*((W_F:ℚ)-((wY:ℚ)-1)-(d1:ℚ)*(wY:ℚ)):=by
   field_simp[hwYQ.ne']; ring
  linarith
 have ⟨hm0,hsurp_fn⟩:=ukI.uBcw c hchk ((W_F:ℚ)/(wY:ℚ)) hc_lo hc_hi Az hAz k hf1_sum hlc1_sum hres_sum
 have hmpos:0<c.m:=Nat.pos_of_ne_zero hm0
 have ⟨hsurp,hcap1,hcap2_fn⟩:=hsurp_fn hmpos
 have hpars:1 <= c.s/\0<c.cHiDen/\0<c.δNum/\0<c.δDen:=by
  unfold ukI.u1l at hchk
  have hmne:(c.m != 0)=true:=bne_iff_ne.mpr hm0
  by_contra hbad
  push Not at hbad
  have hfail:(c.cLoDen == 0 || c.cHiDen == 0)=true \/
    (c.m != 0 && (c.s<1 || c.vx == 0 || c.δNum == 0 || c.δDen == 0))=true:=by
   rcases lt_or_ge c.s 1 with hs | hs
   .exact Or.inr (by simp[hmne,hs])
   .rcases Nat.eq_zero_or_pos c.cHiDen with hd | hd
    .exact Or.inl (by simp[hd])
    .rcases Nat.eq_zero_or_pos c.δNum with hdn | hdn
     .exact Or.inr (by simp[hmne,hdn])
     .rcases Nat.eq_zero_or_pos c.δDen with hdd | hdd
      .exact Or.inr (by simp[hmne,hdd])
      .have:=hbad hs hd hdn; omega
  rcases hfail with hf | hf
  .simp[hf] at hchk
  .split_ifs at hchk<;>simp_all
 refine ⟨c,hmpos,hpars.1,hpars.2.1,hpars.2.2.1,hpars.2.2.2,hc_hi,hsurp,hcap1,?_⟩
 exact hcap2_fn (List.all_eq_true.mp uBaY c hc_mem)
theorem uDbL
  (u₀ u₁:Idx -> Fld) {W_F D_ZF q₀:ℕ} (hq₀:q₀=1\/q₀=2)
  (hWF_hi:(W_F:ℚ)/(wY:ℚ) <= cMax)
  (hDZ:D_ZF<=468)
  (f_coord:KerDIdx wY W_F 1 -> Polynomial Fld)
  (hirr:Irreducible (liftCRat (∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1)))
  (hFdeg:(∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).natDegree=1)
  (hFwdeg:wdeg wY (∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1)=W_F)
  (hf_wYZ:wYZ q₀ (∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1)<=D_ZF)
  (S:Finset Fld) (P:Fld -> Polynomial Fld) (Az:Fld -> Finset Idx)
  (hP:∀ z∈S,(P z).natDegree<=wY)
  (hFvan:∀ z∈S,evalContact (ubu (∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1) z) (P z)=0)
  (hcard:∀ z∈S,A<=(Az z).card)
  (hmatch:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z ^ q₀*u₁ i)
  (hbad:∀ z∈S,ufs u₀ u₁ (Az z))
  (outside:let F := ∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1
        ¬((F.coeff 1).natDegree=4/\(F.coeff 0).natDegree<=5/\(W_F:ℚ)/wY<28/5)) :
  (S.card:ℚ)<=1200000000000000000:=by
 classical
 let Fpoly:ContactPoly (Polynomial Fld) := ∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1
 have hFne:Fpoly≠0:=fun h0 => hirr.ne_zero (by change liftCRat Fpoly=0; rw[h0,map_zero])
 have hf1_ne:Fpoly.coeff 1≠0:=by
  rw[<- hFdeg,Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hFne
 have hWF_lo:1*(wY-1)<=W_F:=by
  have h1:=uxR (le_of_eq hFwdeg) 1 hf1_ne; omega
 have hZ_F:∀ k' j' i',(((Fpoly.coeff k').coeff j').coeff i').natDegree<=D_ZF :=
  unG hf_wYZ
 have hfc_deg:∀ e:KerDIdx wY W_F 1,(f_coord e).natDegree<=D_ZF:=by
  intro e
  by_cases he:f_coord e=0
  .simp[he]
  .have h1:=uAAP (by norm_num[wY]) f_coord hf_wYZ e he
   omega
 let Loc (i:Idx):LocalPoly (Polynomial Fld) :=
  ∑ e:KerDIdx wY W_F 1,locC (f_coord e)*udF (Polynomial.C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q₀ i) e.1
 have hLoc_ne:∀ i:Idx,Loc i≠0:=fun i =>
  u4m (Polynomial.C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q₀ i) f_coord hFne
 let k:Idx -> ℕ:=fun i => exactTwOrd (Loc i)
 have hk_exact:∀ i:Idx,twOrdGE (Loc i) (k i)/\(∀ m,k i < m -> ∃ p q,p+q=k i/\twCoeff (Loc i) p q≠0) :=
  fun i => ⟨u5r (hLoc_ne i),fun _ _ => uyc (hLoc_ne i)⟩
 have hvan_z:∀ (z:Fld) (i:Idx),
   twOrdGE (∑ e:KerDIdx wY W_F 1,
    locC ((f_coord e).eval z)*udF (BinaryIRSProfile.domain i) (u₀ i+z ^ q₀*u₁ i) e.1) (k i):=by
  intro z i
  have h1:=u1H (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) f_coord z (hk_exact i).1
  simpa only [udz] using h1
 let f0:=Fpoly.coeff 0
 let f1:=Fpoly.coeff 1
 have hf0_degZ:∀ j a,((f0.coeff j).coeff a).natDegree<=D_ZF:=fun j a => hZ_F 0 j a
 have hf1_degZ:∀ j a,((f1.coeff j).coeff a).natDegree<=D_ZF:=fun j a => hZ_F 1 j a
 have hd0_le20:f0.natDegree<=20:=by
  by_cases h0:f0=0
  .simp[h0]
  .have hw0:wdegBiDom wY f0<=W_F:=by
    simpa only [Nat.zero_mul,Nat.sub_zero] using u5x (le_of_eq hFwdeg) 0
   have h1:=uu2 wY f0 h0
   have hwY:wY=1048575:=rfl
   have hWF_20:2*W_F<=41*wY:=by
    have hwQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
    have hlegacy:(W_F:ℚ)/(wY:ℚ)<=41/2:=hWF_hi.trans (by norm_num[cMax])
    have:=(div_le_div_iff₀ hwQ (by norm_num:(0:ℚ)<2)).mp hlegacy
    exact_mod_cast (show (2:ℚ)*(W_F:ℚ)<=41*(wY:ℚ) by linarith)
   rw[hwY] at hw0 h1 hWF_20
   omega
 have hd1_le20:f1.natDegree<=20:=by
  have hw1:wdegBiDom wY f1+(wY-1)<=W_F:=by
   simpa only [one_mul] using uxR (le_of_eq hFwdeg) 1 hf1_ne
  have h1:=uu2 wY f1 hf1_ne
  have hwY:wY=1048575:=rfl
  have hWF_20:2*W_F<=41*wY:=by
   have hwQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
   have hlegacy:(W_F:ℚ)/(wY:ℚ)<=41/2:=hWF_hi.trans (by norm_num[cMax])
   have:=(div_le_div_iff₀ hwQ (by norm_num:(0:ℚ)<2)).mp hlegacy
   exact_mod_cast (show (2:ℚ)*(W_F:ℚ)<=41*(wY:ℚ) by linarith)
  rw[hwY] at hw1 h1 hWF_20
  omega
 have hT4:¬(f1.natDegree=4/\f0.natDegree<=5/\(W_F:ℚ)/wY<28/5):=outside
 let S_clean:Finset Fld :=
  if hd1:2<=f1.natDegree then
   S.filter fun z =>
    (uep f0 z).natDegree=f0.natDegree /\
    (uep f1 z≠0/\(uep f1 z).natDegree=f1.natDegree) /\
    (Polynomial.resultant f0 f1 f0.natDegree f1.natDegree).map (Polynomial.evalRingHom z)≠0
  else
   S.filter fun z =>
    (uep f0 z).natDegree=f0.natDegree /\
    (uep f1 z≠0/\(uep f1 z).natDegree=f1.natDegree)
 have hS_split:S.card<=S_clean.card+42*D_ZF:=by
  dsimp only[S_clean]
  split_ifs with hd1
  .have ⟨hf0_ne,_,hres_ne⟩:=u06 Fpoly hirr hFdeg (by change 1<=f1.natDegree; omega)
   let B0:=S.filter fun z => (uep f0 z).natDegree≠f0.natDegree
   let B1:=S.filter fun z => ¬ (uep f1 z≠0/\(uep f1 z).natDegree=f1.natDegree)
   let B2:=S.filter fun z => (Polynomial.resultant f0 f1 f0.natDegree f1.natDegree).map (Polynomial.evalRingHom z)=0
   have hB0:B0.card<=D_ZF:=uxs f0 hf0_ne hf0_degZ S
   have hB1:B1.card<=D_ZF:=u3t f1 hf1_ne hf1_degZ S
   have hB2:B2.card<=(f0.natDegree+f1.natDegree)*D_ZF :=
    uqg _ hres_ne (udD.uvk f0 f1 f0.natDegree f1.natDegree D_ZF hf0_degZ hf1_degZ) S
   have hsub:S ⊆ (S.filter fun z => (uep f0 z).natDegree=f0.natDegree /\
     (uep f1 z≠0/\(uep f1 z).natDegree=f1.natDegree) /\
     (Polynomial.resultant f0 f1 f0.natDegree f1.natDegree).map (Polynomial.evalRingHom z)≠0) ∪ (B0 ∪ (B1 ∪ B2)):=by
    intro z hz; simp only[Finset.mem_union,B0,B1,B2,Finset.mem_filter]
    by_cases h0:(uep f0 z).natDegree=f0.natDegree
    .by_cases h1:uep f1 z≠0/\(uep f1 z).natDegree=f1.natDegree
     .by_cases h2:(Polynomial.resultant f0 f1 f0.natDegree f1.natDegree).map (Polynomial.evalRingHom z)=0
      .exact Or.inr (Or.inr (Or.inr ⟨hz,h2⟩))
      .exact Or.inl ⟨hz,h0,h1,h2⟩
     .exact Or.inr (Or.inr (Or.inl ⟨hz,h1⟩))
    .exact Or.inr (Or.inl ⟨hz,h0⟩)
   have hle:=(Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
   have:(f0.natDegree+f1.natDegree)*D_ZF<=40*D_ZF:=Nat.mul_le_mul_right D_ZF (by omega)
   omega
  .let B0:=S.filter fun z => (uep f0 z).natDegree≠f0.natDegree
   let B1:=S.filter fun z => ¬ (uep f1 z≠0/\(uep f1 z).natDegree=f1.natDegree)
   have hB0:B0.card<=D_ZF:=by
    by_cases hf0_ne:f0=0
    .dsimp only[B0]; rw[hf0_ne]; simp[uep]
    .exact uxs f0 hf0_ne hf0_degZ S
   have hB1:B1.card<=D_ZF:=u3t f1 hf1_ne hf1_degZ S
   have hsub:S ⊆ (S.filter fun z => (uep f0 z).natDegree=f0.natDegree /\
     (uep f1 z≠0/\(uep f1 z).natDegree=f1.natDegree)) ∪ (B0 ∪ B1):=by
    intro z hz; simp only[Finset.mem_union,B0,B1,Finset.mem_filter]
    by_cases h0:(uep f0 z).natDegree=f0.natDegree
    .by_cases h1:uep f1 z≠0/\(uep f1 z).natDegree=f1.natDegree
     .exact Or.inl ⟨hz,h0,h1⟩
     .exact Or.inr (Or.inr ⟨hz,h1⟩)
    .exact Or.inr (Or.inl ⟨hz,h0⟩)
   have hle:=(Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
   omega
 have hS_clean_sub:S_clean ⊆ S:=by dsimp only[S_clean]; split_ifs<;>exact Finset.filter_subset _ _
 have hcl:(S_clean.card:ℚ)<=(priceLimit 1:ℚ):=by
  by_cases hemp:S_clean.Nonempty
  .obtain ⟨z0,hz0⟩:=hemp
   have hz0S:z0∈S:=hS_clean_sub hz0
   have hFz0:ubu Fpoly z0 = ∑ e:KerDIdx wY W_F 1,cC ((f_coord e).eval z0)*ucS e.1 :=
    usp f_coord z0
   have hf0z:(∑ e:KerDIdx wY W_F 1,cC ((f_coord e).eval z0)*ucS e.1).coeff 0=uep f0 z0:=by
    rw[<- hFz0]; simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f0]
   have hf1z:(∑ e:KerDIdx wY W_F 1,cC ((f_coord e).eval z0)*ucS e.1).coeff 1=uep f1 z0:=by
    rw[<- hFz0]; simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f1]
   have ⟨hd0z,hf1z_ne,hd1z,hresz⟩ :
     (uep f0 z0).natDegree=f0.natDegree /\
     uep f1 z0≠0 /\
     (uep f1 z0).natDegree=f1.natDegree /\
     (2<=(uep f1 z0).natDegree ->
      Polynomial.resultant (uep f0 z0) (uep f1 z0)
       (uep f0 z0).natDegree (uep f1 z0).natDegree≠0):=by
    dsimp only[S_clean] at hz0
    split_ifs at hz0 with hd1
    .obtain ⟨_,h0,⟨hne1,h1⟩,h2⟩:=Finset.mem_filter.mp hz0
     refine ⟨h0,hne1,h1,fun _ => ?_⟩
     rw[h0,h1]
     have hm:=Polynomial.resultant_map_map f0 f1 f0.natDegree f1.natDegree
      (Polynomial.mapRingHom (Polynomial.evalRingHom z0))
     rw[<- Polynomial.coe_mapRingHom,<- hm] at h2
     exact h2
    .obtain ⟨_,h0,⟨hne1,h1⟩⟩:=Finset.mem_filter.mp hz0
     exact ⟨h0,hne1,h1,fun hge => by omega⟩
   obtain ⟨c,hmpos,hs,hcHiD,hδN,hδD,hcHi,hsurp,hcap1,hcap2_fn⟩ :=
    uBOv (fun e => (f_coord e).eval z0) (fun i => u₀ i+z0 ^ q₀*u₁ i) k
     (hvan_z z0) (P z0) (hP z0 hz0S) (Az z0) (hcard z0 hz0S)
     (fun i hi => (hmatch z0 hz0S i).mp hi) (by rw[<- hFz0]; exact hFvan z0 hz0S)
     (by rw[hf1z]; exact hf1z_ne) hWF_hi
     (fun h2 => by rw[hf0z,hf1z]; exact hresz (by rw[<- hf1z]; exact h2))
     (by rw[hf0z,hf1z,hd0z,hd1z]; exact hT4)
   have hprice:checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen q₀=true:=by
    rcases hq₀ with rfl | rfl
    .exact hcap1
    .exact hcap2_fn
   exact ukI.uAqG u₀ u₁ hprice hq₀ le_rfl hs hmpos
    hcHiD hδN hδD hWF_lo hcHi f_coord hirr hFdeg hFwdeg hf_wYZ k
    (fun i => ⟨(hk_exact i).1,(hk_exact i).2 c.m⟩) hsurp S_clean P Az
    (fun z hz => hP z (hS_clean_sub hz)) (fun z hz => hFvan z (hS_clean_sub hz))
    (fun z hz => hcard z (hS_clean_sub hz)) (fun z hz => hmatch z (hS_clean_sub hz))
    (fun z hz => hbad z (hS_clean_sub hz)) hDZ
  .rw[Finset.not_nonempty_iff_eq_empty.mp hemp,Finset.card_empty,Nat.cast_zero]
   positivity
 have htot:(S.card:ℚ)<=(S_clean.card:ℚ)+42*(D_ZF:ℚ):=by exact_mod_cast hS_split
 have hz:(D_ZF:ℚ)<=468:=by exact_mod_cast hDZ
 dsimp only[priceLimit] at hcl; norm_num at hcl
 have hclQ:(S_clean.card:ℚ)<=1199999999999979000:=by exact_mod_cast hcl
 linarith only[htot,hclQ,hz]
