import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.LocalWide71PriceProofP6463x341r1gen71
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.ProbePrices72
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.Pay73J
namespace ProximityPrize.SubmissionBinaryLower.Pay73J4
noncomputable section
set_option maxHeartbeats 45000000
set_option maxRecDepth 8000
private abbrev _R:=FQ.R
def AfT:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (891575183270400607817425088096504192) (.sub xv0 xv1)) (.mul (801507020652861986981519752392226944) xv1)) (.mul (-773298843841250628586720343577727744) xv2)) (.mul (138134837536962151191379188402163080) xv3)) (.mul (563240423855310648747056998315955800) (.sub xv4 xv5))) (.mul (-701375261392272799938436186718118880) xv6)) (.mul (-123988666790143485335893869835831096) (.sub xv7 xv5))) (.mul (26872192284799433427207208519228242) xv8)) (.mul (18671192203362466189302687700059584) xv9)) (.mul (26084753813521092470349343110377360) xv10)) (.mul (27745244165088214307818377498573515) xv11)) (.mul (14311737676920094346154774254083968) xv12)) (.mul (9912258995245456165462377676298432) xv13)) xk0
def AfU:_R:=.le (.mul (-4) (.k 64)) xv12
def AfV:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3297687331909360588969451136) (.sub xv0 xv1)) (.mul (3297687331909360588969451136) xv1)) (.mul (-5898310685107628602897352064) xv2)) (.mul (598910973725664814630120208) xv3)) (.mul (2350244368828149486818555824) (.sub xv4 xv5))) (.mul (-2949155342553814301448676032) xv6)) (.mul (-749657815183310835617470384) (.sub xv7 xv5))) (.mul (333228165618609309934891216) xv8)) (.mul (80029327682241932560054272) xv9)) (.mul (117900348817588561360794240) xv10)) (.mul (86191401389950028096441960) xv11)) (.mul (2919884197939389348948247) xv12)) (.mul (83421336565093654988348899) xv13)) xk0
def AfW:_R:=.le (.mul (-8) (.k 64)) xv12
def AfX:_R:=.le (.mul (3) (.k 64)) (.mul (4) (.add (.sub xv3 xv5) xv4))
def AfY:_R:=.le (.mul (-12) (.k 64)) xv12
def AfZ:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (891575183270400607817425088096504192) (.sub xv0 xv1)) (.mul (801507020652861986981519752392226944) xv1)) (.mul (-773298843841250628586720343577727744) xv2)) (.mul (138134837536962151191379188402163080) xv3)) (.mul (563240423855310648747056998315955800) (.sub xv4 xv5))) (.mul (-701375261392272799938436186718118880) xv6)) (.mul (-123988666790143485335893869835831096) (.sub xv7 xv5))) (.mul (26872192284799433427207208519228242) xv8)) (.mul (773298843841250628586720343577727744) xv6)) (.mul (18671192203362466189302687700059584) xv9)) (.mul (26084753813521092470349343110377360) xv10)) (.mul (-299260169724106443339440744338840364) xv11)) (.mul (27745244165088214307818377498573515) xv12)) (.mul (14311737676920094346154774254083968) xv13)) (.mul (9912258995245456165462377676298432) xv14)) xk0
def Af0:_R:=.le (.add (.mul (-12) (.k 64)) (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv13
def Af1:_R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) (.mul (15) (.k 64))) xv13
def Af2:_R:=.le (.mul (-5) (.k 64)) xv13
def Af3:_R:=.le (.mul (9) (.k 64)) xv13
def Af4:_R:=.le (.add (.mul (-3) (.k 64)) (.mul (3) xv17)) xv13
def Af5:_R:=.le (.add (.mul (-3) (.k 64)) (.mul (3) xv15)) xv13
def Af6:_R:=.le (.add (.mul (-2) (.k 64)) (.mul (2) xv17)) xv14
def Af7:_R:=.le (.add (.mul (-3) (.k 64)) (.mul (3) xv16)) xv13
def Af8:_R:=.le (.mul (-9) (.k 64)) xv13
def Af9:_R:=.le (.sub xv1 (.mul (2) xv2)) (.mul (4) (.k 24))
def Aga:_R:=.ge (.mul (2) (.sub (.mul (3) xv0) (.mul (2) xv7))) (.add (.mul (3) (.sub xv8 xv3)) xv5)
def Agb:_R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv9) (.mul (4) xv6)) xv8) xv5)) (.mul (4) xv1)) (.mul (10) xv2)) (.mul (48) xv3)) (.k 28)) xv10
def Agc:_R:=.le xv10 (.k 27)
def Agd:_R:=.le (.sub xv0 xv5) (.mul (2) (.k 21))
def Age:_R:=.eq (.mul (4) (.add (.sub xv9 xv0) xv6)) (.mul (6) (.k 64))
def Agf:_R:=.le (.mul (4) (.add (.k 24) xk1)) (.sub xv0 (.mul (2) xv1))
def Agg:_R:=.le xv0 (.k 99)
def Agh:_R:=.le xv0 (.k 27)
def Agi:_R:=.eq xv1 (.sub (.add (.mul (2) xv2) xv6) xv3)
def Agj:_R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv7) (.mul (4) xv1)) (.k 34)) (.mul (31) xv5)) xv6) xv4) xv0
def Agk:_R:=.eq (.mul (4) (.add (.sub xv7 xv3) xv1)) (.mul (6) (.k 64))
def Agl:_R:=.le (.add (.k 52) xk1) xv7
def Agm:_R:=.ge (.mul (2) (.sub (.mul (3) xv5) (.mul (2) xv0))) (.add (.mul (3) (.sub xv4 xv1)) xv3)
def Agn:_R:=.le (.sub xv0 xv1) (.mul (2) (.k 21))
def Ago:_R:=.le xv3 (.k 30)
def Agp:_R:=.ge (.mul (2) (.sub (.mul (3) xv0) (.mul (2) xv4))) (.add (.mul (3) (.sub xv5 xv2)) xv1)
def Agq:_R:=.eq xv6 (.sub (.add (.mul (2) xv4) xv5) xv0)
def Agr:_R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv7) (.mul (4) xv6)) (.k 34)) (.mul (31) xv2)) xv5) xv1) xv3
def Ags:_R:=.eq (.mul (4) (.add (.sub xv7 xv0) xv6)) (.mul (6) (.k 64))
def Agt:_R:=.le (.add (.k 27) xk1) xv9
def Agu:_R:=.le xv0 (.k 30)
def Agv:_R:=.le xv1 (.k 96)
def Agw:_R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv9) (.mul (4) xv4)) xv6) xv8)) (.mul (4) xv1)) (.mul (10) xv10)) (.mul (48) xv3)) (.k 28)) xv0
def Agx:_R:=.le (.add (.k 52) xk1) xv9
def Agy:_R:=.le (.sub xv7 xv8) (.mul (2) (.k 21))
def Agz:_R:=.eq (.mul (4) (.add (.sub xv9 xv7) xv4)) (.mul (6) (.k 64))
def AgA:_R:=.le xv0 (.k 53)
def AgB:_R:=.le (.add (.k 96) xk1) xv10
def AgC:_R:=.ge (.mul (2) (.sub (.mul (3) xv2) (.mul (2) xv0))) (.add (.mul (3) (.sub xv3 xv4)) xv1)
def AgD:_R:=.le (.sub xv2 xv1) (.mul (2) (.k 21))
def AgE:_R:=.ge (.mul (2) (.sub (.mul (3) xv6) (.mul (2) xv3))) (.add (.mul (3) (.sub xv5 xv0)) xv1)
def AgF:_R:=.eq (.mul (4) (.add (.sub xv7 xv6) xv4)) (.mul (6) (.k 64))
def AgG:_R:=.le xk2 (.sub (.add (.mul (3) xv2) xv3) (.mul (2) xv1))
def AgH:_R:=.le (.sub (.mul (2) xv0) (.mul (2) xv1)) xv2
def AgI:_R:=.le (.add (.add (.sub (.mul (8) xv4) (.mul (4) xv0)) xv2) xv3) (.sub (.add (.k 34) (.mul (31) xv1)) xk1)
def AgJ:_R:=.le xv0 (.add xv5 xv1)
def AgK:_R:=.le (.add xv1 xv7) xk1
def AgL:_R:=.le (.add (.sub (.mul (4) xv7) (.mul (3) xv1)) xv6) (.sub (.mul (2) xv4) xv0)
def AgM:_R:=.le (.mul (3) (.k 32)) (.mul (4) (.add (.sub xv4 xv5) xv0))
def AgN:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3297687331909360588969451136) (.sub xv0 xv1)) (.mul (3297687331909360588969451136) xv1)) (.mul (-5898310685107628602897352064) xv2)) (.mul (598910973725664814630120208) xv3)) (.mul (2350244368828149486818555824) (.sub xv4 xv5))) (.mul (-2949155342553814301448676032) xv6)) (.mul (-749657815183310835617470384) (.sub xv7 xv5))) (.mul (333228165618609309934891216) xv8)) (.mul (5898310685107628602897352064) xv6)) (.mul (80029327682241932560054272) xv9)) (.mul (117900348817588561360794240) xv10)) (.mul (-1104317287239461175327752672) xv11)) (.mul (86191401389950028096441960) xv12)) (.mul (2919884197939389348948247) xv13)) (.mul (83421336565093654988348899) xv14)) xk0
def AgO:_R:=.le (.add (.mul (-12) (.k 32)) (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv14
def AgP:_R:=.le (.sub xv4 xv6) (.mul (2) (.k 17))
def AgQ:_R:=.le (.mul (2) (.add (.k 17) xk1)) (.sub xv4 xv6)
def AgR:_R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) (.mul (15) (.k 32))) xv14
def AgS:_R:=.le (.mul (-5) (.k 32)) xv14
def AgT:_R:=.le (.mul (9) (.k 32)) xv14
def AgU:_R:=.le (.add (.mul (-3) (.k 32)) (.mul (3) xv16)) xv14
def AgV:_R:=.le (.add (.mul (-3) (.k 32)) (.mul (3) xv15)) xv14
def AgW:_R:=.eq (.mul (4) (.add (.sub xv3 xv7) xv4)) (.mul (3) (.k 32))
def AgX:_R:=.le (.k 32) xv0
def AgY:_R:=.eq xv5 (.sub (.add (.mul (2) xv0) xv6) xv7)
def AgZ:_R:=.le (.mul (2) (.add (.k 14) xk1)) (.sub xv7 xv8)
def Ag0:_R:=.le xv7 (.k 30)
private abbrev _I:=Int
def Ag1:_I:=0x113a3cf0e0ad503645f30d0
def Ag2:_I:=0x474bbd3b590f5a6bdb8e68
def Ag3:_I:=0x26a4f3d52885ee4e3a917
def Ag4:_I:=0x450127b77ea0ed6dc85de3
def Ag5:_I:=0x557f236ffe936612355598fbbbacb
def Ag6:_I:=0x2c19f86824b02a20fb3f336705f80
def Ag7:_I:=0x1e8b64c3378ad58d81860b15658c0
def Ag8:_I:=0x52ce6c03ac87bd7314b5be6ca5b52
def Ag9:_I:=0x1158b4096580558411ab6973f1d100
def Aha:_I:=0x61865eb75b98ebc7c53280
def Ahb:_I:=0x1007d6a4ffbba3236a000caf333061
def Ahc:_I:=0x844de9386e107e62f1bd9a3511e80
def Ahd:_I:=0x5ba22e49a6a080a88492214030a40
def Ahe:_I:=0xf86b440b059738593e213b45f11f6
def Ahf:_I:=0x4232de8bf9e893a1fa3800
def Ahg:_I:=0x295fcb177c315c453c63000
def Ahh:_I:=-0x1c6d86df82a44474bd9e2c4
def Ahi:_I:=0x340a1c1c3081008c35023c5bd57300
def Ahj:_I:=0x302e163bf1b8941d78d0440
def Ahk:_I:=0x3988f93cbdf67e84d846c8cab85c0
def Ahl:_I:=0x2347652c0677cd88c00fd80
def Ahm:_I:=0x21196f45fcf449d0fd1c00
def Ahn:_I:=0xac9aebb639e37b8e88d45a6029140
def Aho:_I:=0x14afe58bbe18ae229e31800
def Ahp:_I:=0x2a4c644f41144f7ecf873528ebe790
def Ahq:_I:=0x1cc47c9e5efb3f426c2364655c2e0
def Ahr:_I:=0xf123ba3e94a374253f28ab6fc0eb0
def Ahs:_I:=0x562330b46362910f5dbf410
def Aht:_I:=0x173d62ed83d729b8f199640
def Ahu:_I:=0xc138c329ca9da78724d73
def Ahv:_I:=0x15905c6957924a324e9d56f
def Ahw:_I:=0x50613e14dc367c0c6a62e3cfeaf90
def Ahx:_I:=0x2546506df350e7be08e106ebed3800
def Ahy:_I:=0x1647ab228bd4cc41b49c808
def Ahz:_I:=-0x18a172941d8c37abd03f42832fe022
def AhA:_I:=0x11facde2fb5d078983961ebf599cc0
def AhB:_I:=0x6fd2f149d9f2b73a1aa314c3c7a800
def AhC:_I:=0xde2fe7c00f6db2e0225e580
def AhD:_I:=0x327bafc229d768a90523c3daf8d4c0
def AhE:_I:=0x6f17f3e007b6d970112f2c0
def AhF:_I:=0x1e79fd994c9fc9ae6d9fc80
def AhG:_I:=0x468eca580cef9b11801fb00
def AhH:_I:=0x7ee52cedc33cee7c6e959f7ac3b6b0
def AhI:_I:=0x19e081c125ea6b33f678cb81f3c89a
def AhJ:_I:=0x1ab7bb12ff8e0fe5b0aabfceaaa5f7
def AhK:_I:=0xdc81da08b770d2a4e83c01031dd80
def AhL:_I:=0x98b8f7d015b62bc3879e376afbbc0
def AhM:_I:=0x199287ae4012417df296648a716b40
def AhN:_I:=0x35f069a8f217169c8ac25c3e0cd640
def AhO:_I:=0x91e98689a24bafbfc7a686796dc0e0
def AhP:_I:=0x16d865fb29bf3c600608076bc96ba80
def AhQ:_I:=0x9877bef783e835b54d922c0
def AhR:_I:=0x18170b1df8dc4a0ebc68220
def AhS:_I:=0x130ef7def07d06b6a9b24580
def AhT:_I:=0x56bb842efb81ab9458590f43b91500
def AhU:_I:=0x191e636684d106c3e13ee730f96dd0
def AhV:_I:=0x52bf962ef862b88a78c6000
def AhW:_I:=-0x7b273ce493bd165b113c4c8fef60aa
def AhX:_I:=-0x49e457bc58a4a70370bdc7898fa066
def AhY:_I:=0x21c12f88d8fcac3794e22c33a3c9660
def AhZ:_I:=0x174bf244b81290d6c58ca4537443000
def Ah0:_I:=0x4b5b2a338e73144ba3bcb592ec4970
def Ah1:_I:=0x295858e1a265277eeb8b4030959880
def Ah2:_I:=0x1ca2ae7704122834a96daa640f3340
def Ah3:_I:=0xdfa5e293b3e56e74354629878f5000
def Ah4:_I:=0x2570a9b786e8df81bdae0fd6bd9dc
def Ah5:_I:=0x14184f85370d9f031a98b8f3fabe4
def Ah6:_I:=0x50273138feaa2fb112003f6bfff1e5
def Ah7:_I:=-0x8e23a25d8d355647b416dd4
def Ah8:_I:=0x27dd4790ac4a9dbd5c55110
def Ah9:_I:=0x4cb7970ac036c479d7c32d9f5441c0
def Aia:_I:=0xd37df58c45658d7a0da409cc9b85d0
def Aib:_I:=0x480996eb3fc01b9bae6ef6b95b1838
def Aic:_I:=0x15988e2340db3db66dc5b6fba1bbc40
def Aid:_I:=0x16142368d0010bd08f512e18a903c80
def Aie:_I:=0x3b0a189bb78e6f911582e24f2f24a20
def Aif:_I:=0x29880d58565f914e62cbe1d3bcfa2ce
def Aig:_I:=0x3200df1659586d8ddbd231c82967580
def Aih:_I:=0xa47616563ca76c0e186b6c12ee0700
def Aii:_I:=0x3e0fb0a33a4a0a67da94800
def Aij:_I:=0x2cddf2092b75fa64a83cde0
def Aik:_I:=0x25e1a425ccecbe25d089220
def Ail:_I:=0x186197add6e63af1f14ca0
def Aim:_I:=0xe623e4f2f7d9fa13611b232ae170
def Ain:_I:=0x298e51b6917604e0db79b071944d60
def Aio:_I:=0x4da1854371bf419be36a6285db59ce
def Aip:_I:=0xb9902822d5d7704fa955f207c978a0
def Aiq:_I:=0x18e6c5a06a997e32fde7880dc9e40
def Air:_I:=0x1f07d8519d250533ed4a400
def Ais:_I:=0x29d146de230258b008eb60
def Ait:_I:=0x13df6eb5574ada6ca3f1e2c0
def Aiu:_I:=0x15e7840232883a7d252d3c20
def Aiv:_I:=0x7311f2797becfd09b08d919570b8
def Aiw:_I:=0x89ea37519a2cfa9142a9ac9aa3550
def Aix:_I:=0x94ee939d87275e9c42b013a8021300
def Aiy:_I:=0xcfc79890d74e186449607237e582e0
def Aiz:_I:=0x22cb07868818650eefc01d6175c69e0
def AiA:_I:=0x1287debdb8f014e31f2f6a84c312ae0
def AiB:_I:=0x3c11c3e1559438e54c561d32564352c
def AiC:_I:=0x13046099db05145a1e24f02d0804220
def AiD:_I:=0x7d9bfd1c900d896f511ebb1767479a
def AiE:_I:=0x18a172941d8c37abd03f42832fe022
def AiF:_I:=0x7fd4c1654abbbd9ffb8023c79c76a6
def AiG:_I:=0x2e4c83c75bd1c791dbfd32f0
def AiH:_I:=0xbf9b8c8f7f594301de0eb78
def AiI:_I:=0x67db4f4cdce7f0723d66dd
def AiJ:_I:=0xb9731abd24507e170a7c521
def AiK:_I:=0xa57f2c5df0c57114f18c00
def AiL:_I:=0x5843d3654d361a2d4da00
def AiM:_I:=0xdca9907d41074171421000
def AiN:_I:=0x2c21e9b2a69b0d16a6d00
def AiO:_I:=0x7ce28ce7dbc74d8725502c0
def AiP:_I:=0x6e54c83ea083a0b8a10800
def AiQ:_I:=0x1148bff9835512367ffade0
def AiR:_I:=0x11fea5328322bb524014fa0
def AiS:_I:=0x3e11022fd5ffe8a596005c
def AiT:_I:=0x8d6b27e0eb842975549f180
def AiU:_I:=0x69fcf91c7c39e2436a5f640
def AiV:_I:=0xb0c971698640c3ff8f3140
def AiW:_I:=0xcad911294b480d790b5ef54715c20
def AiX:_I:=0x23f59bc5f6ba0f13072c3d7eb33980
def AiY:_I:=0x9e5c83140e0595e21aa87c57128140
def AiZ:_I:=0x18a3fd8b04b4d34e6128ea9c8e53ec0
def Ai0:_I:=0xba5f9225c09486b62c65229ba21800
def Ai1:_I:=0xe1715e44325dcb94c8b9570cf1cc20
def Ai2:_I:=0x5da26aafb850478ca758da730319c0
def Ai3:_I:=0x5498c89e82289efd9f0e6a51d7cf20
def Ai4:_I:=0x3475c39f8e538574f9efdb6a1dffda
def Ai5:_I:=0x3899958402bbe8979aea339f6d350e0
def Ai6:_I:=0x12dddc81563ea2dd33a3668a79bc5a0
def Ai7:_I:=0x1537193c3a330abc7e3b0204939600
def Ai8:_I:=0x1527a736b9788fb67259da87e680e8
def Ai9:_I:=0x4a8ca0dbe6a1cf7c11c20dd7da7000
def Aja:_I:=0xb29495d33fff56750017d292204232
def Ajb:_I:=-0x390d21cd910f3d0e5a6ed087180c660
def Ajc:_I:=0x435b81b44ee2ffab76b934be836480
def Ajd:_I:=0xfdca59db8679dcf8dd2b3ef5876d60
def Aje:_I:=0x83c7d96bc5cf8792af60ac0
def Ajf:_I:=0xcedef7756cf6cd5a2def000
def Ajg:_I:=0x112ede6e2043efbcc8a33a80
def Ajh:_I:=0x15855eae66f164b407308d40
def Aji:_I:=0x88328d436fdcff40e46d700
def Ajj:_I:=0x9ae26db76b7bd6933276aa0
def Ajk:_I:=0x1784ee1d59a533b0800a900
def Ajl:_I:=0x775e4fb186f3ebe450762c0
def Ajm:_I:=0x7598a692c03a02728034d00
def Ajn:_I:=0x16f34b5ea45e2946d3a74bc891dd740
def Ajo:_I:=0x1af834d4790b8b4e45612e1f066b20
def Ajp:_I:=0x2216953fc858f885ad0371b5a618e0
def Ajq:_I:=0xf2f7396896a73e8de008b962f9d0
def Ajr:_I:=0x80a6fb81517dc8633eb06a649d490
def Ajs:_I:=0x6ce155eb14963692a76f48387b9400
def Ajt:_I:=0x56714b88209177bc0c500159ac0e40
def Aju:_I:=0x50ce98ba8f7c3fcea125a0c131a100
def Ajv:_I:=0x7fdca667405b4775bceff6b4371840
def Ajw:_I:=0x4f11baaff5c23f4a7d2a60c81453e0
def Ajx:_I:=0x1457387a5742fa245d3eae6d00b760
def Ajy:_I:=0x1b3a4141c054e875f42ec5fae4772bc
def Ajz:_I:=0x2ca52574cfffd59d4005f4a488108c8
def AjA:_I:=0xe4348736443cf43969bb421c603198
def AjB:_I:=0x982304ced828a2d0f1278168402110
def AjC:_I:=0x2ebda911e6718dbdd97833572221940
def AjD:_I:=0x34490e4691ecc11ab41196b866dc140
def AjE:_I:=0x109d7fdaf1bb8d75addf12dd1fd380
def AjF:_I:=0x5c0a0178bb4d6d89e09d744c8d2220
def AjG:_I:=0x10258aa62fea961b0f81719f44ba90e
def AjH:_I:=0x162c1b95fda28ae4ae772c6ab7916e0
def AjI:_I:=0x97730f467d8639fb0f6b4b90ea7e40
def AjJ:_I:=-0x13f3ee13668d9066e5fb6b4b82ca26
def AjK:_I:=0x7051fd2694ba9e85390a2f8438d94
def AjL:_I:=0x3c48ee8fa528dd094fca2adbf03ac
def AjM:_I:=0x64c45e7f0092b80efa2dbc0
def AjN:_I:=0x1b7e30b0339fe5fada9ec40
def AjO:_I:=0x58f45b0c17d08661a83b400
def AjP:_I:=0x106191e8cc62af9a8e1f7b80
def AjQ:_I:=0x108cb7a2fe7a24e87e8e00
def AjR:_I:=0x37e26f1af449e1f6bd9de0
def AjS:_I:=0x1fc93e3a57332f695435fa0
def AjT:_I:=0x598de1536de9f062b533440
def AjU:_I:=0xc1d78a0f001991fa89f52c0
def AjV:_I:=0x1a200cfef2472c14a10d2080
def AjW:_I:=0x1c34c8fc2f3bc63f5759fc4
def AjX:_I:=0x1003fd2543c8a8c65eb3ac4
def AjY:_I:=0x1218f34f4c3f3a755d03f3b0
def AjZ:_I:=0xf4018abd6a67c16885d3540
def Aj0:_I:=0xc85e44c2b473a457bee95c0
def Aj1:_I:=0x4f7dbad55d2b69b28fc78b0
def Aj2:_I:=0x20655301829214b21fe07880
def Aj3:_I:=0x2c0341d3db7513ca2a1ce080
def Aj4:_I:=0xf84408bf57ffa296580170
def Aj5:_I:=0x6ba6c215055578fa5ed95c0
def Aj6:_I:=0xd3f9f238f873c486d4bec80
def Aj7:_I:=0x3e486e868db2889d40d8b00
def Aj8:_I:=0x1c6d86df82a44474bd9e2c4
def Aj9:_I:=0xd5e337b20b2e0f4392ab38
def Aka:_I:=0x73eedb7f7991caeaafb45
def Akb:_I:=0xcf0377267be2c8495919a9
def Akc:_I:=0x882a5262cefadadb802140
def Akd:_I:=0x16756b66cf0df030f7b812c0
def Ake:_I:=0xfbd739c9a4be62443113d90
def Akf:_I:=0xb51417262361280ae8edb80
def Akg:_I:=0x7eacdea83a5290660890e40
def Akh:_I:=0x311d6c6b40bcf2975bcfac4
def Aki:_I:=0x2e71c7f69b4585ecbc8c098
def Akj:_I:=0xc10160fd0efc3edbeae4fc027ecba0
def Akk:_I:=0x15aaf8041263049c5280feb41e2a80
def Akl:_I:=0x686c196b1bee7f458fe6201905ab00
def Akm:_I:=0x10353e29861b4673424f0040d042ac0
def Akn:_I:=0x127497e5e586e76472c1c418bb76440
def Ako:_I:=0x9d675e72de3bff92de0b0c11e12140
def Akp:_I:=0x1d2d2ba657da0abb2f2f504e2f72a20
def Akq:_I:=0x1506696ceece771a384225599612fd2
def Akr:_I:=0x46785b662c595b6887c85c670661100
def Aks:_I:=0xabd65781f86282f32b1547f63e5cb90
def Akt:_I:=0x1460fda264be5ab3684b7810508420
def Aku:_I:=0x1468b0c34be9d57f27031bd7caa9390
def Akv:_I:=0x15b547ff6fa36cea9f8abbd7eaa6d8b
def Akw:_I:=0xb3298127150bab25fcb0c0d2883f80
def Akx:_I:=0x7c16495911a4038ede308d06ec88c0
def Aky:_I:=-0x640fe179b809a229fe00fe34f27e8a2
def Akz:_I:=0x45d8201a2610aab26362ea7ec59820
def AkA:_I:=0xbcf5aa6b883b4c20dad760a6c42e4
def AkB:_I:=0x1953d6922040016f3ec968a8671eba0
def AkC:_I:=0x7cdda283ca5cf7c93611c9ab2077c0
def AkD:_I:=0x902682ffb38cb3f88b0c3e96f60c60
def AkE:_I:=0x1810f119bcca66d30c9e49fce19b40
def AkF:_I:=0xa36d5dce1a30fdd6e206481b02c20
def AkG:_I:=0x55ae5020523e5e44bd8d75a1b0c6a
def AkH:_I:=0x3d16c9866f15ab1b030c162acb180
def AkI:_I:=0x4542883047c4b2cc18757b67f72ba0
def AkJ:_I:=0x62d4a3f3da55c4bb50fce2c41063a0
def AkK:_I:=0x1405ebf5c731684c6ec75f10c76bc64
def AkL:_I:=0x3b86dc9bbfffc77c555d4630b56b66
def AkM:_I:=0x519311e938445ef0cbf6dee97eae80
def AkN:_I:=0x2e5fa068cce6262b70e7b02c96015a
def AkO:_I:=0x11c0c6afc45779e76f0cdcb50bb846
def AkP:_I:=0x7c7707e01d668da5621a5cf95fb4c0
def AkQ:_I:=0x3fc2f220830397c32934c831d7dec0
def AkR:_I:=0x18ce9bba94a317b28d538ce9f35b80
def AkS:_I:=0x85860c06a5566fc37453b5abf405a0
def AkT:_I:=0x1678beb1f4ca269eb2a88044dba470
def AkU:_I:=0x914cb5ca43d654ece2f86a85491f30
def AkV:_I:=0x45b30a89c19924c7224510fd726a7a
def AkW:_I:=0xc6f41d73b80c5c6c3bfc14a2799ca
def AkX:_I:=0x32a7ad24408002de7d92d150ce3d740
def AkY:_I:=0x47abc2d2005e6e5d5efb0c05800a06
def AkZ:_I:=0x303132c74bcab5668903ad7ac946e0
def Ak0:_I:=0x60c32f2126b7640a020568b9731a00
def Ak1:_I:=0xcc943d7200920bef94b324538b5a0
def Ak2:_I:=0x5cf0b046576d9b4aeb61ed2125180
def Ak3:_I:=0x6dfe26a20950feb53e8d2080b0b00
def Ak4:_I:=0x3d6c70afab77b0a9912d5f185d4b40
def Ak5:_I:=0x1b26d8dababf4a34c51b8bd29f9c30
def Ak6:_I:=0x27d469ed4f73cb0c55d17b2710f850
def Ak7:_I:=0x38331ad9612bda9c0ad06ec36c340
def Ak8:_I:=0x4038ec06bb751d24f676f0bf0840
def Ak9:_I:=-0x113a231ee72aa83214b2b9ed1c8400
def Ala:_I:=-0xf86b440b059738593e213b45f11f6
def Alb:_I:=0x19a1a92ec971bc3ec9fa9ea0
def Alc:_I:=0x95109965492499c92f5b8a0
def Ald:_I:=0x2cc6f0a9b6f4f8315a99a20
def Ale:_I:=0x23fd4a65064576a48029f40
def Alf:_I:=0x37f74ab7c4907bab5e41580
def Alg:_I:=0x4bc3484b99d97c4ba112440
def Alh:_I:=0x3741657ec4c2d28f9e273c0
def Ali:_I:=0x90cf46d232acc2f2535a800
def Alj:_I:=0x2574ee6d6c24938e9b384340
def Alk:_I:=0x17f22fb4b842108fdf25a9440
def All:_I:=0x60a1309640f42ed4da8a3c0
def Alm:_I:=-0x587a808b7737fdd458ea5e6c
def Aln:_I:=0xf0e66f2bb89ae4935c11540
def Alo:_I:=0x1de741b85eb0427f92c44e0
def Alp:_I:=0x1610f4d9534d868b536800
def Alq:_I:=0x36fc6160673fcbf5b53d88
def Alr:_I:=0x6e82cafd8985a51f3c4e78
def Als:_I:=0xac2af573378b25a039846a0
def Alt:_I:=0x33953bce2c7c30099706e60
def Alu:_I:=0x1c585db10f5420e598692c0
def Alv:_I:=0xaa7c87478c183539cef9e80
def Alw:_I:=0xf2a70f687a1de2cd5a4ba80
def Alx:_I:=0x3bb68b8ce8f92df94f330d0
def Aly:_I:=0x1a5596fb4d9df5e49de2ef0
def Alz:_I:=0x11ce10780d20379fd5479100
def AlA:_I:=0x3a25409dce13ff632135300
def AlB:_I:=0x34fe7c8e3e1cf121b52fb20
def AlC:_I:=0x253c9d2ebc92d30b1cbf800
def AlD:_I:=0xcad9ee37043191bccaa90a0
def AlE:_I:=0x438297625212d3b341f61c0
def AlF:_I:=0x733b21c8c75562aa30d2ac0
def AlG:_I:=0xa7451b788c0962c023ad80
def AlH:_I:=0xd6876f9abe32401d2826ac0
def AlI:_I:=0x8d82718b043ac18b900bd90
def AlJ:_I:=0xc6989ba3edb9bae5eea800
def AlK:_I:=0x124931c2612cac3574f9780
def AlL:_I:=-0x93b6b753eec044953bc4d7ec7d7976
def AlM:_I:=0x91b5759e094952d976d9c1c3da06a0
def AlN:_I:=0x1743983f6a20ee5818ed92448e5ae40
def AlO:_I:=0x8ac097d08ae8f568fafb4c71735860
def AlP:_I:=0x10c6fe700c8b4c0234e26153fce1290
def AlQ:_I:=0x30a32cd88b6e8fea97e22cd32495a0
def AlR:_I:=0x1014df702a2fb90c67d60d4c93a920
def AlS:_I:=0x12c39c8c3087313ab6d48595381af940
def AlT:_I:=0x1531708da0c9b3ce261cff2b8f7ab6a0
def AlU:_I:=0x4e6a0a28e65c38af6724a25e081e8c0
def AlV:_I:=0x40537dc0a8bee4319f5835324ea48
def AlW:_I:=0xeaf3249f1366f3c150b43b7fea940
def AlX:_I:=0x816288c5bd941803d05bf989c2eb02
def AlY:_I:=0x1b1a994eae98859e5b9bd4c529d6900
def AlZ:_I:=0x42175cbbd5afbc362443430ff099d10
def Al0:_I:=0x8596a75efdc64f7c7355bf09553dd3
def Al1:_I:=0x44e89422b95341d38892c050f95380
def Al2:_I:=0x2fb9cd7106c8edad1a6171516eaac0
def Al3:_I:=-0x267c43076e2b16fc7562d7ecface352
def Al4:_I:=0x1a095f39873fe9e2b30773681044e80
def Al5:_I:=0x557c26e6f0c7e16ccfb291147aae40
def Al6:_I:=0x3e78faa2daf3ce1a01565d65340c0
def Al7:_I:=0x883eb54c96330257adb0b02fb5178
def Al8:_I:=0x656c8894a5a406bc85af7aa38ae10
def Al9:_I:=0x204571a4dfb4120038415d89eeabc0
def Ama:_I:=0x21e284542f569b9f5c36ad00125ea0
def Amb:_I:=0x7e17116f2e5183e1e2671ecd23d580
def Amc:_I:=0x4ed991bcdbdc3dc79d4fbb8e943fc0
def Amd:_I:=0xdf65dd6c4abb0dea64081d7c031c80
def Ame:_I:=0xa1fa2645b9c4d45e955b2641fbe0
def Amf:_I:=0x85b6ccb37f4bef06335b4396ad280
def Amg:_I:=0x11f6b377cf479d10663a6c3bb8996d0
def Amh:_I:=0x95c2a6de1ba37e06f6b83f5af6770
def Ami:_I:=0x205d0c322adaa72ab9a7d0f207b3c0
def Amj:_I:=0xdbb3c49bbe20e4733027cd3fe15480
def Amk:_I:=0x94788a648a795dee3fb02ac6c8d930
def Aml:_I:=0x328c5a99c487c2e8a0130519fb2214
def Amm:_I:=0x1b07648422318a09156c6bfd00bdbc
def Amn:_I:=0x1716d645f96bd65038f7932e2e3c24
def Amo:_I:=0x675efea598f161ad57100034f8326c
def Amp:_I:=0x7c6b14556fb995c9ff3723f2614254
def Amq:_I:=0x12d99ad381efc9e12d478e240cc716
def Amr:_I:=0x9cbe0c8633a34ec510009513ffb2
def Ams:_I:=0x27d92d324acac2a03577b6f1a2ac5bc
def Amt:_I:=0xa837741970571acb97aa8893d7a7a0
def Amu:_I:=0xa59cd807590f7ae6296b7cd94b6a4
def Amv:_I:=0x22b16812cb00ab082356d2e7e3a200
def Amw:_I:=0xaafe46dffd26cc246aab31f777596
def Amx:_I:=0x5833f0d049605441f67e66ce0bf00
def Amy:_I:=0x64798d9a13441b0f84fb9cc3e5b74
def Amz:_I:=0x1e9d631c08628b5f18ba4f4d849bac0
def AmA:_I:=0xdd7c3d8b9edfff2e7b1fcdd2d4ee2
def AmB:_I:=0x940d55fd4592c48857bb02b0603fb3
def AmC:_I:=0x881b2e29d86cffad872774b90cf0af
def AmD:_I:=0x9d614adeaafa905eedcf923e59ff8e
def AmE:_I:=0x1b7c1c6e348fb3387a9250d73944e1
def AmF:_I:=0xdda1b3cdb2756f59e7de57b316f20
def AmG:_I:=0x1c32ed8a2b62dfa9dfaf78c5f29a60
def AmH:_I:=0x19b8fd84539ff79c6ca834b708e66e0
def AmI:_I:=0x48d425fe045e27c0eeaf8db861f22a
def AmJ:_I:=-0x13046099db05145a1e24f02d0804220
def AmK:_I:=0x7e75d4eb925d37fd90079363266e90
def AmL:_I:=0x2ae3f5f6e5222eb496237e0fe10640
def AmM:_I:=0x3ba6e2c72612554594f8b483750b5a
def AmN:_I:=0x5eda544791708e0af007e3405db880
def AmO:_I:=0x5a09db1bec70dfa459d46de6579400
def AmP:_I:=0x1172aad0a706beddec025207dcf4e0
def AmQ:_I:=0x8aab2ee412e37f62ec31e9c68961e
def AmR:_I:=0x8e1bfe98a4f56fd3e9758f4487119c
def AmS:_I:=0x12f4bec7a1c5722723bdcb6c0a84b80
def AmT:_I:=-0x7fd4c1654abbbd9ffb8023c79c76a6
def AmU:_I:=0x193c2b477ab42a5f6de1b5f24060070
def AmV:_I:=0x8ec4c6d3a112e10cfc6a811b5b2c88
def AmW:_I:=0x3d290a5384b016266172f89fb9eb94
def AmX:_I:=0x16cfb87c92eb218d83f4d9e85e2b4ce
def AmY:_I:=0x95facb0134b370dd1aae2c8020d2e8
def AmZ:_I:=0x39ff57466d28c7cb074db0c8d3fd10
def Am0:_I:=0x4aa0404371ff03ac363d2c335893b0
def Am1:_I:=-0x4da1854371bf419be36a6285db59ce
def Am2:_I:=-0x40ebdc358cb02cff0a8cc35ab3f8efa
def Am3:_I:=-0x52ce6c03ac87bd7314b5be6ca5b52
def Am4:_I:=0x8a96622a8c874682b654c1b4d88760
def Am5:_I:=0x45b828c88b857d2ad4cc2c0
def Am6:_I:=0x527b2cbc9f660bd98534440
def Am7:_I:=0x418647a3318abe6a387dee0
def Am8:_I:=-0x4810f3eeb31a9c7a48694c2c
def Am9:_I:=0x640856287bb7cac0f8c0de0
def Ana:_I:=0x44f4fd272452447364a5000
def Anb:_I:=0x25f8a585416dc0591e2c5e0
def Anc:_I:=0x25d6237612ac3d0c29b7840
def Ane:_I:=0x6ce4b24758737d83c6d440
def Anf:_I:=0x25af654eeb7b1f76b903ac70
def Ang:_I:=0xd555ef31185e83c4ff5e780
def Anh:_I:=0x9bf5adf1d2d195cbf047838
def Ani:_I:=0x5488d56248a4f94b201e25
def Anj:_I:=0x96f286e165000760264d609
def Ank:_I:=0x2160d612b34fcb692786e930
def Anl:_I:=0x8a22bea2fc8dbf30f963e98
def Anm:_I:=0x4adf986cfe837db79179c9
def Ann:_I:=0x85b23cf38557cc04b435e7d
def Ano:_I:=0x634c4dd1f6dcdd72f75400
def Anp:_I:=0x18f74ce5605179a831cbb360
def Anq:_I:=0x1ed165f87978cb752b66d5e00
def Anr:_I:=0x21d66f7d2b806cebd23b27c0
def Ans:_I:=0x1744ce2cbc65b7cc8a5409300
def Ant:_I:=0x20a36e1f9512da99d25ed0600
def Anu:_I:=0x6832a75c1dae9f64871eac0
def Anv:_I:=0x75fd4063f1bf137b9b3fac0
def Anw:_I:=0x84a2066ca183c27d6d2b140
def Anx:_I:=-0x3ba62a19799617d686f2374
def Any:_I:=0xa0999f727b11edb792b6380
def Anz:_I:=0x1139a712dee068c4d507bea0
def AnA:_I:=0x3741657ec4c2d28f9e273c
def AnB:_I:=0x45fc979290c015dc7c2b64d0
def AnC:_I:=0x18c31e0c8e41d3ddb911d280
def AnD:_I:=0x121a3b0c119ce5f562bf2868
def AnE:_I:=0x9cfe1e91f4a0181dcdeed7
def AnF:_I:=0x11854b159726dc48dfdfd6a3
def AnG:_I:=-0x737cf3ec02bb561a425293c4
def AnH:_I:=0x1ef6974a05c4438d730fd30
def AnI:_I:=0x8a00fbadbd258b1a16ed3c
def AnJ:_I:=0x1aeaff385f0ecd54cd4bc450
def AnK:_I:=0x9861f3fe7f1ef068241ee80
def AnL:_I:=0x6f6657acbb27fd48870e828
def AnM:_I:=0x3c61bcfd0f51445a3b833f
def AnN:_I:=0x6bd1ce0eb5db72fb8912b2b
def AnO:_I:=0x24a840eaef7fdd4e78d3b0
def AnP:_I:=0x80d6eb73014593c678b850
def AnQ:_I:=0x6b9ad96802b6f78423f2c240
def AnR:_I:=0x9877bef783e835b54d922c
def AnS:_I:=0x8af9e4448937cea6d5138
def AnT:_I:=0x5f4ad75ab2712191507b5b80
def AnU:_I:=0x292e73f1add0da5dd6ce35c0
def AnV:_I:=-0x8b6cc0e836873f3e71ed7bc
def AnW:_I:=0x13abade429582a88f6cda60
def AnX:_I:=0x1267edf2d90545e7b709120
def AnY:_I:=0x7bd43d30758ad7d6fa92720
def AnZ:_I:=0xa3b93d4355817f69bf6a80
def An0:_I:=0x44aed98a961bc4e329c99a0
def An1:_I:=0x176958eb49fd12c851e24e0
def An2:_I:=0x33fce940968638bffcb3bd
def An3:_I:=0x7b2b8012a460b3e8837c9f
def An4:_I:=0x1f7d5d87b02dd984ae2e4ac0
def An5:_I:=0x1bc5fcf801edb65c044bcb00
def An6:_I:=0x21c26d315841b59aa617c840
def An7:_I:=0x442485bfe3edc3b9e7dd4d8
def An8:_I:=0x1f145cf74c6390491c47940
def An9:_I:=0xbac1b8fba0236bae381ea40
def Aoa:_I:=0x1e5119571d9402a929bf390
def Aob:_I:=0x12da83779eb12e1e4adddd40
def Aoc:_I:=0x2e15bfb6be1f262b100001c
def Aod:_I:=0x4863cd3d30fce9d5740fcec
def Aoe:_I:=-0x13df6eb5574ada6ca3f1e2c0
def Aof:_I:=0x2fa56bad593890c8a83dadc0
def Aog:_I:=0xeb3755267c4aee3fc6582c0
def Aoh:_I:=0x38d42d17d95d671344fdf80
def Aoi:_I:=0x79e7f665327f26b9b67f20
def Aoj:_I:=0x11699e6f3ba327585fd41690
def Aok:_I:=0x1cd8a6acf4b572a5a085a040
def Aol:_I:=0xc08316bb0ba69cba245c0c0
def Aom:_I:=0x1680dd20c606469115fcb40
def Aon:_I:=0x1711522eb79d1f01fbda1e80
def Aoo:_I:=0x193455072ce84b928c6b7ec
def Aop:_I:=0x513d12a8287bfa0298b8110
def Aoq:_I:=0x1294705c9b694f8a7a0ecac0
def Aor:_I:=0x2a39f81857e5972ffa2d680
def Aos:_I:=0x22dc146445c2be956a66160
def Aot:_I:=0x32d294fd2bf811e719db640
def Aou:_I:=0x1e22af716ddf63c47ba9e40
def Aov:_I:=0x8d3aa35175963d348cd9100
def Aow:_I:=0x23c13d4475086004dc06720
def Aox:_I:=-0x4af478049139edf09f5f360
def Aoy:_I:=0x17a0d1735763460502a17c80
def Aoz:_I:=0x90c79a7a61f9d3aae81f9d8
def AoA:_I:=0x4f5a25b1158440cfbe9ebc0
def AoB:_I:=0x132b2c92986027b0c0dc8ba0
def AoC:_I:=0x465adac844a52df1f3f860
def AoD:_I:=0x3b9e4c2005e08f45ebd5a840
def AoE:_I:=0x29a8fb7402e4918a0671b080
def AoF:_I:=0x344a1e9668a41de01f99210
private abbrev _L:=List FQ.C
@[reducible] def AoG:_L:=[⟨[Agf,Agg,Ao],[1,1,2]⟩,⟨[Y1,AI,Ao],[1,1,2]⟩]
theorem AoH:FQ.allOk 2 AoG=true:=by decide +kernel
@[reducible] def AoI:_L:=[⟨[AU,P2,Wa,AK],[2,3,1,1]⟩,⟨[Y8,Yp],[1,1]⟩]
theorem AoJ:FQ.allOk 3 AoI=true:=by decide +kernel
@[reducible] def AoK:_L:=[⟨[P1,G6,AgG,AL,AU],[2,3,1,1,2]⟩]
theorem AoL:FQ.allOk 4 AoK=true:=by decide +kernel
@[reducible] def AoM:_L:=[⟨[IH,Vu,BY,Ax,Agm,KE,Av],[4,1,2,3,1,6,3]⟩,⟨[IH,P2,AgC,Ay,Iz,Ml,AgD],[4,5,1,3,3,3,6]⟩]
theorem AoN:FQ.allOk 6 AoM=true:=by decide +kernel
@[reducible] def AoO:_L:=[⟨[AgA,El,Tj,Fu,GQ,FL,AN,QL],[12,12,4,8,4,4,12,-3]⟩]
theorem AoP:FQ.allOk 7 AoO=true:=by decide +kernel
@[reducible] def AoQ:_L:=[⟨[Bc,Hb,Az,Pq,LL,Av,An,AV,AfX],[2,4,1,1,1,2,51,43,1]⟩,⟨[Agh,ZW,Agi,Fu,AN,AbL,Agj,Agk,Agl],[3,1,3,10,98,5,3,1,28]⟩,⟨[Agn,AK,Ago,Agp,Fw,LZ,Agq,Agr,Ags],[14,126,3,11,28,8,36,3,-6]⟩,⟨[EE,Ao,BA,LF,Fw,Aef,Ly,R2],[8,12,4,4,8,12,12,-3]⟩,⟨[AI,Wa,Hx,Ep,AgE,AK,QD,AgF],[28,4,24,36,12,4,36,-9]⟩,⟨[AgH,Aw,AgI,AgJ,Az,Bi,AgK,AgL,AgM],[1,1,1,4,2,51,43,2,1]⟩,⟨[Bc,Bt,An,Az,Ael,Av,AV,Wo,AgW],[2,-6,14,6,10,2,6,12,1]⟩]
theorem AoR:FQ.allOk 8 AoQ=true:=by decide +kernel
@[reducible] def AoS:_L:=[⟨[AgX,By,AgY,AgZ,IA,Vx,Aw,Ag0,Ao,RH],[12,2,-6,6,6,6,2,16,14,1]⟩]
theorem AoT:FQ.allOk 9 AoS=true:=by decide +kernel
@[reducible] def AoU:_L:=[⟨[LZ,Af9,VD,SW,Aga,SY,Ax,Agb,Agc,Av,Agd,Age],[19,12,21,180,55,140,21,3,3,6,49,-30]⟩,⟨[Agu,Agv,Dv,Kv,Bt,HA,Ec,Agw,Agx,Ap,Agy,Agz],[4,16,192,192,20,40,20,4,220,40,40,15]⟩]
theorem AoV:FQ.allOk 11 AoU=true:=by decide +kernel
@[reducible] def AoW:_L:=[⟨[AfT,Aa,AQ,Ak,Ad,AA,Bn,An,AB,Ap,Av,Aq,Ar,As],[1,-0x1a9a92c488bcc08932a48f0f590d88,Ahp,AhD,Ahp,Ag8,Ag9,0x67e1a91a6b585b2cf408df3dad63c0,Ahk,Ahw,0x24a194854eb011b366a5de5fc765a0,Ag5,Ag6,Ag7]⟩,⟨[AfT,Ae,Am,AA,Bn,An,AM,AB,Ai,A2,Pc,YV,EN,AP,Gw],[1,AkC,Ai3,Ag8,Ag9,AkD,AhD,Ahk,AkE,Ahw,Ag5,Ag6,Ag7,AkF,Amq]⟩,⟨[AfT,Ae,Am,AA,Bn,An,AM,AB,Ai,A2,Pc,YV,NO,AP,Gw],[1,AkC,Ai3,Ag8,Ag9,AkD,AhD,Ahk,AkE,Ahw,Ag5,Ag6,Ag7,AkF,Amq]⟩,⟨[AfT,Ae,Am,AA,Bn,An,AM,AB,Ai,A2,Pc,YV,Mc,AP,E0],[1,AkC,Ai3,Ag8,Ag9,AkD,AhD,Ahk,AkE,Ahw,Ag5,Ag6,Ag7,AkF,0x10f0e4874e771c88552f2d72b66e56]⟩,⟨[AfV,Aa,Ak,Ad,AA,An,AB,Ap,Ay,Aq,Ar,As],[1,-0x1ef6854f122e59487db2b10,Am5,AhV,Ag1,AjM,Ahf,Aha,AhV,Ag2,Ag3,Ag4]⟩,⟨[AfV,A0,Am,Ae,AA,An,AB,AM,A2,Jx,Ng,Ch,Ai,OE],[1,0x328b09cd562a07ef8b6a380,AhV,AhQ,Ag1,Alv,Ahf,0x132d1efb355b753b4961f40,Aha,Ag2,Ag3,Ag4,0x3361ab5cd79425d636bdbc0,0x117016f7b4b04a969e66443]⟩]
theorem AoX:WidePrice73.allOkay73 14 AoW=true:=by decide +kernel
@[reducible] def AoY:_L:=[⟨[AfT,B3,CG,Ax,Az,AA,Bn,Ad,Ak,Ap,Av,Pc,AfU,Nn,Ag,Ee],[1,Ahq,AhA,Al8,0x2f99a11fa7bcd630c2676493d42830,Ag8,Ag9,Ahp,Ajt,Ahw,0x861f53bf7c3671576794bde79f43e0,Ag5,Ag6,Ag7,AhM,Ahz]⟩,⟨[AfV,Cx,Ad,Az,Ak,AA,AR,BZ,Ap,Ay,Jx,Ng,WY,BK,Hd],[1,Ahm,0x529d141fc9a1353d8451260,Air,0x5a8a9063785fae9a6772860,Ag1,0x4bcec8fb5419fd6547e3e20,0xdbf185819cff2fd6d4f620,Aha,0x527a92109adfb1f08fdc4c0,Ag2,Ag3,Ag4,Ahj,Ahh]⟩,⟨[AfV,B4,Ak,Ag,AA,AR,Az,A5,A2,Jx,Ng,WY,CG,Hd],[1,Ahm,Alc,Ahj,Ag1,Ald,Am9,Ahl,Ahg,Ag2,Ag3,Ag4,Aho,Ahh]⟩,⟨[AfV,B2,Ag,Av,Ad,Ak,AA,Az,BZ,A5,A2,Jx,Ng,WY,Hd],[1,Ahm,Ahj,AjN,AiK,Aje,Ag1,0x5d1788f4d76f0f9bc7dec00,Air,0x18ef7266276b767770f7180,Air,Ag2,Ag3,Ag4,Ahh]⟩,⟨[AfV,Cv,Ag,Ae,Av,AA,Ak,BZ,A5,A2,Jx,Ng,WY,Ax,Hd],[1,Ahm,Anc,AiK,Ane,Ag1,Aje,Air,Ahl,Ahg,Ag2,Ag3,Ag4,AiK,Ahh]⟩,⟨[AfV,Cu,B5,Az,Ad,AA,Ak,Ag,Ax,A5,A2,Jx,Ng,WY,Hd],[11,Ano,0x108cb7a2fe7a24e87e8e000,0x2708e142f3cae112e79d70a0,0x37a8ebac51075c767b85ca0,0xbd809e59a772725501718f0,0x56b86a6fe45a0c8e5ae92e40,0x1d3eb43f028a452dc565e6c0,Anp,0x14c686d37f61e7869c5287e0,Anp,0x31041218cd3a8e2a26f1e78,0x1a9167a28bdc13d5c843fd,0x2f70cb4e270ea33b79c08c1,-0x138b4cb9a9d0ef10425cbe6c]⟩,⟨[AfV,Cc,Ad,Az,Ag,AA,Ak,CG,Ax,A5,A2,Jx,Ng,WY,Hd],[1,AiL,AiQ,Aij,Ahj,Ag1,AhE,AiM,AhR,AiR,AhR,Ag2,Ag3,Ag4,Ahh]⟩,⟨[AfV,Ca,Ad,Ag,AA,Ak,CG,Ax,A5,A2,Jx,Ng,WY,Az,Hd],[1,AiN,AjR,Ahj,Ag1,AiO,AiP,Aik,AjS,Aik,Ag2,Ag3,Ag4,Aij,Ahh]⟩,⟨[AfV,Cw,B5,Az,AA,Ak,Ag,Ax,A5,A2,Jx,Ng,WY,AR,Hd],[5,0x31a626e8fb6e6eb97baa00,0x73d90574f557025b75e200,0x10116e5a070f4f7ae18feb60,Ahs,0x281e3833fb73b9a40d5d2320,Aln,Ajf,0xb064f9dc205703abc04f380,Ajf,Ahy,Ahu,Ahv,0x1103bbdb25d20b9c97112a0,Ah7]⟩,⟨[AfV,Cw,Ak,Az,Ax,AA,Ad,FG,Ap,Ay,Jx,Ng,WY,BK,Hd],[43,AjO,Alj,Anr,Anq,AiG,Ans,All,AjP,Ant,AiH,AiI,AiJ,Alk,Alm]⟩,⟨[AfV,CG,Cc,Az,AA,Ak,Ag,Ax,A5,A2,Jx,Ng,WY,Ad,Hd],[1,AiM,AiL,Aij,Ag1,AhE,Ahj,AhR,AiR,AhR,Ag2,Ag3,Ag4,AiQ,Ahh]⟩,⟨[AfV,CG,Ca,Az,AA,Ak,Ag,Ax,A5,A2,Jx,Ng,WY,Ad,Hd],[1,AiP,AiN,Aij,Ag1,AiO,Ahj,Aik,AjS,Aik,Ag2,Ag3,Ag4,AjR,Ahh]⟩,⟨[AfV,B4,CG,Ae,Az,AA,Av,Ak,A5,A2,Jx,Ng,WY,Hd],[1,Ahm,Aho,Ahj,0xc0fd5d0e2465570fcc2ac40,Ag1,AjT,AjU,Ahl,Ahg,Ag2,Ag3,Ag4,Ahh]⟩,⟨[AfT,Av,Ae,Cn,AR,AA,Bn,FG,Ag,AB,A5,A2,Pc,AfU,Nn,Ee],[1,0x61e049c97fbe9a083a4fcfaf9f06e70,0x5cc814116aebb827d4aaf903e4bc50,Ahp,0x1d9779adab4a2839d206bd7742fe060,Ag8,Ag9,Ahp,0x6562b1c24182546f81302159e0dc520,Ahk,Ahx,Ahp,Ag5,Ag6,Ag7,-0x5b3f6d4fa457cf1febb78e15ae1282]⟩,⟨[AfT,Cm,CG,Ae,Ad,Ap,AA,Bn,CL,AP,AQ,Pc,AfU,Nn,An,Ee],[3,Ahk,0x139444c4153cb7dd0afb2604b110100,Akj,AhH,Ahr,Ahe,Ahi,Ajn,0x3057b3b8575b20ceb674e94b2bc260,0x1304599bdf0ec1435910e6feaa0a30,Ahb,Ahc,Ahd,0x868f6a06a974d28fd9d15e710dd60,AlL]⟩,⟨[AfT,Cx,Ad,Av,Ak,AA,Bn,AR,BZ,Ap,Ay,Pc,AfU,Nn,BK,Ee],[1,Ahq,0x3c06c389727e66d93e629583c84b60,0x4349f37adec19a147af1ec73925e80,0x42104de5bbd31d08a40489495b8a20,Ag8,Ag9,0x54b47b630d7d3ee507a3ad429f28a0,0x3cbdce5a25a9cfa378022e58be740,Ahw,0x2374be7462d42eb4ddb6c0b5b8c7a0,Ag5,Ag6,Ag7,AhM,Ahz]⟩,⟨[AfT,B4,Ak,Ag,AA,Bn,AR,Ax,Az,A5,A2,Pc,AfU,Nn,CG,Ee],[1,Ahq,0x4fa8d3da9ee79618aba2f64e21f0a0,AhM,Ag8,Ag9,0x4eb3af396f1dffc96f058608f090a0,AiW,0x227a60e8dbb8b421995f61de115c80,Ahx,Ahp,Ag5,Ag6,Ag7,AhA,Ahz]⟩,⟨[AfT,CY,Ax,Ak,AA,Bn,Ad,CG,B3,Ap,Ay,Pc,AfU,Nn,Av,Ee],[5,0x664a1eb9004905f7ca599229c5ad0,0x8dd569e57a182998f8dbd682091700,0xb07d2cda2220c7c0c3b01957ee16c0,AhI,AhT,0xe5371cbc7f6bed71bb7f0051e4ed60,0xd9c2abd6292c6d254ede9070f72800,0x298c505eda9f3654525763d107390,AhU,0x23724e60740cbfef5bb5ed0a92cf20,AhJ,AhK,AhL,0x42bfb1199f549157b0edd10b9ba940,AhW]⟩,⟨[AfT,B2,Ag,Av,Ad,A5,AA,Bn,Ak,Az,BZ,A2,Pc,AfU,Nn,Ee],[1,Ahq,AhM,0x80d216ef158deaa574b48e7cb70340,Akk,0xf9b5869e0ede321b6600837cf0d80,Ag8,Ag9,Akl,0x50e89e7d6b22a1ead0238a5d134160,Ajo,0x14a16c4b2eb14ae27d063674cdbd10,Ag5,Ag6,Ag7,Ahz]⟩,⟨[AfT,Cc,Ag,Ax,AA,Bn,Az,Ak,Av,Ad,A2,Pc,AfU,Nn,CG,Ee],[3,Aim,Ah9,Ajp,Ahe,Ahi,AlM,Akm,AlN,AhB,Ahr,Ahb,Ahc,Ahd,AiX,AhX]⟩,⟨[AfT,Ca,Ax,CG,Ak,Ag,AA,Bn,Az,Av,A2,Pc,AfU,Nn,Ad,Ee],[3,Aiv,Ajp,AhA,Akn,Ah9,Ahe,Ahi,0xb5ab1164000361ec7e05ff428d4020,0x1bc24bb828f8303a79d319f464c2140,Ahr,Ahb,Ahc,Ahd,AhB,AhX]⟩,⟨[AfT,Cy,Ax,Az,Ak,AA,Bn,Ad,B7,Ap,Av,Pc,AfU,Nn,BK,Ee],[5,Ajq,0x6b9f2c9f22d785a73fc99042097750,0x292c18f2faa076785f1384eca512ce0,0x2cbe14d739707a9de2f47b3c46e7540,AhI,AhT,Aia,Ajr,AhU,0x3b544e98a6f385b271e0a93dc44fbe0,AhJ,AhK,AhL,Ajs,AhW]⟩,⟨[AfT,B4,Ak,Ax,Ae,AA,Bn,Az,A5,Av,A2,Pc,AfU,Nn,CG,Ee],[1,Ahq,AiY,AiW,AhM,Ag8,Ag9,AlO,Ahx,Ako,Ahp,Ag5,Ag6,Ag7,AhA,Ahz]⟩,⟨[AfT,Cy,B6,Az,Ax,AA,Bn,Ad,Ak,Ap,Av,Pc,AfU,Nn,BK,Ee],[5,Ajq,Ajr,0xb04f600ab86fb811c622bfd1035b20,AlP,AhI,AhT,Aia,AiZ,AhU,Akp,AhJ,AhK,AhL,Ajs,AhW]⟩,⟨[AfT,CG,B3,A5,Ax,AA,Bn,Az,Ak,Av,A2,Pc,AfU,Nn,Ae,Ee],[1,AhA,Ahq,Ahx,AlQ,Ag8,Ag9,0x1edfc47ea6bac82fe57693f559abe0,Ajt,0x31868b20fa0dd259c8865395c774c0,Ahp,Ag5,Ag6,Ag7,AhM,Ahz]⟩,⟨[AfT,Cy,B5,Az,AA,Bn,A5,Ag,Ak,Av,A2,Pc,AfU,Nn,Ax,Ee],[1,Aim,Aim,0xce8957a7d144cf91faa7bb11d970,Ag8,Ag9,Ahx,0x797b9cb44b539f46f0045cb17ce80,Ajt,0x1f8bbd3dfeb0cad044f034d66dd800,Ahp,Ag5,Ag6,Ag7,0x429dfabb86cb97741b784b927e3260,Ahz]⟩,⟨[AfT,Cd,Ax,Az,Ak,AA,Bn,Ad,Cy,Ap,Av,Pc,AfU,Nn,BK,Ee],[65,AlR,0xd00de00a88b50874ee9928f3fb25610,0x82b02f7914e57cfcbfdd0175ff5de90,AlS,Akq,Akr,Aks,Akt,Aku,AlT,Akv,Akw,Akx,AlU,Aky]⟩,⟨[AfT,Cc,Ak,Ag,AA,Bn,Av,CG,Az,Ad,A2,Pc,AfU,Nn,Ax,Ee],[3,Aim,Akm,Ah9,Ahe,Ahi,AlN,AiX,AlM,AhB,Ahr,Ahb,Ahc,Ahd,Ajp,AhX]⟩,⟨[AfT,Cb,Ax,Cy,Az,AA,Bn,Ad,Ak,Ap,Av,Pc,AfU,Nn,BK,Ee],[35,AlV,0x6b63e96a3d714067b14ae0fc0dde6b0,AlW,0x4a9f771b2a196b9dd675c1d77a65710,0xb5238c480968ee6bbd4d908daa7c36,0x25f209d48e08bb10e6a6f6ada0f9300,0x5c871b6d5e5c6de565f7c449840a8b0,0xac7beecd20f1c724a81e6a47e44b740,0xafd4b7cda1b72f5b28b85256d200b0,0xcc3c318c66f64b1e4a4b32234c226e0,0xbb061d84fce26f47d4ab3ea6aa89c1,0x6078cf63d0415c28259a40715d0e80,0x42d0ec6b097fb3258b55383ece2240,0x259589f0bea3e438685ae748d9c70c0,-0x35e12aa400a2b9c7d78a617ef8ba4a6]⟩,⟨[AfT,Ca,Az,CG,Ak,AA,Bn,A5,Ag,Av,A2,Pc,AfU,Nn,Ax,Ee],[3,Aiv,Akz,AhA,Akn,Ahe,Ahi,AhB,Ah9,0xdc7ed8eedb9d953367eb75bebcd140,AhH,Ahb,Ahc,Ahd,AhO,AhX]⟩,⟨[AfT,Cy,Ak,Az,BZ,An,AA,Bn,GX,B7,A5,A2,Pc,AfU,Nn,Ee],[25,0x6c28c34db9ca4e48e0d138478db20,0x8c38ad64b11636a218ebf333721ad00,0x329cef76467465cd3cdd945fc44b140,0x24b591312d61a58c353cf6bf1f43c20,0x4e746e98e46fbcc5e02a313c1778ac0,AlX,AlY,0x6df63357160874fcf9a4d5eed19e580,0x2630768298cbedf33aea3959e72cc0,0x3a3dddabcc2e6a18eddf9ad0a2a7800,AlZ,Al0,Al1,Al2,Al3]⟩,⟨[AfT,Cy,B6,GX,Av,Ax,AA,Bn,Az,Ad,A2,Pc,AfU,Nn,Ak,Ee],[5,Ajq,Ajr,Ajs,Al4,0x4bcb9e91245959c1e0866bffd05860,AhI,AhT,0x9730fca4339eb14de4e3d8a009ed50,Ai0,AhU,AhJ,AhK,AhL,AiZ,AhW]⟩]
theorem AoZ:WidePrice73.allOkay73 15 AoY=true:=by decide +kernel
@[reducible] def Ao0:_L:=[⟨[AfT,Cy,B5,GX,Ax,AA,Bn,Az,Av,Ad,A2,Pc,AfU,Nn,Ak,Ee],[5,0x4f82f1573229581a7d58c0c87e418,AlV,0x1c78f8ba41a79954a04105b9994660,0x9c33fbc1f747f6ffe7b4ae7eb2a600,AhI,AhT,0x8316e557fee309fe631848005159e8,Al4,Ai0,AhU,AhJ,AhK,AhL,AiZ,AhW]⟩,⟨[AfT,Cd,GX,Ad,Av,AA,Bn,Cy,Az,Ap,AQ,Pc,AfU,Nn,Ak,Ee],[65,AlR,AlU,Aks,AlT,Akq,Akr,Akt,0xb5e9fb31d0e21412e02ce5adea46320,Aku,0x3339cbb8bbfc9716204fe437eae8490,Akv,Akw,Akx,AlS,Aky]⟩,⟨[AfT,Cb,GX,An,Av,BZ,AA,Bn,A5,Ax,A2,Pc,AfU,Nn,Ak,Ee],[3,Aiv,0x57d2edfd216db23be6f9093e1f34e0,0xb1b56f26136edc20f35db9ecaf320,0x41701afcf457b54c9627321dd5f40,0x22ec100d1308555931b1753f62cc10,Ahe,Ahi,AhB,0x6efd767c8f435a6695f5113a0af4d0,AhH,Ahb,Ahc,Ahd,Ai1,AhX]⟩,⟨[AfT,Cv,A5,Ae,Ax,BZ,AA,Bn,Ak,Av,Az,A2,Pc,AfU,Nn,Ee],[1,Ahq,Ahx,AhM,Akk,Ajo,Ag8,Ag9,Akl,Al5,Al6,Ahp,Ag5,Ag6,Ag7,Ahz]⟩,⟨[AfT,Cu,AR,A2,Az,AA,Bn,B7,Ax,A5,Ak,Pc,AfU,Nn,BK,Ee],[5,0x797b9cb44b539f46f0045cb17ce8,0x11560fb96130a6cc3d181c2fe539b50,Aia,0xd238a9152e9a312a9fc3f4c65084c8,AhI,AhT,Al7,0x13f1d222b683d13214d6d9a0ea4fd20,Ai0,0x1c97ba259afc24dfd73469f41d65e30,AhJ,AhK,AhL,0x7b1dd248356a033cf78fcb15483730,AhW]⟩,⟨[AfT,CG,B4,Av,Ag,AA,Bn,Az,Ax,A5,A2,Pc,AfU,Nn,Ak,Ee],[1,AhA,Ahq,Ako,AhM,Ag8,Ag9,0x712e10224ad6b3eb0864e7e701ed20,AiW,Ahx,Ahp,Ag5,Ag6,Ag7,AiY,Ahz]⟩,⟨[AfT,B6,Ax,DA,Az,AA,Bn,Ad,Ak,Ap,Av,Pc,AfU,Nn,BK,Ee],[5,Ajr,AlP,Ajq,0xc80984a5ef260d2da10399ebadc070,AhI,AhT,Aia,AiZ,AhU,Akp,AhJ,AhK,AhL,Ajs,AhW]⟩,⟨[AfT,Cu,B5,Av,AR,AA,Bn,Ak,Ax,A5,A2,Pc,AfU,Nn,Ag,Ee],[1,0x7d87f13eb5bcb6f34c3d59001de0,0x14ebfd8a739f73d3375f8ed55a500,0x63b5557d8139ffbdc40a59299d680,Al9,Ag8,Ag9,0x433f5859c9210e1fd6aa5d1515d480,AlQ,Ahx,Ahp,Ag5,Ag6,Ag7,0x14ab3841ccf8e258719bff10704080,Ahz]⟩,⟨[AfT,Cd,Ax,Az,Ak,AA,Bn,Ad,Cu,Ap,Av,Pc,AfU,Nn,BK,Ee],[125,0x220fad53258cc095eb6c2c0bed45e0,0x1a79e49a840106539b9563bc0a2567d0,0x118b752f5884206def89fb4e6c1ae3d0,0x23d7029eb86b8b1ec16b7b23afd9ab40,0x286ecabdcb3e4781311cbdfb0ce970a,0x8784fe8968fa9c17ca0b27d9d130d00,0x14a74cfab2c6ead0eb5504f4fb301150,Akt,0x273f7b502f869a920ff2493c85bb950,0x2844211eeb66b2ad0cf106984d103220,0x29bf144daf4df8d6e40acbb2eaa351f,0x1588ae4ad9ea04921aaddc194dea180,0xeea1033521eca46183e736972955c0,0xbb0c257bd597a6f7d607c66f63c3500,-0xc06d4f2526d772ee4aee37a0e60709a]⟩,⟨[AfT,Cc,AR,Av,Ax,AA,Bn,Ak,CG,A5,A2,Pc,AfU,Nn,Ag,Ee],[3,Aim,Ama,Aju,AhO,Ahe,Ahi,Ai1,AiX,AhB,AhH,Ahb,Ahc,Ahd,Ah9,AhX]⟩,⟨[AfT,Cb,Ax,Az,Ak,AA,Bn,Ad,Cu,Ap,Av,Pc,AfU,Nn,BK,Ee],[65,Al7,0xd72c1e39191eeeca16a96a626176f90,0xa0dfc98740e1d544e514eec7738f930,0x14053e00f3d2ebafaef13e9f33a42fc0,Akq,Akr,Aks,AlW,Aku,0x17b4b377276128b81656713f868d23a0,Akv,Akw,Akx,0x5eb5c7c5ad88248a1c5bee1f6d99ec0,Aky]⟩,⟨[AfT,Ca,AR,Av,Ax,AA,Bn,Ak,CG,A5,A2,Pc,AfU,Nn,Ag,Ee],[3,Aiv,Akz,Aju,AhO,Ahe,Ahi,Ai1,AhA,AhB,AhH,Ahb,Ahc,Ahd,Ah9,AhX]⟩,⟨[AfT,Cu,Ae,An,AA,Bn,Bd,AE,Bi,A5,A2,Pc,AfU,Nn,Bq,Ee],[1,Ahq,Amb,0xccf0a32c0a2dc1a97fb6da5bb81540,Ag8,Ag9,0x16d7822e58d5daba6048f4dade3d80,0x116eae77886e843f2c0e324279d89e0,0x3965238fba56c4901060f4a120d7c0,0x3030d286e101fa6787397a39fdbc0,0x8092109bbd387673f19c5e09e8b50,Ag5,Ag6,Ag7,0xa6adf14633be17067cf9ead5ab2380,Ahz]⟩,⟨[AfT,Ad,Ap,An,Ax,Az,AA,Bn,B7,Ay,Dg,CG,Pc,AfU,Nn,Ee],[1,0x5c7217b1bef0b6d7a4ee28935aa640,Ahw,0x84c9fb65cdf35464281217cca11600,0x4e97fc74e3c95fe206704318293720,0x2f43a4bffbc1d4e092aa94234a1220,Ag8,Ag9,Ahq,0x644b66c4fbb8ceb1aacde6d4dd7d60,AiY,AhA,Ag5,Ag6,Ag7,Ahz]⟩,⟨[AfT,AQ,B6,Ad,CG,AA,Bn,Dg,An,Az,Ap,Ay,Pc,AfU,Nn,Ee],[1,0x3c9d2e91e86c585882da2458cf9a60,Ahq,0x4a7749cec393af4e215809d4010980,AhA,Ag8,Ag9,Ajt,0x3cdec3d9e07f363e19b99ccf3aa300,AhN,Ahw,0x4055caff04febf9ea3a1a9562a43e0,Ag5,Ag6,Ag7,Ahz]⟩,⟨[AfT,Ax,B5,Az,Dg,AA,Bn,Bd,An,Ad,Ap,Ay,Pc,AfU,Nn,Ee],[1,0x339fc7a06abdd493c10f14f922cc00,Ahq,0x250a20887594208c9b34744ea0a40,AiY,Ag8,Ag9,AhN,Amc,0x2f7f14fa4a8823ffdbf6dbb4fa9e60,Ahw,0xac369e50e92cecd7b92661d243f060,Ag5,Ag6,Ag7,Ahz]⟩,⟨[AfT,Cd,Ad,An,Dg,AA,Bn,CG,AQ,Az,Ap,Ay,Pc,AfU,Nn,Ee],[3,Aim,Amd,0xb69c4b8da17da2ba4d2cd66dafe900,Akm,Ahe,Ahi,AiX,0xb5d78bb5b9450909888e6d0a6ecf20,0xb3cc0addd1a24b5f23dd3379801f80,Ahr,Akj,Ahb,Ahc,Ahd,AhX]⟩,⟨[AfT,Cb,Ad,An,Dg,AA,Bn,CG,AQ,Az,Ap,Ay,Pc,AfU,Nn,Ee],[3,Aiv,Amd,0xda91e7539837b1cd545913ec632280,Akn,Ahe,Ahi,AhA,0xd9cd277bafff181c8fbaaa892208a0,0xd7c1a6a3c85c5a722b0970f8335900,Ahr,Akj,Ahb,Ahc,Ahd,AhX]⟩,⟨[AfT,Cw,A2,Az,AA,Bn,Ax,B7,AR,A5,Ak,Pc,AfU,Nn,BK,Ee],[5,Ame,Aia,0xc9857986efdfdec28b3e4f78453d80,AhI,AhT,0x14bc4ad28dac073b8b118b90bccaaa0,Amf,0x110a227770819288b0c21975f64ba40,Ai0,0x1c7e6b0fa0171e1ea86d13b62316880,AhJ,AhK,AhL,Ajv,AhW]⟩,⟨[AfT,CG,B4,Ak,Ae,AA,Bn,Av,Ax,A5,A2,Pc,AfU,Nn,Az,Ee],[1,AhA,Ahq,AiY,AhM,Ag8,Ag9,Ako,AiW,Ahx,Ahp,Ag5,Ag6,Ag7,AlO,Ahz]⟩,⟨[AfT,Cw,B6,Ax,Az,AA,Bn,Ad,Ak,Ap,Av,Pc,AfU,Nn,BK,Ee],[5,Ame,Amf,Amg,0xb83816e92001d470646db32f3c2790,AhI,AhT,Aia,AiZ,AhU,Akp,AhJ,AhK,AhL,Ajv,AhW]⟩,⟨[AfT,Cw,B5,Av,AR,AA,Bn,Ak,Ax,A5,A2,Pc,AfU,Nn,Ag,Ee],[5,0x2b26baed8e78dee3a23516980a450,0x64afb42a4c6f5d687a7bdf62c2a10,0x4dbe1d3d7dd327cf968dffe40c46a0,0xaed752a29b0a1fa83bf76ac12c9050,AhI,AhT,0x15b452c74f09e5cb3938735bbefc6b0,0xf32fe03ab928cf94f76ae01fb6ec20,Ai0,Aia,AhJ,AhK,AhL,Ajv,AhW]⟩,⟨[AfT,Cd,Ak,Az,Ax,AA,Bn,Ad,Cw,Ap,Av,Pc,AfU,Nn,BK,Ee],[5,0x151cdcf3ebadac7a3e00efb979a80,0x16fdbc47f64b41d4d450d7e210d2cc0,0xad390e7f6a975ff0b977e0fea22010,Amg,AhI,AhT,Aia,0x1129416054d6316ea8ab57a1f2f60,AhU,0x19e0a9203b06e7c8157f2ad93470620,AhJ,AhK,AhL,Ajv,AhW]⟩,⟨[AfT,Cc,Ax,Av,AR,AA,Bn,Ak,CG,A5,A2,Pc,AfU,Nn,Ag,Ee],[3,Aim,AhO,Aju,Ama,Ahe,Ahi,Ai1,AiX,AhB,AhH,Ahb,Ahc,Ahd,Ah9,AhX]⟩,⟨[AfT,Cb,Ak,Az,Ax,AA,Bn,Ad,Cw,Ap,Av,Pc,AfU,Nn,BK,Ee],[25,0x32248cc34fbc79a25342395880ef0,0x7b33f3b717882087e5cc950ec7a39c0,0x3adfd0289abed038aee2ac27bb7d410,0x59d181570c661151ff241d2a9aff210,AlX,AlY,AlZ,0x7579924f89b379e0a85a1dbff54a0,0x7d97f100981521d3663a83f4df2510,0x91e1da3fb74235a7ebec9186ed3d2a0,Al0,Al1,Al2,0x27f4f400441c8654cb0afd185137940,Al3]⟩,⟨[AfT,Ca,Ax,Ag,AR,AA,Bn,Ak,CG,A5,A2,Pc,AfU,Nn,Av,Ee],[3,Aiv,AhO,Ah9,Akz,Ahe,Ahi,Ai1,AhA,AhB,AhH,Ahb,Ahc,Ahd,Aju,AhX]⟩,⟨[AfT,Av,Aa9,Ad,AA,Bn,Ak,D0,Adm,Bd,AR,Pc,AfU,Nn,Ax,Ee],[1,0x673f8f40d57ba927821e29f2459800,Amh,0x6b58c05ae65f48775fb6c403b4720,Ag8,Ag9,0x6e641e78023d0b95aaa0a32d3bc000,Ahk,0x3cbaee2cdcdf7c4951d3c8a5a31ec0,AhA,0xd894261accd633ced7605a4b938c80,Ag5,Ag6,Ag7,0x5f8050ce64e8c501aba8314361500,-0x39cafc0250211e47a84a536bf24492]⟩,⟨[AfT,BR,TI,Av,Ad,AA,Bn,Bd,D0,Ak,AR,Ay,Pc,AfU,Nn,Ee],[1,Ah4,AkA,0x709bb9aeb735e107f189ade7f4ff70,0x321e3aca1b9d60594e63ff2b2ef9e0,Ag8,Ag9,Aiw,Ah5,0x4c579a2176bfd7a441a39437f774b0,0x41c464772e35982fa7d1fb0c8f9cec,0x360ec908446314122ad8d7fa017b78,Ag5,Ag6,Ag7,-0x14f014f1a753e243f192fbd48f9d49]⟩,⟨[AfT,Ay,Az,Av,Ag,AA,Bn,At,Ee,Ak,BR,Pc,AfU,Nn,Ad,Y5],[1,0x41e073c2beb42f3cc0376266790040,Ami,0xe581cb1961fd480def306ddf79a440,0x32be74b8d32e18d811355c63221380,Ag8,Ag9,Ahk,-0xdd7c3d8b9edfff2e7b1fcdd2d4ee2,Ai2,Ahk,Ag5,Ag6,Ag7,0x46368a4f52aaff5c68fcb81f29b820,Ahw]⟩,⟨[AfT,BH,CG,Ae,Ax,Ag,AA,Bn,CL,A5,A2,Pc,AfW,NF,Av,Dh],[3,Ahk,Ajn,AkB,0x2608b337be1d8286b221cdfd541460,0x383e30aef2971b9e518601e4933d60,Ahe,Ahi,Ajn,Amj,Amk,Ahb,Ahc,Ahd,0xeafdef8612116bd760c5172fef000,AlL]⟩,⟨[AfT,Cx,Ak,Av,Ag,AA,Bn,AR,Ax,A5,A2,Pc,AfW,NF,CG,Dh],[1,Ahq,Amb,0x5cdc7b291ed3db926d8850fe03c9c0,AhM,Ag8,Ag9,Al9,AiW,Ahx,Ahp,Ag5,Ag6,Ag7,AhA,Ahz]⟩,⟨[AfT,Cy,Ad,Ae,Ak,AA,Bn,An,Ay,Ap,AQ,Pc,AfW,NF,CG,Dh],[1,Ahq,0x2e751b6853f0901100afec683838b0,Ajo,0xe8613fc331d5995fdf7865c459b40,Ag8,Ag9,0x255b48ec2fb358e359f70713483960,0x8516e3225b8812462516e7e98a240,Ahw,0x2623ad362e380eec9e5e7de99f9670,Ag5,Ag6,Ag7,AhN,Ahz]⟩]
theorem Ao1:WidePrice73.allOkay73 15 Ao0=true:=by decide +kernel
@[reducible] def Ao2:_L:=[⟨[AfT,Cv,A5,Ae,Ax,BZ,AA,Bn,Ak,Av,Az,A2,Pc,AfW,NF,Dh],[1,Ahq,Ahx,AhM,Akk,Ajo,Ag8,Ag9,Akl,Al5,Al6,Ahp,Ag5,Ag6,Ag7,Ahz]⟩,⟨[AfT,Cu,BH,Ae,Ad,AP,AA,Bn,CG,A5,A2,Pc,AfW,NF,An,Dh],[75,0x5bcd2d7a9178a51b4e9d2f224775d0,0x1cb291c7dd2b624808307a50906be0,0x15dc23231cbbeb6d34766c2963052dc0,0xae2e10e04ee4ea5498994cc6acb31a0,0x508f92fcbe26cf1cb91a0a5a7ea5630,0x184279a5138bc480b7113ec9d48c106,0x514fcbec0bc990db12d37e4f7d83b00,0x1cb01e364d75b39888911ebab654d100,0x365a5979d457ac3d406069024a0daa0,0x22dafbfe251a8f28d742aa475b42cd0,0x190c3f61cf952ee755a013d1bffb979,0xceb9bc682bf9c57a99b840f2ebfa80,0x8f2d6853145ac9074f2453f44c0040,0x5f5963b5034269c440a3d6c7e384580,-0x6a7cfb87d563b63edd99618dc348e96]⟩,⟨[AfT,Cw,BH,Ae,Ad,AP,AA,Bn,CG,Ap,A2,Pc,AfW,NF,An,Dh],[5,0x7a66e74e174b86cf137c3ed85f47c,0xe4a5a86826878fe062324c19e698,0x137dff5169a7aff9bf59e6bdeae9260,0xd864767e84a4ecb8abe8fb34ade650,0x6ce1c605d5989fcbdd5cac2918f444,AhI,AhT,0x2178233f5a5ea6dc9f53f92f2a0d9e8,0x3397a9c8f8c83263401f3ae02c880,0x75610031a7ce20a4083c60890710,AhJ,AhK,AhL,0x5872114bd2050f036fa36f5ba41898,-0x76b0009a8afc708baf5151136ddfb2]⟩,⟨[AfT,BR,AR,Ax,Ag,Ad,AA,Bn,Ak,D0,Av,Bd,Pc,AfW,NF,Dh],[1,Ah4,Aml,Amm,AkA,Amn,Ag8,Ag9,Amo,Ah5,Amp,Aiw,Ag5,Ag6,Ag7,-0x17e3eb9b5574cf7474fe59572aae02]⟩,⟨[AfT,BR,AR,Ax,Ag,Ad,AA,Bn,Ak,D0,Av,Bd,Pc,AfY,NF,EZ],[1,Ah4,Aml,Amm,AkA,Amn,Ag8,Ag9,Amo,Ah5,Amp,Aiw,Ag5,Ag6,Ag7,0x17e3eb9b5574cf7474fe59572aae02]⟩,⟨[AfT,Cm,Ax,Ae,Cn,AR,AA,Bn,Ak,Av,A2,Pc,AfY,NF,Ad,EZ],[3,Ahk,Ajp,0xee88d405967c084f780a42597ac480,AhN,0xde6d0ca8c98017534e9cef632e4860,Ahe,Ahi,0x24e6d5ef98344fe0d65314a9d5e260,0x5930a79fe553fab091e65a3cafa040,Ahr,Ahb,Ahc,Ahd,AhB,0x37e989d95d479f79ed27a8ca3603a6]⟩,⟨[AfZ,EB,AA,Ag,A3,PU,Bm,Bn,Av,D2,A5,AM,DX,Af0,H2,Zo],[3,Ahk,0x1ccbefdf42c7e702d676a9f76c3f2,0x21d129ebf462ab9f9cbb80ad9ed8ac0,0x4643a12130efd890bb1466fb8c24e0,Ain,0x4f9704ee4f9387678d9b7e6ee861c0,Ahi,0x5e46e3e6b0b49e2503a7cfe1e751c0,0xdb9f542bc2cf515667aa914e84e04,0x473b3a3733a78684f077a279187b50,0x128f114c914f2bbdc7f60558d91b260,Ahb,Ahc,Ahd,AkG]⟩,⟨[AfZ,Av,Bm,Ah,EB,A2,Ag,AA,Bn,Z5,DM,Aev,A5,DX,Af0,H2],[3,0x34b892301f3e9944282e1f70530460,AkB,Ain,Ahk,Amk,0x1c9f5fb52233eb03814c4a9f6c4f000,Ahe,Ahi,0x567248788c54bf3702c457c82c6966,Ams,Ajn,Amj,Ahb,Ahc,Ahd]⟩,⟨[AfZ,A3,Bm,AP,Z5,PU,AA,Bn,Ag,DM,A5,A2,DX,Af0,H2,TY],[1,AhD,0xfcd03cb7f27fb9c936b8f2e5af76c0,0x9a5d58dc952fc3d5f92ca318a63880,0x4354da052130b3712946d21bf8572,Amt,Ag8,Ag9,Aix,0x1bffdcf101be372464236ae7a769254,Ahx,Ahp,Ag5,Ag6,Ag7,Ahk]⟩,⟨[AfZ,Af,Ee,An,AA,Bn,Ah,Bm,AB,Ai,A2,DX,IJ,DP,Az,DM],[3,AhD,0x549e9cdae5e23ed9c9676a1f9a03a,Ajw,Ahe,Aiq,Ai7,AiC,Ahn,Ah3,Ahr,Ahb,Ahc,Ahd,Ajx,Ajy]⟩,⟨[AfZ,AB,Af,Ah,Ey,BJ,Bn,Az,An,Ai,A2,Ar,Af1,DP,AA,EW],[3,Ahn,AhD,Ai7,0x835e0a7e54fd41bd609d5cddc7309c,0xace7ff1f5b5403e481b1a5f2b91184,Aiq,0x97b542f8ac403be1bddc0b4ac7e7fc,0x17f57c44da61384ec5f796398949600,Ah3,Ahr,Ahb,Ahc,Ahd,Ahe,0x1384b1ece644f3c4f0bd1647f9bb46]⟩,⟨[AfZ,A1,AQ,Ac,Ah,Do,Bn,Af,An,AB,Al,A2,D2,OX,ON,Af3],[3,0x64f75f8453aed1520a4787b5f1a980,0xb597868e501aa87fb75060fee29ba0,Ai8,0xf4dcfbcfee187930b3812b8c22e600,AmD,Aiq,AhD,0x1e44f23d1f9c2563e69c0eb4e863f80,Ahn,0x15b7238b0c87cbd020b71a1babfd00,Ahr,Ahe,Ahd,Ahb,Ahc]⟩,⟨[AfZ,AB,Av,Af,AN,KA,H0,Do,Ao,Ah,D2,A2,DX,NF,Gh,Di],[3,Ahn,0x151033769535daa4ab8c13d98b3f6e0,Aip,Ah3,AkB,0x1b75a81fe5c514d48868130fd50e600,AmD,AkS,Ain,Ahe,Ahr,Ahb,Ahc,Ahd,-0x1c7b344a7ca1ddfc0c7614e93a88be]⟩,⟨[AfZ,D2,H0,An,AN,AB,Do,Bn,HY,AK,Di,A2,DX,NF,Gh,Ah],[1,Ag8,Ai3,Amt,Ai9,Ahk,Ai4,Ag9,AhD,0x87147860ac0007a6a4322e2cd0a3e0,0x5f8473f6846aa07f49fcd32e7f1ce,Ahw,Ag5,Ag6,Ag7,AmF]⟩,⟨[AfV,Ad,Ax,Az,Cn,FG,AA,AR,D0,Ak,Jx,Ng,WY,AB,Hd],[43,0x5ab77b6c1e494c78e0a2b5a0,0x506815d48a5c8afdaffc2d20,Alb,Alb,Am6,AiG,0x7ca533a1c13156f89fd8c7e0,Am7,0x13f0a55cd1436c3de5fd620a0,AiH,AiI,AiJ,0x70626e74fe164e5917f8920,Am8]⟩,⟨[AfV,Av,Af,CG,Ag,AA,Ao,CL,AB,A5,A2,Jx,Ng,WY,FG,Hd],[1,0x1ae6b1172dd96c77c5ae22840,AhC,0x4384da62b0836b354c2f9080,0x189ee0f61ca38617afbfcd7c0,Ag1,AhC,0x4d0c565228c1ee90a108b340,Ahf,Ahl,Ahg,Ag2,Ag3,Ag4,AhQ,-0x1fdc684ab67ace28f2d84a54]⟩,⟨[AfV,CG,Ag,Av,AA,Ad,Ak,B3,Ax,A2,Jx,Ng,WY,Az,Hd],[1,Aho,Ahj,Ale,Ag1,Ahl,AhE,Ahm,Aha,Aha,Ag2,Ag3,Ag4,Alf,Ahh]⟩,⟨[AfV,Cc,Ak,Ad,CG,AA,Az,Ap,Ag,Jx,Ng,WY,Av,Hd],[1,AiL,AhE,Ahg,AiM,Ag1,Ana,Aha,Ahj,Ag2,Ag3,Ag4,Ahj,Ahh]⟩,⟨[AfV,Ca,Ak,Ad,CG,AA,Az,Av,Ap,Jx,Ng,WY,Ag,Hd],[1,AiN,AiO,Ahg,AiP,Ag1,AhV,Alg,Aha,Ag2,Ag3,Ag4,Ahj,Ahh]⟩,⟨[AfV,Cy,Ax,Ap,AA,Ad,Ak,Ay,FG,Az,Jx,Ng,WY,BK,Hd],[43,AjO,0xfa03965d9deab93bf3a7be00,AjP,AiG,0x12423494e45bbda028040c300,0x759e87eaecc43654c0381340,0x169e3aefe4fee6410dbed6600,Alh,0x1f4072cbb3bd57277e74f7c0,AiH,AiI,AiJ,0xa356145ec05acece218ca440,-0x534e872887b1d24bb15dfe6c]⟩,⟨[AfV,B4,AR,CG,A2,AA,Ag,A5,Ak,Jx,Ng,WY,Az,Hd],[1,Ahm,Ald,Aho,Ahg,Ag1,Ahj,Ahl,Alc,Ag2,Ag3,Ag4,Am9,Ahh]⟩,⟨[AfV,CG,B3,Ag,Az,AA,Ad,Ak,A5,A2,Jx,Ng,WY,Ax,Hd],[1,Aho,Ahm,Ahj,Anb,Ag1,AiQ,AhE,AiR,AhR,Ag2,Ag3,Ag4,AhR,Ahh]⟩,⟨[AfV,B2,Az,Cy,Ax,AA,AK,Ak,A5,A2,Jx,Ng,WY,Ag,Hd],[1,AjQ,0xf83ec28ce928299f6a5200,AjQ,Aii,Ag1,Alh,AhE,Ahl,Ahg,Ag2,Ag3,Ag4,AjN,Ahh]⟩,⟨[AfV,Cc,Az,Ak,Ax,AA,Ad,CG,A5,A2,Jx,Ng,WY,Ag,Hd],[1,AiL,Aij,AhE,AhR,Ag1,AiQ,AiM,AiR,AhR,Ag2,Ag3,Ag4,Ahj,Ahh]⟩,⟨[AfV,Ca,Az,CG,Ax,AA,Ad,Ak,A5,A2,Jx,Ng,WY,Ag,Hd],[1,AiN,Aij,AiP,Aik,Ag1,AjR,AiO,AjS,Aik,Ag2,Ag3,Ag4,Ahj,Ahh]⟩,⟨[AfV,Cy,GX,Ae,FG,AA,Ag,BZ,AK,A5,A2,Jx,Ng,WY,Hd],[1,Ahm,0xb8b2bc6b249c126e00459dc,0x858d5f46d6c4c9a108e73ec,0x8926ceace171502f5922d4,Ag1,0x30940df849efce457d3bd40,0x419abc595c348e848da1a58,0x7ace10afe71bd3841501454,Ahl,Ahg,Ag2,Ag3,Ag4,-0x2d9260b51ed26e7aa8c286c]⟩,⟨[AfV,Cu,B7,AQ,BK,AA,Ad,AK,FG,A2,Jx,Ng,WY,Ax,Hd],[35,0x42b5f3008e12c5d8285f718,0x5b1b0688b439ba1014dce8,0xd359de80a605ad56acc67eb8,0x14ac10a8e80a10c1d52983850,Anf,0x4d2c2d504e26119b2422a880,0x207d1a55cf2e04a4c2cbb71a0,0x65bc2b59cc712601815a040,Ang,Anh,Ani,Anj,0x1bba7f3a1851fabd6d69356c8,-0x4ae71c7427557a7f8ef5414c]⟩,⟨[AfV,B4,Az,Av,CG,AA,A5,Ak,A2,Jx,Ng,WY,Ag,Hd],[1,Ahm,Ali,AjT,Aho,Ag1,Ahl,AjU,Ahg,Ag2,Ag3,Ag4,Ahj,Ahh]⟩,⟨[AfV,Cu,BK,FG,DA,Az,AA,Ad,Ap,Ay,Jx,Ng,WY,Ax,Hd],[31,0x2f0c365df84e7c21e67cd48,0x1060af3eeeba348dbd45cc990,0x5399c32fd416f3753690680,0x11151139a1cad2e303e96b8,0x33f4ed7c6a36416b92c5b278,Ank,0x1276801ff8f91e80f464b3540,0xbcf45783417848d30e11d80,0x1ae7cd1041de48a924296ca80,Anl,Anm,Ann,0x13fbe9c7dd80ef59ba57fe740,-0x41876db707a12310d63482bc]⟩,⟨[AfV,Ak,Ag,CG,Az,AA,Ad,B3,Ax,Av,Jx,Ng,WY,A2,Hd],[1,AhE,Ahj,Aho,Alf,Ag1,Ahl,Ahm,Aha,Ale,Ag2,Ag3,Ag4,Aha,Ahh]⟩,⟨[AfV,Cu,Cd,Az,Ax,AA,Ad,FG,Ap,Ay,Jx,Ng,WY,BK,Hd],[61,0x6d1be70132988689c111548,0x2d8d83445a1cdd080a6e74,0x4fd9f58318d7ac5dca229b98,0x2811d3235ee2f52e6f5d05f40,0x41ae08565894c1ceeaaea190,0x24548880fa6e54cc337bd47c0,0xa2aaec552a175a475a6e690,0x173d0491b0d3702e99fd0880,0x34f16a38c3ad239f68307af80,0x10fd0c172438a88bb350eec8,0x9354e19caa7e9c8a3f4a7b,0x10714676b92c589328be5f17,0x21e7ef0c3586dad9591510210,-0x80b6efbec7553045fe38d5d4]⟩,⟨[AfV,Cu,Cb,Ap,Ay,AA,Az,FG,Ad,Ax,Jx,Ng,WY,BK,Hd],[403,0x2db323b59088811edcfb8bb0,0x88a889cd0e5697181f4b5c,0x9986871aa531bb2b7b6e7f80,0x15dc569d35849b096d61a84880,0x1b1eadef31b0d545701d9d770,0x1fdf3f8731564777f3e24ceb0,0x43ecee96dc52a5cf3c555480,0xf004819fa4a68c8c691d1b440,0x10bccbf3943633a68e04d56480,0x703c3ae46d332b57caa12db8,0x3cd5abd88ecad6252632f35,0x6ca0d185dc5755c3d26bcc59,0xe19688fae58933b71972a18e0,-0x353e0924b632ec7dae0aaa38c]⟩]
theorem Ao3:WidePrice73.allOkay73 15 Ao2=true:=by decide +kernel
@[reducible] def Ao4:_L:=[⟨[AfV,Cw,Ak,BK,AK,AA,A2,AQ,FG,Ad,Jx,Ng,WY,Ax,Hd],[43,AjO,Alj,Alk,0x22afa05cae9f308d2422bfd00,AiG,AjP,0xf3a693684979177d4edad6c0,All,0x5ecfdfe65161f85f842a9480,AiH,AiI,AiJ,0x20eeccf04c30d243e88a885c0,Alm]⟩,⟨[AfV,B4,A2,CG,AA,A5,Ak,Av,Az,Jx,Ng,WY,Ag,Hd],[1,Ahm,Ahg,Aho,Ag1,Ahl,AjU,AjT,Ali,Ag2,Ag3,Ag4,Ahj,Ahh]⟩,⟨[AfV,Cw,Ak,Ax,Az,AA,Ad,FG,Ap,Ay,Jx,Ng,WY,BK,Hd],[43,AjO,Alj,Anq,Anr,AiG,Ans,All,AjP,Ant,AiH,AiI,AiJ,Alk,Alm]⟩,⟨[AfV,B3,A2,CG,Az,AA,Ad,Ag,Ax,Av,Jx,Ng,WY,Ak,Hd],[1,Ahm,Aha,Aho,Alf,Ag1,Ahl,Ahj,Aha,Ale,Ag2,Ag3,Ag4,AhE,Ahh]⟩,⟨[AfV,Cw,Ae,BZ,FG,AA,AK,GX,Ak,A5,A2,Jx,Ng,WY,Hd],[1,Ahm,0x7f0fcbc9c831592b09dcbb1,0x1c558e631a15c675d0eeb42,0x6851e5a310dcae7b5ba25f,Ag1,0xa0c9ee09e8659d1d138286f,0xc2f5453e35ca84f63f7dc25,0x88ae20dab9cba913ee28b0,Ahl,Ahg,Ag2,Ag3,Ag4,-0x2977c393e4bfda442912782]⟩,⟨[AfV,BR,Ax,Az,Ad,AA,AR,D0,Ak,AB,Jx,Ng,WY,Bd,Hd],[43,Am6,0x4397413d25a3acde4afeddd0,0xcd0d49764b8de1f64fd4f50,0x3444fda5f01eb21ab1aac7b0,AiG,0x9646dcd08aa3133769d36680,Am7,0x158abfefbdda8801d29d0bf40,Alo,AiH,AiI,AiJ,Alb,Am8]⟩,⟨[AfV,Cm,Ad,Av,Cn,AA,AR,D0,Ak,Ag,Jx,Ng,WY,Bd,Hd],[1,0xdf06cf4b6561d9002f920,0xae5cd7e2f919296cec3380,0x2a19a10e7e3b9c5d955e4a0,0x572e6bf17c8c94b67619c0,Ag1,0x48ed9ca565626f0577955c0,Ail,0x819850068833c775e279280,0x32cfe52770316ed79739fe0,Ag2,Ag3,Ag4,0xf3cfecca64fe4d736cfe40,-0x1fb0e4395cd14da35818444]⟩,⟨[AfV,Cm,CG,Ae,Ad,Ag,AA,CL,Ap,Jx,Ng,WY,An,Hd],[1,Alp,Aje,Anu,Ahg,Anv,Ag1,AhQ,Aha,Ag2,Ag3,Ag4,Anw,Anx]⟩,⟨[AfV,CY,Ak,Ag,AA,Ap,CG,B3,Ad,Ay,Jx,Ng,WY,Az,Hd],[5,0x403d72fa97a0c57ca115b0,0x18ade23edab805178c335a40,Any,Ahs,AhF,0xb7bc4b73f4045d88e0529c0,0x6541b9635924ab98507650,0x11f2bc72eaa7fc435f74a1c0,Any,Ahy,Ahu,Ahv,0xe601a376e5e93d2b7b8b640,Ah7]⟩,⟨[AfV,Cc,Ag,Ap,AA,Az,Av,Ak,Ad,Jx,Ng,WY,CG,Hd],[1,AiL,Ahj,Aha,Ag1,Ana,Ahj,AhE,Ahg,Ag2,Ag3,Ag4,AiM,Ahh]⟩,⟨[AfV,Ca,Ag,CG,Ak,Av,AA,Az,Ap,Jx,Ng,WY,Ad,Hd],[1,AiN,Ahj,AiP,AiO,Alg,Ag1,AhV,Aha,Ag2,Ag3,Ag4,Ahg,Ahh]⟩,⟨[AfV,Cy,Ax,Az,Ak,AA,Ad,B7,Ap,Av,Jx,Ng,WY,BK,Hd],[5,Alq,Ajg,0x1f557a0cf43b432a636c2c98,0x2b647cb68fc40de182796340,Ahs,Ajf,Alr,AhF,0x8b7c9254bf762f6897f29a0,Ahy,Ahu,Ahv,Als,Ah7]⟩,⟨[AfV,Cy,B6,Az,Ax,AA,Ad,Ak,Ap,Ay,Jx,Ng,WY,BK,Hd],[5,Alq,Alr,0xe0641b09821e855759b65b8,Anz,Ahs,Ajh,AjV,AhF,Ajg,Ahy,Ahu,Ahv,Als,Ah7]⟩,⟨[AfV,Cy,B5,Az,Ax,AA,Ad,Ak,Ap,Ay,Jx,Ng,WY,BK,Hd],[5,0x6e3dc6df2c029e855364c4,AnA,0xcf1fab51e4a1a38a784a18c,0xce88b24f78130519cacadf0,Ahs,Ajh,AjV,AhF,Ajg,Ahy,Ahu,Ahv,0x67193694c1979e6cb3d35f0,Ah7]⟩,⟨[AfV,Cd,Ax,Az,Ak,AA,Ad,Cy,Ap,Ay,Jx,Ng,WY,BK,Hd],[65,0xdd0595fb130b4a3e789cf0,0xc606d461e529ff4b7f424a00,0xbccaffdc94c7a103cd6cc360,0x1425c393ab0205b3f4c3e63c0,AnB,0x1290a3e92d7befef13ee36f00,Alt,AnC,0x101ea2b06de6cf02ff3227e00,AnD,AnE,AnF,0x8340af91ce629dabbe0574c0,AnG]⟩,⟨[AfV,Cb,Az,Cy,Ax,AA,Ad,Ak,Ap,Ay,Jx,Ng,WY,BK,Hd],[35,AnA,0x60033ddd353dbe1c9b123fb0,AnH,0x6ff159a849646c7b62801500,Anf,0x96a596c4d099c0ec3253dcc0,0xb6e05af89ff23490675be380,Ang,0x78481502e1db8e297c769980,Anh,Ani,Anj,0x42b09386998e6f8fa873cd00,-0x3e2f9708edc755bf5eca00cc]⟩,⟨[AfV,B4,Av,Az,AA,Ak,CG,A5,A2,Jx,Ng,WY,Ag,Hd],[1,Ahm,AjT,Ali,Ag1,AjU,Aho,Ahl,Ahg,Ag2,Ag3,Ag4,Ahj,Ahh]⟩,⟨[AfV,CG,B3,Ak,Az,AA,Ad,Ag,A5,A2,Jx,Ng,WY,Ax,Hd],[1,Aho,Ahm,AhE,Anb,Ag1,AiQ,Ahj,AiR,AhR,Ag2,Ag3,Ag4,AhR,Ahh]⟩,⟨[AfV,B2,Ak,Az,Cy,AA,Ad,Ag,Av,A2,Jx,Ng,WY,Ax,Hd],[1,AjQ,AhE,0x32cb5154d50a5022b6b4f80,AjQ,Ag1,Ahl,AjN,0xf4d64d9482cc881e1f8740,Aha,Ag2,Ag3,Ag4,0x1ac84b7733d23cdf1a84a80,Ahh]⟩,⟨[AfV,Cc,Ak,Az,Ag,AA,Ad,CG,A5,A2,Jx,Ng,WY,Ax,Hd],[1,AiL,AhE,Aij,Ahj,Ag1,AiQ,AiM,AiR,AhR,Ag2,Ag3,Ag4,AhR,Ahh]⟩,⟨[AfV,Ca,Az,CG,Ak,AA,Ad,Ag,A5,A2,Jx,Ng,WY,Ax,Hd],[1,AiN,Aij,AiP,AiO,Ag1,AjR,Ahj,AjS,Aik,Ag2,Ag3,Ag4,Aik,Ahh]⟩,⟨[AfV,Cy,GX,AP,Ak,AA,AK,An,A5,A2,Jx,Ng,WY,AQ,Hd],[1,Ahm,Aii,Air,Alu,Ag1,0xf83ec28ce928299f6a52000,Alh,Ahl,Ahg,Ag2,Ag3,Ag4,AhV,Ahh]⟩,⟨[AfV,Cy,AE,Ae,Ak,AA,An,Ag,Ai,A2,Jx,Ng,WY,Bq,Hd],[1,Ahm,Ajf,0x71c76e809587bdbe6610400,Alu,Ag1,0xe8f15db3a0fb611d88598c0,0x3fe889b446b0d0cf8422100,AhG,Aha,Ag2,Ag3,Ag4,Aii,Ahh]⟩,⟨[AfV,Cu,Ad,A2,Az,AA,B7,Ax,A5,Ak,Jx,Ng,WY,BK,Hd],[5,0x1b7e30b0339fe5fada9ec4,0x55941300ac6fe66f880c038,0x794ae474c086e6eaa5e2fc8,0x20e1b1f02956ec1803a4b3e4,Ahs,AnI,0x18c38cb56c4c5e2b73016a48,0x5ad0e6db73e71d3c3843348,0x2fb0345217d509d0b4a231e0,Ahy,Ahu,Ahv,0xdfb790bd9856f4d6936e198,Ah7]⟩,⟨[AfV,BK,B6,Ax,DA,Ak,AA,Ad,Ap,Ay,Jx,Ng,WY,Az,Hd],[5,Als,Alr,Anz,Alq,AjV,Ahs,Ajh,AhF,Ajg,Ahy,Ahu,Ahv,0x1364e73302372340744e6800,Ah7]⟩,⟨[AfV,Ag,B3,CG,Ak,AA,Ad,Ap,Av,Jx,Ng,WY,Az,Hd],[1,Ahj,Ahm,Aho,AhE,Ag1,Ahg,Aha,Ahj,Ag2,Ag3,Ag4,Aii,Ahh]⟩,⟨[AfV,Cu,Cd,Az,Ax,AA,Ad,Ak,Ap,Ay,Jx,Ng,WY,BK,Hd],[125,Alt,0x22803eeb6f4962c685bb4f0,0x1bf61b52f5cfc21b486d78360,0x1ae6b65a00adbde108fcb0900,0x8696fc19db4a02a8027ad590,0x245268dae58ae910cdae7ee00,0x26200f63f5dd7928b931e09c0,0x2f9e9c3f87b9ab208b49a880,0x203d4560dbcd9e05fe644fc00,0x22cffb65fa7c7f26aa3488c8,0x12de8b0f14c9655c329903b,0x21b1906498d493ee9ad5d7d7,0x1582ac85374a467204176c380,-0xde17adb22ca356d00963b9b4]⟩,⟨[AfV,Cu,Cb,Ap,Ay,AA,Az,Ak,Ad,Ax,Jx,Ng,WY,BK,Hd],[65,AnH,AnI,AnC,0xdf614b97a3732c963049f880,AnB,0xe14e98869957fe74f7c79fb0,0x153a0a8f24d9d3d0c2daaa680,0x117c5cedb3a421d245d772c40,0xf11191beb30cc8b38da36480,AnD,AnE,AnF,0xb0611bc542632f7f52e43060,AnG]⟩,⟨[AfV,Cu,Cm,Ae,Ag,AA,An,AE,Ai,A2,Jx,Ng,WY,Bq,Hd],[25,0x261defbde0fa0d6d53648b0,0x9113414fc2d19462564ce0,0xdf7c5f30d8fe97d3337578f0,0x8ebab96b0f00adb806c1cd90,AnJ,0x1dfd717ef4a8e928ed95be6c0,0x1acd0c91822fd170dea2b1bc0,0x6e3f1c299436624b58318300,AnK,AnL,AnM,AnN,0xb6158de1b877fb70dde835e0,-0x2995c276ad5293107c97a4c4]⟩,⟨[AfV,Cw,Ad,A2,Az,AA,B7,Ax,A5,Ak,Jx,Ng,WY,BK,Hd],[5,AnO,0x66c2f16eccb3d62c50af3e0,0x681c0606a042f72ddd3fc20,0x1ee9a8738af9cdf50ca75530,Ahs,AnP,0x1a8dc3e0e4fe1c79c7e7c060,0x49a2086d53a32d7f6f9ffa0,0x2e41a1c8ea7a0b2ba3e9ed00,Ahy,Ahu,Ahv,Aln,Ah7]⟩,⟨[AfV,Cw,B6,Ax,Az,AA,Ad,Ak,Ap,Ay,Jx,Ng,WY,BK,Hd],[5,AnO,AnP,Ajh,0xfd078dc10d3a6a3ca81bbd0,Ahs,Ajh,AjV,AhF,Ajg,Ahy,Ahu,Ahv,Aln,Ah7]⟩,⟨[AfV,B3,CG,Az,AA,Ad,Ak,Ap,Av,Jx,Ng,WY,Ag,Hd],[1,Ahm,Aho,Aii,Ag1,Ahg,AhE,Aha,Ahj,Ag2,Ag3,Ag4,Ahj,Ahh]⟩]
theorem Ao5:WidePrice73.allOkay73 15 Ao4=true:=by decide +kernel
@[reducible] def Ao6:_L:=[⟨[AfV,Cw,Cd,Az,Ax,AA,Ad,Ak,Ap,Ay,Jx,Ng,WY,BK,Hd],[95,Alt,0x18284c25903d0bb536a28f0,0x13e165a85f8e1e15c2a222360,0x17ab3a7c2af9e2aba044f4900,0x6649c9d636050c423f531d30,0x1b71866209836c7ff0ce5ae80,0x1d22e97bd06fbf6e56fae36c0,0x2430dd260afdbf7f222dbd80,0x182df408a4da36847ecb3bd00,0x1a751b39060cb28e0679d898,0xe57367c1a09b36f07bbf89,0x199b6dbd17fdb81bbd5ad73d,0x11e11a403eb37ef6efd5493c0,-0xa8ca50cf17af567525db26bc]⟩,⟨[AfV,Cw,Cb,Az,Ax,AA,Ad,Ak,Ap,Ay,Jx,Ng,WY,BK,Hd],[25,0xf7b4ba502e221c6b987e98,0x3050984b207a176a6d451e,0x50547598f3a56f2464b677d8,AnQ,AnJ,AnQ,0x82a040fabb63dc672541a280,AnK,0x55ea5826a153aeafeb302480,AnL,AnM,AnN,0x4b4802bda9b0676e0cc56a40,-0x2c6b22bd3c20aaf668472524]⟩,⟨[AfV,Cw,Cm,Ae,Ag,AA,An,AE,Ai,A2,Jx,Ng,WY,Bq,Hd],[5,AnR,AnS,0x2c7fa6db2e3a264b89973ccc,0x1cbe9144002c1ad04eda37b4,Ahs,0x6259b092202c248d00af1070,AnT,0x160c9f3b840ae0757809e700,AhF,Ahy,Ahu,Ahv,AnU,AnV]⟩,⟨[AfV,Av,Ae,Cn,AR,AA,FG,Ag,AB,A5,A2,Jx,Ng,Xh,He],[1,0x55d634083d3e75c278f4eec0,AhE,Ahg,0x1e37617b3657317df30aa2c0,Ag1,Ahg,0x61f3aca92d400ee221944180,Ahf,Ahl,Ahg,Ag2,Ag3,Ag4,-0x5a7d3782bcee4edc9832ac4]⟩,⟨[AfV,Cm,CG,Ae,Ad,Ag,AA,CL,Ap,Jx,Ng,Xh,An,He],[1,Alp,Aje,Anu,Ahg,Anv,Ag1,AhQ,Aha,Ag2,Ag3,Ag4,Anw,Anx]⟩,⟨[AfV,Cx,Ak,Az,Ag,AA,AR,CG,A5,A2,Jx,Ng,Xh,He],[1,Ahm,Alc,0x6f0cd33a448bb2530e21e0,Ahj,Ag1,Ald,Aho,Ahl,Ahg,Ag2,Ag3,Ag4,Ahh]⟩,⟨[AfV,Cy,Ad,Ae,Ak,AA,An,Ag,Ap,Ay,Jx,Ng,Xh,CG,He],[1,Ahm,AhV,Air,Alu,Ag1,0x4bf14b0a82db80b23c58bc0,0x33b7bddd5b3db3568b7bc00,Aha,AhV,Ag2,Ag3,Ag4,Aii,Ahh]⟩,⟨[AfV,Cv,Ag,Ae,Ak,AA,BZ,A5,Av,A2,Jx,Ng,Xh,Ax,He],[1,Ahm,Anc,AiK,Aje,Ag1,Air,Ahl,Ane,Ahg,Ag2,Ag3,Ag4,AiK,Ahh]⟩,⟨[AfV,Cu,Cm,Ae,Ak,AA,Ad,Ag,Ap,Jx,Ng,Xh,CG,He],[115,0x5626bbc13326547696fca20,0x652ab803e4a3a96502d3140,0xb6881d911b9da95eed927ba0,0x22d6a971b84657221eddfa7c0,0x7bd296034eddb08616c2ed70,0x1296083b8cca2c731a2079000,0x12b9b05ec4a7be8082db44d60,0x2bcf5c8c5e25b1eabd95af80,0x20070601a901e59e73a0f8b8,0x115c1988c1342a0d244f555,0x1eff84d76de24aa851022cf9,0x14fe99e425966378240494740,-0xacb5dfe54389871781fee7cc]⟩,⟨[AfV,Cw,Cm,Ae,An,AA,Ad,Ag,Ap,Jx,Ng,Xh,CG,He],[5,AnR,AnS,0x1f91b763d76ab975e6b84ccc,0x355bfced48c750f95c2ce1b0,Ahs,Ajf,0x25dd41082d678e7024052eb4,AhF,Ahy,Ahu,Ahv,AnU,AnV]⟩,⟨[AfV,BR,Av,Ag,Ad,AA,Ak,D0,Bd,AR,Jx,Ng,Xh,Ax,He],[1,Ais,AnW,Alo,AnX,Ag1,AnY,Ail,AnZ,An0,Ag2,Ag3,Ag4,An1,-0x1c34c8fc2f3bc63f5759fc4]⟩,⟨[AfV,Cm,Ax,Av,Cn,Ae,AA,Ak,Ag,A5,A2,Jx,Ng,Wx,Jd],[1,Alp,Ahg,AjN,Aho,0x227a7e9392292239b252800,Ag1,AhE,Alg,Ahl,Ahg,Ag2,Ag3,Ag4,0x15883a5b989c0a69338dac4]⟩,⟨[AfV,BR,AR,Ax,Ad,Ag,AA,Ak,D0,Av,Bd,Jx,Ng,Wx,Jd],[1,Ais,An0,An1,AnX,Alo,Ag1,AnY,Ail,AnW,AnZ,Ag2,Ag3,Ag4,AjW]⟩,⟨[AgN,Af,Hd,An,AA,Ao,Ah,Bm,AB,Ai,A2,Jy,As,Na,Az,IC],[1,Aht,AiS,Aji,Ag1,Aht,AiT,AiU,Ahf,AhG,Aha,Ag2,Ag3,Ag4,AiV,Ajj]⟩,⟨[AgN,Af,Hd,An,BJ,Ah,Ao,J7,AB,Ai,A2,Jy,IM,Na,Az,I5],[1,Aht,AiS,0xf22f865fec16e1844eccd40,AiU,AiT,Aht,Ag1,Ahf,AhG,Aha,Ag2,Ag3,Ag4,AiV,0x421fb18bcfef44860e0a530]⟩,⟨[AgN,AB,Af,Bm,Ah,An,AA,Ao,IC,Ai,A2,Ar,IM,AgR,Az,I4],[1,Ahf,Aht,AiU,AiT,Aji,Ag1,Aht,Ajj,AhG,Aha,Ag2,Ag3,Ag4,AiV,0x90f274f6a5e2dfa3c3194d]⟩,⟨[AgN,A1,AQ,AH,Ah,Hs,Ao,Af,An,AB,Ac,A2,Oq,J7,Jl,AgT],[9,0x13d828e8c3a3639cec08e980,0x2712ed2c5229c34a6d9a8fc0,0xb3360af013685e92322f00,0x7cd648978c5c6180693cc880,0x166c784160e9f8ba83efd990,An9,An9,0xa1ac94d6390b856be9ed98c0,AlC,0x8ba644eba17fcb749180cf0,0x36db9547238604a05eec680,0x15bcc927e6cb560c00f1cf,0x9b0c2477e617d1e8758b750,0x281a9a716218a2dcab801a8,0x26d0a657373a858dc0b4cfb]⟩,⟨[AgN,IV,Hs,Af,An,J7,Ao,Hf,AB,Az,A2,Jy,IM,ND,AN,Ah],[1,AiU,Ah8,Aht,0x138be50b7f9067c95ceec840,Ag1,Aht,AiS,Ahf,0x2e7ac5db07ae5371e332c80,Aha,Ag2,Ag3,Ag4,AhG,Aj6]⟩,⟨[AgN,An,T3,Az,AW,J7,Ai,Hs,Ao,Hf,Af,AB,AZ,Jy,IM,ND],[1,AjM,AiU,AhQ,0x813a5c0a00110bfc5bf8c80,Ag1,Aj6,Ah8,Aht,AiS,Aht,Ahf,Aha,Ag2,Ag3,Ag4]⟩,⟨[AgN,Az,TX,An,Af,AN,Hs,Ao,AK,J7,AB,A2,Ar,Jz,Nl,Hg],[1,AhQ,AiU,AjM,Aht,AhG,Ah8,Aht,Aj6,Ag1,Ahf,Aha,Ag2,Ag3,Ag4,AiS]⟩,⟨[AgN,An,AB,Af,J7,Hs,Ao,AK,Kf,HT,AN,A2,Jy,As,NM,Hh],[1,AjM,Ahf,Aht,Ag1,Ah8,Aht,Aj6,AhQ,0x10274b814002217f8b7f1900,AhG,Aha,Ag2,Ag3,Ag4,AiS]⟩,⟨[AgN,J7,AN,AB,Ah,Hs,Af,IU,Ao,Ky,A2,Jy,As,NM,Av,Hh],[1,Ag1,AhG,Ahf,0x1b611435d807c7ffc9101360,Ah8,AlD,0x11d998465fc944a47436f0a0,AlD,0x21ad5a1dc810f380b8b2ef20,Aha,Ag2,Ag3,Ag4,0x3b0897e4a89725b852081060,-0x290612af62b69b769ce3e3c]⟩,⟨[AgN,J7,IU,AB,An,Hs,AK,Az,AN,A2,Jy,As,NM,HS,Hh],[1,Ag1,AhV,Ahf,Alv,Ah8,AhS,Aog,AhG,Aha,Ag2,Ag3,Ag4,Am5,0x9b068de5e55c8f895c65ec]⟩]
theorem Ao7:WidePrice73.allOkay73 15 Ao6=true:=by decide +kernel
@[reducible] def Ao8:_L:=[⟨[AfZ,A3,Bm,AP,Bb,PU,AA,Bn,Be,Ag,Z5,A5,A2,DX,Af0,H2,DM],[1,Ai2,0x5e978f50e819dddbe3f64ab83479c0,0x6ee5a30ee681fa18ef740912dccc0,Ahk,0x18610501956ede7f7af992990ac1a0,Ag8,Ag9,Ahk,0x91560409bb47f6b3f52ba71b568d40,Amr,0x1fe179104181cbe1949a6418ebef60,0x24e78cf18f4533a25b409255ea9ef0,Ag5,Ag6,Ag7,0x838c74420717ba6b9cb15e1f809854]⟩,⟨[AfZ,Be,D2,A5,AP,Ah,Bm,Bn,Bb,An,EB,A3,A2,DX,Af0,H2,I0],[2,AkG,Amu,0x54e28ed098f919e0b7dcdc4909d43d,0xc8df781760646905cba934c4f5afe6,0x124824239092ad75439874ff5e91996,Ai4,Amv,AkG,0x55e7bcf2bf2243b8e9cc89b0cf0cf0,Amr,0xc9f6a68c0577de7bc831c2dfe62c30,0x503ce5669fa899ffcba92ac9273aad,Amw,Amx,AkH,0x3a93aea5ed53da7ee50978e0757f06]⟩,⟨[AfZ,AG,BV,Az,Af,Au,AA,Ao,An,Be,AB,Av,A2,DX,Af0,H2,DM],[15,0x19e8dcb754bdb7c39408679c504572,0x390d21cd910f3d0e5a6ed087180c660,Aiy,Aiz,AhY,Aio,AiA,Ai5,AhZ,AhN,AhP,Ah0,Ah6,Ah1,Ah2,AiB]⟩,⟨[AfZ,Ah,Bm,BF,Af,AP,AA,Bn,Be,AB,An,A3,DX,Af0,H2,AM,DM],[1,0x6d82472ef3dfb54ceeab8f33d6576c,0x43c3921d39dc722154bcb5cad9b958,Ah5,0x8492ce53c84d9e796ed32a9fb5808,0x5960931877841ca657ddefec668cd8,Ag8,0x90f872428fb7b9c7abe36c9f678f8,Amy,Ah4,0x8ad74f6d789640fdd0f26099a94b2c,0x2fc886e7a69898b51e99181b53103c,Ag5,Ag6,Ag7,0x3532cc5e5c235688c57fc954a005dc,0x4de479daaa9ce2f67e3e3444cb1784]⟩,⟨[AfZ,Av,BV,Az,AG,Af,AZ,AA,Ao,Be,AB,An,Ay,DX,Af0,H2,DM],[5,Ai6,AiC,AkI,0x8a2f43d1c3f3d4131582289701726,Aip,AhU,AhI,AkJ,AiC,AhA,Ai6,Amz,AhJ,AhK,AhL,AkK]⟩,⟨[AfZ,Af,Ee,Az,Av,An,AA,Ao,Be,BV,AB,Ap,Ay,DX,IJ,DP,DM],[5,Aip,AkL,AkI,Ai6,Ai6,AhI,AkJ,AiC,AiC,AhA,AhU,Amz,AhJ,AhK,AhL,AkK]⟩,⟨[AfZ,AT,Bb,Ah,AP,Ey,BJ,Bn,Be,D2,An,Ai,A2,DX,Af1,DP,EZ],[1,Ai2,Ahk,AkM,AkN,AkO,Ai4,Ag9,Ahk,Ag8,AkP,AkQ,Ahw,Ag5,Ag6,Ag7,0x161ca26c40cf07d916cdd6807e6d62]⟩,⟨[AfZ,AT,Bb,Ah,Be,AP,Ey,BJ,Bn,A2,D2,Ai,An,DX,IQ,DP,Js],[1,Ai2,Ahk,AkM,Ahk,AkN,AkO,Ai4,Ag9,Ahw,Ag8,AkQ,AkP,Ag5,Ag6,Ag7,AmA]⟩,⟨[AfZ,AT,Bb,Ah,Be,AP,Ey,BJ,Bn,Ai,D2,An,A2,DX,IJ,DP,DT],[1,Ai2,Ahk,AkM,Ahk,AkN,AkO,Ai4,Ag9,AkQ,Ag8,AkP,Ahw,Ag5,Ag6,Ag7,AmA]⟩,⟨[AfZ,Af,Ac,An,Co,AA,Bn,Ah,AB,Ai,A2,Qb,Af2,Gh,Abi,Az,DM],[3,AhD,Ai8,Ajw,AjB,Ahe,Aiq,Ai7,Ahn,Ah3,Ahr,AmC,Ahc,Ahd,Ahb,Ajx,Ajy]⟩,⟨[AfZ,Af,Ac,An,Co,AA,Bn,Ah,AB,Ai,A2,EX,Qe,DM,ER,Az,I8],[3,AhD,Ai8,Ajw,AjB,Ahe,Aiq,Ai7,Ahn,Ah3,Ahr,Ahc,AjB,Ajy,Ahd,Ajx,Ahb]⟩,⟨[AfZ,Af,Ac,An,AcV,AA,Bn,Ah,AB,Ai,A2,DM,Co,ER,Abi,Az,Af3],[3,AhD,Ai8,Ajw,AmC,Ahe,Aiq,Ai7,Ahn,Ah3,Ahr,Ajy,AjB,Ahd,Ahb,Ajx,Ahc]⟩,⟨[AfZ,Aj,Av,A2,Be,Ah,Af,AA,Ao,Au,DM,BN,AB,Ar,Af8,DP,Dh],[3,Aip,AmH,Ahr,Ai9,Ain,Aip,Ahe,AkS,0x9120a0234786d728317e8aa6ce0300,0x10a7282df00fd496404cf8b0a97d47c,-0xdbad40ff2e28a6a44340987ea87300,Ahn,Ahb,Ahc,Ahd,AmI]⟩,⟨[AfZ,Ah,BN,Av,Au,Af,AA,Ao,KC,DM,AB,Be,A2,DX,NF,Gh,Di],[3,Ain,-0x1953d6922040016f3ec968a8671eba0,AmH,0x14ab0c8461d5e4777dad47cae977ba0,Aip,Ahe,AkS,0x173205045abaee09f52abe40f92f140,Ams,Ahn,Ai9,Ahr,Ahb,Ahc,Ahd,AmI]⟩,⟨[AfZ,An,Af,AZ,AK,Di,AA,Ao,AB,BD,DM,BN,AO,DX,NF,Gh,Az],[5,Ai6,Aip,AhU,0x26841884c6717cea8189a28e47c80,AkL,AhI,AkJ,AhA,AiC,AkK,AmJ,0x1a6fbeb188acb1af41b481399370ba0,AhJ,AhK,AhL,AkI]⟩,⟨[AfZ,Be,Af,DM,Ab,An,AB,AA,Ao,A6,Di,BN,A2,DX,NF,Gh,Ah],[15,AhZ,Aiz,AiB,-0x23d4df8437341de64a9e0e8f47c3d60,0x45960f0d1030ca1ddf803ac2eb8d3c0,AhN,Aio,AiA,-0x21c12f88d8fcac3794e22c33a3c9660,Aja,Ajb,Ah0,Ah6,Ah1,Ah2,Aiy]⟩,⟨[AfZ,Az,BN,Ao,Af,CX,An,AA,Be,AB,DM,Av,A2,Ar,Nn,DO,Dj],[15,AjC,Ajb,AjD,AjE,AhY,AhP,Aio,AhZ,AhN,AiB,AhP,Ah0,Ah6,Ah1,Ah2,Aja]⟩,⟨[AfZ,CX,BN,FM,GR,Be,AA,Ao,Au,DM,AB,Ap,Av,DX,NO,ER,Dk],[1,0x2aed83397eac065682b60323260260,-0x4e4cd9ea522caa5a82fe458e793260,0x1bb43679b64eadeb3cfbcaf662de40,0x38c79e7659d35d4c2133e89e577180,AmG,Ag8,0x4482526997d7b728f3c09cd25a33c0,0x72c6926a81dc45a2098c9a56095a0,0x62f70974db3d5368dac153cc0a0994,Ahk,Ahw,0x32fa66d29eeb9a67a7d771aa8890e0,Ag5,Ag6,Ag7,0xed01ceb9d26d308f4b1ddcdbcbdce]⟩,⟨[AfZ,EU,BN,Ah,Do,D2,Ao,AB,Az,An,Be,A2,DX,NO,ER,Af,Dk],[9,AhY,-0xdfa5e293b3e56e74354629878f5000,0xd4be8d6c7bdcbf2d9e3521bd6fa200,0x18d81b749924d4345ee263abef5eaa,0x2e941cc2110c5a90bba63b1d1d35e2,0x45e15bcdd2a507d28226a455449540,Ami,0x1c3ff6044c85012ee425ab2d189dc80,0x43825f11b1f9586f29c458674792cc0,Ah3,0x2d36b2ebbbdea5c6fbd7a024f42c10,0x301783eeff32e96a3e00260d999123,AkR,0x112e68adcf3e181f98db663c091ec0,0xe1ffb02264280977212d5968c4ee40,0x35240dd6fe6b5386dea46ad1da18ae]⟩,⟨[AfZ,AK,D2,G8,FL,BP,Do,Bn,J6,BF,BN,GQ,AN,Ar,IQ,EO,Dl],[1,Aix,Ag8,0x4eb5bc0fd83c83d2d569e764fcbb80,0xbd75822951a4038b3aa13035f4bb00,0x6cfd6c30efb1152180aaff28451980,0x1326637c7646fbecb027217395b6c5a,Ag9,Amh,Ahk,0x158f31275ca7046ee05971c3828e940,0x8cd25550c63573a0a2bf0362d02560,Ajc,Ag5,Ag6,Ag7,-0x3e49af7b0ef8602a092fdb1bc8abc2]⟩,⟨[AfZ,J6,An,GQ,Dl,AK,Do,Bn,Au,BF,BN,FN,Be,Ar,IQ,EO,D2],[3,0x1c147f49a52ea7a14e428be10e3650,0x3d4e8cdb86d39be2d8602f86a6de580,0x5f7ebb5f838d1b7d663c0cafa123a0,0x588a2d3a13206874ebad7f2c6352aa,0x17b70392446931c295157063982d480,0x17d9dc47694ff25ad571b79164c78e,Ahi,0x35589f40440965f3203814d6040dc0,Ahn,-0x42c3b74ba0d54f020c2eed567a9c00,0x3617bba7d777098539cb68bcfff2540,Ajc,Ahb,Ahc,Ahd,Ahe]⟩,⟨[AfZ,AU,D2,Ah,BN,HZ,AK,Do,A4,Dl,BF,Bb,FL,Ar,IQ,EO,AN],[1,0xb5ed7153ff3febf6adc978fd54870c,Ag8,AkT,Aiw,AkU,AmK,AkV,Ag9,AkW,Ah5,Ah4,Ajc,Ag5,Ag6,Ag7,Aib]⟩,⟨[AfZ,Ag,D2,Ah,BN,HZ,Bn,Do,Dl,Bw,BF,Bb,FL,Ar,IQ,EO,AN],[1,AmK,Ag8,AkT,Aiw,AkU,0x13463463f919d23f43dd10c607af59c,AkV,AkW,0x1230a92362c1cce702c25a2ec89249c,Ah5,Ah4,Ajc,Ag5,Ag6,Ag7,Aib]⟩,⟨[AfZ,Agt,Ji,Ah,AU,Do,A4,Ag,BP,FL,D2,AN,Ar,IQ,EO,BN,Dl],[3,Ahn,Ahr,AjF,AkX,AjG,Ahi,AjH,AhD,Ajd,Ahe,Ah3,Ahb,Ahc,Ahd,AjI,AjJ]⟩,⟨[AfZ,D2,Ji,BN,An,AK,Do,Bn,AN,FL,Bb,FN,Ar,IQ,EO,GQ,Dl],[1,Ag8,Ahw,Ahk,AmL,Aix,AmM,Ag9,Ai9,AmN,Ahk,AmO,Ag5,Ag6,Ag7,AmP,AmQ]⟩,⟨[AfZ,HV,Ji,Ah,AU,Do,A4,Ag,BP,FL,BN,AN,Ar,IQ,EO,D2,Dl],[3,Ahn,Ahr,AjF,AkX,AjG,Ahi,AjH,AhD,Ajd,AjI,Ah3,Ahb,Ahc,Ahd,Ahe,AjJ]⟩,⟨[AfZ,HV,Ji,Bw,Bn,BN,Do,Ah,Ag,BP,FL,AN,Ar,IQ,EO,D2,Dl],[3,Ahn,Ahr,0x2f670b627d77f2d5ba42ad8b10e6440,AkX,AjI,AjG,AjF,AjH,AhD,Ajd,Ah3,Ahb,Ahc,Ahd,Ahe,AjJ]⟩,⟨[AfZ,D2,AK,BN,An,AN,Do,Bn,FN,GQ,Bb,FL,Ar,IQ,EO,AgB,Dl],[1,Ag8,Aix,Ahk,AmL,Ai3,AmM,Ag9,AmO,AmP,Ahk,AmN,Ag5,Ag6,Ag7,Ahw,AmQ]⟩,⟨[AfZ,Agt,AgB,BN,AK,AU,Do,A4,BP,FL,AN,Ah,Ar,IQ,EO,D2,Dl],[3,Ahn,Ahr,AjI,AjH,0x1c7b918e42dd77f9cf1ba4e616ac060,AjG,Ahi,AhD,Ajd,Ajd,AjF,Ahb,Ahc,Ahd,Ahe,AjJ]⟩,⟨[AfZ,Agt,BN,Bn,AK,D2,Do,Dl,AN,BF,Ah,HZ,Bw,Ar,IQ,EO,FL],[1,Ah4,Amy,0xfc20af8c1c348f09f16fd6aff80ed4,0x80ccdf870acbc5f5abe2746092486c,Ag8,0x4104f552d0bc08d6ea8f4f029ab6c2,0xaadf9e2a12ddb4caedb988c16b665,Aib,Ah5,0x1421b4167c5b98a696cd9f476fca94,0x778f411c17163b43b090bfa1a6c2bc,0xeac7fb82b6b43985dfc46d3c063dd4,Ag5,Ag6,Ag7,Aib]⟩,⟨[AfZ,Av,D2,G8,Ah,BN,Do,Bn,ET,BF,Bb,AN,Ar,IQ,EO,BP,Dl],[2,0x71bb989061ae2579e03a86fea0066c,Amu,0x195375168323b18807294f7cd201144,0x19b98bfcb6ffce2b2659aae4ea42c6c,0x2c90e03e6ed2d61ac60db026b06ba44,0x25b469311547775ca6a38aa8ab10a0c,Amv,0x86b703689dc5ff56ed72697d06c900,0x28309f0a6e1b3e06353171e7f57c8,0x4ae1536f0dd1bf037b5c1fad7b3b8,0x90132dd67f8037375cdded72b63070,Amw,Amx,AkH,0xe7f03efee8a2961e12d74447e61a8c,-0x9515ab90b778650906a1f0a19d6055]⟩,⟨[AfZ,Bb,An,Dl,BN,Do,Bn,AK,BF,Az,FN,AN,Ar,IQ,EO,ET,D2],[1,Ah4,AmR,AkW,Aiw,AkV,Ag9,Aix,Ah5,0x59d4406643ad264a2961b5035f08f0,AkU,Aib,Ag5,Ag6,Ag7,Ajc,Ag8]⟩]
theorem Ao9:WidePrice73.allOkay73 16 Ao8=true:=by decide +kernel
@[reducible] def Apa:_L:=[⟨[AfZ,Ai,D2,Bl,Bb,BN,Do,Bn,G8,BF,Ah,AO,Ar,IQ,EO,FM,Dl],[3,0x3238042d83987b1377da9b16addf98,Ahe,0xa494bd4a99bf96729c1e0f8962b60c,AjK,0x19dbea5f4ce86efb3c7fd05cfe9ff0,0x3636c14c7abc9c81fd747711de2179e,Ahi,0x183019116353af17663ad0e1f1230ac,AjL,0x18c93b6ab11dda0c150359fe1585968,0xa5e4c0943ba7d7bf93724915636910,Ahb,Ahc,Ahd,0x16ea74267866895750049adc4ece38c,-0xa86c27178dad2abaf7e64f8d449631]⟩,⟨[AfZ,Bb,An,Dl,BN,Do,Bn,Ai,BF,FN,Be,AW,Ar,IQ,EO,Az,D2],[1,Ah4,AmR,0x14dab20dc55d25bc3296e7e1f8065a,-0x190f1d650dceb02ca731ff95977cf0,0x25788d572b6251bab8bdc3eef05fa,Ag9,0x7340d2c35fb5dec687537948c060c0,Ah5,0xb2fa76a46b47d4c29e5504e48ad170,0x21adc0da27717fd5bb5c9a5f41b240,0x90407e66964a42ac0afa51ad2a5f48,Ag5,Ag6,Ag7,AkT,Ag8]⟩,⟨[AfZ,BN,GQ,G8,Ag,FL,Do,Bn,D2,Eu,C9,A5,A2,Ar,IQ,EO,Dl],[3,AmS,0x288262aaaca2449c553331df2e4e460,0x1c724c9adbb280ae9684e21f06618c0,0x8f7fce5e791ef9628c3384375ded80,0x4b53c71006cf549306c3b13a9149d40,0x2fbf923d2e3a8d5436588ffbfaa968e,Ahi,Ahe,Ahn,AmS,AhB,AhH,Ahb,Ahc,Ahd,-0x85bd207ed5579321400ef3c79c5056]⟩,⟨[AfZ,Cr,GQ,An,Be,AP,DM,AA,Bn,FN,BN,Ap,Ay,Ar,IQ,EO,Dl],[1,Ahq,0xf939fa6282e02d4ded7dfa7cdf9060,Amc,Aix,0xeb5fdf25a7b8d6584f001501ae2140,0xcc44e1154e78acd952f8b280689154,Ag8,Ag9,0xfd5aad08a315dde1d29633c107be00,-0x82f3c5ba8bca5712bf19f4e8a87640,Ahw,0x16a32f23a134d7cd72901d0a62e69e0,Ag5,Ag6,Ag7,0x26b538ae0b393fcca4664a6d120f5e]⟩,⟨[AfZ,Cr,BC,An,C9,ET,Do,Bn,D2,BN,A5,A2,Ar,IQ,EO,Ah,Dl],[1,Ahq,0x1e99b9d385d2e1b3c4df0fb617d1f0,0xa2f32cb44a968296d6c3ce33554810,0x159c52e208245def031400566b0390,0x64d9398e1965cf8d5fd53cdfa76b20,0xc0d778d0a0fc13cd91023901d6e45a,Ag9,Ag8,0x4630da988954472c4b892ecbdc7240,Ahx,Ahp,Ag5,Ag6,Ag7,0x7f5240bb7f0300ad3f9c1351970f70,Ahz]⟩,⟨[AfZ,Cs,An,BN,Au,FN,Do,Bn,AK,AP,A5,A2,Ar,IQ,EO,D2,Dl],[1,Ahq,0x96c4c948c9505bedaba8368bfab2c0,-0x1851966c45b747f54bf11669924ad0,Al8,0xb6ae198053bcddd7669992c0a4cc10,0x3d296c702e4f58a620dae96f96a3a,Ag9,0xb8e42f637de16daf49dc5126b54c80,0x3a111c4f124cc7306fda95823503e0,Ahx,Ahp,Ag5,Ag6,Ag7,Ag8,0x150a13cbf762ffca0967222cf952e2]⟩,⟨[AfZ,Cq,BP,Av,BN,DZ,Do,Bn,D2,Ah,Az,A5,A2,Ar,IQ,EO,Dl],[3,Ahn,Aic,Aid,Aie,AhO,Aif,Ahi,Ahe,Aig,Aih,AhB,AhH,Ahb,Ahc,Ahd,AmT]⟩,⟨[AfZ,Cq,D2,Az,DZ,Ah,BN,Do,Bn,Av,BP,A5,A2,Ar,IQ,EO,Dl],[3,Ahn,Ahe,Aih,AhO,Aig,Aie,Aif,Ahi,Aid,Aic,AhB,AhH,Ahb,Ahc,Ahd,AmT]⟩,⟨[AfZ,Bb,D2,Be,AS,GQ,Do,Bn,Av,BF,BP,BN,Ah,DX,IR,DP,DT],[3,AjK,Ahe,Aib,0x9fd64f37a62c1b28f911cc6721dc83,0x65d6f7f13903535df1c41b9e4ddf73,0x12916e27db35a8beef3758c1c59752c,Ahi,0x15a32d5715f5d3751659d75d97d9238,AjL,0x7408785b7707aa6874c2234b5c3317,0x12debbc86723f5298ec574385b820fd,0x519bbc801c62cae69af7887ba140f4,Ahb,Ahc,Ahd,AkY]⟩,⟨[AfZ,Bb,D2,BN,Ah,An,Do,Bn,ET,BF,Be,Ai,DX,IR,DP,BP,DT],[11,0x19bd74ae2cc019a93267aae3a25c74,0x38edea42869d523f1e3cf2eab1ec86,0x69d1cd5b9043492719e813a6474a180,0x4be0bdd7582bfde99a380a3c80f59e8,0x3e2d97d6d766e07bd4887053c477ae4,0x632c0a7d8f78304f57647d9b0c115be,0xbecfbc675c83acacc25d87fb63fb00,0x174b990f2f270fecad540dea8c2be30,0xdd0b6ab95d95d522248ff27bc62cc,0xb81a80e638a7fec9a25a32c37149a8,0xf019f9691349335397b601ac962d70,0x3ac7685cff05562c84aad92d1106b9,0x1e51dac799391cf6acbb7356d41a80,0x14ffd546362f72d1490c279eb5d040,0x252221add0b9f36fd21024229dc8ae8,0x106cb1facac04ea0106edd6bed57a16]⟩,⟨[AfZ,Cr,BN,Av,BC,BP,Az,Do,Bn,D2,A5,A2,DX,IR,DP,AS,DT],[1,Ahq,AkZ,Ak0,Ak1,Ak2,Ak3,AiD,Ag9,Ag8,Ahx,Ahp,Ag5,Ag6,Ag7,Ak4,AiE]⟩,⟨[AfZ,Cs,Ag,D2,Bl,AS,Do,Bn,AP,A5,BP,A2,DX,IR,DP,BN,DT],[1,Ahq,AhM,Ag8,Ak5,Ak6,AiD,Ag9,Ak7,Ahx,Ak8,Ahp,Ag5,Ag6,Ag7,Ak9,AiE]⟩,⟨[AfZ,Cq,Av,D2,BN,DZ,Do,Bn,Az,BP,A5,A2,DX,IR,DP,Ah,DT],[3,Ahn,Aid,Ahe,Aie,AhO,Aif,Ahi,Aih,Aic,AhB,AhH,Ahb,Ahc,Ahd,Aig,AiF]⟩,⟨[AfZ,Cq,Az,D2,DZ,BN,Do,Bn,Av,BP,A5,A2,DX,IR,DP,Ah,DT],[3,Ahn,Aih,Ahe,AhO,Aie,Aif,Ahi,Aid,Aic,AhB,AhH,Ahb,Ahc,Ahd,Aig,AiF]⟩,⟨[AfZ,Bb,D2,BN,Ah,An,Do,Bn,BP,BF,AS,Az,Be,DX,IJ,DP,DU],[3,AjK,Ahe,AmU,AmV,AmW,AmX,Ahi,AmY,AjL,AmZ,Am0,Aib,Ahb,Ahc,Ahd,AkY]⟩,⟨[AfZ,Cr,BN,AS,BC,BP,Az,Do,Bn,D2,Av,A5,A2,DX,IJ,DP,DU],[1,Ahq,AkZ,Ak4,Ak1,Ak2,Ak3,AiD,Ag9,Ag8,Ak0,Ahx,Ahp,Ag5,Ag6,Ag7,AiE]⟩,⟨[AfZ,Cs,AP,D2,Bl,Ag,Do,Bn,AS,A5,BP,A2,DX,IJ,DP,BN,DU],[1,Ahq,Ak7,Ag8,Ak5,AhM,AiD,Ag9,Ak6,Ahx,Ak8,Ahp,Ag5,Ag6,Ag7,Ak9,AiE]⟩,⟨[AfZ,Cq,BP,Az,BN,DZ,Do,Bn,Av,D2,A5,A2,DX,IJ,DP,Ah,DU],[3,Ahn,Aic,Aih,Aie,AhO,Aif,Ahi,Aid,Ahe,AhB,AhH,Ahb,Ahc,Ahd,Aig,AiF]⟩,⟨[AfZ,Cq,Av,D2,DZ,Az,Do,Bn,BN,BP,A5,A2,DX,IJ,DP,Ah,DU],[3,Ahn,Aid,Ahe,AhO,Aih,Aif,Ahi,Aie,Aic,AhB,AhH,Ahb,Ahc,Ahd,Aig,AiF]⟩,⟨[AfZ,Be,BN,CX,Ba,An,Gv,Ao,Az,Af,AB,Av,A2,DX,Nn,DO,Dp],[15,AhZ,Ajb,AhY,Am1,AhP,Aja,AjD,AjC,AjE,AhN,AhP,Ah0,Ah6,Ah1,Ah2,Am2]⟩,⟨[AfZ,Af,An,Be,Ba,BN,CX,Ao,AB,Dp,Az,Av,A2,Ar,Nn,DO,Fp],[15,AjE,AhP,AhZ,Am1,Ajb,AhY,AjD,AhN,Am2,AjC,AhP,Ah0,Ah6,Ah1,Ah2,Aja]⟩,⟨[AfZ,Bb,Ba,Az,Ah,BN,Dp,Bn,BP,BF,An,AS,Be,DX,Nn,DO,Gl],[3,AjK,Ala,Am0,AmV,AmU,AmX,Ahi,AmY,AjL,AmW,AmZ,Aib,Ahb,Ahc,Ahd,AkY]⟩,⟨[AfZ,Cr,Az,Av,Ba,BP,BN,BC,Bn,Dp,A5,A2,DX,Nn,DO,AS,Gl],[1,Ahq,Ak3,Ak0,Am3,Ak2,AkZ,Ak1,Ag9,AiD,Ahx,Ahp,Ag5,Ag6,Ag7,Ak4,AiE]⟩,⟨[AfZ,Cs,Ba,Dp,Bl,Ag,Bn,AP,AS,BP,A5,A2,DX,Nn,DO,BN,Gl],[1,Ahq,Am3,AiD,Ak5,AhM,Ag9,Ak7,Ak6,Ak8,Ahx,Ahp,Ag5,Ag6,Ag7,Ak9,AiE]⟩,⟨[AfZ,Cq,BP,Av,BN,Ah,DZ,Bn,Ba,Dp,Az,A5,A2,DX,Nn,DO,Gl],[3,Ahn,Aic,Aid,Aie,Aig,AhO,Ahi,Ala,Aif,Aih,AhB,AhH,Ahb,Ahc,Ahd,AiF]⟩,⟨[AfZ,Cq,Ba,Dp,Az,BN,Av,Bn,Ah,DZ,BP,A5,A2,DX,Nn,DO,Gl],[3,Ahn,Ala,Aif,Aih,Aie,Aid,Ahi,Aig,AhO,Aic,AhB,AhH,Ahb,Ahc,Ahd,AiF]⟩,⟨[AfZ,Be,Bj,CX,Gu,An,BN,Ao,Az,Af,AB,Av,A2,DX,Nn,DO,Dq],[15,AhZ,AhI,AhY,Aja,AhP,Ajb,AjD,AjC,AjE,AhN,AhP,Ah0,Ah6,Ah1,Ah2,-0x3f4dd4197a51864bcb2536a294bc660]⟩,⟨[AfZ,AB,Bj,An,Be,CX,BN,Av,Ao,Az,Dq,Ap,Af,Ar,Nn,DO,Fq],[5,AhA,0x8a02b4061f8ce66a77d992b5142de,Am4,0x8cfea3b2d8ee5e515e6d5bddbd03e0,0xa34765ead762e75083e1a6f2c33e40,AmJ,Am4,0x1061c09deb1b8ac0bd4de89b6d3a1e0,0xe889ee1b1f279a1c9c57225aba69e0,-0x1519f15dd370821943b712363194220,AhU,0x1648c237fe7488ff25744b15063a60,AhJ,AhK,AhL,AkL]⟩,⟨[AfZ,Gm,Dq,Av,BP,Ah,BN,Bb,Bn,AP,D2,AS,Be,A2,DX,Nn,DO],[3,0x29874b8a2dc9ffd8b715f69787eca6,0xcc390b9f764520bf6a87d6e60cc2ce,0xb036210215a0d02e48b9102247fbc0,0x572ed280e8a8dff36790ea85b14060,0xd7fe504afc8de24b5cd4dd5b3e1940,0xc5c9856236f708170d7df75f3be260,Ahn,Ahi,0x4c777d581ed0c5be313cfcbdf5fa40,Ahe,0x531dbaacf1f9ce8ee88c97f9cd6ae0,Ai9,Ahr,Ahb,Ahc,Ahd]⟩,⟨[AfZ,Be,BN,Az,AS,DS,BP,Bn,An,Af,AB,Ap,Ay,DX,Nn,DO,E2],[21,0x3779c8dcbed4a5e7d0c537596441ee0,-0x3a8602b9d30c4e78d69835185e8470,0x23741150402f97cd2123ce89a5aa670,0x118a65e786e7e33748747abab52cdf4,0x6caeedc4d27228a70b2e89ee997dba,0x1145cd90608bf5aac11e9157f4c88d0,0x54efbfb5b7c91e34df4fc861af16ec,0x6253d566e7cb301d38c26b89a1c1df4,0x11757050f9bbde5a093bfde21270e14,0x4b83c71fb953860e5bdce78a11f8c0,0x697fa17b610782d04ba1cb00e466d0,0x3764d34631a8a10a918cba80c185f00,0x7036de82fe2175f7e60058ca6652a7,0x39e21608b027374b49c2f37737d580,0x2816f44038e63849b9ffee8c1547c0,0xc276fb049c9ec6268f9368adfb184]⟩,⟨[AgN,An,Bm,Ah,AM,Bb,AA,Be,AB,A3,A2,Jy,IM,AgO,AP,IC],[1,0xc0fbff1d97b0dd0f24cabb8,0x45c05bded2c12a5a799910c,0x12dafaf5afe6807de9b591c3,0x3ccf5e9bf0b6706d80bdfc9,An2,Ag1,An2,0xe35f54b63625ae1fd8443,0x2fe6791d0bb3b74d5194fd3,Aha,Ag2,Ag3,Ag4,0x91f821cf71176e9d4dfbb46,0x5269333c188a66c150ea038]⟩,⟨[AgN,AG,BV,Ah,Af,An,AA,Ao,Az,Be,AB,Ap,Ay,Jy,IM,AgO,IC],[5,An3,Ait,Ait,AhC,An4,Ahs,AhC,An5,Ait,Aho,AhF,An6,Ahy,Ahu,Ahv,Aiu]⟩]
theorem Apb:WidePrice73.allOkay73 16 Apa=true:=by decide +kernel
@[reducible] def Apc:_L:=[⟨[AgN,Af,Hd,Ah,Au,Av,AA,Ao,Be,BV,AB,Ap,AgP,Jy,As,Na,IC],[1,An7,0x1a54a18c2d6b4b8ad481fa8,0x21f109f81fb115f3e89e008,0x6b2036677822e5d4ba89bc8,0x1d28d5184fb8a19f1530de8,Ag1,An7,0x1b95320fa820e82e2842000,0x86b568772043ce02e2cbbc8,Ahf,Aha,0x7686b4ff64371fc164f42b8,Ag2,Ag3,Ag4,0xd4534c6cb38fae12234f5b0]⟩,⟨[AgN,J7,Hd,An,Ah,AgQ,Af,Ao,Be,BV,AB,A2,Jy,As,Na,AA,Az],[1,0xa0da846d9ad8692a232fe0,0x7cc8d27e1a631d26eb71dc,0xea588c56238a7af4241ea40,0x9d191bf47c9cf695a9fb780,0x42ca16eb917be17294f8740,An8,An8,Ajk,Ajk,Ahf,Aha,Ag2,Ag3,Ag4,0x72c94aa06ffc9a3a3c00f0,0x3e28b9ee98c72092388f280]⟩,⟨[AgN,AB,Af,BV,Ah,Az,An,AA,Ao,Be,IC,Ay,Ap,Ar,IM,AgR,He],[5,Aho,AhC,Ait,Ait,An5,An4,Ahs,AhC,Ait,Aiu,An6,AhF,Ahy,Ahu,Ahv,An3]⟩,⟨[AgN,AT,Bb,Ah,AP,HW,BJ,Be,J7,An,Ai,A2,Jy,IM,AgR,Jd],[1,Ajl,Ahf,Alw,Alx,Aly,Ah8,Ahf,Ag1,Alz,AlA,Aha,Ag2,Ag3,Ag4,0x1cf43497ab86d54af44546d]⟩,⟨[AgN,AT,Bb,Ah,Be,AP,HW,BJ,A2,J7,Ai,An,Jy,IM,IP,ZV],[1,Ajl,Ahf,Alw,Ahf,Alx,Aly,Ah8,Aha,Ag1,AlA,Alz,Ag2,Ag3,Ag4,AjX]⟩,⟨[AgN,AT,Bb,Ah,Be,AP,HW,BJ,Ai,J7,An,A2,Jy,IM,Na,Ju],[1,Ajl,Ahf,Alw,Ahf,Alx,Aly,Ah8,AlA,Ag1,Alz,Aha,Ag2,Ag3,Ag4,AjX]⟩,⟨[AgN,Af,Ac,An,Co,AA,Ao,Ah,AB,Ai,A2,Qa,Jz,AgS,J9,Az,IC],[1,Aht,Aj4,Aji,AlB,Ag1,Aht,AiT,Ahf,AhG,Aha,0x3089c0ba888bfb7af776cb8,Ag3,Ag4,Ag2,AiV,Ajj]⟩,⟨[AgN,Af,Ac,An,Co,AA,Ao,Ah,AB,Ai,A2,Yr,Qd,IC,PF,Az,I6],[1,Aht,Aj4,Aji,AlB,Ag1,Aht,AiT,Ahf,AhG,Aha,Ag4,0x34d7d79a68f46b3366f5209,Ajj,Ag3,AiV,Ag2]⟩,⟨[AgN,Af,Ac,An,Km,AA,Ao,Ah,AB,Ai,A2,IC,Co,PF,J9,Az,AgT],[1,Aht,Aj4,Aji,0x30631bc6b363758ca93c3a1,Ag1,Aht,AiT,Ahf,AhG,Aha,Ajj,AlB,Ag3,Ag2,AiV,Ag4]⟩,⟨[AgN,Af,Ac,An,Co,Ah,Ao,Az,J7,AB,A2,AgV,AF,PF,J9,A1,I5],[1,Aht,Aj4,0xab22f41eebf9d5cafd47b90,0x118b9839f277a819a185128,0x8cbd2b3fd6ce3b780633fa0,Aht,0xbba93b7ad19fa3d475e320,Ag1,Ahf,Aha,Ag4,0x239e637c90d2c4876745670,Ag3,Ag2,Ahl,Aoa]⟩,⟨[AgN,Aj,BN,A2,Av,Au,Af,AA,Ao,Be,IC,Ah,AB,Ar,IM,Xn,He],[1,0x9e08f154859ed501dbf03a0,-0x5f332c21fedc18c26bcfae0,Aha,Aob,0x47ae3e04a536e511ebc51e0,Aj5,Ag1,Aj5,Ajk,0x854ed3c270c0439135573e0,AhQ,Ahf,Ag2,Ag3,Ag4,Aoc]⟩,⟨[AgN,IC,AB,Ap,Be,LX,AA,Ao,Hf,Kg,Ag,BN,Ay,Jy,IM,ND,CX],[5,0x28cc55ba02a3bcfff415cf60,Aho,AhF,0xc48b621465d2abf916ed900,0x30efde597a1d14f4cb1ddbc0,Ahs,0x221242dff1f6e1dcf3eea6c0,0x6194e4dcf12197d9329b3dc,0x40ae8d1d523401b722350120,0xedd9b7988263317d72f3500,-0x1d51d7913f589bae0b662c60,0xafe43752578a6936e8eab00,Ahy,Ahu,Ahv,0x1109216ff8fb70ee79f75360]⟩,⟨[AgN,AdP,BN,Ao,Av,Au,AA,Af,AB,IC,Ah,Be,A2,Ar,Jz,Nl,Hg],[1,0x13c11e2a90b3daa03b7e0740,-0xfd3c1d76847aedc447bfe80,Aj5,Aob,0xe5b72f592ad5ba13c7b5580,Ag1,Aj5,Ahf,0x1c160b66b7bfded94ed37b20,AhQ,Ajk,Aha,Ag2,Ag3,Ag4,Aoc]⟩,⟨[AgN,An,Af,Hg,AZ,BD,AA,AB,AK,IC,Ao,BN,AO,Ar,Jz,Nl,Az],[5,0xb9deed258e2ff180a3c6800,AhC,Aod,AhF,Ait,Ahs,Aho,0x27bedd6aae95b4d947e3c580,Aiu,AhC,Aoe,0x19dbdeeead9ed9ab45bde000,Ahy,Ahu,Ahv,Aof]⟩,⟨[AgN,Ah,Af,An,Ab,A6,AB,AA,Be,Ao,IC,BN,A2,Ar,Jz,Nl,Hg],[5,Aof,AhC,0x3b435a7fb21b8fe0b27a15c0,-0xf4018abd6a67c16885d3540,-0xc85e44c2b473a457bee95c0,Aho,Ahs,Ajm,AhC,Aiu,Aoe,AhF,Ahy,Ahu,Ahv,Aod]⟩,⟨[AgN,BN,BU,Ky,Ai,AB,Ao,AA,Af,IC,BD,AZ,AO,Jy,As,NM,Hh],[1,-0x45c9e1a368e00fcedee1fc0,AhQ,0x1efa7cdb97b2a8401b4bc00,0x4d9ec98fa25acf1d872c780,Ahf,Aoh,Ag1,Aoh,0x527c3ec544c831aa1b7bda0,0x45c9e1a368e00fcedee1fc0,Aha,0x520cc9f5607e96cf199880,Ag2,Ag3,Ag4,0xcedd601423673277c3f5fc]⟩,⟨[AgN,AB,TW,Az,BN,AW,Hs,Ai,BF,HS,An,Jy,As,NM,J7,Hh],[1,Ais,AlE,0xa0163e5dd7102820e8fa1e0,Aoi,0xed6ce68cb5bd97b7592e3c0,0x371a465d529a82949324f50,AhS,Ail,0x9987a22e1e3ce7ca8243920,0xf3a14e5110cae60fa2dfc80,Ag2,Ag3,Ag4,Ag1,0xf67486b1cb3bec94a54544]⟩,⟨[AgN,BN,Bb,Ab,Ai,J7,An,Hs,IU,Ah,A2,Jy,As,NM,A6,Hh],[1,Ajl,Ahf,-0xe329b73850765a00ed555c0,AhG,Ag1,0x1f7c462e7a33cc18a02876c0,Aoj,AhS,Aok,Aha,Ag2,Ag3,Ag4,AlF,-0x1003fd2543c8a8c65eb3ac4]⟩,⟨[AgN,Av,Ke,AP,Bb,BP,AA,Au,BF,AS,Ag,Be,Jy,IM,Xi,Ju],[1,0x230569f37753a830558c2f08,0xec55169f3c1828f78edcd90,0x3b5be2b31f99dfcebcc1fd8,Ais,0xe45e120633dfb7ce892078,Ag1,0x1e8c5a14990bc3dc3fb00a8,Ail,Aol,0x48b8e519886a34f64c7a648,Aom,Ag2,Ag3,Ag4,AjW]⟩,⟨[AgN,Av,J7,BN,Ads,Ah,ES,Hs,BP,BF,Aa7,AN,Jy,IM,Xi,Ju],[1,0xc9663aeed263ecd0ffe69e0,Ag1,0x3801ac155121ef67df6de5e0,0x24223d5ff9d714fb3b7c0320,0x1fa55b8ddda34583b9b0af60,Ahg,0x298d9a52e60802a3f7e80a50,0x123ce49431c02181e72e44a0,Ahf,AlG,Aj7,Ag2,Ag3,Ag4,0xc1a661eb2819468449bfb8c]⟩,⟨[AgN,Aa7,An,Az,Rg,ES,BN,Hs,AK,BF,T6,AN,Jy,IM,Xi,J7],[1,AlG,Aon,AlH,Aoo,Ahg,Aho,Aop,AhS,Ahf,Aoq,Aj7,Ag2,Ag3,Ag4,Ag1]⟩,⟨[AgN,BP,AN,BN,BF,Hs,J7,Ads,Ah,Bb,ES,Jy,IM,Xi,Av,Ju],[1,0xc1cbcb2a79f49841ddfca10,AlE,0x24f9ef553a335e0bc35ec8b0,Ail,0x1bfec058e0ae3fe2e503ba30,Ag1,0x18f1bde98978f440211907f0,0x1a2c78c7cc0e76e8b085e250,Ais,Aj7,Ag2,Ag3,Ag4,0x71d80e8db91703206d39cd0,0x7ffbc0a2551f973fdbbe1c0]⟩,⟨[AgN,Az,AN,T6,Aa8,AK,BF,Hs,J7,An,BN,ES,Jy,IM,Xi,Rg],[1,AlH,Aj7,Aoq,AlG,AhS,Ahf,Aop,Ag1,Aon,Aho,Ahg,Ag2,Ag3,Ag4,Aoo]⟩,⟨[AgN,BN,J7,Ah,Kf,BP,Hs,BD,BF,Bb,AO,Jy,IM,Xi,AK,Ju],[1,Aol,Ag1,0x7772a58a4f3bfb897b31c5c,0x894580c5be151963c7ef8f8,0x5e04d3845410c7415998814,0x30d026f57354ba2c3eab240,0x63c6f7a625e3d10084641fc,Ail,Ais,AlE,Ag2,Ag3,Ag4,0xb97cd864b8946fe11ff2924,AjW]⟩,⟨[AgN,Bb,J7,BN,Bl,An,Ah,Hs,BF,Az,AO,Jy,IM,Xi,IU,Ju],[5,0xd1166256af0bbb702c98e0,Ahs,0x3329e3250ab877d10bd1480,0xb64782e6d64e84c38865640,0x5925310365859446835b17a0,AnT,0x406c437b8cc20176306e1750,Aoi,0x9313d9a4be97a4a36562080,0x1518cf4eb9a5e228049ce8c0,Ahy,Ahu,Ahv,0x1edb1ab879acb2fd5cca0d40,0x8d07ececec2adf3cb4c1ed4]⟩,⟨[AgN,Cr,Be,Ag,BP,BC,AA,IC,AP,Ap,Ay,Jy,IM,Xi,Ke,Ju],[1,Ahm,0x118d872d10ef4215bdebc360,AhR,0x23e59a19eefbbf2bfba82e0,AhQ,Ag1,0x567ee3e62ef70ebc4c589a0,0x14bf3c1792ed2f19137db120,Aha,0x2f7c9c2443479ab89236ea20,Ag2,Ag3,Ag4,0x16fd95b931dceb0bd3383400,Aj8]⟩,⟨[AgN,Cr,AeE,AK,BN,Ah,Hs,BC,J7,A5,A2,Jy,IM,Xi,ES,Ju],[31,AlD,0x115714d3ed430856fc085940,0x184a538c9539098aef99ee1c0,0x1807eebb83db6c4f87acdea40,0xca2acb35cb93376f92f788c0,0x34e3a9218c93e1b8fd880a570,0x101b6b6d5db17c9e27c244400,Ank,0x445a54054c881e38f41eb280,0x5029997d809fa2c624ffd000,Anl,Anm,Ann,0xa479800c17191942c8d09780,0x8dc79d74af6d6e551b8c33fc]⟩,⟨[AgN,BN,Az,AK,ES,Hs,J7,An,Ju,A5,A2,Jy,IM,Xi,BC,TV],[1,Aos,Aog,AhS,0x759baa933e25771fe32c160,0x6d95705937d01ae831213d0,Ag1,Alv,0x7bda153c48b96521f6cac4,Ahl,Ahg,Ag2,Ag3,Ag4,Aos,Ahf]⟩,⟨[AgN,Cr,BN,AS,An,Ab,Hs,Ah,J7,Ai,A2,Jy,IM,Xi,A6,Ju],[1,Ahm,Aot,0x65a529fa57f023ce33b6c80,0x866c582d000f055c506bcc0,-0x144abb349e8c7f4950168a40,AlI,AhQ,Ag1,AhG,Aha,Ag2,Ag3,Ag4,Aou,Aj8]⟩,⟨[AgN,Cs,J7,BP,Hs,An,AX,AK,A5,A2,Jy,IM,Xi,BN,Ju],[3,Ano,0x33aeb6d2a207f0a2d1d9270,AlH,0x1a88754a10cb044a2b0238b0,0x89eb03ef1602be10af41540,Aov,0x49c287e65019b9444136f180,0x69d62f841367689a402f880,0x7c1f6146749414cfb529000,Aj9,Aka,Akb,0x245869e2d004cb5ef9ddf840,0x5548949e87eccd5e38da84c]⟩,⟨[AgN,Cq,An,J7,BN,Ah,DZ,Hs,Az,BP,A5,A2,Jy,IM,Xi,Ju],[1,Ahf,Akc,Ag1,Akd,AhS,Ahg,Ake,Akf,Akg,Ahl,Ahg,Ag2,Ag3,Ag4,Akh]⟩,⟨[AgN,Cq,J7,Az,DZ,BN,Hs,An,BP,A5,A2,Jy,IM,Xi,Ah,Ju],[1,Ahf,Ag1,Akf,Ahg,Akd,Ake,Akc,Akg,Ahl,Ahg,Ag2,Ag3,Ag4,AhS,Akh]⟩]
theorem Apd:WidePrice73.allOkay73 16 Apc=true:=by decide +kernel
@[reducible] def Ape:_L:=[⟨[AgN,Bb,J7,BN,Ah,An,Hs,BP,BF,AS,Az,Be,Jy,IM,Na,Jv],[1,Ais,Ag1,0xaf3c62760a00a13f0f7cc40,0xd553cfba3b3236ed31aa840,0xab2744b54bd3c5d324e02a0,0x8c53d223f20d75c4194ad90,0x3e808e96338f9a9dd880f00,Ail,0x1146b44501a5fb7b14df480,0xbe011a7b19db15c905f400,Aom,Ag2,Ag3,Ag4,AjW]⟩,⟨[AgN,Cr,BN,Ah,BC,Az,Hs,J7,An,AS,A5,A2,Jy,IM,Na,Jv],[1,Ahm,Aot,0x12e593cb5f8d6b43baf0c80,Aou,0x676f7bbab67b66ad16f7800,AlI,Ag1,0x1efcdc7249939eaf39744c0,0x47827a88ea10c009b80ce40,Ahl,Ahg,Ag2,Ag3,Ag4,Aj8]⟩,⟨[AgN,Cs,Ah,J7,Bl,An,Hs,AS,A5,Ai,A2,Jy,IM,Na,BN,Jv],[1,Ahm,Aov,Ag1,Aow,0x5d0c8d1583dda9171408cc0,AlI,Aow,0x43f8cda6952c854d2c5980,Aii,AiK,Ag2,Ag3,Ag4,-0x14afe58bbe18ae229e31800,Aj8]⟩,⟨[AgN,Cq,BP,Az,BN,Ah,DZ,Hs,An,J7,A5,A2,Jy,IM,Na,Jv],[1,Ahf,Akg,Akf,Akd,AhS,Ahg,Ake,Akc,Ag1,Ahl,Ahg,Ag2,Ag3,Ag4,Akh]⟩,⟨[AgN,Cq,An,J7,DZ,Az,Hs,BN,BP,A5,A2,Jy,IM,Na,Ah,Jv],[1,Ahf,Akc,Ag1,Ahg,Akf,Ake,Akd,Akg,Ahl,Ahg,Ag2,Ag3,Ag4,AhS,Akh]⟩,⟨[AgN,Be,BN,Az,Ba,AS,Ah,Ao,An,Af,AB,Au,A2,Jy,IM,Nl,Ht],[3,AhG,Aox,Aoy,-0x33aeb6d2a207f0a2d1d9270,Aoz,AoA,Aki,AoB,Aki,AlJ,AoC,AlK,Aj9,Aka,Akb,-0x1e5119571d9402a929bf390]⟩,⟨[AgN,Be,Bj,Az,Oz,An,BN,Ao,Ah,Af,AB,Ap,Ay,Jy,IM,Nl,Hu],[15,AoD,Ahs,0x5351f6e805c923140ce36100,0xd92b67b792f6bd805c2f6c4,0x5e78189710898c8e0a8ae040,-0x3b9e4c2005e08f45ebd5a840,AoE,AoD,AoE,Aii,0x5b6df8cbe5df5d0b48df580,0x6547479408c520cff24758c0,0x42d70167a37e64c51dd5818,0x243aa497d5fd8f6956e859,0x40b1153c06b6de96ebd804d,-0x4c7af21d240501995b3f9c80]⟩,⟨[AgN,AB,Bj,An,Be,Az,BN,AS,Ao,Ah,Hu,Ap,Af,Ar,Jz,Nl,Q5],[3,AlJ,Ag1,0x12e4d1b7d01b8282cee89340,AhV,0x176a7a6b79355e8956ff0840,-0x52bf962ef862b88a78c6000,0x8709b4c56106d66a985f210,AoF,AhV,-0x1cad18bb0b3847a69699c00,AlK,AoF,Aj9,Aka,Akb,0x2ec2b4fe6af4bf9b1868bc]⟩,⟨[AgN,NS,Hu,An,BP,Ah,BN,Bb,Az,J7,AS,Be,A2,Jy,IM,Nl],[1,AjX,0x4b4f92ff0a522de995d3d90,0x4b26ff78cda93dba7ec2740,0x251ae5ebc90a728c7d26740,0xabad174696be3ce53572480,0x5beef18ec118ad2f170c4c0,Ahf,0x1608bb8575d2f496b4e9d80,Ag1,0x1b6f5e22c5db3eb53969e00,Ajk,Aha,Ag2,Ag3,Ag4]⟩,⟨[AgN,Be,BN,Az,AS,Jm,Ah,Ao,An,Af,AB,Au,A2,Jy,IM,Nl,J7],[3,AhG,Aox,Aoy,Aoz,Aoa,AoA,Aki,AoB,Aki,AlJ,AoC,AlK,Aj9,Aka,Akb,0x155d9d7b8473edf9a819ee0]⟩]
theorem Apf:WidePrice73.allOkay73 16 Ape=true:=by decide +kernel
@[reducible] def Apg:_L:=[⟨[AfZ,Ac,Az,Af,Au,Cj,AA,Ao,Av,An,AB,Be,A2,D8,Af2,Gh,PI,DM],[15,Ajz,Aiy,Aiz,AhY,AjA,Aio,AiA,AhP,Ai5,AhN,AhZ,Ah0,AmB,Ah1,Ah2,Ah6,AiB]⟩,⟨[AfZ,Ac,Az,Af,Au,Cj,AA,Ao,Av,An,AB,Be,A2,EX,D9,DM,ER,I8],[15,Ajz,Aiy,Aiz,AhY,AjA,Aio,AiA,AhP,Ai5,AhN,AhZ,Ah0,Ah1,AjA,AiB,Ah2,Ah6]⟩,⟨[AfZ,Ac,Az,Af,Au,Fj,AA,Ao,Av,An,AB,Be,A2,DM,Cj,ER,PI,Af3],[15,Ajz,Aiy,Aiz,AhY,AmB,Aio,AiA,AhP,Ai5,AhN,AhZ,Ah0,AiB,AjA,Ah2,Ah6,Ah1]⟩,⟨[AfZ,Af,Ac,An,Co,Ah,Bn,D2,AB,Ai,A2,UJ,AF,Af7,Abi,BG,A1,DR],[3,AhD,Ai8,0xc22b71b1c62a52cbac5b0740e85e17,AmE,Ain,Aiq,Ahe,Ahn,0xdc9ad0a6a58419634238b02e7f2f2,Ahr,Ahd,0x5ec27e877925195cd1f1f80bd352d7,Ahc,Ahb,AkR,0x68ee1ac4a4c6966f00914f4253ae87,0x33c995c479d09b4d31c7e4c65881f6]⟩,⟨[AgN,Ac,Az,Af,Au,Cj,AA,Ao,Ah,An,AB,Be,A2,Kn,Jz,AgS,PH,IC],[5,AjY,AjZ,AhC,Aj0,Aj1,Ahs,AhC,Aj2,Aj3,Aho,Ajm,AhF,0x39360fb2d1569d70db2b0a8,Ahu,Ahv,Ahy,Aiu]⟩,⟨[AgN,Ac,Az,Af,Au,Cj,AA,Ao,Ah,An,AB,Be,A2,Yr,Kq,IC,PJ,I6],[5,AjY,AjZ,AhC,Aj0,Aj1,Ahs,AhC,Aj2,Aj3,Aho,Ajm,AhF,Ahv,0x4ebc82123360cc0b08a2b3d,Aiu,Ahu,Ahy]⟩,⟨[AgN,Ac,Az,Af,Au,Ks,AA,Ao,Ah,An,AB,Be,A2,IC,Cj,PJ,PH,AgT],[5,AjY,AjZ,AhC,Aj0,0x3874d6efa78bffc95406335,Ahs,AhC,Aj2,Aj3,Aho,Ajm,AhF,Aiu,Aj1,Ahu,Ahy,Ahv]⟩,⟨[AgN,Ac,Az,Af,Au,Cj,An,Ao,Ah,J7,AB,Be,A2,AgU,Jz,Ar,PH,I5],[5,AjY,AjZ,AhC,Aj0,Aj1,Aj3,AhC,Aj2,Ahs,Aho,Ajm,AhF,Ahv,Ahu,0x77b05893560412610acfa5,0xecca59956748b1ba3ef863,0x1b49b70d78be638e1b093030]⟩,⟨[AgN,AK,Bb,Az,J7,BN,Hs,AN,Y4,ES,D5,An,Jy,IM,Xi,D3,Ju],[1,AhS,Ahf,Aok,Ag1,Ajl,Aoj,AhG,Aha,AhS,AlF,Aor,Ag2,Ag3,Ag4,AlF,AjX]⟩,⟨[AgN,AK,Bb,T6,Tz,Gn,AA,AN,Fc,An,Az,IC,Jy,IM,Xi,BN,Rg],[1,AhS,Ahf,AhQ,Aha,AlC,Ag1,AhV,AlC,Aor,0x9c9aece04386beef6d35ac0,0x91b5a0a6cf0a5ae57efe20,Ag2,Ag3,Ag4,-0x21196f45fcf449d0fd1c000,0x1619f2989d3164a6f4b0dec]⟩]
theorem Aph:WidePrice73.allOkay73 17 Apg=true:=by decide +kernel
@[reducible] def Api:_L:=[⟨[AfZ,Ac,Az,Af,Au,Cj,An,Ao,Av,D2,AB,Be,A2,UK,Ar,Af4,PI,OO,DR],[15,Ajz,Aiy,Aiz,AhY,0x682b7c915d0d7dbca719818a9f6818,Ai5,AiA,AhP,Aio,AhN,AhZ,Ah0,Ah2,0x21411195a9c1025dbdc212a97ef04d,Ah1,0x2ee61fa354e92d53543e2cc2810198,0x7c090aa4e72f767cc2a1c091c0c980,0x40ebdc358cb02cff0a8cc35ab3f8efa]⟩,⟨[AfZ,D2,Ac,Co,Az,Ck,Af,Ao,Ap,Ay,Ax,Bh,Af5,An,AB,PN,Af6,Bf,DR],[3,Ahe,0x5e729db1f04d184d0e8ab21b29e340,AkR,Ain,AmE,0x57212affc541acf4533c2fa49a85ec,0x23170ee394c0ac681e39f348c512ec,Ahr,0x290ad2b0fad45b119433363b4cf690,0x476d69f47df7c0c4412dce0c711544,0xba962df51cf64de6f29c6f748f234,Ahc,0xcc216e3d770515cc0c2c7ce411d3bc,Ahn,Ahb,Ahd,0x62470ed9806f68037b1f7c659c2150,0xa1ba077d4c0f682f1c1128233d957a]⟩,⟨[AfZ,D2,Ac,Co,Az,Ck,Af,Ao,Ap,Av,Ax,Bh,UJ,An,PN,AB,Af4,Bf,DR],[1,Ag8,0x2b5a0f2e4fee2b50574bd16019c3c0,AkH,AmF,0xd9cd0ca86ca3e47527133330cd94b,0x22fa50f96c5575ecc4f83037b968a4,0x11a19cf006d52068b34cc6c3c797a4,Ahw,0x132d9dd2559158c0b0e025fcd629f0,0x309ba12ea496d4c701b7e2bd10a6c,0x1a40559fefc619736a15540640cacc,Ag7,0x3b2440c8e7cd02305b8df920126c94,Ag5,Ahk,Ag6,AmG,0x47b6751643c3d78c5a5cc3b8fb907e]⟩]
theorem Apj:WidePrice73.allOkay73 18 Api=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower.Pay73J4
open ProximityPrize.SubmissionBinaryLower.Pay73J4
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f11 → q11
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → q3
open ProximityPrize.SubmissionBinaryLower.FQ renaming f4 → q4
open ProximityPrize.SubmissionBinaryLower.FQ renaming f5 → q5
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7 → q7
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → q8
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → q9
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f14 → w14
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f15 → w15
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f16 → w16
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f17 → w17
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f18 → w18
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G64Pay73psix265a0n0SB:MixRules62 .psi 64 ⟨891575183270400607817425088096504192,801507020652861986981519752392226944,-773298843841250628586720343577727744,138134837536962151191379188402163080,563240423855310648747056998315955800,-701375261392272799938436186718118880,-123988666790143485335893869835831096,0,26872192284799433427207208519228242,773298843841250628586720343577727744,18671192203362466189302687700059584,26084753813521092470349343110377360,-299260169724106443339440744338840364,0,27745244165088214307818377498573515,0,14311737676920094346154774254083968⟩ 9912258995245456165462377676298432:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have x:=h.q.hv.1
  have y:=h.q.hr
  have d:=h.q.he.1
  have u0:=h.limit
  have u3:=h.pay.pole.1
  have u5:=h.q.hv.2
  have u6:=hz.hw
  have u8:=h.q.hi
  have v2:=h.q.he.2
  have v3:=h.pay.pos
  have v6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨l,o,y0,i1⟩|⟨l,o⟩|⟨l,o⟩|⟨l,o⟩|⟨l,o⟩
  ·have mixZ:=rootZero73 (by decide) l mix (by decide)
   obtain ⟨c0,m,k0,p0⟩:=mixZ
   exact w14 AoX 0 J l re erz ezr n h.bi u8 v3 u3 x o i1 p0
  ·have mixZ:=rootOne73 (by decide) l mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨c0,m⟩:=mixZ
   rcases h.fix with j|⟨j,g0,l0⟩
   ·rcases h.noGPay with a0|⟨a0,j0⟩|a0
    ·exact w15 AoZ 13 J x ez az u6 n h.bi a0 u5 v3 j ut t o m l
    ·exact q1 Afw 0 a0 j
    ·rcases h.zeros60 with ⟨e0,s0⟩|⟨e0,s0⟩|⟨e0,s0,z0,q0⟩|⟨e0,s0,z0,q0⟩|⟨e0,s0,z0,q0⟩|⟨e0,s0,z0,q0⟩|⟨e0,s0,z0,q0⟩
     ·exact q1 Afw 0 e0 j
     ·exact w15 AoZ 14 J a0 u0 ez ezr u3 n h.bi s0 v2 re t o m u8 l
     ·rcases h.zero67plus with s|s|s|s|⟨s,t0⟩|s|s|s;exact q1 Afw 0 s j;exact q3 AfA 1 s s0;exact w15 AoZ 15 J q0 ezr x erz n h.bi u6 z0 u3 un t o m s l;exact w15 AoZ 16 J s erz u5 n h.bi u6 y d j ut t o m u0 l;exact w15 AoZ 17 J s y erz n h.bi ezr u0 t0 u3 un t o m x l;exact w15 AoZ 18 J s u5 x ezr j n h.bi erz d z0 ut t o m l;exact w15 AoZ 19 J s u5 y n h.bi d erz x ezr ut t o m u0 l;exact w15 AoZ 20 J s y u0 erz u5 n h.bi d x ut t o m ezr l
     ·rcases h.zero66 with s|s|s|s;exact q1 Afw 0 s j;exact q3 AfA 0 s0 s;rcases h.alignedZero73 e0 s0 with ⟨f0,alignedPay⟩|⟨⟨f0,x0⟩,alignedPay⟩|⟨f0,alignedPay⟩|⟨f0,alignedPay⟩|⟨f0,alignedPay⟩;rcases alignedPay with i0|i0;exact w15 AoZ 21 J q0 y d erz n h.bi ezr f0 u3 x t o m i0 l;exact w15 AoZ 22 J i0 erz y ez n h.bi d j x ut t o m u0 l;rcases alignedPay with i0|⟨i0,e1⟩;exact w15 AoZ 23 J q0 x0 d y n h.bi ezr erz u3 x t o m i0 l;exact w15 AoZ 24 J u0 e1 j y n h.bi d erz x ut t o m ez l;exact w15 AoZ 25 J q0 f0 d n h.bi j u5 erz x ut t o m y l;rcases alignedPay with i0|i0;exact w15 AoZ 26 J f0 y d erz n h.bi ezr q0 u3 x t o m i0 l;exact w15 AoZ 27 J i0 erz u5 n h.bi x u0 d ezr ut t o m y l;rcases alignedPay with i0|i0;exact w15 AoZ 28 J f0 y q0 d n h.bi ezr erz u3 x t o m i0 l;exact w15 AoZ 29 J i0 d u0 erz n h.bi j u5 x ut t o m y l;rcases h.zero67 with f0|f0|f0|⟨f0,x0⟩|f0|f0|f0;exact q1 Afw 0 f0 j;exact q3 AfA 0 s0 f0;exact w15 AoZ 30 J q0 erz d z0 u8 n h.bi s f0 j ut t o m l;exact w15 AoZ 31 J q0 x0 s x y n h.bi d ezr ut t o m erz l;exact w15 Ao1 0 J q0 f0 s y n h.bi d x ezr ut t o m erz l;exact w15 Ao1 1 J f0 s ezr x n h.bi q0 d u3 re t o m erz l;exact w15 Ao1 2 J f0 s u8 x z0 n h.bi j y ut t o m erz l
     ·exact w15 Ao1 3 J q0 j ez y z0 n h.bi erz x d ut t o m l
     ·rcases h.neg hz with s|⟨s,t0⟩
      ·rcases h.vCases with f0|⟨f0,x0,t1,u1,v1,c2⟩
       ·rcases h.alignedZero73 e0 s0 with ⟨i0,alignedPay⟩|⟨⟨i0,e1⟩,alignedPay⟩|⟨i0,alignedPay⟩|⟨i0,alignedPay⟩|⟨i0,alignedPay⟩;rcases alignedPay with m0|m0;exact w15 Ao1 4 J q0 u6 ut d n h.bi i0 y j erz t o m m0 l;exact w15 Ao1 5 J u0 m0 x u5 n h.bi d y j ut t o m erz l;rcases alignedPay with m0|⟨m0,f1⟩;exact w15 Ao1 6 J e1 y i0 d n h.bi ezr erz u3 x t o m m0 l;exact w15 AoZ 0 J f1 u0 y d n h.bi ezr erz u3 x t o m u5 l;exact w15 Ao1 7 J q0 i0 x u6 n h.bi erz y j ut t o m u5 l;rcases alignedPay with m0|m0;exact w15 Ao1 8 J i0 y d erz n h.bi ezr q0 u3 x t o m m0 l;exact w15 Ao1 9 J m0 u6 x y n h.bi erz u0 j ut t o m u5 l;rcases alignedPay with m0|m0;exact w15 Ao1 10 J i0 y d erz n h.bi ezr q0 u3 x t o m m0 l;exact w15 Ao1 11 J m0 u6 x y n h.bi erz u0 j ut t o m u5 l
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv f0
        exact w15 Ao1 12 J q0 ez u8 n h.bi av vr s j ut t o m x0 l
      ·rcases h.zero67 with f0|f0|f0|⟨f0,x0⟩|f0|f0|f0;exact q1 Afw 1 j f0;exact q3 AfA 1 f0 s0;exact w15 Ao1 13 J ezr u3 u8 y d n h.bi f0 un s u0 t o m l;exact w15 Ao1 14 J re x0 ezr u0 n h.bi s u8 d u3 un t o m l;exact w15 Ao1 15 J y f0 d s n h.bi av u8 ezr u3 un t o m l;exact w15 Ao1 16 J f0 ezr u8 s n h.bi u0 re d u3 un t o m l;exact w15 Ao1 17 J f0 ezr u8 s n h.bi u0 re d u3 un t o m l
     ·rcases h.alignedZero73 e0 s0 with ⟨s,alignedPay⟩|⟨⟨s,t0⟩,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩;rcases alignedPay with f0|f0;exact w15 Ao1 18 J q0 ut d n h.bi y s u6 j erz t o m f0 l;exact w15 Ao1 19 J u0 f0 erz ez n h.bi x y j ut t o m d l;rcases alignedPay with f0|⟨f0,x0⟩;exact w15 Ao1 20 J q0 t0 y d n h.bi ezr erz u3 x t o m f0 l;exact w15 AoZ 0 J x0 u0 y d n h.bi ezr erz u3 x t o m u5 l;exact w15 Ao1 21 J q0 s x u6 n h.bi erz y j ut t o m u5 l;rcases alignedPay with f0|f0;exact w15 Ao1 22 J s erz d y n h.bi ezr q0 u3 x t o m f0 l;exact w15 Ao1 23 J f0 y x u6 n h.bi erz u0 j ut t o m u5 l;rcases alignedPay with f0|f0;exact w15 Ao1 24 J s erz d y n h.bi ezr q0 u3 x t o m f0 l;exact w15 Ao1 25 J f0 y u5 u6 n h.bi erz u0 j ut t o m x l
   ·rcases h.cash67 with a0|⟨a0,j0⟩;exact q1 Afw 0 j a0;rcases splitGap53 h.modT (by decide) (34) with e0|e0;rcases step53 k (15) with s|s;exact w15 Ao1 26 J x e0 ezr n h.bi erz j0 s av u6 t o m y l;exact w15 Ao1 27 J v6 s x ezr n h.bi av j0 erz u6 un t o m l;exact w15 Ao1 28 J un d x u5 n h.bi h.q.ha l erz v6 t o m ezr e0
  ·have mixZ:=pickZero73_2 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨c0,m⟩
   ·rcases h.fix with j|⟨j,g0,l0⟩;rcases h.zeros60 with ⟨a0,j0⟩|⟨a0,j0⟩|⟨a0,j0,r0,n0⟩|⟨a0,j0,r0,n0⟩|⟨a0,j0,r0,n0⟩|⟨a0,j0,r0,n0⟩|⟨a0,j0,r0,n0⟩;exact q1 Afw 0 a0 j;exact w15 Ao1 29 J rb u0 ez y u5 n h.bi j0 j ut t o m x l;exact w15 Ao1 30 J n0 erz x u5 n h.bi u6 y j ut t o m u0 l;exact w15 Ao1 31 J n0 ezr ez erz n h.bi u8 un u3 re t o m u0 l;exact w15 Ao3 0 J n0 j ez y r0 n h.bi erz x d ut t o m l;exact w15 Ao3 1 J n0 rb ez ezr v2 n h.bi u0 j ut t o m u8 l;exact w15 Ao3 2 J n0 rb ez ezr v2 n h.bi u0 u3 ut t o m u8 l;rcases h.cash67 with a0|⟨a0,j0⟩;exact q1 Afw 0 j a0;exact w15 Ao3 3 J v6 u6 y u5 ezr n h.bi erz j0 x av t o m l
  ·have mixZ:=pickZero73_3 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨c0,m⟩
   ·rcases h.noGPay with j|⟨j,g0⟩|j;exact q8 AoR 0 h.so u6 d az j h.b0 x u5 l;rcases h.cash67 with a0|⟨a0,j0⟩;exact q1 Afw 0 j a0;exact w15 Ao3 4 J v6 u6 y u5 ezr n h.bi erz j0 x av t o m l;exact w15 Ao3 5 J j y ez az u6 n h.bi erz x ut t o m ezr l
  ·have mixZ:=pickZero73_4 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨c0,m,k0⟩|⟨c0,m,k0⟩|⟨c0,m⟩;exact w14 AoX 1 J ez kwz n h.bi u8 uk v3 uv ut t o k0 v2 l;exact w14 AoX 2 J ez kwz n h.bi u8 uk v3 uv ut t o k0 v2 l;exact w14 AoX 3 J ez kwz n h.bi u8 uk v3 uv ut t o m v2 c0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hL
  have x:=h.q.hc
  have y:=h.q.hi
  have u0:=h.q.he.2
  have u3:=h.q.hK
  have u4:=h.q.hv.1
  have u5:=h.pay.floor
  have u6:=h.q.hv.2
  have u7:=h.pay.pos
  have u8:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨l,o⟩|⟨l,o⟩|⟨l,o,y0⟩|⟨l,o,y0⟩|⟨l,o⟩
  ·obtain ⟨c0,m⟩:=jointFarLeft73 mix l
   rcases h.cash67 with j|⟨j,g0⟩;rcases hf with n|n;rcases splitGap53 h.q.hp (by decide) (63) with d|d;rcases step53 p (2509) with s|s;rcases splitMultiple53 hb0 (by decide) (-49) with f0|f0;exact q8 AfM 4 u5 u0 u3 h.q.ha u4 d u6 s f0;exact w16 Ao9 0 J u3 n u0 u5 d x h.bi av u6 f0 j ut t o m hg;rcases step53 w (-646) with f0|f0;rcases splitMultiple53 hb0 (by decide) (-49) with i0|i0;exact w15 Ao3 6 J lf x u6 u3 d n h.bi u4 cm j uk t o m i0;exact w15 Ao3 7 J u4 n ie lf ut u6 x h.bi i0 hg f0 j t o m;rcases splitMultiple53 hb0 (by decide) (-49) with i0|i0;exact q6 AfG 22 u0 u4 d f0 u3 u6 i0;exact w15 Ao3 8 J u3 n u0 i0 d x h.bi u6 hg j ut t o m s;exact w16 Ao9 1 J av cm j u0 ie n h.bi u5 y lf u3 ut t o m d;exact w16 Ao9 2 J l n u8 h.so h.q.ha x h.b0 y av u7 u4 ut t o m hg;rcases hf with n|n;exact w16 Ao9 3 J ie n g0 h.so u0 x h.bi av u7 y u3 t o m uk hg;exact w16 Ao9 4 J u4 n u8 l h.so j x h.b0 av u7 y un t o m hg
  ·obtain ⟨c0,m,k0⟩:=jointFarOne73 mix l (by decide)
   rcases hf with j|j;exact w15 Ao3 9 J h.so l y x h.bi ie j u7 uv ut t o k0 u8 hg;exact w16 Ao9 5 J h.so l u8 u4 y x h.b0 av j u7 h.pay.pole.1 un t o k0 hg
  ·rcases jointFarTwo73 mix l hp (by decide) with ⟨c0,m,k0⟩|⟨c0,m⟩;exact w15 Ao3 10 J u7 h.so ie her gr h.bi u8 y uv ut m y0 k0 x l;exact w16 Ao9 6 J hw u5 ie u0 her gr h.bi av cm y uv ut t y0 m c0
  ·obtain ⟨c0,m⟩:=jointFarRest73 mix l (by decide) (by decide)
   exact w16 Ao9 7 J hw u5 ie av u0 her gr h.bi ut cm uv y t y0 m l
  ·obtain ⟨c0,m⟩:=jointFarRest73 mix l (by decide) (by decide)
   exact w16 Ao9 8 J hw u5 ie av u0 her gr h.bi uv cm y ut t o m l
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hi
  have n:=h.pay.pos
  have s:=h.q.he.1
  have o:=h.q.ha
  have d:=h.q.hc
  have u0:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨l,x⟩:=mixCell
    rcases nu with j|j;exact w17 Aph 0 J hk s h.so o j d h.b0 u0 m n av ut l wax1 x lmu hg;exact w16 Ao9 9 J h.so hk m j d h.bi ie n uv ut l wax1 x lmu s hg
   ·obtain ⟨l,x,k0,p0⟩:=mixCell
    rcases nu with j|j;exact w17 Aph 1 J hk s h.so o j d h.b0 u0 m n av ut wax3 l hg p0 wax1;exact w16 Ao9 10 J h.so hk m j d h.bi ie n uv ut wax3 l hg p0 s wax1
   ·obtain ⟨l,x,k0,p0⟩:=mixCell
    rcases nu with j|j;exact w17 Aph 2 J hk s h.so o l d h.b0 u0 m n av ut hg j p0 lmu wax3;exact w16 Ao9 11 J h.so hk m l d h.bi ie n uv ut hg j p0 lmu s wax3
   ·obtain ⟨l,x,k0⟩:=mixCell
    exact w15 Ao3 11 J ur re hk ie g0x0 h.bi h.so m n ue ut cm k0 wax0 wax2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with l|l;rcases nu with j|j;exact w18 Apj 0 J hk s h.so o l m h.b0 u0 cm n av ut y2 hL y lmu2 j g0x0;exact w18 Apj 1 J cm hk j s l h.so h.b0 h.pay.pole.1 un h.q.hr o y m n lmu2 y2 av g0x0;rcases nu with j|j;exact w18 Apj 2 J cm hk l s j h.so h.b0 h.pay.pole.1 u0 h.q.hr o y2 m lmu n y av g0x0;exact w17 Aph 3 J h.so hk m l ie h.bi cm n uv ut y2 rv y lmu2 j ur g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.hv.1
  have u3:=h.q.hL
  have u6:=h.q.hv.2
  have u7:=h.q.he.1
  have u8:=h.q.hi
  have u9:=h.q.he.2
  have v2:=h.pay.floor
  have v3:=h.pay.pos
  have v4:=high.w2
  have v5:=h.q.ha
  have v8:=h.q.hc
  have y3:=high.w5
  have y4:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have paired:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact q8 AfK 13 hw l h.b0 u6 m h.so v5 wax0 hg
   ·exact q8 AfK 14 m v5 u6 wax0 h.b0 hw h.so l hg
   ·obtain ⟨c0,d0,k0⟩:=mixCell
    exact w16 Ao9 12 J hw m ut av ie h.so v8 h.b0 v5 hg l v3 wax1 wax2 k0 wax0
   ·obtain ⟨c0,d0⟩:=mixCell
    rcases step53 r (57) with j|j;exact w16 Ao9 13 J ie l m v5 h.so v8 h.b0 j hg v3 av ut u3 wax1 d0 wax0;rcases h.vCases with x|⟨x,j0,r0,n0,c1,d1⟩;rcases h.uCases with o|⟨o,s0,z0,q0,o1⟩;rcases step53 k (35) with s|s;exact w15 Ao3 12 J v3 m h.so o s j g0x0 h.b0 ie cm ut u3 wax1 d0 wax0;exact w15 Ao3 13 J cm j u8 o v3 g0x0 h.bi s x wax0 ut u3 wax1 d0 ie;exact w16 Ao9 14 J u8 h.so s0 x wax0 v8 h.b0 v3 z0 hg l um u3 wax1 d0 u7;exact w16 Ao9 15 J av h.so hg x u8 v3 v8 h.b0 j0 wax0 l ut u3 wax1 d0 ie
   ·obtain ⟨c0,d0,k0,p0⟩:=mixCell
    exact w16 Ao9 16 J u7 l h.b0 h.so la u8 v8 av v3 hg m ut wax1 wax3 p0 wax0
   ·obtain ⟨c0,d0,k0⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with j|j;rcases step53 r (44) with x|x;exact q8 AfK 15 u6 m h.so x v5 l h.b0 hg wax0;exact w16 Ao9 17 J la l x j av v8 h.b0 v5 hg v3 y4 m u3 wax2 k0 wax0;exact w16 Ao9 18 J j l ie g0x0 cm h.b0 v3 u7 u8 av ut u3 wax2 k0 h.so wax0
   ·obtain ⟨c0,d0,k0,_⟩:=mixCell
    rcases h.mains60 high with ⟨j,n⟩|⟨j,n,l0,d⟩|⟨j,n,l0,d⟩|⟨j,n,l0,d,a1⟩|⟨j,n,l0,d,a1⟩
    ·rcases h.cash67 with x|⟨x,j0⟩
     ·exact q1 Afw 0 j x
     ·rcases splitGap53 h.q.hp (by decide) (21) with o|o
      ·rcases splitGap53 h.modT (by decide) (23) with s|s;rcases step53 r (42) with f0|f0;exact q6 AfG 14 ie hg v5 m lm f0 u6;rcases h.vCases with t|⟨t,e1,d2,e2,w1,f2⟩;rcases h.uCases with m0|⟨m0,f1,j1,p1,g1⟩;rcases step53 k (53) with o0|o0;exact w16 Ao9 19 J t cm o0 f0 lm g0x0 h.bi s j0 l o m0 wax1 wax2 k0 wax0;exact w16 Ao9 20 J s u8 o wax0 t g0x0 h.bi v5 j0 l o0 av wax1 wax2 k0 cm;exact q6 AfG 15 u6 hg o lm m j1 u9;exact q1 Afw 0 j w1;rcases step53 p (27) with f0|f0;rcases step53 r (42) with t|t;exact q6 AfG 16 m v5 t hg lm u6 ie;rcases h.vCases with m0|⟨m0,f1,j1,p1,g1,x1⟩;rcases h.uCases with o0|⟨o0,y1,k1,z1,a2⟩;rcases step53 T (99) with b1|b1;rcases splitGap53 h.modT (by decide) (24) with u0|u0;exact q11 AoV 0 t u0 ie l lm g0x0 m j0 f0 un o wax0;exact q2 AoH 0 u0 b1 un;rcases step53 k (52) with u0|u0;exact q8 AfK 16 u6 ie lm g0x0 m u0 l wax0;rcases step53 b (0) with v0|v0;rcases step53 i (0) with w0|w0;exact q8 AoR 1 f0 y3 l g0x0 w0 o v2 wax0 u0;exact w16 Ao9 21 J w0 cm ie l u0 m0 g0x0 v0 wax0 j0 v2 t wax1 wax2 k0 o0;exact w16 Ao9 22 J u6 cm ie l u0 h.bi g0x0 wax0 v0 j0 v2 t wax1 wax2 k0 o0;exact q6 AfG 17 k1 hg u9 lm u6 o m;exact q2 Afy 16 g1 s un;rcases step53 r (42) with t|t;exact q6 AoN 0 hg ie u6 v5 lm t m;rcases h.vCases with m0|⟨m0,f1,j1,p1,g1,x1⟩;rcases h.uCases with o0|⟨o0,y1,k1,z1,a2⟩;rcases step53 T (96) with b1|b1;rcases step53 p (30) with u0|u0;rcases step53 b (0) with v0|v0;rcases step53 i (0) with w0|w0;exact q8 AoR 2 o w0 u0 lm g0x0 t l v2 wax0;exact w16 Ao9 23 J f0 s ie w0 g0x0 v0 u6 lm t cm o0 wax1 wax2 k0 l wax0;rcases step53 k (52) with w0|w0;exact q8 AfM 5 u6 lm g0x0 w0 m l ie wax0;exact q11 AoV 1 u0 b1 v0 h.bi l g0x0 u9 j0 w0 un o wax0;rcases step53 b (0) with v0|v0;rcases step53 i (0) with w0|w0;rcases step53 k (53) with l1|l1;exact q7 AfI 7 l o l1 w0 lm g0x0 t wax0;exact w16 Ao9 24 J cm s l u8 m0 g0x0 h.bi o0 t v2 l1 wax1 wax2 k0 o wax0;exact w16 Ao9 25 J u0 s ie w0 g0x0 v0 u6 lm t l o0 wax1 wax2 k0 cm wax0;exact w16 Ao9 26 J u0 s v0 h.bi l g0x0 ie u6 lm t o0 wax1 wax2 k0 cm wax0;rcases step53 b (0) with u0|u0;rcases step53 i (0) with v0|v0;rcases step53 k (53) with w0|w0;exact q7 AoP 0 w0 l lm g0x0 o t v0 wax0;exact w16 Ao9 27 J cm m0 l u8 o0 g0x0 h.bi w0 o v2 t wax1 wax2 k0 b1 wax0;exact w16 Ao9 28 J f0 b1 l m0 v0 g0x0 u0 lm t o0 ie wax1 wax2 k0 cm wax0;rcases step53 k (52) with v0|v0;exact q8 AoR 3 u6 m ie lm g0x0 v0 l wax0;exact w16 Ao9 29 J f0 l h.bi m0 cm g0x0 wax0 o0 j0 ie v0 u0 wax1 wax2 k0 t;exact q6 AoN 1 hg u9 lm m k1 u6 o;exact q2 AoH 1 s g1 un
      ·rcases h.vCases with s|⟨s,t0,h1,r1,m1,b2⟩;rcases h.uCases with f0|⟨f0,x0,t1,u1,v1⟩;rcases step53 k (53) with t|t;exact w16 Ao9 30 J m cm t ie l g0x0 h.bi o j0 v2 f0 wax1 wax2 k0 lm wax0;exact w16 Ao9 31 J v2 u8 wax0 l g0x0 h.bi s j0 u7 t f0 wax1 wax2 k0 o cm;rcases step53 k (53) with t|t;rcases splitGap53 (remAeps73 a) (by decide) (1) with m0|m0;exact q9 AfO 8 m t lm l g0x0 ay m0 o ie wax0;rcases step53 r (44) with o0|o0;exact q7 AfI 8 m ie m0 lm ya o0 hg o;exact w16 Apb 0 J uv cm y3 v2 l g0x0 h.bi t j0 ie um wax1 wax2 k0 o0 wax0;exact w16 Apb 1 J v2 u8 wax0 l g0x0 h.bi uv j0 t av f0 wax1 wax2 k0 u7 cm;exact q1 Afw 0 j m1
    ·rcases splitGap53 h.q.hp (by decide) (21) with x|x;rcases step53 r (42) with o|o;exact q7 AfI 1 m u6 n o lm hg l v5;rcases h.vCases with s|⟨s,t0,h1,r1,m1,b2⟩;rcases step53 p (158) with f0|f0;exact q9 AfO 9 d l u6 m g0x0 n u9 f0 x wax0;rcases step53 k (53) with t|t;exact w16 Apb 2 J l x t u6 o g0x0 h.bi cm f0 l0 j ut wax1 wax2 k0 wax0;exact w16 Apb 3 J d x u8 av u9 hg v8 h.bi t l y4 un wax1 wax2 k0 wax0;exact q7 AfI 2 l s x v4 hg u6 t0 u9;exact w16 Apb 4 J d n u8 l0 x g0x0 h.bi cm l j ut wax1 wax2 k0 ie wax0
    ·rcases h.vCases with x|⟨x,j0,r0,n0,c1,d1⟩;rcases step53 b (0) with o|o;rcases step53 i (0) with s|s;rcases step53 k (53) with f0|f0;exact q8 AoR 4 s n g0x0 l lm x f0 wax0;exact w16 Apb 5 J d u8 l v5 f0 g0x0 h.bi x u9 j ut wax1 wax2 k0 cm wax0;exact q3 AoJ 0 s u9 n x;exact q4 AoL 0 h.bi u9 n x o;exact q6 AfG 13 u8 x l0 u9 v4 j0
    ·exact w16 Apb 6 J d lm m l n g0x0 h.bi cm ie u7 j ut wax1 wax2 k0 wax0
    ·exact w16 Apb 7 J d cm u7 n ie l g0x0 h.bi m lm j ut wax1 wax2 k0 wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨c0,d0⟩:=mixCell
     rcases h.mains60 high with ⟨j,n⟩|⟨j,n,l0,d⟩|⟨j,n,l0,d⟩|⟨j,n,l0,d,a1⟩|⟨j,n,l0,d,a1⟩;rcases h.cash67 with x|⟨x,j0⟩;exact q1 Afw 0 j x;rcases splitGap53 h.q.hp (by decide) (21) with o|o;exact w16 Apb 8 J v2 cm av v4 o g0x0 h.bi m j0 lm l ie u3 y7 d0 wax0;exact w16 Apb 9 J v2 cm l ie u8 g0x0 h.bi o j0 av uv u3 y7 d0 lm wax0;exact w16 Apb 10 J d l m n lm u7 g0x0 h.bi cm j ut u3 y7 d0 v4 wax0;exact w16 Apb 11 J d u6 cm y3 v4 g0x0 h.bi u9 j lm ut u3 y7 d0 l wax0;exact w16 Apb 12 J d m cm l n g0x0 h.bi u7 lm j ut u3 y7 d0 ie wax0;exact w16 Apb 13 J d u7 cm n l g0x0 h.bi m lm j ut u3 y7 d0 ie wax0
    ·obtain ⟨c0,d0⟩:=mixCell
     rcases h.mains60 high with ⟨j,n⟩|⟨j,n,l0,d⟩|⟨j,n,l0,d⟩|⟨j,n,l0,d,a1⟩|⟨j,n,l0,d,a1⟩;rcases h.cash67 with x|⟨x,j0⟩;exact q1 Afw 0 j x;exact w16 Apb 14 J v2 cm l ie u8 g0x0 h.bi lm j0 v4 u7 av u3 wax1 d0 ge8;exact w16 Apb 15 J d l v4 n lm u7 g0x0 h.bi cm m j ut u3 wax1 d0 ge8;exact w16 Apb 16 J d u9 cm y3 u6 g0x0 h.bi v4 j lm ut u3 wax1 d0 l ge8;exact w16 Apb 17 J d lm u7 l n g0x0 h.bi m cm j ut u3 wax1 d0 ie ge8;exact w16 Apb 18 J d m cm n u7 g0x0 h.bi l lm j ut u3 wax1 d0 ie ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with c0|⟨c0,d0⟩|c0;exact w16 Apb 19 J av l la g0x1 u8 c0 h.b0 u7 h.so v3 m ut u3 y y2 g0x0;exact w16 Apb 20 J h.so u8 av g0x1 l la h.b0 v3 g0x0 u7 m ut d0 y y2 c0;rcases h.mains60 high with ⟨j,n⟩|⟨j,n,l0,d⟩|⟨j,n,l0,d⟩|⟨j,n,l0,d,a1⟩|⟨j,n,l0,d,a1⟩;rcases h.cash67 with x|⟨x,j0⟩;exact q1 Afw 0 j x;exact w16 Apb 21 J v2 g0x1 u7 ie l g0x0 h.bi lm j0 u8 v4 av u3 y y2 c0;exact w16 Apb 22 J d u7 m g0x1 lm l n h.bi g0x0 j ut u3 y y2 v4 c0;exact w16 Apb 23 J d g0x1 g0x0 y3 u6 h.bi u9 v4 lm j ut u3 y y2 l c0;exact w16 Apb 24 J d lm m l ie n h.bi g0x1 g0x0 u7 j ut u3 y y2 c0;exact w16 Apb 25 J d g0x1 g0x0 u7 l m h.bi ie n lm j ut u3 y y2 c0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with c0|⟨c0,d0,k0⟩|c0;exact w16 Apb 26 J av g0x1 la c0 u8 l h.b0 u7 h.so v3 m ut u3 y y2 g0x0;exact w16 Apb 27 J v3 g0x1 u8 av la l m h.b0 u7 g0x0 y4 h.so d0 y y2 c0;exact w16 Apb 28 J c0 g0x0 m lm ie l v2 h.bi u9 cm v4 av ut u3 y y2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,psiSpec] at y2
   exact w16 Apb 29 J av l u7 v4 g0x1 lm h.bi u8 h.so v3 y4 un u3 y y2 g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G32Pay73skipx252a0n0SB:MixRules62 .skip 32 ⟨3297687331909360588969451136,3297687331909360588969451136,-5898310685107628602897352064,598910973725664814630120208,2350244368828149486818555824,-2949155342553814301448676032,-749657815183310835617470384,0,333228165618609309934891216,5898310685107628602897352064,80029327682241932560054272,117900348817588561360794240,-1104317287239461175327752672,0,86191401389950028096441960,2919884197939389348948247,83421336565093654988348899⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have t:=h.q.hX
  have y:=h.q.he.1
  have d:=h.q.hv.2
  have u0:=h.q.hr
  have u3:=h.limit
  have u6:=h.pay.pole.1
  have u7:=h.q.hv.1
  have u9:=hz.hw
  have v0:=h.q.hi
  have v3:=h.pay.pos
  have v6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨l,o,y0,i1⟩|⟨l,o⟩|⟨l,o⟩|⟨l,o⟩|⟨l,o⟩
  ·exact w14 AoX 4 J l erz ezr m v0 v3 u6 un o y0 i1
  ·rcases h.noGPay with c0|⟨c0,d0⟩|c0
   ·rcases h.zeros60 with ⟨j,g0⟩|⟨j,g0⟩|⟨j,g0,l0,h0⟩|⟨j,g0,l0,h0⟩|⟨j,g0,l0,h0⟩|⟨j,g0,l0,h0⟩|⟨j,g0,l0,h0⟩
    ·rcases h.cash67 with x|⟨x,j0⟩;exact q1 Afw 1 x j;exact w15 Ao3 14 J ezr u0 y az c0 m u9 j0 erz n t o v3 l
    ·exact w15 Ao3 15 J u7 h.so u3 d m h.b0 g0 v3 j ut n t o c0 l
    ·rcases h.zero67plus with x|x|x|x|⟨x,j0⟩|x|x|x;exact q1 Afw 0 x j;exact q3 AfA 1 x g0;exact w15 AoZ 1 J h0 ezr y erz m u9 l0 u6 un n t o x l;exact w15 AoZ 2 J x erz d m u9 y j ut n t o u3 l;exact w15 Ao3 16 J u3 d u7 m ezr erz j0 u0 ut n t o y l;exact w15 AoZ 3 J x d u7 ezr erz m y l0 j ut n t o l;exact w15 Ao3 17 J x erz ezr u3 m y u6 d n t o u7 l;exact w15 Ao3 18 J x erz ezr u3 m y u7 u6 n t o d l
    ·rcases h.vCases with x|⟨x,j0,r0,n0,c1,d1⟩
     ·rcases h.zero66 with e0|e0|e0|e0;exact q1 Afw 0 e0 j;exact q3 AfA 0 g0 e0;rcases h.zero67plus with s|s|s|s|⟨s,t0⟩|s|s|s;exact q1 Afw 0 s j;exact q3 AfA 0 g0 s;exact w15 Ao3 19 J h0 u0 u6 m ezr erz un c0 y n t o s l;exact w15 Ao3 20 J s u9 u3 ut m d j erz n t o y l;exact w15 Ao3 21 J u3 t0 d y m ezr erz j ut n t o u0 l;exact w15 Ao3 22 J s y h0 u0 m x erz j ut n t o d l;exact w15 Ao3 23 J s y erz u0 m ezr u3 j ut n t o d l;exact w15 Ao3 24 J s y u3 u0 m ezr erz j ut n t o d l;exact w15 Ao3 25 J h0 e0 ez c0 m d l0 x j ut n t o l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
      exact q7 AfI 9 vr y c0 l0 x d vw l
    ·exact w15 AoZ 4 J h0 d ez u7 m erz l0 j ut n t o u0 l
    ·rcases h.vCases with x|⟨x,j0,r0,n0,c1,d1⟩
     ·rcases h.alignedZero73 j g0 with ⟨e0,alignedPay⟩|⟨⟨e0,s0⟩,alignedPay⟩|⟨e0,alignedPay⟩|⟨e0,alignedPay⟩|⟨e0,alignedPay⟩;rcases alignedPay with s|s;exact w15 Ao3 26 J h0 e0 re s m ezr x c0 ut n t o u0 l;exact w15 Ao3 27 J s y u7 u3 m j erz ut n t o d l;rcases alignedPay with s|⟨s,t0⟩;exact w15 Ao3 28 J h0 s c0 e0 y m ezr u6 un n t o u0 l;exact w15 Ao3 29 J erz d u3 y m ezr t0 u0 u7 n t o ut l;exact w15 AoZ 5 J h0 e0 y ezr m erz d u0 j ut n t o l;rcases alignedPay with s|s;exact w15 Ao3 30 J h0 e0 y u0 m ezr c0 u6 un n t o s l;exact w15 AoZ 6 J s ezr y d m erz u3 u0 j ut n t o l;rcases alignedPay with s|s;exact w15 Ao3 31 J h0 e0 u6 un m y c0 ezr u0 n t o s l;exact w15 AoZ 7 J s ezr d m erz u3 u0 j ut n t o y l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
      exact q7 AfI 10 vw y c0 x vr l0 d l
    ·rcases h.vCases with x|⟨x,j0,r0,n0,c1,d1⟩
     ·rcases h.zero66 with e0|e0|e0|e0;exact q1 Afw 0 e0 j;exact q3 AfA 0 g0 e0;rcases h.alignedZero73 j g0 with ⟨s,alignedPay⟩|⟨⟨s,t0⟩,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩;rcases alignedPay with f0|f0;exact w15 Ao5 0 J h0 erz f0 x m ut re c0 ezr n t o u0 l;exact w15 Ao5 1 J f0 ut u3 m j erz u7 y n t o d l;rcases alignedPay with f0|⟨f0,x0⟩;exact w15 Ao5 2 J h0 erz u0 y m ezr c0 u6 un n t o f0 l;exact w15 Ao5 3 J x0 ut u3 y m ezr d u0 u7 n t o erz l;exact w15 AoZ 8 J h0 s y m erz d u0 j ut n t o u9 l;rcases alignedPay with f0|f0;exact w15 AoZ 9 J h0 erz y u0 m ezr c0 u6 un n t o f0 l;exact w15 AoZ 10 J u3 f0 y m erz d u0 j ut n t o ezr l;rcases alignedPay with f0|f0;exact w15 AoZ 9 J h0 erz y u0 m ezr c0 u6 un n t o f0 l;exact w15 AoZ 11 J u3 f0 y m erz d u0 j ut n t o ezr l;exact w15 Ao5 4 J h0 ez l0 c0 m x e0 erz j ut n t o l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
      exact q7 AfI 11 y c0 x vr vw l0 d l
   ·rcases h.cash67 with j|⟨j,g0⟩;exact q1 Afw 1 j c0;exact w15 Ao5 5 J v6 u0 y ezr m u9 g0 erz v3 n t o av l
   ·rcases h.zeros60 with ⟨j,g0⟩|⟨j,g0⟩|⟨j,g0,l0,h0⟩|⟨j,g0,l0,h0⟩|⟨j,g0,l0,h0⟩|⟨j,g0,l0,h0⟩|⟨j,g0,l0,h0⟩
    ·rcases h.cash67 with x|⟨x,j0⟩;exact q1 Afw 1 x j;exact w15 Ao5 6 J c0 ezr u7 az m u9 j0 erz d n t o av l
    ·exact w15 Ao5 7 J c0 u3 ez ezr d m g0 u6 n t o v0 l
    ·rcases h.zero67plus with x|x|x|x|⟨x,j0⟩|x|x|x;exact q1 Afw 0 x j;exact q3 AfA 0 g0 x;exact w15 AoZ 1 J h0 ezr y erz m u9 l0 u6 un n t o x l;exact w15 AoZ 2 J x erz d m u9 y j ut n t o u3 l;exact w15 Ao5 8 J x erz d m u6 u3 j0 ezr un n t o y l;exact w15 AoZ 3 J x d u7 ezr erz m y l0 j ut n t o l;exact w15 Ao5 9 J x d u6 m y u7 erz ezr n t o u3 l;exact w15 Ao5 10 J x d u3 erz u7 m y u6 n t o ezr l
    ·rcases h.vCases with x|⟨x,j0,r0,n0,c1,d1⟩
     ·rcases h.zero66 with e0|e0|e0|e0;exact q1 Afw 0 e0 j;exact q3 AfA 0 g0 e0;rcases h.zero67plus with s|s|s|s|⟨s,t0⟩|s|s|s;exact q1 Afw 0 s j;exact q3 AfA 0 g0 s;rcases h.zero67 with f0|f0|f0|⟨f0,x0⟩|f0|f0|f0;exact q1 Afw 0 f0 j;exact q3 AfA 1 f0 g0;exact w15 Ao5 11 J h0 u0 y erz m ezr f0 u6 u7 n t o s l;exact w15 Ao5 12 J h0 x0 y u0 m ezr erz u6 un n t o s l;exact w15 Ao5 13 J h0 f0 y u0 m ezr erz u6 un n t o s l;exact w15 Ao5 14 J f0 u0 y erz m ezr h0 u6 un n t o s l;exact w15 Ao5 15 J f0 y h0 u0 m ezr erz u6 un n t o s l;exact w15 Ao5 16 J s u7 y m erz u3 j ut n t o d l;exact w15 Ao5 17 J u3 t0 erz y m ezr d j ut n t o u0 l;exact w15 Ao5 18 J s erz y h0 m ezr d u7 ut n t o u0 l;exact w15 Ao5 19 J s erz y d m ezr u3 j ut n t o u0 l;exact w15 Ao5 20 J s y u3 erz m ezr d j ut n t o u0 l;exact w15 Ao5 21 J h0 e0 h.q.he.2 erz m x v0 j ut n t o re l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
      exact w15 Ao5 22 J h0 vr ez erz m v0 d uv ut n t o j0 l
    ·exact w15 AoZ 4 J h0 d ez u7 m erz l0 j ut n t o u0 l
    ·rcases h.vCases with x|⟨x,j0,r0,n0,c1,d1⟩
     ·rcases h.alignedZero73 j g0 with ⟨e0,alignedPay⟩|⟨⟨e0,s0⟩,alignedPay⟩|⟨e0,alignedPay⟩|⟨e0,alignedPay⟩|⟨e0,alignedPay⟩;rcases alignedPay with s|s;exact w15 Ao5 23 J h0 ezr ut y m e0 u0 j erz n t o s l;exact w15 AoZ 12 J s u3 ez y m u7 erz j ut n t o l;rcases alignedPay with s|⟨s,t0⟩;exact w15 Ao5 24 J s s0 u0 e0 erz m ezr u6 un n t o y l;exact w15 Ao5 25 J d t0 u3 erz m ezr u6 u7 n t o y l;exact w15 AoZ 5 J h0 e0 y ezr m erz d u0 j ut n t o l;rcases alignedPay with s|s;exact w15 Ao5 26 J h0 e0 y u0 m ezr erz u6 un n t o s l;exact w15 AoZ 6 J s ezr y d m erz u3 u0 j ut n t o l;rcases alignedPay with s|s;exact w15 Ao5 27 J h0 e0 u6 un m y erz ezr u0 n t o s l;exact w15 AoZ 7 J s ezr d m erz u3 u0 j ut n t o y l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
      exact w15 Ao5 28 J h0 c0 ez d m v0 vr uv ut n t o j0 l
    ·rcases h.vCases with x|⟨x,j0,r0,n0,c1,d1⟩
     ·rcases h.alignedZero73 j g0 with ⟨e0,alignedPay⟩|⟨⟨e0,s0⟩,alignedPay⟩|⟨e0,alignedPay⟩|⟨e0,alignedPay⟩|⟨e0,alignedPay⟩;rcases alignedPay with s|s;exact w15 Ao5 29 J h0 ezr ut y m e0 u0 j erz n t o s l;exact w15 AoZ 12 J s u3 ez y m u7 erz j ut n t o l;rcases alignedPay with s|⟨s,t0⟩;exact w15 Ao5 30 J h0 s0 u0 y m ezr erz u6 un n t o s l;exact w15 Ao5 31 J t0 u3 y m ezr erz u6 u7 n t o d l;exact w15 AoZ 8 J h0 e0 y m erz d u0 j ut n t o u9 l;rcases alignedPay with s|s;exact w15 Ao7 0 J h0 e0 y u0 m ezr erz u6 un n t o s l;exact w15 AoZ 10 J u3 s y m erz d u0 j ut n t o ezr l;rcases alignedPay with s|s;exact w15 Ao7 1 J h0 e0 y u0 m ezr erz u6 un n t o s l;exact w15 AoZ 11 J u3 s y m erz d u0 j ut n t o ezr l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
      exact w15 Ao7 2 J h0 c0 ez d m v0 vr uv ut n t o j0 l
  ·rcases h.fix with c0|⟨c0,d0,k0⟩;rcases h.noGPay with j|⟨j,g0⟩|j;exact w15 Ao7 3 J u7 ez az u9 m j d v3 c0 ut n t o l;exact q1 Afw 0 j c0;rcases h.zeros60 with ⟨x,j0⟩|⟨x,j0⟩|⟨x,j0,r0,n0⟩|⟨x,j0,r0,n0⟩|⟨x,j0,r0,n0⟩|⟨x,j0,r0,n0⟩|⟨x,j0,r0,n0⟩;exact q1 Afw 0 x c0;exact w15 Ao7 4 J j u3 ez ezr d m j0 u6 n t o v0 l;exact w15 Ao7 5 J n0 erz y d m u9 u3 c0 ut n t o l;exact w15 Ao7 6 J n0 ezr ez erz m v0 d u6 un n t o u3 l;exact w15 Ao7 7 J n0 d ez erz m r0 c0 u7 ut n t o u0 l;exact w15 Ao7 8 J n0 j ez erz m ezr d u6 n t o u3 l;exact w15 Ao7 9 J n0 j ez v0 m ezr d u6 n t o u3 l;rcases h.cash67 with j|⟨j,g0⟩;exact q1 Afw 0 c0 j;exact w15 Ao7 10 J v6 u7 d ezr m erz g0 av u9 n t o u0 l
  ·rcases h.fix with c0|⟨c0,d0,k0⟩;rcases h.noGPay with j|⟨j,g0⟩|j;exact q8 AoR 5 az y j u9 h.b0 u7 d h.so l;exact q1 Afw 0 j c0;exact w15 Ao7 11 J j u0 u7 az ez m erz d c0 ut n t o l;rcases h.cash67 with j|⟨j,g0⟩;exact q1 Afw 0 c0 j;exact w15 Ao7 12 J v6 u9 u0 ezr d m erz g0 u7 av n t o l
  ·exact w14 AoX 5 J kz kwz ez m v0 v3 uk ut n t o uv l
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hi
  have s:=h.q.hL
  have t:=h.pay.pos
  have x:=h.q.hX
  have y:=h.q.hc
  have d:=h.q.he.1
  have u1:=h.pay.floor
  have u2:=h.q.he.2
  have u4:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨l,o⟩|⟨l,o⟩|⟨l,o,y0⟩|⟨l,o,y0⟩|⟨l,o⟩;rcases hf with m|m;exact w16 Apb 30 J n m ie uk u1 y av t h.q.hK ut s x o u2 hg;exact w16 Apb 31 J l m ie h.so n y h.b0 d av t u4 un s x o hg;rcases h.far1 hg more l with m|m;rcases hf with j|j;exact w15 Ao7 13 J h.so l n y h.b0 ie j t uv ut s m o d hg;rcases splitGap53 h.q.hp (by decide) (17) with a0|a0;exact w16 Apd 0 J h.so l ie h.q.ha h.q.hv.1 y h.b0 av j t u4 a0 s m o hg;exact w16 Apd 1 J cm l n ie a0 h.so h.b0 av j t ut s m o y d;exact w15 Ao7 14 J h.so l n gr ie h.b0 cm t uv ut s x o d m;rcases id hp with m|⟨m,d0⟩|m;exact q3 AoJ 1 m l;rcases hf with j|j;exact w15 Ao7 15 J t h.so j ie n y h.b0 hg uv ut d0 x y0 d l;exact w16 Apd 2 J t h.so j ie d n y h.b0 av hg un u4 d0 x y0 m;exact w16 Apd 3 J hw u1 ie u2 her gr av cm n uv ut s x y0 m;exact w16 Apd 4 J hw u1 ie av u2 her gr ut cm uv n s x y0 l;exact w16 Apd 5 J hw u1 ie av u2 her gr uv cm n ut s x o l
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.q.he.1
  have s:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact w17 Aph 4 J hk n h.so h.q.ha j s h.b0 ie l m av ut wax0 hX wax1 lmu hg;exact w16 Apd 6 J h.so hk l j s h.b0 ie m uv ut wax0 hX wax1 lmu n hg;rcases nu with j|j;exact w17 Aph 5 J hk n h.so h.q.ha j s h.b0 ie l m av ut wax3 wax0 hg xmu wax1;exact w16 Apd 7 J h.so hk l j s h.b0 ie m uv ut wax3 wax0 hg xmu n wax1;rcases nu with j|j;exact w17 Aph 6 J hk n h.so h.q.ha wax0 s h.b0 ie l m av ut hg j xmu lmu wax3;exact w16 Apd 8 J h.so hk l wax0 s h.b0 ie m uv ut hg j xmu lmu n wax3;exact w15 Ao7 16 J ur re h.q.hs ie g0x0 h.b0 h.so l m hk ut wax1 cm wax0 wax2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact w17 Aph 7 J hk n h.so h.q.ha j l h.b0 ie cm m av ut y hX hL lmu g0x0;exact w16 Apd 9 J h.so hk l j ie h.b0 n cm m ut y rv xmu lmu ur g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hL
  have x:=h.q.hi
  have o:=h.q.hX
  have d:=h.q.he.1
  have u3:=h.pay.pos
  have u5:=h.q.hv.1
  have u6:=h.q.ha
  have u7:=high.w2
  have u8:=h.q.hc
  have v0:=h.pay.floor
  have v1:=h.q.hv.2
  have v2:=h.q.hp
  have v5:=h.q.he.2
  have v7:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact XF (q8 AfM 6 hw m h.b0 v1 u5 h.so u6 wax0 hg)
   ·exact XF (q8 AfM 7 u5 hw v1 u6 h.so h.b0 wax0 m hg)
   ·exact LB fun J=>w16 Apd 10 J hw m ut u5 u6 h.so u8 h.b0 av hg ie u3 wax1 o wax2 wax0
   ·rcases splitGap53 v2 (by decide) (14) with l|l;rcases step53 r (28) with j|j;exact XF (q8 AoR 6 h.so m u5 u6 j h.b0 v1 hg wax0);exact LB fun J=>w16 Apd 11 J hg u3 v7 av j u8 h.b0 wax0 l v1 m un n o wax1 la;rcases h.uCases with j|⟨j,g0,l0,h0,a1⟩;exact LB fun J=>w15 Ao7 17 J l g0x0 h.so x cm h.b0 wax0 u3 d ut n o wax1 j ie;rcases step53 r (30) with t|t;exact XF (q9 AoT 0 hg h.so m l l0 ie h.b0 t u5 wax0);exact LB fun J=>w15 Ao7 18 J x t d j cm uv g0x0 h.b0 wax0 h.so u3 g0 n o wax1
   ·rcases step53 r (25) with l|l;exact LB fun J=>w16 Apd 12 J l m h.b0 u5 u6 u8 h.so u3 hg ie av ut wax1 wax2 wax3 wax0;rcases h.vCases with j|⟨j,g0,l0,h0,a1,s1⟩;rcases h.uCases with t|⟨t,j0,r0,n0,c1⟩;exact LB fun J=>w15 Ao7 19 J d l x h.so t g0x0 h.b0 j cm u3 ut wax1 wax2 wax3 wax0;exact LB fun J=>w16 Apd 13 J x h.so wax0 j0 r0 u8 u3 j hg h.b0 m um wax1 wax2 wax3 d;exact LB fun J=>w16 Apd 14 J ie h.so x j g0 u3 u8 av h.b0 hg m ut wax1 wax2 wax3 wax0
   ·rcases step53 r (22) with l|l;rcases splitGap53 v2 (by decide) (10) with j|j;exact XF (q9 AfO 10 v1 u5 j u6 m v5 h.b0 hg h.so wax0);exact XF (q9 AfO 11 ie m u5 l u6 h.so h.b0 hg j wax0);rcases h.vCases with j|⟨j,g0,l0,h0,a1,s1⟩;rcases h.uCases with t|⟨t,j0,r0,n0,c1⟩;rcases splitGap53 v2 (by decide) (11) with e0|e0;exact LB fun J=>w15 Ao7 20 J x u3 h.so cm g0x0 h.b0 j e0 l t ut n wax1 wax2 wax0;rcases step53 k (21) with s|s;exact LB fun J=>w15 Ao7 21 J cm t u3 ie g0x0 h.so e0 h.b0 s ut n wax1 wax2 u5 wax0;exact LB fun J=>w15 Ao7 22 J cm e0 u3 x g0x0 j d t ut n wax1 wax2 s wax0;rcases step53 k (21) with e0|e0;rcases step53 e (0) with s|s;exact XF (q9 AfO 12 m s e0 u5 h.so h.b0 hg r0 ie wax0);exact LB fun J=>w16 Apd 15 J m s e0 uv u3 h.b0 u8 h.so hg r0 j0 um n wax1 wax2 wax0;rcases h.fix with s|⟨s,t0,h1⟩;exact XF (q1 Afw 0 j0 s);rcases h.cash67 with f0|⟨f0,x0⟩;exact XF (q1 Afw 0 j0 f0);rcases step53 r (24) with i0|i0;exact XF (q5 AfE 8 m e0 r0 hg i0 wax0);exact LB fun J=>w16 Apd 16 J u3 i0 d m t g0x0 uv x0 e0 x n wax1 wax2 cm wax0;rcases splitGap53 v2 (by decide) (11) with t|t;exact XF (q6 AfG 23 m g0 v5 h0 hg t wax0);exact LB fun J=>w16 Apd 17 J m v0 j uv cm x g0x0 t ie ut n wax1 wax2 g0 wax0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨l,d0⟩|⟨l,d0,k0,p0⟩|⟨l,d0,k0,p0⟩|⟨l,d0,k0,p0,n1⟩|⟨l,d0,k0,p0,n1⟩;rcases h.cash67 with j|⟨j,g0⟩;exact XF (q1 Afw 0 l j);rcases splitGap53 v2 (by decide) (10) with t|t;exact LB fun J=>w16 Apd 18 J u5 t v5 v0 lm u8 u6 g0 u7 v1 av n o y7 wax0;rcases h.vCases with e0|⟨e0,s0,z0,q0,o1,g2⟩;rcases h.uCases with s|⟨s,t0,h1,r1,m1⟩;rcases splitGap53 h.modT (by decide) (26) with f0|f0;rcases step53 k (34) with i0|i0;exact LB fun J=>w16 Apd 19 J u5 cm m i0 ie t g0x0 lm g0 f0 s n o y7 wax0;exact LB fun J=>w16 Apd 20 J f0 x d eq7 t m g0x0 e0 g0 i0 s n o y7 cm;rcases step53 k (34) with i0|i0;exact LB fun J=>w16 Apd 21 J lm s m g0 g0x0 cm i0 ie v0 t n o y7 u5 wax0;rcases step53 T (110) with m0|m0;rcases splitGap53 h.modT (by decide) (27) with o0|o0;exact LB fun J=>w16 Apd 22 J d s i0 o0 e0 g0 g0x0 cm x m t n o y7 eq7;exact XF (q2 Afy 17 o0 un m0);rcases splitGap53 (remAeps73 a) (by decide) (0) with o0|o0;rcases splitGap53 h.modT (by decide) (27) with b1|b1;exact XF (q2 Afy 18 m0 b1 s);exact LB fun J=>w17 Aph 8 J e0 v0 d cm m g0x0 s b1 t ay x n o y7 o0 wax0;exact LB fun J=>w17 Aph 9 J e0 v0 i0 m0 o0 u8 s ya x d hg n o y7 m eq7;rcases splitGap53 v2 (by decide) (11) with f0|f0;exact LB fun J=>w16 Apd 23 J m cm ie f0 lm g0x0 h1 g0 v0 um n o y7 e0 wax0;exact LB fun J=>w16 Apd 24 J v0 cm m high.w5 x ie g0x0 g0 d um n o y7 f0 wax0;exact XF (q1 Afw 0 l o1);rcases splitGap53 v2 (by decide) (10) with j|j;exact LB fun J=>w16 Apd 25 J p0 av v1 lm d0 u8 hg v5 v7 un n o y7 j wax0;rcases h.vCases with t|⟨t,j0,r0,n0,c1,d1⟩;rcases step53 p (239) with e0|e0;exact LB fun J=>w16 Apd 26 J p0 e0 t m ie g0x0 d0 cm l ut n o y7 j wax0;exact LB fun J=>w16 Apd 27 J m d t j g0x0 cm x wax0 l ut n o y7 d0 e0;exact LB fun J=>w16 Apd 28 J p0 m u7 x t g0x0 ie cm uv ut n o y7 j0 wax0;rcases h.vCases with j|⟨j,g0,l0,h0,a1,s1⟩;exact LB fun J=>w16 Apd 29 J p0 cm lm g0x0 x d0 j l ut n o y7 m wax0;exact XF (q6 AfG 1 x k0 u7 v5 j g0);exact LB fun J=>w16 Apd 30 J p0 x cm m ie d0 g0x0 d lm l ut n o y7 wax0;exact LB fun J=>w16 Apd 31 J p0 cm d d0 m g0x0 x lm l ut n o y7 ie wax0
    ·rcases h.mains60 high with ⟨l,d0⟩|⟨l,d0,k0,p0⟩|⟨l,d0,k0,p0⟩|⟨l,d0,k0,p0,n1⟩|⟨l,d0,k0,p0,n1⟩;rcases h.cash67 with j|⟨j,g0⟩;exact XF (q1 Afw 0 l j);exact LB fun J=>w16 Apf 0 J v0 cm m ie x g0x0 lm g0 u7 d av n o wax1 ge8;exact LB fun J=>w16 Apf 1 J p0 m ie d0 d g0x0 cm x u7 l ut n o wax1 ge8;exact LB fun J=>w16 Apf 2 J p0 ie cm high.w5 x g0x0 u7 l uv ut n o wax1 m ge8;exact LB fun J=>w16 Apf 3 J p0 lm d m ie d0 g0x0 x cm l ut n o wax1 ge8;exact LB fun J=>w16 Apf 4 J p0 x cm d0 d g0x0 m lm l ut n o wax1 ie ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact LB fun J=>w16 Apf 5 J av m d g0x1 u7 ie h.b0 x h.so u3 u6 ut n o y g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with l|⟨l,d0,k0⟩|l;exact LB fun J=>w16 Apf 6 J av g0x1 d l x m h.b0 ie h.so u3 v7 un n o y g0x0;exact LB fun J=>w16 Apf 7 J u3 g0x1 x av d m u7 h.b0 ie g0x0 v7 h.so d0 k0 y l;exact LB fun J=>w16 Apf 8 J l g0x0 x lm ie m v0 d cm u7 av ut n o y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact LB fun J=>w16 Apf 9 J av m d u7 g0x1 ie h.b0 x h.so u3 u6 ut n o y cm
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
