import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false

set_option linter.all false

open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree68hb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (q:0≤ -i+e)
 (y:0≤ 1-e)
 (K:0≤ H)
 (r:0≤ 1-i-H)
 (a0:0≤ a)
 (p:0≤ a-z)
 (h8:0≤ z)
 (J:0≤ 1-z)
 (a7:0≤ m)
 (c6:0≤ 2*o+4*g-m)
 (a9:0≤ k+2*i-m)
 (d4:0≤ -2*d+o)
 (A:0≤ 1+2*d-o)
 (U:0≤ -a-2*d+3*o+i)
 (V:0≤ g)
 (x:0≤ yy)
 (t:0≤ -l+2*s-o)
 (d0:0≤ k+3*i+T)
 (G:0≤ 1+4*T+π₀)
 (a8:0≤ -2*l+4*i+3*m)
 (c9:0≤ 2*a+2*i+4*R+m)
 (j:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (S:0≤ -k+2*a+4*R-4*H+2*xr)
 (Q:0≤ k-2*a-4*R+4*H-2*xr)
 (W:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (c1:0≤ a-o-yy+R-g+zz)
 (E:0≤ -a+o+yy-R+g-zz)
 (b2:0≤ -xr+yr∨0≤ yr)
 (d8:0≤ yr-uu∨0≤ yr-zz)
 (D:0≤ 2+yy+v-g)
 (b3:0≤ 2+yy+v-g+zz)
 (b1:0≤ 2+yy+v-g+xr-yr+zz)
 (d9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (F:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (h2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (c2:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (g3:0≤ 2-rA)
 (d5:0≤ yy+v-g+rA)
 (h3:0≤ 2-rB)
 (e6:0≤ yy+v-g+zz+rB)
 (e7:0≤ -k-2*z∨0≤ -4+k+2*z)
 (rowX63:0≤ -d∨0≤ -1+d)
 (g2:0≤ -k+xr∨0≤ -2+k-xr)
 (d3:0≤ -4-yy+g+rA∨0≤ yy-g-rA)
 (h7:0≤ -4-xr+2*zz+rB∨0≤ xr-2*zz-rB)
 (b5:0≤ -1-d∨0≤ d)
 (old62:0≤ 2*k-l-s+a+2*d-o-z+7*i-3*b+2*yy+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug112:0≤ -(g-yy)+(-2)∨0≤ (g-yy)-(0))
 (plusaug116:0≤ -(R-T)+(0)∨0≤ (R-T)-(4))
 (plusaug117:0≤ -(R-T)+(4)∨0≤ (R-T)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusnnI:0≤ i):
 0≤2*k-1*l-2*s-1*a+2*d+2*o+12*i-5*b+7*yy-2*R+5*H+3*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 23 (.branch 22 (.leaf zz) (.leaf rA)) (.branch 24 (.leaf rB) (.leaf rC))))))
  (.branch 31 (.branch 15 (.branch 7 (.branch 3 (.branch 1 row68_11 (.branch 2 row68_25 row68_7)) (.branch 5 (.branch 4 row68_9 row68_8) (.branch 6 row68_4 row68_18))) (.branch 11 (.branch 9 (.branch 8 row68_5 row68_17) (.branch 10 row68_13 row68_10)) (.branch 13 (.branch 12 row68_2 row68_3) (.branch 14 row68_33 row68_26)))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 row68_0 row68_35) (.branch 18 row68_1 row68_20)) (.branch 21 (.branch 20 row68_15 row68_19) (.branch 22 row68_47 row68_95))) (.branch 27 (.branch 25 (.branch 24 row68_29 row68_14) (.branch 26 row68_24 row68_23)) (.branch 29 (.branch 28 row68_22 row68_28) (.branch 30 row68_37 row68_72))))) (.branch 46 (.branch 38 (.branch 34 (.branch 32 row68_43 (.branch 33 row68_454 row68_629)) (.branch 36 (.branch 35 row68_630 row68_181) (.branch 37 row68_209 row68_287))) (.branch 42 (.branch 40 (.branch 39 row68_228 row68_180) (.branch 41 row68_537 row68_124)) (.branch 44 (.branch 43 row68_631 row68_117) (.branch 45 row68_55 row68_398)))) (.branch 54 (.branch 50 (.branch 48 (.branch 47 row68_538 row68_534) (.branch 49 row68_45 row68_724)) (.branch 52 (.branch 51 row68_54 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 14) (.var 9))) (.neg (.num 2)))) (.le (.num 0) (.sub (.sub (.var 14) (.var 9)) (.num 0)))))) (.branch 53 row68_725 row68_489))) (.branch 58 (.branch 56 (.branch 55 row68_61 row68_164) (.branch 57 row68_12 row68_16)) (.branch 60 (.branch 59 row68_31 row68_367) (.branch 61 row68_6 (.leaf (.lt (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 1))) (.mulL 2 (.var 2))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 2 (.var 5))) (.mulL 12 (.var 7))) (.mulL 5 (.var 8))) (.mulL 7 (.var 9))) (.mulL 2 (.var 10))) (.mulL 5 (.var 11))) (.mulL 3 (.var 13))) (.num 0)))))))))
  (.step 46 (.step 52 (.step 58 (.step 31 (.sum 19 22 0xaa0c0f4400e874910101e181141a02810290d01e0a07444148f405130da1b03c28620b86c0f98a270440c360d0a81d12a3c4a41e) (.step 48 (.sum 21 19 0x3970603b8804ec0401e1817d068878100bc3403a22420180258f41743800e260921703c07c24c4e06a0601d188770e872c1e) (.sum 19 19 0x370612e204640405860550685e1a054443a0c0431e8ba1c2a85c3807c0b119562700c4a078192e1d2423c7cc1e))) (.step 22 (.sum 16 19 0xc180c40243a1404143014320c082444147a285c2c4e0c0c482c0c623c6c3c7288741c20441e) (.step 22 (.sum 18 18 0x250609c40090e97c04050c08c1a050c82444171e8b85c2f138540c240b05462331c96874070823c1e) (.sum 17 19 0x190606880343a2202070c088341c32160a0d11048f42c28882e451396058b0685239281d07841641e)))) (.step 58 (.step 22 (.sum 17 19 0x2f0602880b43a2a181f068a864ec0852220510888f43422582e2d13b40583068a03a7f1e12841041e) (.step 22 (.sum 15 15 0x7060e202c042834302063d142230b87139016106850e891e06105c1e) (.step 43 (.sum 14 17 0xc18310143ab010c085108c7a908a85c415ac4e903202c51b28743083c1e) (.step 59 (.sum 18 21 0xd4183d0e894240d0105c30210685c322d1104442151eaa05c1215aa44e7c0b0940a141a19074241d994782b082f41e) (.step 59 (.step 48 (.step 30 (.sum 21 19 0x459060148801c43a3f2020390b8b0834424080721a0700f038885660600723d003130248441185609016085028840e81841e) (.sum 21 17 0xde4180d220029120c88085441a1ea040290d028079060600a23d0031300c0b80385603227065030ac0e83441e)) (.step 53 (.sum 15 14 0xe202c041834818063d142270b8f139016106a50e8b1e06105c1e) (.step 30 (.step 44 (.sum 15 16 0x283070ea6020c2e20b0502061a103c388431e8e11102c10d4a1d0e3c0c1e) (.sum 16 19 0xc181c40343abc04142e20581c081434203c34421c7a4422385c3c4e402c787464780c206c1e)) (.step 45 (.step 50 (.sum 19 19 0x51060c22001c24148603106822130847a0485069089402e1405a5089c400b0a0321006a500e8061da420f12c02) (.step 50 (.sum 17 12 0x2212130c088102422142b24168a81500649035101d888012406) (.step 50 (.sum 22 20 0x291060f24400891200d4242790109bc3021d068244262711e80fc4c0f304840c284dc168a40640d01aa6e0740341d83242063907897402) (.sum 19 19 0x61061522048404278607d06810301e47a0c8982b04812140a4224e0b48303044320a06acc0e823000f2104841e)))) (.sum 22 21 0x3041842110001c24c810103242e0d1068784343c00f0680601e11e80c44c019048224221901683040c0a01a9f80740061da91c780070018041e))))) (.sum 14 18 0x5060c4050e8c24b010c1a30214145108c7aa172c4e80b287421da4783083c1e)))))) (.step 22 (.sum 16 19 0xc180c40243a1404143014320c082444147a285c2c4e0c0c482c0c623c6c3c7288741c20441e) (.step 22 (.sum 15 15 0x5060e202c04183431e8a11185c389c80b0834146c58e4a1d06105c1e) (.step 59 (.sum 18 20 0x11060c43a1f0906430190c80c0831110447a0908a805ca1139c02c101a1046c511c978741e1d8440629082c41e) (.step 59 (.step 21 (.step 30 (.sum 17 19 0xb0603880643aa602090b878102434201e1910858f474221c2e0f1399054602c0834241d018407c1e) (.sum 20 18 0x1a41832c4084c0418c1a0dc341b03c1ac7a0244c014221785c17c4e1540c4d82a0d462010680546c5f87464c1e)) (.step 21 (.sum 18 22 0x11060c43a1f0906430190c8840831110447a0908a805ca1139e02a700b04068411b144725e1d078761f000440629082c41e) (.step 43 (.sum 16 23 0x1418343a24241c301c3224083444147aa05c7856a44ef40c802a702c1068446c947054722076240014062c20b41e) (.step 30 (.sum 16 22 0x14181440243a0c24140e9404142e1434203c2442147a105c1056144e202a202c140a5472687408760c00341e) (.step 53 (.sum 16 16 0x44185c40cc043c1a0c34103c2c7a785c10567c4e302c2462306a6c72c874fc1e) (.step 50 (.sum 14 19 0x14187100c24b010c1a30d103c31e985c713902a40b106441aac72a1d0876f078c02) (.step 50 (.sum 20 22 0x104180c4403e43a3dc241a4041f4307c408164343e4446a03c1e47a0144c0c40c2002c08462f6064d606a76472438743d8763dc002a41e) (.step 50 (.sum 23 20 0x2ba830ce910035e127084041b28343490d0d201e16847a01a8982cd0489b0160964620628143ec1903c0354de472d400e81ae1da5120f08fc02) (.sum 12 4 0xc0c82a864c00))))))))) (.sum 14 17 0xc18310143a3092c04505144231ea85cb13a02c51b2c72a1d08763083c1e))))))) (.step 52 (.step 43 (.step 31 (.step 58 (.step 48 (.sum 19 19 0x11d060a2021741a22810110d04e0802c14b80c0111e8421b07412140b829140401f00c4a02818201a0903a0441e) (.step 47 (.sum 18 22 0x291ea6478a81d1406814179605c15149645005131403e290e94436290d02c2ec9070b41a3d0609c1405048ac1011033c404) (.sum 17 20 0x120c11010a860841ad20e07098982900602a3d290e060b834500a232915130aca05ea2065c1d068f1941e))) (.step 22 (.sum 18 22 0x19060843a4d01044301106814321f04084441d1e864361f048805c21140603e15030f02c151886068511cad0740d080741e) (.step 22 (.sum 17 18 0x12830243abe02050c11835541c0a1909110b8f4985c4e28150312058546266395a1d03840ec1e) (.sum 17 20 0x4a0c090eaf8081430460d7907048885c7a121b2617138a0203e2a061c0b0a8c4906866395a1d018405c1e)))) (.step 47 (.step 58 (.sum 19 20 0xa830290ea820207c2e0283429070521a0fc101d828291e80a26014122c0b859140a01f0f4521e0bc11031503a26478) (.sum 21 21 0xd4184721d7c90102785c1441a0d20e0690d00b8203a4442a23d0171300b8245c05c2e2281b80f8c28a46105e282060e9189948e528074)) (.step 48 (.sum 22 21 0x2544182450100a4303590689740806d0d02ac10b981802547a1290e02ac12104170414500d80f8144540111281405e0490300a46222d1c88341e) (.step 58 (.sum 17 20 0x120c11010a860841ad20e07098982900602a3d290e060b834500a232915130aca05ea2065c1d068f1941e) (.step 22 (.sum 16 19 0x247ae07474721462405e105c4454145044382430502c1420a41e341a44182c122c10140c2404) (.step 22 (.sum 17 18 0x12830243abe02050c11835541c0a1909110b8f4985c4e28150312058546266395a1d03840ec1e) (.sum 17 19 0x1d061b8081430360d5107078f424382c2e1714048a8205e1a06140b068c4506846393a1d018407c1e))))))) (.step 58 (.step 31 (.sum 17 19 0x29060a81d9404420d79070a8680c102a3d03131486c0c12582e2d141407c38565034541d348f0541e) (.sum 17 18 0x14830540eca022106a883854340608151e948700c4c06092c17168a0a03e1c2b541d348f0f41e)) (.step 22 (.sum 16 18 0x1c18243a2c0e54040c1a0c102442147a0c12105c14502056402c1c0a5472b8741420141e) (.step 22 (.sum 16 15 0x3418140e7c042c1a741c1c7a385c3c501056302c14624c7288740c204c1e) (.sum 16 16 0x3418140e7c042c1aa41c1c7a385c3c501056302c146230684c7288740c201c1e))))) (.step 47 (.step 30 (.step 43 (.step 31 (.step 58 (.step 48 (.sum 21 22 0x22a8304c43a5920203b0b8ad8346e40807a1a0420f066885690600ca3d0370d81d8440e05c072280360f80a88c0cc520642f015030020d073074) (.step 51 (.sum 18 21 0x1a43ab90100c3039070a408050d02c261f0501444651088060291e8343625088303e09119105691030a066181a2e074) (.step 22 (.sum 17 18 0x68f5a478783a0c1a060cc8060182f0d1492888f43a26190d0c2a05834223e100506948103404) (.step 22 (.sum 15 21 0x1418a875d010617141c18649020a22147a88448171228185648a48179a06502c80d141d0e10241e) (.step 44 (.step 55 (.sum 16 21 0x147a5074c06e10683066205e685624523444743a1c320c30702c84222c20341c1418d40c44083404c400) (.step 55 (.sum 18 20 0x490ea24040f0b8c0582d0202434100f0c442111e904221215834520c178940c300b02066101a0a06e501d02420) (.sum 16 18 0x643ac4040c2e340844424060247a8422205c245038561452105e740c802ca06ea0742420))) (.sum 17 20 0x4a1d350104860841c12194416088885442263d0508830b88c160e280711920ad3c0c08164e1d078404c1e)))))) (.step 51 (.sum 20 18 0x5043af7c040c42e00c1a0c434044101803c504422847a0441200c460344a21c0c1b4622806606c6c6a47299874) (.step 53 (.step 22 (.sum 16 18 0x1418543a140414301c3234083444147a14221452105e702c10661068246c547290742c20) (.step 22 (.sum 17 18 0x12830243abe02050c11835541c0a1909110b8f4985c4e28150312058546266395a1d03840ec1e) (.step 55 (.sum 12 3 0x86e874c00) (.step 55 (.step 44 (.step 59 (.sum 20 21 0x2247a1e8766a874504720a06e040684e0661e4623805e0c0583845248444b843a24432084307602c1ec24284201e40c21c088a404) (.step 59 (.step 21 (.sum 21 21 0x7243a852020550b8240b02140805e1a05c0f0988842647a08a110581702c8a00844609a2904c17810818ae02a0881605c1b90a0e80ac20) (.step 21 (.sum 18 23 0x747a1a1d96874451c810683c19864622c178b4523d112543a1f0c82430640b1a02a1b0908c200d070141819030d4086d0106c00) (.sum 20 23 0x4c43a0fc24bc4041642e3c0582e408114342203c384421447a0405c044500a4520a05e3e02a2e02c100683206e64472458740f8760fc0003420))) (.step 21 (.sum 21 21 0x7243a852020550b8240b02140805e1a05c0f0988842647a08a110581702c8a00844609a2904c17810818ae02a0881605c1b90a0e80ac20) (.step 21 (.sum 20 22 0x2247a1e8766a874504720a06e040684e0661e4623805e0c0583845248444b843a24432084307602c3d02a1ec24284201e40c21c088a404) (.sum 18 21 0x447a0e1d8d874511c8a06e101a0205e30160245231108603c410e83434110b8a02c300a83c240508054101b0224404))))) (.step 59 (.sum 21 21 0x2447a1c83b2a41d1268e41906805a3101c179dc0b00745230a221bd0e8618642d430680160e50900a84449c200b20f48d070bc82c0b40c) (.step 59 (.step 21 (.sum 16 19 0x1c3a9c040c2ea41c70580c34103c1c421c7a3c22305c24163450782a502c186a787414201c1e) (.step 21 (.sum 18 23 0x747a1a1d96874451c810683c19864622c178b4523d112543a1f0c82430640b1a02a1b0908c200d070141819030d4086d0106c00) (.sum 18 22 0x190e83c2499010242ea1071c058090d0403c19108647a30170841631140e02a500b0606a791ca18740e1d83c0011080641e))) (.step 21 (.sum 14 17 0x143a3092c04d072058505144231e885c3058c50a0aa02ca1d08763080c1e) (.step 21 (.sum 21 22 0x488f4390765483a24d1c8320d00b4620382f3b81600e8a46144437a1d0c30c85a860d002c390150e50900a84449c200b20f48d070bc82c0b40c) (.sum 14 17 0x143a3092c04d0720585108c7a2170c16314102a80b2c72a1d08763080c1e)))))) (.step 59 (.sum 19 19 0x211e8743b16874508e5201b840340405e088a461111021d0c43214860e00b07612064222884031068a20c11c08) (.step 59 (.step 21 (.sum 18 21 0x7418170e9d404050b8241a03110547a030d8b4223a170ec50020f82c520a179902a500b0986a2d1b2d06e641d05420) (.step 21 (.sum 18 23 0x747a1a1d96874451c810683c19864622c178b4523d112543a1f0c82430640b1a02a1b0908c200d070141819030d4086d0106c00) (.sum 18 23 0x547a0e1d95874651c8e06e08178505c09148545029108603c390e83434110b8e02c380a83c2409080141e150607408a50103c00))) (.sum 18 23 0x9c182d0e85c246901014300f068b41415110647a150d8d05c35140503e0d148305e600b0706a2d1b3606e791c9e074161d86420))))))) (.step 22 (.sum 16 18 0x1418543a140414301c3234083444147a14221452105e702c10661068246c547290742c20) (.step 22 (.sum 17 18 0x12830243abe02050c11835541c0a1909110b8f4985c4e28150312058546266395a1d03840ec1e) (.step 59 (.sum 17 21 0x4418e21d1b09188082430620e270218888447a621b19089807c8452402f400b180cc406aa2392a1d0d0ec4420) (.step 59 (.step 21 (.sum 19 20 0xf8308f0eb560208c2e1a810230d0881e23c421e8f437088242e04c500588c0b03230150802c0b0d4da1d00e100f41e) (.step 21 (.sum 17 23 0x1106388746c246202090c1883904086222111e9886c6422601f2114900bda02a80163019880d54472543a1a1d8d8004420) (.sum 15 22 0xa0c343a2849d010617241c481030d081e344228f46159a06402a605841aaa39107420ec5000610141e))) (.sum 17 21 0x34185a1d0f0926808142e420e0f02018687414081e2510868f41452082f2c0b060d4f4725c3a0e1d85840141e)))))))) (.sum 19 21 0x641828875590102217124081c86841110723d0144c408444017082282c03e250ac03128c2291805e54818801a1e2390a41e)) (.step 58 (.step 22 (.sum 17 19 0x9060c874840e8202070b82868203c2221091e840b824502c2b0514820bc602c1a05281d308f01420) (.step 22 (.sum 18 21 0x6418650eb4404170b8b41c030c81444191e8e4224417114500e158c45230179902c1d028e068781d1e4781b080741e) (.step 53 (.sum 21 21 0x144181721d22903a0880820c2e1b20e0690d068078144420d23d005130640b83245023c2b0351481a0bc2002c00a050801a8f40e904478) (.step 59 (.sum 17 19 0x906108742c24360731010185c641c3221091e890ac1452082f200b05814206a503a0a1da18f02420) (.step 59 (.step 55 (.step 50 (.sum 15 22 0xa0c343a1848503ba020c2e483830d081e344228f4908842b302c40c841a8c37507410ed91e0610141e) (.step 50 (.sum 16 22 0x2418843a1c2444041c30641c2432242644442442247a28561452105e402c540ac064206aa0741876bc781c00) (.step 50 (.sum 18 23 0x5418310e83c241d03a9404110b8a41c110d0803c31108547a0c1703450300b0740a38190206a2a1b990740e1da047805080541e) (.sum 19 22 0x420c2043afc808310b8621a124143007881108823d04422140b82914012230e85601894100b0420512064940e9711e092001041e)))) (.step 55 (.sum 18 20 0x350eb4404170b8c41c170d0b03c35108647a39088505c151403856340b0740a041a8606e781d1e47803080641e) (.sum 18 20 0x19060d43ad10105c2e170d0b03c35108647a39088505c151403856340b0740a041a8c06e781d1e47803080641e))) (.sum 15 20 0x2830d0e8a127404185c907061a24142078d108a3d085660585028835507420ed51e0610141e)))))) (.step 22 (.sum 16 18 0x1c18243a2c0e54040c1a0c102442147a0c12105c14502056402c1c0a5472b8741420141e) (.step 22 (.sum 16 15 0x3418140e7c042c1a741c1c7a385c3c501056302c14624c7288740c204c1e) (.sum 18 20 0xd060e43a1503b7404150b85434280f0e4421d1e844220c1703450161580c4a100b024620d029b472981d0741e))))) (.sum 24 22 0x9a4181a443a9d840406942e0d841c08240812f434030c2625e03c1a447a02944c091c1217442239005c3904500d24520d205e0b840c0144621740686b04725b2478)) (.step 43 (.step 30 (.step 58 (.sum 18 21 0x14418310c1041a2107014340d0402c26080f0a47a690e0ac121908824466915120566817a640c181a2e074211e3e41e) (.sum 17 21 0x74189202030c0a834241c221a0904100781442223d210e0482424224a2a0312920bc140c1034491ca20e9641e)) (.sum 21 21 0x2d41803a1d6d1010078600941a1da041690d065820074445d81e1691e81289832c1264a112fc1717e8a08d8569fa063241a2f48e45a41e)) (.step 30 (.step 58 (.sum 17 21 0x4c180e0769010385c2c1a221a0304100785442223d0304848445454102b03128a0bc1c0a1034481d278f0e41e) (.sum 18 20 0x13060243a2b03a54040d0b82c1a150d0a03c19108547a03130105c0514044541a158405e0302954727e1d0d41e)) (.step 59 (.sum 18 21 0x4c18310e8dc2455010643003068f408250d0c444780f0947a03130905c251400c4a0d03360689d1c8d876551e0941e) (.step 59 (.sum 19 20 0x108300f092d2020241a1c868700f0923d0e4120c844a817152280244a1081811188a03446472070ed371e01e001241e) (.sum 22 22 0xfb0600443a107092694040090c00cc1a1f50d03a414011110fe03c1f51e80cc4c1250490f05c43d1401b856015029060688351c8418768351e07d41e))))))))
  ⟨⟨⟨⟨⟨q,⟨y,K⟩⟩,⟨⟨r,a0⟩,⟨p,h8⟩⟩⟩,⟨⟨⟨J,a7⟩,⟨c6,a9⟩⟩,⟨⟨d4,A⟩,⟨U,V⟩⟩⟩⟩,⟨⟨⟨⟨x,t⟩,⟨d0,G⟩⟩,⟨⟨a8,c9⟩,⟨j,n⟩⟩⟩,⟨⟨⟨S,Q⟩,⟨W,a3⟩⟩,⟨⟨c4,c1⟩,⟨E,b2⟩⟩⟩⟩⟩,⟨⟨⟨⟨d8,⟨D,b3⟩⟩,⟨⟨b1,d9⟩,⟨F,h2⟩⟩⟩,⟨⟨⟨c2,g3⟩,⟨d5,h3⟩⟩,⟨⟨e6,e7⟩,⟨rowX63,g2⟩⟩⟩⟩,⟨⟨⟨⟨d3,h7⟩,⟨b5,old62⟩⟩,⟨⟨plusadv12,plusaug112⟩,⟨plusaug116,plusaug117⟩⟩⟩,⟨⟨⟨plusaug14,plusaug2⟩,⟨plusaug26,plusaug29⟩⟩,⟨⟨plusaug30,plusaug33⟩,⟨plusnnI,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r68hb (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .hb k l s a d o i b yy P R H T v):
 0≤2*k-1*l-2*s-1*a+2*d+2*o+12*i-5*b+7*yy-2*R+5*H+3*v:=by
 have old62:=row_j r pr
 simp only[grade] at old62
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=he
 subst zd
 refine tree68hb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - na nb nc nd ne nf ni;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - ex nc;omega
 ·clear * - ;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r23 r6;omega
 ·clear * - r0;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
