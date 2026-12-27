import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem tree69PaMix_part0 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rC rU rH fee:ℤ}
 (a4:0≤ i)
 (a2:0≤ -i+e)
 (t:0≤ H)
 (b0:0≤ 1-i-H)
 (S:0≤ a)
 (E:0≤ a-z)
 (f2:0≤ z)
 (c2:0≤ 1-z)
 (h0:0≤ m)
 (g7:0≤ 2*o+4*g-m)
 (W:0≤ k+2*i-m)
 (U:0≤ -2*d+o)
 (c3:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (I:0≤ yy)
 (c1:0≤ -l+2*s-o)
 (B:0≤ -d+o-z+i)
 (n:0≤ k+3*i+T)
 (f5:0≤ -2*l+4*i+3*m)
 (r:0≤ -k+2*a+4*R-4*H+2*xr)
 (f9:0≤ k-2*a-4*R+4*H-2*xr)
 (y:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d5:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (u:0≤ -a+o-2*R+T+2*g-uu)
 (K:0≤ a-o-yy+R-g+zz)
 (a5:0≤ -a+o+yy-R+g-zz)
 (f4:0≤ xr-yr∨0≤ xr)
 (A:0≤ -xr)
 (rowX63:0≤ -uu+zz∨0≤ -yr+zz)
 (e4:0≤ yr-uu∨0≤ yr-zz)
 (j:0≤ 1-R-T+v)
 (j8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d6:0≤ 6*k+3*a-z+20*i-2*b+4*v)
 (h6:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (c9:0≤ 6*k+4*a+2*d-4*z+22*i-2*b+4*v)
 (a8:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (g3:0≤ 1-rA)
 (e1:0≤ -R-T+v+rA)
 (l4:0≤ rB)
 (b3:0≤ 1-rB)
 (f7:0≤ rC)
 (e9:0≤ 1-rC)
 (b4:0≤ -g∨0≤ -1+g)
 (j9:0≤ -2-xr+rC∨0≤ xr-rC)
 (m6:0≤ -k-2*z+2*rC∨0≤ -4+k+2*z-2*rC)
 (c8:0≤ -2-R-T-rA∨0≤ R+T+rA)
 (d7:0≤ -z∨0≤ -1+z)
 (k8:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (l0:0≤ -2-l+a+T+rB∨0≤ l-a-T-rB)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusaug74:0≤ -(yy)+(0)∨0≤ (yy)-(1))
 (pluscut23:0≤ (0)-(-1*R+T-1*rU+rH)∨0≤ (-1*R+T-1*rU+rH)-(2))
 (pluscut26:0≤ (0)-(-1*xr-1*rB+rU)∨0≤ (-1*xr-1*rB+rU)-(2))
 (pluscut34:0≤ (-2)-(2*g-1*xr-1*uu+rU)∨0≤ (2*g-1*xr-1*uu+rU)-(0))
 (plusintI:0≤ -i∨0≤ i-1)
 (plusm2:0≤ fee+rC+yr)
 (plusm4:0≤ fee+rH∨0≤ fee-uu+yr+rA)
 (plusrH:0≤ rH∧0≤ 1-rH)
 (plusrU:0≤ rU∧0≤ 1-rU)
 (bad62:4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*fee<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 20 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e))) (.branch 18 (.branch 17 (.leaf m) (.leaf xr)) (.branch 19 (.leaf yr) (.leaf uu)))) (.branch 23 (.branch 21 (.leaf zz) (.branch 22 (.leaf rA) (.leaf rB))) (.branch 25 (.branch 24 (.leaf rC) (.leaf rU)) (.branch 26 (.leaf rH) (.leaf fee))))))
  (.branch 32 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15))))) (.branch 3 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))) (.branch 7 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16))))) (.branch 11 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7))))) (.branch 15 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))))) (.branch 22 (.branch 21 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 18)))))) (.branch 23 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 19))))))) (.branch 28 (.branch 26 (.branch 25 (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 19)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 20))))) (.branch 27 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 20)))) (.leaf (.alt (.le (.num 0) (.sub (.var 17) (.var 18))) (.le (.num 0) (.var 17)))))) (.branch 30 (.branch 29 (.leaf (.le (.num 0) (.neg (.var 17)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.var 20))) (.le (.num 0) (.add (.neg (.var 18)) (.var 20)))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.sub (.var 18) (.var 20))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13))))))))) (.branch 48 (.branch 40 (.branch 36 (.branch 34 (.branch 33 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 3 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 13)))))) (.branch 35 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.add (.sub (.sub (.mulL 12 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 4 (.var 3))) (.var 5)) (.var 6)) (.mulL 40 (.var 7))) (.mulL 3 (.var 8))) (.mulL 4 (.var 13))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.mulL 6 (.var 0)) (.mulL 4 (.var 3))) (.mulL 2 (.var 4))) (.mulL 4 (.var 6))) (.mulL 22 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 13))))))) (.branch 38 (.branch 37 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.var 8)) (.mulL 3 (.var 11))) (.mulL 4 (.var 13))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 21))))) (.branch 39 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 21)))) (.leaf (.le (.num 0) (.var 22)))))) (.branch 44 (.branch 42 (.branch 41 (.leaf (.le (.num 0) (.sub (.num 1) (.var 22)))) (.leaf (.le (.num 0) (.var 23)))) (.branch 43 (.leaf (.le (.num 0) (.sub (.num 1) (.var 23)))) (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14))))))) (.branch 46 (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 2)) (.var 17)) (.var 23))) (.le (.num 0) (.sub (.var 17) (.var 23))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 23)))) (.le (.num 0) (.sub (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 23))))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.num 2)) (.var 10)) (.var 12)) (.var 21))) (.le (.num 0) (.add (.add (.var 10) (.var 12)) (.var 21))))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))))))) (.branch 56 (.branch 52 (.branch 50 (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 23)))) (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 6))) (.mulL 2 (.var 23)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.sub (.neg (.num 2)) (.var 1)) (.var 3)) (.var 12)) (.var 22))) (.le (.num 0) (.sub (.sub (.sub (.var 1) (.var 3)) (.var 12)) (.var 22)))))) (.branch 51 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))))) (.branch 54 (.branch 53 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1)))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 9)) (.num 0))) (.le (.num 0) (.sub (.var 9) (.num 1)))))))) (.branch 60 (.branch 58 (.branch 57 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.sub (.add (.mulL (-1) (.var 10)) (.var 12)) (.mulL 1 (.var 24))) (.var 25)))) (.le (.num 0) (.sub (.add (.sub (.add (.mulL (-1) (.var 10)) (.var 12)) (.mulL 1 (.var 24))) (.var 25)) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.sub (.mulL (-1) (.var 17)) (.mulL 1 (.var 22))) (.var 24)))) (.le (.num 0) (.sub (.add (.sub (.mulL (-1) (.var 17)) (.mulL 1 (.var 22))) (.var 24)) (.num 2)))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.add (.sub (.sub (.mulL 2 (.var 14)) (.mulL 1 (.var 17))) (.mulL 1 (.var 19))) (.var 24)))) (.le (.num 0) (.sub (.add (.sub (.sub (.mulL 2 (.var 14)) (.mulL 1 (.var 17))) (.mulL 1 (.var 19))) (.var 24)) (.num 0))))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.sub (.var 7) (.num 1))))))) (.branch 62 (.branch 61 (.leaf (.le (.num 0) (.add (.add (.var 26) (.var 23)) (.var 18)))) (.leaf (.alt (.le (.num 0) (.add (.var 26) (.var 25))) (.le (.num 0) (.add (.add (.sub (.var 26) (.var 19)) (.var 18)) (.var 21)))))) (.branch 63 (.leaf (.both (.le (.num 0) (.var 25)) (.le (.num 0) (.sub (.num 1) (.var 25))))) (.branch 64 (.leaf (.both (.le (.num 0) (.var 24)) (.le (.num 0) (.sub (.num 1) (.var 24))))) (.leaf (.lt (.add (.add (.add (.sub (.sub (.add (.sub (.add (.sub (.add (.sub (.mulL 4 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 3))) (.mulL 1 (.var 4))) (.mulL 1 (.var 5))) (.mulL 1 (.var 6))) (.mulL 14 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 10))) (.mulL 7 (.var 11))) (.mulL 2 (.var 13))) (.mulL 2 (.var 26))) (.num 0))))))))))
  (.step 44 (.step 27 (.step 30 (.step 48 (.step 43 (.sum 17 18 0x282ca05612400d07a88a8d40c401b0d0a078243c100a2208160e0c0c4660a34111e04808242a) (.sum 14 14 0x30224068158c1850b903cd15340c40d8c2861814227198c1a)) (.step 53 (.sum 18 18 0x1d080740a3100024481d200742e1d0b0703c3d1507036190f8a05812180d422301a8e4780709b1404) (.sum 16 18 0x1420140a1480240e142e142c103c14541036243e2058186034222468406a24780c269404))) (.sum 21 20 0x4b20e2590c88a8004b4800f20f02f1185a8581a4424b01e4b1151a406c1e42807a0903d040068809605822a342591e07483595404)) (.sum 12 3 0xc54836858)) (.step 48 (.sum 13 7 0x50e182940c60841610c1466) (.step 57 (.step 53 (.step 61 (.step 58 (.sum 22 20 0x1f90e00e4200830281b4161af050524000ed2003041e1af0400b4441290f801c401481a84a0741d81e87647d1291f81a4268150104a430) (.step 43 (.sum 18 20 0x410e0440a0d02044161d05084000f120c056212001c1e190b0741003110c0582c1a8c478101e8447d0909b5c04) (.step 30 (.step 45 (.sum 19 20 0x228704d020120b074480c0ac392008a170e42c22078090300e1414058090b445088a8350b478220f4451f42a0d47404) (.sum 18 19 0x34381d080740a3100024481d200742e1d0b0703c09148643e12168d422301a874781c1e8747d0709b1404)) (.step 47 (.step 55 (.step 45 (.step 59 (.step 49 (.step 29 (.sum 18 22 0xd0807408240e8f400111204c50241589480250b80c46130b0903c251484c2824160486213088d06a481e9247d0f06a1404) (.step 56 (.sum 20 22 0x10c0a06c08104162003a8a400204340fc48304502048046452234280243e46058300623086a2006e2e0704007a1247d2e47f25c041042a) (.sum 22 21 0x11420185000064500e12003241e2f9061ae42e02311a724521890a04e43e015102720580181885506a7d81c1ae0741c01ea6647d1211f8e941a))) (.step 56 (.sum 20 23 0x764382e41c2e432154080b4800a41e05c461742c2e03c6b40c014405f058160622f85a2c4220906a1607016072a30761607a0e41a00c264f404) (.sum 20 21 0x5c200840a10c801e41e3d41882c2eacc52154282143e03440ac8580d8620dc4e1b06ab1070828742107ad247d2ec7e4bc1a1fc04))) (.sum 17 20 0x121c07028883844321240030604858a85e201e29148887c50602211101a9d0ec407a223e87068284d2404)) (.sum 17 20 0x121c07028883844327600092001830242c542f100f148a4443e282d1108880d4407a223e87068284d2404)) (.sum 17 16 0x321905020682834000a240d200188c342c301e0d04080d4606e303d191f448352404)) (.sum 17 20 0x321009028c8386432260a09120c90014461a1620178c0781c241a29070a060b0806a603d311f42835e404))))) (.step 43 (.sum 16 20 0x4438140a140814161c142400144820562480142e242c144a1c1030581422306a3478107a0c26d404) (.step 45 (.sum 19 19 0x450e09a04024160e8901815872401142e1c858090300e141144a280b0121688a111506a168f0441e82a0d47404) (.sum 18 18 0xd0e074201d028c4000912074801d0b8742c09148744a190f8485a35088c06a1d1e0707a0709b1404)))) (.step 50 (.sum 12 3 0xc0286486a) (.step 61 (.step 50 (.sum 18 20 0x110e0740a1105814140f120848007078940e190b0141003110606030190b468501a8c478101e8447d0909b5c04) (.step 46 (.step 30 (.sum 19 20 0x1e870050283a400742e100b8071183a160844c0e0781c160ba11040640a8cc2d1a03a3c0707a0e8fa05068221341404) (.step 47 (.sum 18 21 0x743821070843211200141818170442c3c178644c200f0b452090f858603908884682c1a8807a211f4341a0f09aa404) (.step 54 (.step 56 (.sum 21 21 0x245020a400510784188c4305e0b61210114842850024402002c009088840c8064661ea3410e1b0040e0020724103d2011f40a83543404) (.sum 18 20 0xd0e0541407120548015078340e10170444c150400c40061907c680a1a88070281e9247d211f82c1a0709a4c04)) (.sum 20 21 0xb4382241c2243202448224801c05c084461142c1c44c2203c08c24384220c0640646618c681986c4407a4447d0d41a05c26fe404)))) (.step 54 (.step 47 (.sum 17 19 0x130284900405c5c2f0509208a414282225110f840b070600432111a2f0d4306c203d111f41834a404) (.sum 22 20 0x2052002d41e0081704044620e1782a42420514840c280091280243e0131008105820a19006c661e51a07e06c4081e90247d02f06a85404)) (.sum 19 19 0x490287a401005c0788c1f091022907c282089403040821f0f058110c024191b8351706c3c0f4791f4120d4b404)))) (.step 50 (.sum 16 18 0x1438240a141614482480240e142e242c144a1860142220643468506a3478107a0c26d404) (.sum 19 19 0x1d0e02a050f4801e85c171187a160f44a1087c0c160303017422180c84d1a098350f4781e0f405068121371404))))) (.sum 12 5 0xc52858c4e872c7f))))
  ⟨⟨⟨⟨⟨⟨a4,a2⟩,⟨t,b0⟩⟩,⟨⟨S,E⟩,⟨f2,c2⟩⟩⟩,⟨⟨⟨h0,g7⟩,⟨W,U⟩⟩,⟨⟨c3,q⟩,⟨I,c1⟩⟩⟩⟩,⟨⟨⟨⟨B,n⟩,⟨f5,r⟩⟩,⟨⟨f9,y⟩,⟨d5,c4⟩⟩⟩,⟨⟨⟨u,K⟩,⟨a5,f4⟩⟩,⟨⟨A,rowX63⟩,⟨e4,j⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨j8,d6⟩,⟨h6,c9⟩⟩,⟨⟨a8,g3⟩,⟨e1,l4⟩⟩⟩,⟨⟨⟨b3,f7⟩,⟨e9,b4⟩⟩,⟨⟨j9,m6⟩,⟨c8,d7⟩⟩⟩⟩,⟨⟨⟨⟨k8,l0⟩,⟨plusaug0,plusaug26⟩⟩,⟨⟨plusaug29,plusaug30⟩,⟨plusaug35,plusaug74⟩⟩⟩,⟨⟨⟨pluscut23,pluscut26⟩,⟨pluscut34,plusintI⟩⟩,⟨⟨plusm2,plusm4⟩,⟨plusrH,⟨plusrU,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree69PaMix_part1 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rC rU fee:ℤ}
 (a4:0≤ i)
 (a2:0≤ -i+e)
 (t:0≤ H)
 (b0:0≤ 1-i-H)
 (S:0≤ a)
 (E:0≤ a-z)
 (f2:0≤ z)
 (c2:0≤ 1-z)
 (h0:0≤ m)
 (g7:0≤ 2*o+4*g-m)
 (W:0≤ k+2*i-m)
 (U:0≤ -2*d+o)
 (c3:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (I:0≤ yy)
 (c1:0≤ -l+2*s-o)
 (B:0≤ -d+o-z+i)
 (n:0≤ k+3*i+T)
 (f5:0≤ -2*l+4*i+3*m)
 (r:0≤ -k+2*a+4*R-4*H+2*xr)
 (f9:0≤ k-2*a-4*R+4*H-2*xr)
 (y:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d5:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (u:0≤ -a+o-2*R+T+2*g-uu)
 (K:0≤ a-o-yy+R-g+zz)
 (f4:0≤ xr-yr∨0≤ xr)
 (A:0≤ -yr)
 (e4:0≤ yr-uu∨0≤ yr-zz)
 (j:0≤ 1-R-T+v)
 (j8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h6:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (c9:0≤ 6*k+4*a+2*d-4*z+22*i-2*b+4*v)
 (a8:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (g3:0≤ 1-rA)
 (e1:0≤ -R-T+v+rA)
 (e9:0≤ 1-rC)
 (b4:0≤ -g∨0≤ -1+g)
 (j9:0≤ -2-xr+rC∨0≤ xr-rC)
 (m6:0≤ -k-2*z+2*rC∨0≤ -4+k+2*z-2*rC)
 (c8:0≤ -2-R-T-rA∨0≤ R+T+rA)
 (d7:0≤ -z∨0≤ -1+z)
 (k8:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusaug78:0≤ -(g)+(1)∨0≤ (g)-(2))
 (pluscut34:0≤ (-2)-(2*g-1*xr-1*uu+rU)∨0≤ (2*g-1*xr-1*uu+rU)-(0))
 (plusintI:0≤ -i∨0≤ i-1)
 (plusm2:0≤ fee+rC+yr)
 (plusrU:0≤ rU∧0≤ 1-rU)
 (bad62:4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*fee<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf xr)))) (.branch 21 (.branch 19 (.leaf yr) (.branch 20 (.leaf uu) (.leaf zz))) (.branch 23 (.branch 22 (.leaf rA) (.leaf rC)) (.branch 24 (.leaf rU) (.leaf fee))))))
  (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 4 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.branch 5 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 6))) (.branch 8 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 16))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16))))) (.branch 12 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.branch 15 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))) (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17)))))))) (.branch 23 (.branch 21 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.branch 22 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 18))))))) (.branch 25 (.branch 24 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 19)))) (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 19))))) (.branch 26 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 20)))) (.leaf (.alt (.le (.num 0) (.sub (.var 17) (.var 18))) (.le (.num 0) (.var 17))))))))) (.branch 40 (.branch 33 (.branch 30 (.branch 28 (.leaf (.le (.num 0) (.neg (.var 18)))) (.branch 29 (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.sub (.var 18) (.var 20))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13)))))) (.branch 31 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.branch 32 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.add (.sub (.sub (.mulL 12 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 4 (.var 3))) (.var 5)) (.var 6)) (.mulL 40 (.var 7))) (.mulL 3 (.var 8))) (.mulL 4 (.var 13))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.mulL 6 (.var 0)) (.mulL 4 (.var 3))) (.mulL 2 (.var 4))) (.mulL 4 (.var 6))) (.mulL 22 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 13)))))))) (.branch 36 (.branch 34 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.var 8)) (.mulL 3 (.var 11))) (.mulL 4 (.var 13))))) (.branch 35 (.leaf (.le (.num 0) (.sub (.num 1) (.var 21)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 21)))))) (.branch 38 (.branch 37 (.leaf (.le (.num 0) (.sub (.num 1) (.var 22)))) (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14)))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 2)) (.var 17)) (.var 22))) (.le (.num 0) (.sub (.var 17) (.var 22))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 22)))) (.le (.num 0) (.sub (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 22)))))))))) (.branch 47 (.branch 43 (.branch 41 (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.num 2)) (.var 10)) (.var 12)) (.var 21))) (.le (.num 0) (.add (.add (.var 10) (.var 12)) (.var 21))))) (.branch 42 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 22)))) (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 6))) (.mulL 2 (.var 22)))))))) (.branch 45 (.branch 44 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7))))) (.branch 46 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1)))))))) (.branch 50 (.branch 48 (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 8))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 14)) (.num 1))) (.le (.num 0) (.sub (.var 14) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.add (.sub (.sub (.mulL 2 (.var 14)) (.mulL 1 (.var 17))) (.mulL 1 (.var 19))) (.var 23)))) (.le (.num 0) (.sub (.add (.sub (.sub (.mulL 2 (.var 14)) (.mulL 1 (.var 17))) (.mulL 1 (.var 19))) (.var 23)) (.num 0))))))) (.branch 52 (.branch 51 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.leaf (.le (.num 0) (.add (.add (.var 24) (.var 22)) (.var 18))))) (.branch 53 (.leaf (.both (.le (.num 0) (.var 23)) (.le (.num 0) (.sub (.num 1) (.var 23))))) (.leaf (.lt (.add (.add (.add (.sub (.sub (.add (.sub (.add (.sub (.add (.sub (.mulL 4 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 3))) (.mulL 1 (.var 4))) (.mulL 1 (.var 5))) (.mulL 1 (.var 6))) (.mulL 14 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 10))) (.mulL 7 (.var 11))) (.mulL 2 (.var 13))) (.mulL 2 (.var 24))) (.num 0)))))))))
  (.step 46 (.step 28 (.step 41 (.step 48 (.step 39 (.step 49 (.sum 22 22 0xa010d82f4081110588246a209078820386e11205b40c0ab090734281ff0482843e1910e80143c1681388a05c398189044663991a1c24041910c07d42a) (.step 42 (.step 38 (.step 26 (.step 37 (.sum 17 18 0x282ca04a12350d07a8890d40c401a0d0a078243c100a1f08130e0a8c4580a2d111984808242a) (.sum 15 14 0x6041c14880c812860c5448a81880d0612142850a8716060d142a)) (.sum 12 3 0xc4883484c)) (.sum 15 11 0x90d8a0a44064891103061214281824813102a142a)) (.step 50 (.step 37 (.step 40 (.sum 20 22 0xa4360d40a0e41606c424c04a1c46a1842e1e0501742c0a8521e4463644802c2407c1201054544223185c1806238466184690c426e0c04) (.sum 19 19 0x390d8d2050a4169c80029108a0251446a1885c301409a16180521807003090622201c12280a87817142336e404)) (.step 40 (.sum 17 19 0x190d85810804a123507060c85c4050121611118c0710448520618139c844405c8432111985834e404) (.step 38 (.step 26 (.sum 18 18 0x1d080740a3100024421d1a8742e1d0b070383d1207034190e8a04c12150d42230170e4660709b1404) (.sum 12 3 0xc4883484c)) (.sum 16 18 0x6436740894001442604a346a642e60500c40342c603834286444604c405c6466241a6404)))) (.sum 16 16 0x44362c0a0c163414246a185224481424443a10544422405c586444660c1ae404)))) (.sum 18 18 0x390d85c0a15059b4001d1a8541e381481448050903412390e80c3c1a138e42234170c0603919b1404)) (.sum 16 17 0x4436240a1c082c00246a0c18442e242c40384448443a8422405c406044661c1ae404)) (.sum 15 14 0xa1b142028143108a35142e2858614881c2448284461712335c04)) (.step 38 (.step 26 (.step 42 (.step 37 (.sum 17 18 0x282ca04a12350d07a8890d40c401a0d0a078243c100a1f08130e0a8c4580a2d111984808242a) (.sum 15 14 0x6041c14880c812860c5448a81880d0612142850a8716060d142a)) (.sum 18 18 0x41080e41c390c8a4000d108746a150600c401d0b0e03839120e03438130705428170e4660506a8404)) (.sum 12 3 0xc4883484c)) (.step 42 (.sum 15 11 0x90d8a0a44064891103061214281824813102a142a) (.sum 23 20 0x3cc86c381080c120e18243224e8000f910879a3503241e0778803050b0c101c0964480328500150f01902608f05424e0b87991982a20d587404)))) (.step 43 (.sum 12 3 0xc0285685c) (.step 42 (.step 38 (.step 26 (.step 37 (.sum 17 18 0x282ca04a12350d07a8890d40c401a0d0a078243c100a1f08130e0a8c4580a2d111984808242a) (.sum 15 14 0x6041c14880c812860c5448a81880d0612142850a8716060d142a)) (.sum 12 3 0xc4883484c)) (.sum 15 11 0x90d8a0a44064891103061214281824813102a142a)) (.step 28 (.step 47 (.step 38 (.step 26 (.sum 16 17 0x44363420340a1442346a240e20341c241428243a30542422545a705c485e6466e404) (.sum 12 3 0xc4883484c)) (.sum 15 13 0x2436282c51a86200c241850413042a145a20b861792335404)) (.step 41 (.sum 16 16 0x44362c0a0c16246a185224481424443a10544422145a585c305e44660c1ae404) (.step 48 (.step 43 (.step 37 (.sum 16 15 0x2436240a14161442204a246a142c34480c2408541c5a305c185e4466b404) (.sum 12 2 0x84a856)) (.sum 17 18 0xc86c240a2235050382880142c2a24070908874185422110c15838b4705c242f0818108cdc404)) (.sum 16 17 0x44363c0a246a0c18442e242c185240384448443a8422445a285c406044661c1ae404)))) (.sum 16 16 0x44361420441c44320c42246a2c0e0c40242c403820542c5a505c4466141acc04)))))
  ⟨⟨⟨⟨⟨a4,⟨a2,t⟩⟩,⟨b0,⟨S,E⟩⟩⟩,⟨⟨f2,⟨c2,h0⟩⟩,⟨⟨g7,W⟩,⟨U,c3⟩⟩⟩⟩,⟨⟨⟨q,⟨I,c1⟩⟩,⟨⟨B,n⟩,⟨f5,r⟩⟩⟩,⟨⟨f9,⟨y,d5⟩⟩,⟨⟨c4,u⟩,⟨K,f4⟩⟩⟩⟩⟩,⟨⟨⟨⟨A,⟨e4,j⟩⟩,⟨j8,⟨h6,c9⟩⟩⟩,⟨⟨a8,⟨g3,e1⟩⟩,⟨⟨e9,b4⟩,⟨j9,m6⟩⟩⟩⟩,⟨⟨⟨c8,⟨d7,k8⟩⟩,⟨⟨plusaug0,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩⟩,⟨⟨plusaug35,⟨plusaug78,pluscut34⟩⟩,⟨⟨plusintI,plusm2⟩,⟨plusrU,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree69PaMix_part2 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rC rU rH fee:ℤ}
 (a4:0≤ i)
 (a2:0≤ -i+e)
 (t:0≤ H)
 (b0:0≤ 1-i-H)
 (S:0≤ a)
 (E:0≤ a-z)
 (f2:0≤ z)
 (c2:0≤ 1-z)
 (h0:0≤ m)
 (g7:0≤ 2*o+4*g-m)
 (W:0≤ k+2*i-m)
 (U:0≤ -2*d+o)
 (c3:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (I:0≤ yy)
 (c1:0≤ -l+2*s-o)
 (B:0≤ -d+o-z+i)
 (n:0≤ k+3*i+T)
 (f5:0≤ -2*l+4*i+3*m)
 (r:0≤ -k+2*a+4*R-4*H+2*xr)
 (f9:0≤ k-2*a-4*R+4*H-2*xr)
 (y:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d5:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (u:0≤ -a+o-2*R+T+2*g-uu)
 (K:0≤ a-o-yy+R-g+zz)
 (a5:0≤ -a+o+yy-R+g-zz)
 (f4:0≤ xr-yr∨0≤ xr)
 (A:0≤ -xr∨0≤ -yr)
 (rowX63:0≤ -uu+zz∨0≤ -yr+zz)
 (e4:0≤ yr-uu∨0≤ yr-zz)
 (j:0≤ 1-R-T+v)
 (j8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d6:0≤ 6*k+3*a-z+20*i-2*b+4*v)
 (h6:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (c9:0≤ 6*k+4*a+2*d-4*z+22*i-2*b+4*v)
 (a8:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (g3:0≤ 1-rA)
 (e1:0≤ -R-T+v+rA)
 (l4:0≤ rB)
 (b3:0≤ 1-rB)
 (f7:0≤ rC)
 (e9:0≤ 1-rC)
 (b4:0≤ -g∨0≤ -1+g)
 (j9:0≤ -2-xr+rC∨0≤ xr-rC)
 (m6:0≤ -k-2*z+2*rC∨0≤ -4+k+2*z-2*rC)
 (c8:0≤ -2-R-T-rA∨0≤ R+T+rA)
 (d7:0≤ -z∨0≤ -1+z)
 (k8:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (l0:0≤ -2-l+a+T+rB∨0≤ l-a-T-rB)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusaug74:0≤ -(yy)+(0)∨0≤ (yy)-(1))
 (plusaug78:0≤ -(g)+(1)∨0≤ (g)-(2))
 (pluscut23:0≤ (0)-(-1*R+T-1*rU+rH)∨0≤ (-1*R+T-1*rU+rH)-(2))
 (pluscut26:0≤ (0)-(-1*xr-1*rB+rU)∨0≤ (-1*xr-1*rB+rU)-(2))
 (pluscut34:0≤ (-2)-(2*g-1*xr-1*uu+rU)∨0≤ (2*g-1*xr-1*uu+rU)-(0))
 (plusintI:0≤ -i∨0≤ i-1)
 (plusm2:0≤ fee+rC+yr)
 (plusm4:0≤ fee+rH∨0≤ fee-uu+yr+rA)
 (plusrH:0≤ rH∧0≤ 1-rH)
 (plusrU:0≤ rU∧0≤ 1-rU)
 (bad62:4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*fee<0) : False:=by
 rcases A with A|A
 ·exact tree69PaMix_part0 a4 a2 t b0 S E f2 c2 h0 g7 W U c3 q I c1 B n f5 r f9 y d5 c4 u K a5 f4 A rowX63 e4 j j8 d6 h6 c9 a8 g3 e1 l4 b3 f7 e9 b4 j9 m6 c8 d7 k8 l0 plusaug0 plusaug26 plusaug29 plusaug30 plusaug35 plusaug74 pluscut23 pluscut26 pluscut34 plusintI plusm2 plusm4 plusrH plusrU bad62
 ·exact tree69PaMix_part1 a4 a2 t b0 S E f2 c2 h0 g7 W U c3 q I c1 B n f5 r f9 y d5 c4 u K f4 A e4 j j8 h6 c9 a8 g3 e1 e9 b4 j9 m6 c8 d7 k8 plusaug0 plusaug26 plusaug29 plusaug30 plusaug35 plusaug78 pluscut34 plusintI plusm2 plusrU bad62

set_option maxHeartbeats 14000000 in
private theorem tree69PaMix_part3 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rC rG rU rH fee:ℤ}
 (a4:0≤ i)
 (a2:0≤ -i+e)
 (t:0≤ H)
 (b0:0≤ 1-i-H)
 (S:0≤ a)
 (E:0≤ a-z)
 (f2:0≤ z)
 (h0:0≤ m)
 (g7:0≤ 2*o+4*g-m)
 (W:0≤ k+2*i-m)
 (U:0≤ -2*d+o)
 (c3:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (f1:0≤ g)
 (I:0≤ yy)
 (c1:0≤ -l+2*s-o)
 (B:0≤ -d+o-z+i)
 (n:0≤ k+3*i+T)
 (f5:0≤ -2*l+4*i+3*m)
 (r:0≤ -k+2*a+4*R-4*H+2*xr)
 (f9:0≤ k-2*a-4*R+4*H-2*xr)
 (y:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d5:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (u:0≤ -a+o-2*R+T+2*g-uu)
 (K:0≤ a-o-yy+R-g+zz)
 (a5:0≤ -a+o+yy-R+g-zz)
 (f4:0≤ xr-yr∨0≤ xr)
 (A:0≤ -xr∨0≤ -yr)
 (rowX63:0≤ -uu+zz∨0≤ -yr+zz)
 (e4:0≤ yr-uu∨0≤ yr-zz)
 (j:0≤ 1-R-T+v)
 (j8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d6:0≤ 6*k+3*a-z+20*i-2*b+4*v)
 (h6:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (c9:0≤ 6*k+4*a+2*d-4*z+22*i-2*b+4*v)
 (a8:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (g3:0≤ 1-rA)
 (l4:0≤ rB)
 (b3:0≤ 1-rB)
 (f7:0≤ rC)
 (e9:0≤ 1-rC)
 (b4:0≤ -g∨0≤ -1+g)
 (j9:0≤ -2-xr+rC∨0≤ xr-rC)
 (m6:0≤ -k-2*z+2*rC∨0≤ -4+k+2*z-2*rC)
 (d7:0≤ -z∨0≤ -1+z)
 (k8:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (l0:0≤ -2-l+a+T+rB∨0≤ l-a-T-rB)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusaug74:0≤ -(yy)+(0)∨0≤ (yy)-(1))
 (pluscut2:0≤ (-2)-(g-yy-rG)∨0≤ (g-yy-rG)-(0))
 (pluscut23:0≤ (0)-(-1*R+T-1*rU+rH)∨0≤ (-1*R+T-1*rU+rH)-(2))
 (pluscut26:0≤ (0)-(-1*xr-1*rB+rU)∨0≤ (-1*xr-1*rB+rU)-(2))
 (pluscut34:0≤ (-2)-(2*g-1*xr-1*uu+rU)∨0≤ (2*g-1*xr-1*uu+rU)-(0))
 (plusintI:0≤ -i∨0≤ i-1)
 (plusm2:0≤ fee-zz+yr+rG)
 (plusm4:0≤ fee+rH∨0≤ fee-uu+yr+rA)
 (plusrG:0≤ rG∧0≤ 1-rG)
 (plusrH:0≤ rH∧0≤ 1-rH)
 (plusrU:0≤ rU∧0≤ 1-rU)
 (bad62:4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*fee<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf xr) (.leaf yr)) (.branch 20 (.leaf uu) (.leaf zz)))) (.branch 24 (.branch 22 (.leaf rA) (.branch 23 (.leaf rB) (.leaf rC))) (.branch 26 (.branch 25 (.leaf rG) (.leaf rU)) (.branch 27 (.leaf rH) (.leaf fee))))))
  (.branch 32 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15))))) (.branch 3 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))) (.branch 7 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.var 16)))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16))))) (.branch 11 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 14)))) (.branch 15 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))))) (.branch 22 (.branch 21 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 18)))))) (.branch 23 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 19))))))) (.branch 28 (.branch 26 (.branch 25 (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 19)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 20))))) (.branch 27 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 20)))) (.leaf (.alt (.le (.num 0) (.sub (.var 17) (.var 18))) (.le (.num 0) (.var 17)))))) (.branch 30 (.branch 29 (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.neg (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.var 20))) (.le (.num 0) (.add (.neg (.var 18)) (.var 20)))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.sub (.var 18) (.var 20))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13))))))))) (.branch 48 (.branch 40 (.branch 36 (.branch 34 (.branch 33 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 3 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 13)))))) (.branch 35 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.add (.sub (.sub (.mulL 12 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 4 (.var 3))) (.var 5)) (.var 6)) (.mulL 40 (.var 7))) (.mulL 3 (.var 8))) (.mulL 4 (.var 13))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.mulL 6 (.var 0)) (.mulL 4 (.var 3))) (.mulL 2 (.var 4))) (.mulL 4 (.var 6))) (.mulL 22 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 13))))))) (.branch 38 (.branch 37 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.var 8)) (.mulL 3 (.var 11))) (.mulL 4 (.var 13))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 21))))) (.branch 39 (.leaf (.le (.num 0) (.var 22))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22))))))) (.branch 44 (.branch 42 (.branch 41 (.leaf (.le (.num 0) (.var 23))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 23))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 2)) (.var 17)) (.var 23))) (.le (.num 0) (.sub (.var 17) (.var 23))))))) (.branch 46 (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 23)))) (.le (.num 0) (.sub (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 23)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6)))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 23)))) (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 6))) (.mulL 2 (.var 23)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.sub (.neg (.num 2)) (.var 1)) (.var 3)) (.var 12)) (.var 22))) (.le (.num 0) (.sub (.sub (.sub (.var 1) (.var 3)) (.var 12)) (.var 22))))))))) (.branch 56 (.branch 52 (.branch 50 (.branch 49 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7))))) (.branch 51 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))))) (.branch 54 (.branch 53 (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 9)) (.num 0))) (.le (.num 0) (.sub (.var 9) (.num 1)))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.sub (.sub (.var 14) (.var 9)) (.var 24)))) (.le (.num 0) (.sub (.sub (.sub (.var 14) (.var 9)) (.var 24)) (.num 0))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.sub (.add (.mulL (-1) (.var 10)) (.var 12)) (.mulL 1 (.var 25))) (.var 26)))) (.le (.num 0) (.sub (.add (.sub (.add (.mulL (-1) (.var 10)) (.var 12)) (.mulL 1 (.var 25))) (.var 26)) (.num 2)))))))) (.branch 60 (.branch 58 (.branch 57 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.sub (.mulL (-1) (.var 17)) (.mulL 1 (.var 22))) (.var 25)))) (.le (.num 0) (.sub (.add (.sub (.mulL (-1) (.var 17)) (.mulL 1 (.var 22))) (.var 25)) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.add (.sub (.sub (.mulL 2 (.var 14)) (.mulL 1 (.var 17))) (.mulL 1 (.var 19))) (.var 25)))) (.le (.num 0) (.sub (.add (.sub (.sub (.mulL 2 (.var 14)) (.mulL 1 (.var 17))) (.mulL 1 (.var 19))) (.var 25)) (.num 0)))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.leaf (.le (.num 0) (.add (.add (.sub (.var 27) (.var 20)) (.var 18)) (.var 24)))))) (.branch 62 (.branch 61 (.leaf (.alt (.le (.num 0) (.add (.var 27) (.var 26))) (.le (.num 0) (.add (.add (.sub (.var 27) (.var 19)) (.var 18)) (.var 21))))) (.leaf (.both (.le (.num 0) (.var 24)) (.le (.num 0) (.sub (.num 1) (.var 24)))))) (.branch 63 (.leaf (.both (.le (.num 0) (.var 26)) (.le (.num 0) (.sub (.num 1) (.var 26))))) (.branch 64 (.leaf (.both (.le (.num 0) (.var 25)) (.le (.num 0) (.sub (.num 1) (.var 25))))) (.leaf (.lt (.add (.add (.add (.sub (.sub (.add (.sub (.add (.sub (.add (.sub (.mulL 4 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 3))) (.mulL 1 (.var 4))) (.mulL 1 (.var 5))) (.mulL 1 (.var 6))) (.mulL 14 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 10))) (.mulL 7 (.var 11))) (.mulL 2 (.var 13))) (.mulL 2 (.var 27))) (.num 0))))))))))
  (.step 51 (.step 54 (.sum 17 17 0x2420421903020182844122e00091208900442c120819038c0cc806c423b411ec18316404) (.step 27 (.step 30 (.sum 18 20 0x790712432050203400051209480190b83c46250b0603c1903060360d0a0642228198c06c491d8647b210630404) (.step 28 (.sum 22 20 0x12c0e22641c5790c836c0003f120644800650783bc1608b1184b42c2580f03840c3200d83ec2800b1006e8663201b0c847625f06193c04) (.sum 22 20 0x12c0e22641c5790c836c0003f120644800650783bc1608b1184b42c2580f03840c1f40d83ec2800b1006e8663201b0c847625f06193c04))) (.step 43 (.sum 12 3 0xc52836856) (.step 44 (.step 28 (.step 46 (.sum 13 7 0x40e182540c60741590b9462) (.step 58 (.step 29 (.sum 16 20 0x6038641c4408603a14483480642e0c46342c940c1c289056485864224066606c907464762418c404) (.step 42 (.sum 17 16 0x620e190c8281034121a0005120c0a8348006230d0b0681c40663036191d848312404) (.step 60 (.step 57 (.sum 22 20 0x1f80e00e4200830281b4141af048524000ed2003041e1af0380b4441290f801c401481984a0721d81e07647d1291f81a4268150104a430) (.step 55 (.step 56 (.step 30 (.sum 16 21 0x6038641c4408603a14483480642e0c46342c603c940c1c289056485864224066606c907464762418c404) (.step 47 (.step 53 (.sum 20 21 0x10c0a06c08104142003a8a400204340fc485e44e2048018036234280243e3005e308662006a2e06e2e070400781247d25c041042a) (.sum 17 15 0x190c8281034121a000512069000c461a160d03880cc606a323b191ec48312404)) (.sum 20 23 0x760382e41c2e432154080b4800a41e05c461742c2e03c6b40c014405f0561605e2f8582c422090661606e16070a3074160780e41800c264f404))) (.sum 12 4 0x836c4c870c7f)) (.sum 20 19 0x74200140a1f400144801441e48416a042e02c46e6036234281e43e024401f066be06ea007228078e647d1e47e57418))) (.sum 16 19 0x60384408144860543480642e0c46342c940c1c28644a9056485864224066907460782418c404)))) (.step 60 (.sum 18 21 0xb40a4107104321f0486448352000c46210b050360b09064500b0a0305c4c1993074411d8a078411eca47d1d063f404) (.sum 19 20 0x3c838490c85a04054481e900310b816230f42c0c06c0d0a062250c422280cc301b0483a12476180f0191ec520c4e404)))) (.step 30 (.step 58 (.sum 15 19 0x40e220e2432290050b8623142c20789030614105610b05088833206c20e891d8a0c5404) (.step 29 (.sum 19 19 0x7907092190b40818074151207a400c42e0588c3d0b0301b0342818844501986036090743c8ec491ec520c4e404) (.sum 19 20 0x3c838490c85a040c03a0a8903d200621702c461e858300f0301b0342818844501986036090743c8ec491ec520c4e404))) (.sum 18 21 0x10038a9071a4321304814482120044160d118542c280f0940c1c0d81c24170a04056081609066401b104762d061f404))) (.sum 18 16 0x41080e41c390c8a4000d1207480150580c461d0b0e4501c160a066391d8e47b050628404))))) (.step 54 (.sum 18 17 0x2420390c824141d04834481d2000c461d0b03c102b038a46428198e06c391d9c47b050628404) (.step 48 (.sum 12 3 0xc02860866) (.step 48 (.sum 17 15 0x31070c86434121a4003118685814421a071818068c830663036191d848315404) (.step 27 (.step 46 (.step 42 (.sum 16 18 0x841c44320c121448a054248014524036142424282c10085c106034643066406c44763404) (.step 30 (.sum 14 14 0x30224068150c1650b903cd14b40c40d8c2861714227188c18) (.step 43 (.sum 17 20 0x920e390c828902480220b090b140786452501b0b0a038201c0e282b0217068c830662036111d8a8301404) (.step 28 (.sum 13 7 0x40e182540c60741590b9462) (.sum 15 11 0x80e0a09440648a5103061214281820815902e142a))))) (.step 52 (.sum 18 19 0x1e41c490c894800f118342c05108c0360d0906450190a0305c251909066241a0c06c491d8647b210627404) (.sum 18 19 0x1841c490c894800b118642c0910860360709034500d0a0185c131909066121a0606c491d8c47b1d0633404))) (.step 43 (.sum 12 3 0xc52836856) (.step 56 (.step 46 (.step 28 (.sum 13 7 0x40e182540c60741590b9462) (.sum 15 11 0x80e0a09440648a5103061214281820815902e142a)) (.step 45 (.sum 17 15 0x19070c864348006230d0b02884605a32280c17068c89066323b191ec48315404) (.step 29 (.sum 20 20 0x3241c1e4321403a01448194801442e0bc461942c1605a0a03605428144220b0601a464040661406c324761e47b0d41898404) (.step 52 (.sum 21 18 0x12c07400c4825a400650784a88c4c05a2581b0650904b85002c4025c300171888d8c84b0684b23b2591ec0d83175c04) (.sum 18 19 0xa41c290c8a03a05120a48011118542c1c16850360b0902c28181803c64101987868511d9447b0d0639404))))) (.sum 12 4 0x836c4c870c7f))))))))
  ⟨⟨⟨⟨⟨⟨a4,a2⟩,⟨t,b0⟩⟩,⟨⟨S,E⟩,⟨f2,h0⟩⟩⟩,⟨⟨⟨g7,W⟩,⟨U,c3⟩⟩,⟨⟨q,f1⟩,⟨I,c1⟩⟩⟩⟩,⟨⟨⟨⟨B,n⟩,⟨f5,r⟩⟩,⟨⟨f9,y⟩,⟨d5,c4⟩⟩⟩,⟨⟨⟨u,K⟩,⟨a5,f4⟩⟩,⟨⟨A,rowX63⟩,⟨e4,j⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨j8,d6⟩,⟨h6,c9⟩⟩,⟨⟨a8,g3⟩,⟨l4,b3⟩⟩⟩,⟨⟨⟨f7,e9⟩,⟨b4,j9⟩⟩,⟨⟨m6,d7⟩,⟨k8,l0⟩⟩⟩⟩,⟨⟨⟨⟨plusaug0,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩,⟨⟨plusaug35,plusaug74⟩,⟨pluscut2,pluscut23⟩⟩⟩,⟨⟨⟨pluscut26,pluscut34⟩,⟨plusintI,plusm2⟩⟩,⟨⟨plusm4,plusrG⟩,⟨plusrH,⟨plusrU,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 140000000 in
private theorem tree69PaMix {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rG rU rH fee:ℤ}
 (a4:0≤ i)
 (a2:0≤ -i+e)
 (t:0≤ H)
 (b0:0≤ 1-i-H)
 (S:0≤ a)
 (E:0≤ a-z)
 (f2:0≤ z)
 (c2:0≤ 1-z)
 (h0:0≤ m)
 (g7:0≤ 2*o+4*g-m)
 (W:0≤ k+2*i-m)
 (U:0≤ -2*d+o)
 (c3:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (f1:0≤ g)
 (I:0≤ yy)
 (c1:0≤ -l+2*s-o)
 (B:0≤ -d+o-z+i)
 (n:0≤ k+3*i+T)
 (f5:0≤ -2*l+4*i+3*m)
 (r:0≤ -k+2*a+4*R-4*H+2*xr)
 (f9:0≤ k-2*a-4*R+4*H-2*xr)
 (y:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d5:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (u:0≤ -a+o-2*R+T+2*g-uu)
 (K:0≤ a-o-yy+R-g+zz)
 (a5:0≤ -a+o+yy-R+g-zz)
 (f4:0≤ xr-yr∨0≤ xr)
 (A:0≤ -xr∨0≤ -yr)
 (rowX63:0≤ -uu+zz∨0≤ -yr+zz)
 (e4:0≤ yr-uu∨0≤ yr-zz)
 (j:0≤ 1-R-T+v)
 (j8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d6:0≤ 6*k+3*a-z+20*i-2*b+4*v)
 (h6:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (c9:0≤ 6*k+4*a+2*d-4*z+22*i-2*b+4*v)
 (a8:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (g3:0≤ 1-rA)
 (e1:0≤ -R-T+v+rA)
 (l4:0≤ rB)
 (b3:0≤ 1-rB)
 (f7:0≤ rC)
 (e9:0≤ 1-rC)
 (b4:0≤ -g∨0≤ -1+g)
 (j9:0≤ -2-xr+rC∨0≤ xr-rC)
 (m6:0≤ -k-2*z+2*rC∨0≤ -4+k+2*z-2*rC)
 (c8:0≤ -2-R-T-rA∨0≤ R+T+rA)
 (d7:0≤ -z∨0≤ -1+z)
 (k8:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (l0:0≤ -2-l+a+T+rB∨0≤ l-a-T-rB)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusaug74:0≤ -(yy)+(0)∨0≤ (yy)-(1))
 (plusaug78:0≤ -(g)+(1)∨0≤ (g)-(2))
 (pluscut2:0≤ (-2)-(g-yy-rG)∨0≤ (g-yy-rG)-(0))
 (pluscut23:0≤ (0)-(-1*R+T-1*rU+rH)∨0≤ (-1*R+T-1*rU+rH)-(2))
 (pluscut26:0≤ (0)-(-1*xr-1*rB+rU)∨0≤ (-1*xr-1*rB+rU)-(2))
 (pluscut34:0≤ (-2)-(2*g-1*xr-1*uu+rU)∨0≤ (2*g-1*xr-1*uu+rU)-(0))
 (plusintI:0≤ -i∨0≤ i-1)
 (plusm2:0≤ fee+rC+yr∨0≤ fee-zz+yr+rG)
 (plusm4:0≤ fee+rH∨0≤ fee-uu+yr+rA)
 (plusrG:0≤ rG∧0≤ 1-rG)
 (plusrH:0≤ rH∧0≤ 1-rH)
 (plusrU:0≤ rU∧0≤ 1-rU):
 0≤4*k-1*l+1*a-1*d+1*o-1*z+14*i-2*b-2*R+7*H+2*v+2*fee:=by
 by_contra! bad62
 rcases plusm2 with plusm2|plusm2
 ·exact tree69PaMix_part2 a4 a2 t b0 S E f2 c2 h0 g7 W U c3 q I c1 B n f5 r f9 y d5 c4 u K a5 f4 A rowX63 e4 j j8 d6 h6 c9 a8 g3 e1 l4 b3 f7 e9 b4 j9 m6 c8 d7 k8 l0 plusaug0 plusaug26 plusaug29 plusaug30 plusaug35 plusaug74 plusaug78 pluscut23 pluscut26 pluscut34 plusintI plusm2 plusm4 plusrH plusrU bad62
 ·exact tree69PaMix_part3 a4 a2 t b0 S E f2 h0 g7 W U c3 q f1 I c1 B n f5 r f9 y d5 c4 u K a5 f4 A rowX63 e4 j j8 d6 h6 c9 a8 g3 l4 b3 f7 e9 b4 j9 m6 d7 k8 l0 plusaug0 plusaug26 plusaug29 plusaug30 plusaug35 plusaug74 pluscut2 pluscut23 pluscut26 pluscut34 plusintI plusm2 plusm4 plusrG plusrH plusrU bad62

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r69PaMix (r:Cell .pa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pa k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .pa true (k+4*H) o l a g yy R T v fee):
 0≤4*k-1*l+1*a-1*d+1*o-1*(a%2)+14*i-2*b-2*R+7*H+2*v+2*fee:=by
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
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,nc⟩:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,ite_false,ite_true] at det
 obtain ⟨m₁,m₂,m₃,m₄,m₅⟩:=det
 refine tree69PaMix (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) (rB:=((uu)%2)) (rC:=((xr)%2)) (rD:=((zz)%2)) (rE:=((yr)%2)) (rG:=((g-yy)%2)) (rU:=((xr+uu)%2)) (rH:=((xr+uu+R-T)%2)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tz;omega
 ·clear * - tv;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pb;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - eu r18 r30;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r3 r0 r11;omega
 ·clear * - r32 r30 r18 na nb nc;omega
 ·clear * - r32 r30 r18 na nb nc;omega
 ·clear * - r32 r30 r18 na nb nc;omega
 ·clear * - r32 r30 r18 na nb nc;omega
 ·clear * - r32 r30 r18 na nb nc;omega
 ·clear * - r32 r30 r18 na nb nc;omega
 ·clear * - ;omega
 ·clear * - m₂;omega
 ·clear * - m₄;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
