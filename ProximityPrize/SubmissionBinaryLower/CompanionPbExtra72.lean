import ProximityPrize.SubmissionBinaryLower.CompanionPb71
import ProximityPrize.SubmissionBinaryLower.Mask71
set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 320000000 in
private theorem tree72pbExtra {k l s a d o z i b yy R H T v g e m pi xr yr uu zz rA:ℤ}
 (h72a6:0≤ i)
 (h72u:0≤ b)
 (h72I:0≤ -i+e)
 (h72w:0≤ H)
 (h72h4:0≤ a-z)
 (h72h8:0≤ 1-z)
 (h72b0:0≤ m)
 (h72b3:0≤ 2*o+4*g-m)
 (h72x:0≤ k+2*i-m)
 (h72V:0≤ -2*d+o)
 (h72c7:0≤ 1+2*d-o)
 (h72h:0≤ -a-2*d+3*o+i)
 (h72Q:0≤ g)
 (h72c4:0≤ s)
 (h72f0:0≤ yy)
 (h72M:0≤ -l+2*s-o)
 (h72h6:0≤ -d+o-z+i)
 (h72y:0≤ k+3*i+T)
 (h72b7:0≤ 1+4*R-e+pi)
 (h72rowX63:0≤ a+3*i+2*m-pi∨0≤ 4*i-e+4*m-pi)
 (h72b9:0≤ -2*l+4*i+3*m)
 (h72N:0≤ -k+2*a+4*R-4*H+2*xr)
 (h72f1:0≤ k-2*a-4*R+4*H-2*xr)
 (h72B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h72d6:0≤ xr-yr∨0≤ xr)
 (h72p:0≤ -xr∨0≤ -yr)
 (h72j:0≤ 1-R-T+v)
 (h72e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h72f4:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (h72L:0≤ 1-rA)
 (h72a9:0≤ -R-T+v+rA)
 (h72a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (h72G:0≤ -i∨0≤ -1+i)
 (h72a0:0≤ -H∨0≤ -1+H)
 (h72old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (h72plusaug26:0≤ 1-i)
 (h72plusaug37:0≤ k+2*i-2∨0≤ -m)
 (h72plusaug43:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (h72plusaug87:0≤ -(k)+(2)∨0≤ (k)-(4))
 (h72plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (h72plusintz:0≤ -z∨0≤ z-1)
 (h72plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (h72pluspbc12:0≤ o-2*d-1∨0≤ a+R-rA-2∨0≤ -a-R+rA)
 (h72pluspbc49:0≤ (a+R)-1∨0≤ 0-(a+R))
 (h72pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (h72existing:0≤7*k+2*s+5*a-18*d+14*o-9*z+34*i-1*b+3*yy+13*H-14*T+15*v)
 (h72x72q3:0≤ yr-uu∨0≤ yr-zz)
 (h72x72q2:0≤ zz-uu∨0≤ zz-yr)
 (h72x72M:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (h72x72V:0≤ a-o+2*R-T-2*g+uu)
 (h72x72W:0≤ a-o-yy+R-g+zz)
 (h72x72X:0≤ -a+o+yy-R+g-zz)
 (h72x72ha:0≤ z)
 (h72x72he:0≤ 1-e)
 (h72x72hc:0≤ 1-H-i)
 (h72x72aodd:0≤ -a∨0≤ a-2∨0≤ z-1)
 (h72x72eq:0≤ -s∨0≤ l-2*s+o)
 (h72x72T:0≤ pi+1+4*T)
 (h72g72red:0≤ -g∨0≤ -yy)
 (h72g72hh:0≤ e-H)
 (h72g72nog:0≤ -e∨0≤ g-1∨0≤ -o+2*d)
 (h72cp72cut1:0≤ (0)-s∨0≤ s-(1))
 (h72cp72cut2:0≤ (1)-d∨0≤ d-(2))
 : 0≤2*k+1*a-4*d+4*o-3*z+10*i-4*T+4*v:=by
 by_contra! h72goal
 exact IntSum67.M71.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf pi) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 32 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.var 8)))) (.branch 3 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6))))) (.branch 7 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.mulL (2) (.var 5)) (.mulL (4) (.var 14))) (.var 16))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL (2) (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5))))) (.branch 11 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL (2) (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL (2) (.var 4))) (.mulL (3) (.var 5))) (.var 7)))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.var 14))) (.leaf (.le (.num 0) (.var 2)))) (.branch 15 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL (2) (.var 2))) (.var 5)))))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL (3) (.var 7))) (.var 12))))) (.branch 19 (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL (4) (.var 10))) (.var 15)) (.var 17)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL (3) (.var 7))) (.mulL (2) (.var 16))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.mulL (4) (.var 7)) (.var 15)) (.mulL (4) (.var 16))) (.var 17))))))) (.branch 22 (.branch 21 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL (4) (.var 7))) (.mulL (3) (.var 16))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL (2) (.var 3))) (.mulL (4) (.var 10))) (.mulL (4) (.var 11))) (.mulL (2) (.var 18)))))) (.branch 23 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL (2) (.var 3))) (.mulL (4) (.var 10))) (.mulL (4) (.var 11))) (.mulL (2) (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL (2) (.var 3))) (.var 5)) (.mulL (4) (.var 10))) (.mulL (2) (.var 14))) (.mulL (2) (.var 19)))))))) (.branch 28 (.branch 26 (.branch 25 (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.var 18)))) (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19)))))) (.branch 27 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL (15) (.var 0)) (.mulL (20) (.var 2))) (.mulL (3) (.var 3))) (.mulL (6) (.var 4))) (.mulL (2) (.var 5))) (.var 6)) (.mulL (50) (.var 7))) (.mulL (2) (.var 8))))))) (.branch 30 (.branch 29 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.add (.sub (.sub (.mulL (12) (.var 0)) (.var 1)) (.mulL (6) (.var 2))) (.mulL (4) (.var 3))) (.var 5)) (.var 6)) (.mulL (40) (.var 7))) (.mulL (3) (.var 8))) (.mulL (4) (.var 13))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22))))) (.branch 31 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 22)))) (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.sub (.neg (.num 2)) (.var 3)) (.var 5)) (.var 10)) (.var 22))) (.le (.num 0) (.sub (.add (.sub (.var 3) (.var 5)) (.var 10)) (.var 22)))))))))) (.branch 48 (.branch 40 (.branch 36 (.branch 34 (.branch 33 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11)))))) (.branch 35 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.add (.mulL (3) (.var 0)) (.var 3)) (.mulL (2) (.var 4))) (.mulL (3) (.var 5))) (.mulL (10) (.var 7))) (.mulL (3) (.var 12))) (.mulL (4) (.var 13))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))))) (.branch 38 (.branch 37 (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL (2) (.var 7))) (.num 2))) (.le (.num 0) (.neg (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 18) (.num 0)))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 0)) (.num 2))) (.le (.num 0) (.sub (.var 0) (.num 4))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 4)))))))) (.branch 44 (.branch 42 (.branch 41 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.sub (.var 6) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.num 1) (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 3))) (.le (.num 0) (.neg (.var 6))))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.sub (.sub (.var 5) (.mulL (2) (.var 4))) (.num 1))) (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 10)) (.var 22)) (.num 2))) (.le (.num 0) (.add (.sub (.neg (.var 3)) (.var 10)) (.var 22)))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.var 3) (.var 10)) (.num 1))) (.le (.num 0) (.sub (.num 0) (.add (.var 3) (.var 10)))))))) (.branch 46 (.branch 45 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL (2) (.var 10))) (.var 7)) (.num 1))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL (3) (.var 7))) (.mulL (2) (.var 12))) (.mulL (2) (.var 13))) (.mulL (2) (.var 5))) (.mulL (4) (.var 4)))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.mulL (7) (.var 0)) (.mulL (2) (.var 2))) (.mulL (5) (.var 3))) (.mulL (18) (.var 4))) (.mulL (14) (.var 5))) (.mulL (9) (.var 6))) (.mulL (34) (.var 7))) (.mulL (1) (.var 8))) (.mulL (3) (.var 9))) (.mulL (13) (.var 11))) (.mulL (14) (.var 12))) (.mulL (15) (.var 13)))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21))))) (.leaf (.alt (.le (.num 0) (.sub (.var 21) (.var 20))) (.le (.num 0) (.sub (.var 21) (.var 19))))))))) (.branch 56 (.branch 52 (.branch 50 (.branch 49 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL (2) (.var 3))) (.var 5)) (.mulL (4) (.var 10))) (.mulL (2) (.var 14))) (.mulL (2) (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL (2) (.var 10))) (.var 12)) (.mulL (2) (.var 14))) (.var 20))))) (.branch 51 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))))) (.branch 54 (.branch 53 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 15))))) (.branch 55 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 11)) (.var 7)))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1))))))))) (.branch 60 (.branch 58 (.branch 57 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.sub (.var 1) (.mulL (2) (.var 2))) (.var 5))))) (.leaf (.le (.num 0) (.add (.add (.var 17) (.num 1)) (.mulL (4) (.var 12)))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.neg (.var 9))))) (.leaf (.le (.num 0) (.sub (.var 15) (.var 11)))))) (.branch 62 (.branch 61 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.sub (.var 14) (.num 1))) (.le (.num 0) (.add (.neg (.var 5)) (.mulL (2) (.var 4))))))) (.leaf (.lt (.add (.sub (.add (.sub (.add (.sub (.add (.mulL (2) (.var 0)) (.mulL (1) (.var 3))) (.mulL (4) (.var 4))) (.mulL (4) (.var 5))) (.mulL (3) (.var 6))) (.mulL (10) (.var 7))) (.mulL (4) (.var 12))) (.mulL (4) (.var 13))) (.num 0)))) (.branch 63 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 2))) (.le (.num 0) (.sub (.var 2) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.num 1) (.var 4))) (.le (.num 0) (.sub (.var 4) (.num 2)))))))))))
  (.step 46 (.step 47 (.step 31 (.step 25 (.step 40 (.step 44 (.sum 15 10 0x83d315862a084f901d4034402480410063000) (.sum 15 12 0x40f509630a8413e807484c88154014202040320036000)) (.step 44 (.step 24 (.sum 17 18 0xc0f4406220ae28563027d803a081c500d18264c13020170c07a0030c0126805100206004a000) (.step 33 (.sum 16 11 0x107a71588142213e203a40344230202c2012300a3000) (.sum 16 12 0x207ac242413e403a80346132302a40127010700c600a6000))) (.step 32 (.step 43 (.step 41 (.step 24 (.sum 17 18 0xc0f4406220ae50558c2a5813ec01d040e28068c1326098100b8603d001860094402860054000) (.step 33 (.sum 16 12 0x107a1258815641524142213e203a20342230102c300a7000) (.sum 16 12 0x207ac242413e403a80346132302a40127010700c600a6000))) (.step 169 (.step 19 (.step 24 (.sum 17 16 0x283d2018902b8525821a9484fa4074a0347099204c060548022800c3c029800cb000) (.step 36 (.sum 15 11 0x41e892c2148427c80e901a21322054c02a0033000) (.sum 16 15 0x307a4076325843526248613e603a60342230102c412640242010900a5000))) (.step 36 (.sum 15 11 0x41e892c2148427c80e901a21322054c02a0033000) (.sum 14 13 0x107a4962352c92213e80ea0344899024404300a8013000))) (.sum 13 2 0x28a5250))) (.sum 15 9 0x425644a08501099102a202040310044006)) (.sum 15 12 0x40f50963120413e807484c88154014202040330054006)))) (.step 32 (.step 40 (.sum 18 18 0x481e8c062305731150d04fb403a0c0e3c034e08c9602e140a0901e2006240123c03820082400a8000) (.step 38 (.sum 17 16 0x203d1018882b8525020a640501827cc03a081c300d18464402e80100c07a00303002) (.step 39 (.step 43 (.sum 15 8 0x20f505598a7224c806900810056000) (.sum 19 16 0x240f4b095901280624c30280104f8201d0203690068f08c8f01705028a804050078780704002)) (.step 42 (.sum 20 16 0x2d07a6c1540724e8c13e8c03a06036b4034a02325002e0a0283c01e280181e00e7a00a0c0026e000) (.step 170 (.sum 15 13 0x107a40c485711aa213e806888c90114018202c40498053000) (.step 63 (.sum 17 16 0x40bf181e980c4c15cc22a3893b00758034c119180b86050c022400b2403880144000) (.sum 15 12 0x84fc41e9031215c806888c90114018202cc0498053000))))))) (.sum 18 18 0x481e8c062305728240d04fb403a0c0e3c034e08c9602e140a0901e2006240123c03b100a080209002))) (.step 24 (.step 32 (.step 33 (.step 62 (.step 40 (.sum 17 15 0x1c1e880c4415c98a8101110284c23e601e104c040588018580b0405040113000) (.sum 16 15 0x417c107a525081421140423e403c4130202e202c8020201e401830165014)) (.step 36 (.sum 15 8 0x20f4852211f403c602c40518053000) (.step 56 (.sum 13 2 0x24f9170) (.sum 16 16 0x427c107a2270624881421140423e403c4130202e202c2028401830161014300a)))) (.step 58 (.step 19 (.step 39 (.step 60 (.sum 13 3 0x45e20ed242) (.step 188 (.sum 13 2 0x26f1174) (.step 40 (.sum 15 9 0x107a28f0c54211f403c602c80410063000) (.sum 16 10 0x107a44786250314e6140423e403cc0202010200c)))) (.step 63 (.step 40 (.sum 16 12 0x417e307a30765150424e3242c03431263024401660105000) (.step 60 (.sum 13 3 0x45e20ed242) (.step 188 (.sum 13 2 0x26f1174) (.sum 15 6 0x20bf347824a049388a01016)))) (.sum 15 11 0x109f883d1076248500d08931024802480418053000))) (.step 40 (.sum 16 15 0x407a20768174c1502242c23ec03c40341226102480168010200e600cc000) (.step 36 (.sum 15 8 0x20f4852211f403c602c40518053000) (.sum 17 14 0x80f46076612810920c484c140211f100f18068322618126008080288010)))) (.step 40 (.sum 16 16 0x507a227420662062215ee1502044a23ea03c2034201880164010400c1008e000) (.step 60 (.sum 13 3 0x45e20ed242) (.step 188 (.sum 15 15 0x41e91bc227440cc81890af1250228088f901e20344045008080b1014) (.step 39 (.sum 16 10 0x107a44786250314e6140423e403cc0202010200c) (.sum 14 14 0x41ea274819a062857924e88fa03c80d20228062016802a000))))))) (.sum 17 15 0x101e880d8206210ae081120480823e401e084c0205860160808040384018c00a)) (.step 58 (.step 60 (.step 39 (.step 19 (.step 55 (.sum 15 11 0x41ea0ba416e847d00f100b2010201cc0318044000) (.step 183 (.step 40 (.sum 16 15 0x307a61788076236e9150c23ec03c4230202c212620249016301440107000) (.step 36 (.sum 15 8 0x20f4852211f403c602c40518053000) (.sum 16 15 0x107ae17880768250114e4248423e403c4230202c21262024c02040148004))) (.step 36 (.sum 15 8 0x20f4852211f403c602c40518053000) (.sum 16 15 0x107ae1788076846e114e4248423e403c4230202c21262024c02040148004)))) (.step 36 (.sum 15 8 0x20f4852211f403c602c40518053000) (.step 40 (.sum 16 16 0x207a2178407681746150823e803c2230102c1226102440163010200e100c6000) (.sum 16 15 0x107ae1788076a2508248423e403c4230202c22262024c02040141008a004)))) (.step 36 (.sum 15 8 0x20f4852211f403c602c40518053000) (.step 19 (.sum 16 16 0x107a617880764174124e3248423e403c4230202c212620242016100e200a2000) (.sum 16 15 0x107a517880761068424e8248423e403c4230202c22262024301610141004)))) (.step 188 (.sum 13 2 0x26f1174) (.step 40 (.sum 15 9 0x107a28f0c54211f403c602c80410063000) (.step 19 (.step 39 (.step 32 (.sum 16 10 0x107a44786250314e6140423e403cc0202010200c) (.sum 15 9 0x107a28f0c90211f403c602c8041006300a)) (.step 36 (.sum 15 8 0x20f4852211f403c602c40518053000) (.sum 16 12 0x107a8076506a324e624840344230202c3126302410161012))) (.sum 19 15 0x681e9523c16076140d828942e11f5c03c18068408c040160b2261604960081900b2c010))))) (.step 32 (.step 39 (.step 40 (.sum 16 16 0x507a227420662062215ee1502044a23ea03c2034201880164010400c1008e000) (.step 60 (.step 36 (.sum 15 8 0x20f4852211f403c602c40518053000) (.step 19 (.sum 16 15 0x107ae17880768250114e4248423e403c4230202c21262024c02040148004) (.sum 16 15 0x107ae1788076a2508248423e403c4230202c22262024c02040141008a004))) (.step 188 (.sum 15 15 0x41e91bc227440cc81890af1250228088f901e20344045008080b1014) (.sum 16 10 0x107a44786250314e6140423e403cc0202010200c)))) (.sum 14 14 0x41ea274819a062857924e88fa03c80d20228062016802a000)) (.sum 17 19 0x241e880ec427420351019880c4415e202268902847d403c1118040b1c02c501008071803340141008))))) (.step 62 (.step 24 (.step 25 (.step 32 (.step 33 (.step 40 (.step 31 (.sum 18 16 0x4c1e8e06238573215038111813e600e94034584c8e130100a9c0186004870084001b2000) (.sum 17 15 0x1c1e880c4415c98a8101110284c23e601e104c040588018580b0405040113000)) (.sum 16 15 0x617c107a925081423140403421326130302e202cc020301e601810165014)) (.step 60 (.sum 13 3 0x45e20ed242) (.step 188 (.sum 17 15 0x101e986f0606230ae1090a006881323098040a8c044c020200b080506020300c) (.step 40 (.sum 15 11 0x41e98a84242806884c881510162024c0418063000) (.step 39 (.step 31 (.sum 16 12 0x207ac242413e403a80346132302a40127010700c600a6000) (.sum 16 10 0x107a44786250314e6140423e403cc0202010200c)) (.sum 16 15 0x617c107a24788076806a324e403421326130302e202c301e601840166000)))))) (.sum 16 16 0x417c107a406ca240403421324130202e102c201e20161010100e200c200a1008)) (.step 32 (.step 31 (.sum 16 14 0x617c107a813e803a40346232302e301e601820122010200c30086000) (.step 40 (.sum 17 14 0xc0f4206210ae485404088c23e601e100d04464a016300804038e0192000) (.step 60 (.sum 16 16 0x417c107a8178807652501140423e403c4130202e202c8020201e401830165014) (.step 188 (.sum 15 12 0x20f50de1031215c24a0450201a22324045008080b1014) (.step 39 (.sum 16 10 0x107a44786250314e6140423e403cc0202010200c) (.sum 16 15 0x617c107a24788076806a324e403422324130302e202c301e601840166000)))))) (.sum 17 16 0x60be081ea00d9f240401a108c90260602e201618078a02c101418070c03060143008))) (.step 25 (.step 58 (.step 41 (.step 43 (.step 33 (.sum 16 10 0x107a1068c1567152814240344230202c40206000) (.sum 17 12 0x203d0c54a048500344099100a98040101608093004180183000)) (.step 31 (.step 44 (.sum 15 10 0x83d6158c4ac84f901d4034402480410063008) (.sum 17 12 0x103d0896184ac413e201d100d14264502a38081c030c0114006)) (.sum 16 13 0x107ac174c256423e403c6132302a20125010300e800c3008c006))) (.step 169 (.step 19 (.step 36 (.step 31 (.sum 16 11 0x207a7148413e403a80346132302a4012600ac0066000) (.sum 15 8 0x20f4852211f403c602c40518053000)) (.step 33 (.sum 17 14 0x80f4307649a960923a28500348118200b1824cc02460100405820249004) (.step 39 (.step 31 (.sum 16 12 0x207ac242413e403a80346132302a40127010700c600a6000) (.step 60 (.sum 13 3 0x45e20ed242) (.step 188 (.sum 13 2 0x26f1174) (.sum 16 11 0x107a4478606c6352914e6242423e403cc0202010200c)))) (.sum 16 12 0x107a8076506a324e624840344230202c3126302410161012)))) (.step 33 (.step 36 (.step 31 (.sum 16 11 0x207a7148413e403a80346132302a4012600ac0066000) (.sum 15 8 0x20f4852211f403c602c40518053000)) (.sum 16 14 0x107a6352c248814240344230202c3226302410161012300a60043000)) (.sum 19 14 0xa03d18076126a424119c1215003420264200a861130c0247804014058280930010))) (.step 31 (.step 44 (.sum 15 10 0x83d315868a484f901d4034402480410063000) (.sum 15 12 0x40f50963229413e807484c88154014202040320036000)) (.step 55 (.sum 15 11 0x41ea0ba416e847d00f100b2010201cc0318044000) (.step 183 (.step 19 (.step 33 (.sum 16 15 0x307a2076236e94526142c23ec03c4230202c212620249016301440107000) (.sum 15 11 0x41e9a294242806884c881510162024c0418063000)) (.sum 15 12 0x40f48dbb229423e807900d09131024802d00410026000)) (.sum 13 2 0x28dd452)))))) (.step 33 (.sum 18 21 0xc17c3c1e942740c1a0806610188825e10570405af05084230080b8202c30080201e04058d01404038100c100081000) (.step 41 (.sum 17 12 0x203d0c54a048500344099100a98040101608093004180183000) (.step 169 (.sum 16 16 0xc17c107a8076c274806a1068c066c25e535240344230602e202c4020601e6000) (.sum 15 11 0x41e9a294242806884c881510162024c0418063000))))) (.step 55 (.step 58 (.step 31 (.sum 16 14 0x617c107a813e803a40346232302e301e601820122010200c30086000) (.sum 15 11 0x41ea0ba416e847d00f100b2010201cc0318044000)) (.step 31 (.sum 16 14 0x617c107a813e803a40346232302e301e601820122010200c30086000) (.sum 16 16 0x307a2274816e20662062225e215c2044223e203c203420182016201290088000))) (.step 183 (.step 33 (.step 41 (.sum 13 2 0x26dd152) (.step 169 (.sum 16 15 0x617c107a33528142403462324230302e202c301e601840162014300a6000) (.sum 16 15 0x617c107a336e34528142403462324230302e202c301e6018401620146000))) (.step 40 (.sum 16 12 0x307a136e2062215c91502044403422324018201620128000) (.step 39 (.step 31 (.sum 16 14 0x617c107a813e803a40346232302e301e601820122010200c30086000) (.step 60 (.sum 13 3 0x45e20ed242) (.step 188 (.sum 16 13 0x107a4378406c2062215c4250114e424240342232202280202014) (.sum 16 11 0x107a4478606c6250314e6242423e403cc0202010200c)))) (.step 60 (.sum 13 3 0x45e20ed242) (.step 188 (.sum 15 13 0x217c20f48de09274034446440b880f2016402080310054000) (.sum 16 14 0x617c107a2478806c324e403462324230302e202c301e60184016e000)))))) (.step 60 (.sum 16 16 0x617c107ab1788076946e403462324230302e202cc020301e6018101650143004) (.step 188 (.sum 16 11 0x307ac3786062615cc034623260228020401620141008) (.step 33 (.sum 16 15 0x617c107a5478946e306c5142403462324230302e202cc020301e60181016) (.step 41 (.sum 17 15 0x185f020f464786a37201b022a440343119108c0605c202c80100c078c0302000) (.step 169 (.step 31 (.sum 16 14 0x617c107a813e803a40346232302e301e601820122010200c30086000) (.step 39 (.sum 16 11 0x107a4478606c6352914e6242423e403cc0202010200c) (.sum 16 14 0x617c107a2478806c324e403462324230302e202c301e60184016e000))) (.sum 13 2 0x28dd452)))))))))) (.step 39 (.step 32 (.step 36 (.step 31 (.step 38 (.step 25 (.sum 15 8 0x20f445398a44034426440aa0104006) (.step 40 (.sum 18 18 0x481e8c062305731150d04fb403a0c0e3c034e08c9602e140a0901e2006240123c03820082400a8000) (.sum 17 16 0x203d1018882b8525020a640501827cc03a081c300d18464402e80100c07a00303002))) (.step 43 (.sum 15 8 0x20f505598a7224c806900810056000) (.step 25 (.sum 15 8 0x20f445398a44034426440aa0104006) (.step 40 (.sum 18 18 0x481e8c062305731150d04fb403a0c0e3c034e08c9602e140a0901e2006240123c03820082400a8000) (.sum 19 16 0x240f4b095901280624c30280104f8201d0203690068f08c8f01705028a804050078780704002))))) (.sum 15 8 0x20f4852211f403c602c40518053000)) (.step 25 (.step 56 (.sum 13 2 0x24f9170) (.step 31 (.step 41 (.sum 18 19 0x3427c341e9127030188606030571315230922a1400c0e28034504c8a02a100a24020300608012a00189002) (.step 169 (.step 63 (.sum 16 18 0x417e427c107a227040622060415c13522140413e403a40344132202a40224018300a8006) (.sum 16 17 0x827e627c207a327060623060615c214e80344132202a602260188012800a80062000)) (.sum 16 18 0xe27c207a727060623060615c8452214e6248614080344132202a20286022601840128006))) (.sum 16 16 0xe27c107a727020621060215c314e92488140423e403c3028202220182012600a))) (.step 31 (.sum 17 16 0x183d18188c2b86248809f400e98068e2322017080a0c0454018300910028a0104000) (.step 56 (.sum 13 2 0x24f9170) (.sum 16 16 0xe27c107a727020621060215c314e92488140423e403c3028202220182012600a))))) (.step 25 (.step 31 (.step 56 (.sum 13 2 0x24f9170) (.sum 18 17 0xe27c481e8727038188706038570e044a0900813e200e90034304c8602a380616012d80298006)) (.step 56 (.sum 13 2 0x24f9170) (.sum 16 15 0x227c407a127020621060215c2044a240823e803c201860162010200cc00a))) (.step 31 (.sum 18 18 0x481e8c062305728240d04fb403a0c0e3c034e08c9602e140a0901e2006240123c03b100a080209002) (.sum 17 14 0xc0f4206210ae081124480c23e601e100d04464a016300804038e019200a)))) (.step 56 (.sum 13 2 0x24f9170) (.step 19 (.step 63 (.step 36 (.step 25 (.sum 16 11 0x417e307a124e9148c0346132302a4016800ac0068000) (.step 31 (.sum 17 16 0x40bf081e860e4c06260ae0c93a027d003a401a308c8624d001820080803860143000) (.sum 15 8 0x20f4852211f403c602c40518053000))) (.sum 16 18 0x417e627c307a327060623060615c424e6248c03431263024602260184016500a30042000)) (.sum 15 10 0x213f107a8068449881240124020c0288024000)) (.step 25 (.step 36 (.step 63 (.sum 16 11 0x417e307a124e9148c0346132302a4016800ac0068000) (.sum 16 14 0x827e207a114880342132102a1226102480124010600a400620048000)) (.sum 15 12 0x20f489391244034244c409080b1012402040290023000)) (.step 63 (.step 36 (.step 31 (.step 42 (.sum 20 16 0x2d07a6c1540724e8c13e8c03a06036b4034a02325002e0a0283c01e280181e00e7a00a0c0026e000) (.step 170 (.sum 15 13 0x107a40c485711aa213e806888c90114018202c40498053000) (.sum 17 16 0x40bf181e980c4c15cc22a3893b00758034c119180b86050c022400b2403880144000))) (.sum 15 8 0x20f4852211f403c602c40518053000)) (.sum 15 12 0x20f489391244034244c409080b1012402040290023000)) (.sum 15 12 0x84fc41e9031215c806888c90114018202cc0498053000)))))))) (.step 41 (.step 24 (.step 31 (.step 25 (.sum 13 8 0x832497227d03a89944c2039018) (.sum 13 7 0x41924b913e81d48ca039018)) (.step 60 (.step 55 (.sum 19 18 0xc83d50178a00ed285bb211f6403c0406ca04c0a0171402c2803d40058c00a0a00e1401924020200146000) (.step 183 (.sum 13 2 0x26dd152) (.sum 20 12 0xf07a6e1787546e331523c23e3c03c02036a00202801a2c0146e00404002))) (.step 188 (.step 25 (.step 32 (.step 55 (.sum 18 11 0xf07ad85bbc23ef00f02036a006a801610052b00810008a000) (.step 183 (.sum 13 2 0x26dd152) (.sum 20 11 0xf07a7546e331526e1403c23e3c03c02036a00202801a2c01404002))) (.sum 16 14 0x107ac378806cc064c25cb24040348132c130202cc01c70165014300a)) (.step 32 (.step 55 (.sum 18 11 0xf07ad85bbc23ef00f02036a006a801610052b00810008a000) (.step 183 (.sum 13 2 0x26dd152) (.sum 20 11 0xf07a7546e331526e1403c23e3c03c02036a00202801a2c01404002))) (.sum 16 14 0x107ac378806cc064c25cb240403482324130202cc01c70165014300a))) (.sum 17 10 0x80f4747818a9408fa0078c020480b2004100183000)))) (.step 25 (.step 33 (.step 40 (.step 55 (.step 31 (.step 44 (.sum 15 10 0x83d315862a084f901d4034402480410063000) (.sum 15 12 0x40f509630a8413e807484c88154014202040320036000)) (.sum 18 11 0xf07ad85bbc23ef00f02036a006a801610052b00810008a000)) (.step 183 (.sum 13 2 0x26dd152) (.sum 13 2 0x28dd150))) (.step 43 (.sum 16 10 0x107a1068c1567152814240344230202c40206000) (.step 31 (.step 44 (.sum 16 11 0x107a71588142213e203a40344230202c2012300a3000) (.sum 17 12 0x103d0896184ac413e201d100d14264502a38081c030c0114006)) (.step 47 (.step 58 (.sum 16 13 0x107ac174c256423e403c6132302a20125010300e800c3008c006) (.sum 15 13 0x107a24e84198831115ea4ac4111099102a203040498044006)) (.step 58 (.sum 16 13 0x107ac174c256423e403c6132302a20125010300e800c3008c006) (.sum 16 17 0x107a42744066425e825622502046423e403c2132202e102a10282016301050084006)))))) (.sum 17 12 0x203d0c54a048500344099100a98040101608093004180183000)) (.step 32 (.step 31 (.sum 13 7 0x41924b913e81d48ca039018) (.step 55 (.sum 18 11 0xf07ad85bbc23ef00f02036a006a801610052b00810008a000) (.step 183 (.sum 13 2 0x26dd152) (.sum 20 11 0xf07a7546e331526e1403c23e3c03c02036a00202801a2c01404002)))) (.step 31 (.sum 13 7 0x41924b913e81d48ca039018) (.step 58 (.sum 15 11 0x41ea0ba1152848108fa01e201640204039806300a) (.step 47 (.sum 17 19 0x241e880ec427420351019880c4415e202268902847d403c1118040b1c02c501008071803340141008) (.sum 16 17 0x207a4274406c4066425e9240823e803c2230202e102c1028501610143010500a1008))))))) (.step 169 (.step 24 (.step 37 (.step 32 (.step 33 (.step 39 (.step 62 (.sum 16 15 0x617c107a3352214a814240346130302e202c301e601840162014300a6000) (.step 56 (.sum 13 2 0x24f9170) (.sum 20 17 0xaa27c412708c064410608c25c4c14e4614a64140020360a1301e02a8c01c0a018060124a00a7800604002))) (.step 36 (.sum 16 14 0x207a4064425c614a514880344130102a401c40184016600a40066000) (.sum 17 15 0x81e8449c414a4124405090068c1303017100b060508018200b0403880144000))) (.step 63 (.step 39 (.sum 15 9 0x107a229c852a121403420550081808300c) (.sum 16 12 0x417e307a124e614ac242c034302a40169010900c800a8000)) (.step 19 (.sum 15 11 0x109f883d1076248500d08931024802480418053000) (.sum 17 14 0x284fc507a303b04d488294e242a01a080a8644c3024a00930041e014e000)))) (.sum 16 16 0x307a4064425c1352814a8240c0348130202e1028401c801860166010300c900a)) (.step 36 (.step 25 (.step 31 (.sum 16 11 0x207a7148413e403a80346132302a4012600ac0066000) (.sum 15 8 0x20f4852211f403c602c40518053000)) (.step 31 (.sum 13 7 0x41924b913e81d48ca039018) (.sum 15 8 0x20f4852211f403c602c40518053000))) (.step 39 (.step 25 (.step 32 (.step 62 (.step 19 (.step 60 (.sum 16 13 0x107a517880763352114e424a624831404034202c312630244020) (.step 188 (.step 58 (.sum 13 2 0x26f1174) (.step 47 (.sum 19 19 0x285f0a03d36378584e8b019960312c15e186a408502801a1213214260140b820152c0227804014078500b10006) (.sum 15 14 0x20be107a84e9019a12f2352229d00d10174020403c80410062000))) (.step 31 (.sum 13 8 0x832497227d03a89944c2039018) (.sum 16 10 0x107a44786352914e6140423e403cc0202010200c)))) (.sum 16 13 0x107a806c6352114e424ac2484034202c32263024402060048000)) (.step 31 (.sum 13 8 0x832497227d03a89944c2039018) (.step 56 (.sum 13 2 0x24f9170) (.sum 20 13 0x8027c0f07a2c2703314e422486e1403c23e3c03c0203616028480201600a04002)))) (.step 31 (.sum 13 8 0x832497227d03a89944c2039018) (.sum 16 15 0x107a806c13523248a240423e403c4130202e202c1028401840162014300a))) (.step 31 (.sum 13 7 0x41924b913e81d48ca039018) (.step 32 (.step 62 (.step 47 (.step 60 (.sum 16 17 0x417c107a817880762352424a423e403c4232202e202c201e401850163014300a5000) (.step 188 (.sum 15 12 0x20f50de1031215e44b84d4a01a2232404480598052000) (.sum 16 10 0x107a44786352914e6140423e403cc0202010200c))) (.step 58 (.step 19 (.step 60 (.sum 16 13 0x107a517880763352114e424a624831404034202c312630244020) (.step 188 (.sum 13 2 0x26f1174) (.sum 16 10 0x107a44786352914e6140423e403cc0202010200c))) (.sum 16 13 0x107a806c6352114e424ac2484034202c32263024402060048000)) (.sum 15 14 0x20be107a84e9019a12f2352229d00d10174020403c80410062000))) (.step 56 (.sum 13 2 0x24f9170) (.sum 20 13 0x8027c0f07a2c2703314e422486e1403c23e3c03c0203616028480201600a04002))) (.sum 16 15 0x107a806c13523248a240423e403c4130202e202c1028401840162014300a)))) (.step 19 (.sum 16 12 0x107a8076506a324e424a62484034202c3126302410161012) (.sum 15 12 0x20f489391244034244c409080b1012402040290023000))))) (.step 19 (.step 39 (.step 36 (.step 25 (.sum 15 8 0x20f445398a44034426440aa0104006) (.step 31 (.sum 13 7 0x41924b913e81d48ca039018) (.sum 15 8 0x20f4852211f403c602c40518053000))) (.step 32 (.step 33 (.sum 17 14 0x80f4307649a960923a28500348118200b1824cc02460100405820249004) (.step 62 (.step 60 (.sum 13 3 0x45e20ed242) (.step 188 (.step 58 (.sum 13 2 0x26f1174) (.step 47 (.sum 16 16 0x207a4378427440664062415e3352214e22482140803411261024402280201004) (.sum 16 16 0xc17c107a8076c274806a1068c066c25e535240344230602e202c4020601e6000))) (.step 25 (.step 31 (.sum 16 12 0x207ac242413e403a80346132302a40127010700c600a6000) (.sum 16 11 0x107a4478606c6352914e6242423e403cc0202010200c)) (.step 31 (.sum 16 14 0x617c107a813e803a40346232302e301e601820122010200c30086000) (.sum 16 11 0x107a4478606c6352914e6242423e403cc0202010200c))))) (.step 31 (.sum 16 14 0x207a3076335222483242413e403a80343126302440124010600a3000) (.step 56 (.sum 13 2 0x24f9170) (.sum 20 13 0x8027c0f07a2c2703314e422486e1403c23e3c03c0203616028480201600a04002))))) (.sum 16 14 0x107a806c33526248b24040344230202c3126302410161012300a3004))) (.step 36 (.step 31 (.step 25 (.sum 16 11 0x207a7148413e403a80346132302a4012600ac0066000) (.sum 13 7 0x41924b913e81d48ca039018)) (.sum 15 8 0x20f4852211f403c602c40518053000)) (.sum 16 12 0x107a8076506a324e624840344230202c3126302410161012))) (.step 25 (.step 36 (.step 31 (.sum 16 11 0x207a7148413e403a80346132302a4012600ac0066000) (.sum 15 8 0x20f4852211f403c602c40518053000)) (.sum 18 14 0x101ea006c54d4b0248400d10230200b0c22630090c020040581012600123000)) (.step 36 (.step 31 (.sum 13 7 0x41924b913e81d48ca039018) (.sum 15 8 0x20f4852211f403c602c40518053000)) (.sum 18 14 0x101ea006c54d4b0248400d10230200b0c22630090c020040581012600123000))))) (.step 25 (.step 56 (.step 31 (.step 44 (.sum 15 10 0x83d315868a484f901d4034402480410063000) (.sum 15 12 0x40f50963229413e807484c88154014202040320036000)) (.step 55 (.sum 18 11 0xf07ad85bbc23ef00f02036a006a801610052b00810008a000) (.step 183 (.step 19 (.step 37 (.step 24 (.sum 15 14 0x83d217026dcd1490a54034426040b880f2018402c80410064000) (.sum 13 2 0x2295230)) (.step 33 (.sum 16 15 0x307a2076236e9452424a6142c23ec03c202c212620249016301440107000) (.sum 15 11 0x41e9a294242806884c881510162024c0418063000))) (.sum 15 12 0x40f48dbb229423e807900d09131024802d00410026000)) (.sum 13 2 0x28dd452)))) (.step 37 (.step 24 (.step 55 (.sum 16 14 0x2270316e80642060825c414a10464130801c401a10161014100e100c) (.step 183 (.sum 16 16 0x307a136e4064425c9452814ac0348130202e1028401c801860166010300c8000) (.sum 13 2 0x28dd452))) (.sum 13 2 0x2295230)) (.step 33 (.step 19 (.step 55 (.step 44 (.sum 16 10 0x107a61583452424a81424034202c101610123000) (.step 31 (.sum 15 12 0x40f50963229413e807484c88154014202040320036000) (.sum 18 11 0xf07ad85bbc23ef00f02036a006a801610052b00810008a000))) (.step 183 (.step 31 (.sum 17 15 0x181e8e6dd2452609f300eb0068413210151c498e048c012700820018e0092000) (.sum 16 15 0x307a2076236e9452424a6142c23ec03c202c212620249016301440107000)) (.sum 13 2 0x28dd452))) (.step 31 (.step 44 (.sum 15 10 0x83d315868a484f901d4034402480410063000) (.sum 15 12 0x40f50963229413e807484c88154014202040320036000)) (.sum 21 17 0x7307aa8a290b0928b0285cc23ee601e0200d82c058162260b01228006a8a02c470142c0080b001020004cd000))) (.sum 15 11 0x41e9a294242806884c881510162024c0418063000)))) (.step 55 (.step 31 (.sum 13 7 0x41924b913e81d48ca039018) (.sum 18 11 0xf07ad85bbc23ef00f02036a006a801610052b00810008a000)) (.step 183 (.step 37 (.step 24 (.sum 16 16 0x307a136e4064425c9452814ac0348130202e1028401c801860166010300c8000) (.sum 13 2 0x2295230)) (.step 31 (.sum 13 7 0x41924b913e81d48ca039018) (.step 33 (.sum 17 16 0x283d08db9e8a4824a80a1508fa807882322017100b040508018880b1c050c020d000) (.step 60 (.sum 13 3 0x45e20ed242) (.step 188 (.sum 16 14 0x307a4378136e9452423e403c80344232202e102860166010300c8000) (.sum 15 9 0x107a28f0d14a11f403c602c80410063000)))))) (.sum 13 2 0x28dd452)))))))
  ⟨⟨⟨⟨⟨⟨h72a6,h72u⟩,⟨h72I,h72w⟩⟩,⟨⟨h72h4,h72h8⟩,⟨h72b0,h72b3⟩⟩⟩,⟨⟨⟨h72x,h72V⟩,⟨h72c7,h72h⟩⟩,⟨⟨h72Q,h72c4⟩,⟨h72f0,h72M⟩⟩⟩⟩,⟨⟨⟨⟨h72h6,h72y⟩,⟨h72b7,h72rowX63⟩⟩,⟨⟨h72b9,h72N⟩,⟨h72f1,h72B⟩⟩⟩,⟨⟨⟨h72d6,h72p⟩,⟨h72j,h72e4⟩⟩,⟨⟨h72f4,h72L⟩,⟨h72a9,h72a2⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨h72G,h72a0⟩,⟨h72old62,h72plusaug26⟩⟩,⟨⟨h72plusaug37,h72plusaug43⟩,⟨h72plusaug87,h72plusaug90⟩⟩⟩,⟨⟨⟨h72plusintz,h72plusparA2⟩,⟨h72pluspbc12,h72pluspbc49⟩⟩,⟨⟨h72pluspbc8,h72existing⟩,⟨h72x72q3,h72x72q2⟩⟩⟩⟩,⟨⟨⟨⟨h72x72M,h72x72V⟩,⟨h72x72W,h72x72X⟩⟩,⟨⟨h72x72ha,h72x72he⟩,⟨h72x72hc,h72x72aodd⟩⟩⟩,⟨⟨⟨h72x72eq,h72x72T⟩,⟨h72g72red,h72g72hh⟩⟩,⟨⟨h72g72nog,h72goal⟩,⟨h72cp72cut1,h72cp72cut2⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g1 f d s pi zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r72pbExtra (r:Cell .pb o g a h y m k Q l R T θ g1 f d s pi zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤2*k+1*a-4*d+4*o-3*(a%2)+10*i-4*T+4*v:=by
 have previous72:=r71pb r pr
 have old62:=row_b r pr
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
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine tree72pbExtra (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (pi:=pi) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tx;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pb;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r0;omega
 ·clear * - r11;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r15 eu na;omega
 ·clear * - ;omega
 ·exact Or.inr (r64pb r pr)
 ·exact previous72
 ·clear * - tw;omega
 ·clear * - tv;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r47;omega
 ·clear * - r24;omega
 ·clear * - red;omega
 ·clear * - hh;omega
 ·clear * - r29 r18 r44 r0;omega
 ·clear * - ;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
