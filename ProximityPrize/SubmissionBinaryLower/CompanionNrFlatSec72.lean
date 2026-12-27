import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree72NrFlatSec {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rJ sec:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (W:0≤ 1-i-H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (f3:0≤ y)
 (b9:0≤ 1-y)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (s2:0≤ s)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (c4:0≤ -xr+yr∨0≤ yr)
 (c6:0≤ -xr∨0≤ -yr)
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (s4:0≤ rA)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (h1:0≤ rB)
 (e0:0≤ 1-rB)
 (f4:0≤ -2-uu+rB∨0≤ uu-rB)
 (e1:0≤ -1-d∨0≤ d)
 (c2:0≤ -d∨0≤ -1+d)
 (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA)
 (g1:0≤ -g₁∨0≤ -1+g₁)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug56:0≤ -(yr)+(0)∨0≤ (yr)-(1))
 (plusaug8:0≤ 1+o)
 (plusaug84:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusbsec72:0≤ sec-g₁+rJ)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (pluscut4:0≤ (16)-(R-T)∨0≤ (R-T)-(32))
 (pluseq67b17:0≤ -2-(l-o)∨0≤ (l-o)-(0))
 (pluseq67b35:0≤ 8-(P-d)∨0≤ (P-d)-(10))
 (plusmn67103:0≤ 4-(g-yy-rA)∨0≤ (g-yy-rA)-(6))
 (plusmn67136:0≤ 20-(xr-rB)∨0≤ (xr-rB)-(22))
 (plusnsec:0≤ sec)
 (plusrJ0:0≤ rJ∧0≤ 1-rJ)
 (plusred:0≤ -g∨0≤ -yy):
 0≤1*k-1*l+1*a+5*d-1*z+10*i-3*b+4*yy+1*P-1*R+3*H+2*T+2*v+6*sec:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 11 (.branch 9 (.branch 8 (.leaf i) (.leaf b)) (.branch 10 (.leaf yy) (.leaf R))) (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.leaf g))))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 (.leaf e) (.leaf m)) (.branch 18 (.leaf π₀) (.leaf xr))) (.branch 21 (.branch 20 (.leaf yr) (.leaf uu)) (.branch 22 (.leaf zz) (.leaf y)))) (.branch 27 (.branch 25 (.branch 24 (.leaf g₁) (.leaf zd)) (.branch 26 (.leaf P) (.leaf rA))) (.branch 29 (.branch 28 (.leaf rB) (.leaf rC)) (.branch 30 (.leaf rJ) (.leaf sec))))))
  (.branch 37 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15))))) (.branch 3 (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.var 3)))) (.branch 7 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.branch 8 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 16))))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16))))) (.branch 12 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))))) (.branch 15 (.branch 14 (.leaf (.le (.num 0) (.var 22))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 3)) (.mulL 2 (.var 5))) (.var 7)) (.var 22)))) (.branch 17 (.leaf (.le (.num 0) (.var 14))) (.leaf (.le (.num 0) (.var 2)))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.neg (.var 4)) (.var 25))))) (.branch 21 (.leaf (.le (.num 0) (.add (.var 4) (.var 25)))) (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.var 7) (.var 10)) (.var 14)) (.var 25))) (.le (.num 0) (.add (.sub (.sub (.add (.add (.sub (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)) (.mulL 2 (.var 22))) (.mulL 4 (.var 25)))))))) (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.mulL 2 (.var 7)))) (.le (.num 0) (.add (.sub (.add (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 7))) (.mulL 2 (.var 14))) (.mulL 2 (.var 16))))))) (.branch 25 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.branch 26 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 14)) (.mulL 2 (.var 23)))) (.le (.num 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.var 16)) (.mulL 8 (.var 23)))))))))) (.branch 32 (.branch 29 (.branch 28 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 3) (.mulL 2 (.var 4))) (.var 7)) (.var 15)) (.var 16)) (.mulL 4 (.var 23)))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))) (.branch 30 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.branch 31 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19)))))))) (.branch 34 (.branch 33 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20))))) (.branch 35 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.branch 36 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.var 19))) (.le (.num 0) (.var 19)))))))))) (.branch 56 (.branch 46 (.branch 41 (.branch 39 (.branch 38 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.leaf (.alt (.le (.num 0) (.sub (.var 20) (.var 21))) (.le (.num 0) (.add (.neg (.var 19)) (.var 20)))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21))))) (.leaf (.le (.num 0) (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)))))) (.branch 43 (.branch 42 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)) (.var 21)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)) (.var 18)) (.var 19)) (.var 21))))) (.branch 44 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 6 (.var 0)) (.mulL 4 (.var 1))) (.mulL 2 (.var 2))) (.var 3)) (.mulL 11 (.var 4))) (.mulL 4 (.var 5))) (.var 6)) (.mulL 28 (.var 7))) (.mulL 6 (.var 8))) (.mulL 3 (.var 25))))) (.branch 45 (.leaf (.le (.num 0) (.var 26))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 26)))))))) (.branch 51 (.branch 48 (.branch 47 (.leaf (.le (.num 0) (.add (.sub (.add (.var 9) (.var 13)) (.var 14)) (.var 26)))) (.leaf (.le (.num 0) (.var 27)))) (.branch 49 (.leaf (.le (.num 0) (.sub (.num 1) (.var 27)))) (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 2)) (.var 20)) (.var 27))) (.le (.num 0) (.sub (.var 20) (.var 27))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4))))))) (.branch 53 (.branch 52 (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.var 9) (.var 14)) (.var 26))) (.le (.num 0) (.add (.sub (.sub (.neg (.num 2)) (.var 9)) (.var 14)) (.var 26)))))) (.branch 54 (.leaf (.alt (.le (.num 0) (.neg (.var 23))) (.le (.num 0) (.add (.neg (.num 1)) (.var 23))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.sub (.var 14) (.var 23))) (.le (.num 0) (.add (.sub (.neg (.num 1)) (.var 14)) (.var 23))))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 5))) (.mulL 2 (.var 9))) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 26)))) (.le (.num 0) (.sub (.sub (.add (.sub (.add (.var 0) (.mulL 2 (.var 5))) (.mulL 2 (.var 9))) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 26))))))))))) (.branch 65 (.branch 60 (.branch 58 (.branch 57 (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.var 0)) (.mulL 2 (.var 5))) (.mulL 2 (.var 12))) (.mulL 4 (.var 23)))) (.le (.num 0) (.add (.add (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 5))) (.mulL 2 (.var 12))) (.mulL 4 (.var 23)))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7))))) (.branch 59 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))))) (.branch 62 (.branch 61 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.num 0))) (.le (.num 0) (.sub (.var 19) (.num 1))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 5))))) (.branch 63 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 4)) (.num 1))) (.le (.num 0) (.sub (.var 4) (.num 2))))) (.branch 64 (.leaf (.le (.num 0) (.add (.sub (.var 30) (.var 23)) (.var 29)))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.var 25) (.var 4)) (.mulL 2 (.var 14)))) (.le (.num 0) (.sub (.sub (.var 25) (.var 4)) (.mulL 2 (.var 23)))))))))) (.branch 70 (.branch 67 (.branch 66 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 10) (.var 12)))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 16))))) (.leaf (.alt (.le (.num 0) (.sub (.num 16) (.sub (.var 10) (.var 12)))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 32)))))) (.branch 68 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.sub (.var 1) (.var 5)))) (.le (.num 0) (.sub (.sub (.var 1) (.var 5)) (.num 0))))) (.branch 69 (.leaf (.alt (.le (.num 0) (.sub (.num 8) (.sub (.var 25) (.var 4)))) (.le (.num 0) (.sub (.sub (.var 25) (.var 4)) (.num 10))))) (.leaf (.alt (.le (.num 0) (.sub (.num 4) (.sub (.sub (.var 14) (.var 9)) (.var 26)))) (.le (.num 0) (.sub (.sub (.sub (.var 14) (.var 9)) (.var 26)) (.num 6)))))))) (.branch 72 (.branch 71 (.leaf (.alt (.le (.num 0) (.sub (.num 20) (.sub (.var 18) (.var 27)))) (.le (.num 0) (.sub (.sub (.var 18) (.var 27)) (.num 22))))) (.leaf (.le (.num 0) (.var 30)))) (.branch 73 (.leaf (.both (.le (.num 0) (.var 29)) (.le (.num 0) (.sub (.num 1) (.var 29))))) (.branch 74 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.neg (.var 9))))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 1 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 3))) (.mulL 5 (.var 4))) (.mulL 1 (.var 6))) (.mulL 10 (.var 7))) (.mulL 3 (.var 8))) (.mulL 4 (.var 9))) (.mulL 1 (.var 25))) (.mulL 1 (.var 10))) (.mulL 3 (.var 11))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 6 (.var 30))) (.num 0))))))))))
  (.step 52 (.step 65 (.step 59 (.step 56 (.step 26 (.step 50 (.sum 17 20 0x1a0a090a0c8141430320303049283c20340619250704928445cc0323d06080d0240c303b18209891c1070) (.step 21 (.sum 17 17 0xe4000a070f050386094060a09040d06928302a322e38190c0d0240c483b1c20a491c0870) (.sum 18 18 0x71000240e1d0503430490180c120d078203419250182a31171c064301a0440c481d8e082912381070))) (.step 50 (.sum 19 21 0x741402804190a0da05034302480c0d048fa0f00834038647d070324a6c06482830190306212120761c10491238622801070) (.step 21 (.sum 18 18 0x71000140e1d05014020d0c1240607048083419250602a31171c064301a0540c481d8e082912381070) (.sum 18 18 0x71000140e1d05014020d0c124060d078083419250182a31171c064301a0540c481d8e082912381070)))) (.step 36 (.step 67 (.sum 19 21 0x4440002828250a00a050f406038240d0f01a1d02c321292819150622e12418180d0250302a161b0761a10430219b24706446) (.step 53 (.sum 19 23 0x150f80e2b03452888001b0a01a053540616928281202a1c0945c20830241a0e03509c0c14848601d840414248e148a00d118383803422) (.step 50 (.sum 21 24 0x421f007158188a409c2837205129018c483c6241c0724a04012010871ac0647620c03303020848210761a23f0082084091c34491082280311181a0e003422) (.step 64 (.sum 19 21 0x7c3e038acb90000a0700c148480c030c8624a0f0480f8706117198321806813818290b0d83b078801c1040621a424703422) (.sum 18 22 0xd0fb740015038d4140f0c2a4060b0c8a4941812034383917360640d060e068501a8540c19091e076282014082f12386450))))) (.step 50 (.step 26 (.sum 20 22 0x343e01414064283240a01c301240603c123441e080343441c0649406048d8064744180640c0c424120762447e02082244910c45005070) (.sum 20 23 0x343e0141404402064283640a01c301240601c123441e020343441c0649406048d8064744180640c0c424120762447e02082244910c45005070)) (.step 39 (.sum 19 23 0x210f8802701c56208814900062070241413850a90182209064321c9287117160321c06801818841d8623f260829091c31244183803422) (.step 21 (.sum 21 22 0x2287c2204e0122b4710002881c2c41407e182a1018198240a4321c24a0c80a8448887045c810321c01a044818224244e03b1c020aa091c04422) (.sum 21 24 0xda1f0d81380a8ad1440009a070070511a80c1041e04e190bd25010054364442f22e2d0190bc0d01740c1b2121bc1d87c8fc3f0826e2470f92441f0e00a422)))))) (.step 27 (.sum 18 19 0x1803605158340e0d0a01430490186412070c86494311701c1021060c06809030c474641d8c082912382422) (.step 53 (.sum 19 21 0x10036068ac3d0384a14034306c80c2907826190a41c2492841011222e02c1010830901a2003524474a20ec9020b624706422) (.step 54 (.step 39 (.sum 17 23 0x110f9209c94401e0a110a1480c641e061d0f0c8c83844940a2a1d1710830706850351103188e9407688416123940d81446) (.step 60 (.sum 15 20 0x187d61386040c28583c30e960e0c9428a93110a0c486a18197090e3a307670f04209a47486c) (.step 37 (.sum 17 19 0x51581828142812055901818644494422a34128587044181a06191d140ec8078404161239088c2422) (.sum 12 2 0x84a878)))) (.sum 17 21 0x14561a070d0a0286124063209070c8c928c45c0e082106180d0240c623a641db08fcc08262476124700d82422))))) (.step 38 (.step 27 (.sum 12 6 0x83684cc42c44c24882) (.sum 15 22 0xc1b6400281c30a10260c30680c910860f0c1c29289110e021418884850b1a3a647e210592452280c26)) (.step 36 (.step 27 (.sum 17 21 0x7036161f111491800440a08264f01828842c9430240d0e028b87c1808340b030b8587c740c413d238888c2c26) (.step 23 (.step 59 (.sum 17 22 0x15800802e1a1413028c0981406322103078a878243a060e0d25088a864181a06090902858907608414923848a04446) (.sum 17 22 0x1005c3428260518130280c6442060f150f048740c1c1a4a11150c830340c1212050b128e8a87608414923848a04446)) (.step 64 (.sum 18 25 0x1036110f8745243000082e19028204c87018244213250a048150e01404330604c0c090909c2c371d0447e1220028825d2384491091407446) (.step 59 (.step 67 (.step 53 (.sum 16 23 0x20360c3e24527c00102e104c8c0614421c942048143824042c18506a1c0c14242c2c487618800882948e14502446) (.sum 15 19 0x514ba00140a2098d018a210c3c2928d061035140c284850b183b1080310d9238a281446)) (.step 62 (.step 56 (.step 69 (.sum 17 26 0x1606c7452520011038b05c804cb203211083878449428240b0e16808145a0a0c290b180ed647e20400c2082114248eb24885140e88c3870) (.sum 16 25 0x503634528400240e282e304ca40634420c3c2494204814385404145c14182424442c6076c47e20801082108ac49134461070)) (.sum 19 24 0x906c110f8622941c00038280c0b83e05254060e92820120221c04c04408301d0301212150763e0f8a91f83840050825492209140622309870)) (.step 66 (.sum 17 22 0x206c343e0a29150004828182e920309250c09034380a02090306848342c303b281f04100108414433123868a01446) (.sum 16 25 0x40361c3e34528400140e202e104ce406144224944048243844042418140c1424442c6076c47e208010841886c49114503446)))) (.step 62 (.sum 17 24 0x381b19148281c382e20264b01888843c942024090e0e8086c18160605090b858ac74943b181f2a8fc388014415524428a06446) (.sum 17 25 0x3036161f11148305c140a0826610182884449430240d0e068086418220611090e858c474983b181f088fc4080a2471124488a04446)))))) (.step 23 (.step 59 (.sum 17 22 0x15800802e1a1413028c0981406322103078a878243a060e0d25088a864181a06090902858907608414923848a04446) (.sum 16 19 0x202e1c28140a204c4c0624420c3c1c94104834181c0c34241c2c4c7468761c7a0882948e3450)) (.step 27 (.step 26 (.sum 17 22 0x3006c143eb2000903900981c306203211089824c034224a2812108b864184034090308858c474c23f1020b09224426) (.sum 17 23 0x600d8287d640032011102900981c3062032110838243034224a2812108b864184034110308858c474c23f1020b09224426)) (.step 21 (.step 59 (.step 26 (.step 68 (.sum 17 22 0x687d24001205201301860c406422107049806844947024200a84830440c4212110b180ed847e20411022309228450) (.step 50 (.sum 18 23 0x243e3d028404c030c09406111081c1241078903441070349420120302ae819204180d03064240d0b09076491f81082492446450) (.step 55 (.step 69 (.step 73 (.sum 18 23 0x640009038c04c0b0c0c406311087c12050f0c03411250a04821168641809030842c301d9847e30208408861246809221140406e) (.sum 18 22 0x5038804c070c09406211084c12240d0349420120302a81168606409030742c241d9247e24209808a49245a09219140406e)) (.sum 17 22 0x287c240e0a0a030c0c80c0c12120f180d0483824941024080a888b500642216181d988fc208a62489114060dc6416)) (.step 51 (.step 56 (.step 69 (.sum 20 23 0xba04c06c3018406ba44213c120543cb003408494b0066b00481045c184180840c204241242c180763047e24082080887408a304914206e4c070) (.sum 19 23 0x250fa42000440e2c098070c122031644209824b00d0624a28048180546117080320840c60848290b1203b4847e1811521244303704070)) (.step 54 (.sum 16 20 0x1c3edc00084c4c060c4238341c943848182a10641c181c0c34244876947e088294913450406c1870) (.step 70 (.sum 18 23 0x543e2b000ec0a46132940647108549450199b848140a86c38351816c1815030a4242f0b0f076791f9308234231e49129141e06c) (.step 66 (.sum 18 22 0x850000c14050283430330484c3a110c8649460198602a6d060945e19030c424481da447e28210908c91244c450801b01070) (.sum 19 22 0x2a1f5e4001c814101301e1824406088842b048624a300661c090300a9b20c0c40c30848901da423f040849092261140c0360c070))))) (.sum 18 22 0x150fae40019038804c070c18406211084c12600d08494601992048100a8240c41090842c601db047e102230491411402416))))) (.step 62 (.step 56 (.step 51 (.step 68 (.sum 18 23 0xd0361a0b8e40a701312406711080c3c19252e0666c121e02a35010d41819030c424290b12076911f92082602224491311404070) (.step 69 (.step 73 (.sum 16 12 0x240a404c0c3044421c12143cc0662048641824724082c092) (.step 55 (.sum 19 24 0x1880431028d02604c303080c691083e090143c0c06821250c0240802ac08b42106042061242c300ecc11f8e0414c08a609234024882280a06e) (.sum 19 24 0x906c1b00828170fc0a4e0980d0193a210443c0b0680525218331f048048b8550600a0604424060ec191f8484101088381141924478370e070))) (.step 50 (.sum 17 23 0x60d8a814104c06180d01828845c1e2e0e052502090102a0e0205172c0c8c4180a060d09028583076323f04228c9221450) (.step 66 (.sum 18 23 0x50360b0f9e4000e0b8404c490184442080d0649424120602a05010c45c38190640c61090642c481da447e08210c08a912441416) (.sum 20 23 0x1b03606c3e6a4000a82e0840a3104c06c305a406314420d8341e4943e0481e02a2a0641e40c3c4242742c5a076b447e0a084b44913c45009070))))) (.sum 17 22 0x806c1c0006070c0b8f09894063e21080d06928c0663c240c0a8581864243616241da48fc108292489914070e06c16)) (.step 69 (.step 64 (.step 68 (.step 70 (.step 49 (.sum 12 4 0x84c848c60862) (.sum 20 25 0x7c3e124020482e4e40a8840683442090340c4940f0481943874418830625145e0c40c184242542c24076c407c4847e7a080900826e0883208c4849118450)) (.sum 18 25 0x2c3e090006402060b9840a4c13134420c0d0343a112518048800a8e41819178440c21090142c301db007c611f8c08270220608c612448450)) (.step 70 (.step 49 (.sum 12 4 0x84c848c60862) (.step 51 (.sum 17 24 0x1a1f6d000c81534062a210d25200cc6048161c1116a283050621a060909028589076923f0c2012104408a284649244c8a04870) (.sum 17 25 0x836161f650009804182e0e0508131c80c3442141a11251a0cc7048061c04188881884242216301db08fc408808466124508a00870))) (.step 54 (.sum 17 24 0x201b050fbc800302e182619018688420340e1d11250a090402a422d0906068bc440c603b611f90114308cc248a114240d82870) (.step 66 (.step 51 (.sum 18 22 0x850000c14050283430330484c3a110c8649460198602a6d060945e19030c424481da447e28210908c91244c450801b01070) (.sum 19 24 0xa87da90000a07144020a8606d0182a090a034098743d25190330a048128bc39030f2120842c5a0ed691f888420f0881211969244f22802870)) (.sum 16 22 0x143ea4003402340a404c0c3064064442183424946048202a445a2418240c242c6076c47e2084408ac4914450))))) (.step 73 (.sum 16 12 0x240a404c0c3044421c12143c204864182472c07c4082c092) (.step 68 (.sum 16 22 0x20360c3ee400182e304c640634421034249440482418240c4424142c6076c47e408020822088c49144501070) (.step 51 (.step 54 (.sum 20 24 0xa0360782e0dc0a2d84c04c062dc420643c0503401c9451066218488745a1941801c0c048760947e018802d8828708a0949184092034504a06c01870) (.sum 18 22 0x50fb240011028204c0b0c12406091087c1219251806610121e41819030c424481da447e18200208291244c450601b06070)) (.sum 17 22 0x587dc4003201060b84814304c62030d10860684494603320120881884241a16301db08fc208010446124508a01070))))) (.sum 17 23 0xd0fbe80034022205041301860c4060a21060d089287048201511170e830440c6212050b180ed847e20456124488a03070))) (.sum 18 23 0x10360f0f9f4001d008282e19028804c490188442100d064943c120602a05060640c31090642c481d8a07c911f8208291244c450))) (.step 26 (.step 50 (.step 69 (.step 73 (.sum 16 12 0x240a404c0c3044421c12143c2048c064641824724082c092) (.sum 16 14 0x240a404c0c3044421c12143c2048c45ac064641824724082c08ac092)) (.step 66 (.sum 15 23 0x40d861f082e680c507881a141c29284120815140448b85060a0664242858d1d283b647e2109022b248a458) (.sum 18 24 0x80d8343e201301c304901884420b048241e380d0241c19250e048180a8240419060640c31090642c491d1e076911f8208491244c450))) (.sum 17 21 0x243e0a0710130186094062221070492068349440240c0a8c0c8240c32120d0b128e90076923f0420a49226450)) (.step 51 (.step 55 (.step 69 (.step 73 (.sum 16 12 0x240a404c0c3044421c12143cc0662048641824724082c092) (.step 54 (.sum 17 17 0x2402041709028a0985442061e040d080cc4048a22d050b088e4608290455024900d8106e) (.sum 19 23 0x19028402606c304880c211089e090143c189281812060151045a3c8303103042121442c488e8581da423f04082909226114240360806e))) (.step 66 (.sum 16 23 0x30360c3e0c0e182e64061c1e1c1c24941048202a3404445c24181c0cc424242c6474a876c47e2084808ac4914458) (.sum 18 22 0x180d8143e05028804c0b0c1240621108183419250a048180a8340419060640c31090642c491d1d076911f8208491244c450))) (.sum 18 23 0x10360f0f874020a0b8c40a38131240639108403419251a06654120602a311713418190318424491d31076911f8208291244606e)) (.sum 18 23 0x10360f0f874020a0b8640a20131240621108403419250a0663c120602a05060640c31090642c491d1f076911f8208291244c450)))) (.step 64 (.step 26 (.step 59 (.step 51 (.step 56 (.step 55 (.step 50 (.sum 21 23 0x150f8788141004c01e18091018208840ac122320f0900d08c8380c4940d024400191248300c40c0c2120310b0480ec4847e060400102089092218450) (.step 69 (.step 73 (.sum 16 12 0x240a404c0c3044421c12143cc0662048641824724082c092) (.sum 20 24 0x840e3604c09c30304063644218c120343c3003410494300480402ad045a200640841a0840c2642c300766047e3c082a408a60491b0092204501606e)) (.sum 17 21 0x143e120705050186064061a0f180d0483824941024020a888b500642216181d988fc208a62489114060dc6416))) (.step 69 (.sum 21 24 0x420749813013860304069322106304806879200340824a34019a400900402a1022e0210681081840424132160c01d8c08fc3c08252045181244c40dc78070) (.sum 19 24 0x1287d2100022072604c0386091019322101c120c83cf00d0624a38048060546117042064042414858901da423f0c08a90922381b8603810458))) (.step 54 (.sum 19 23 0x1b0fa1a0000c0a05098030c0b60302c420683c3c0d03e4a0f84803054310603e060f4242d0ecb51f80c40028825a9223d140783607870) (.sum 19 23 0x150fb22000840a080980f0c12203044420f82431250c0330e04806054a9060320d0c40c30848901da423f040829092261140c0360c070))) (.sum 18 23 0x443e8d000540e20130143049018844207049203419251806640120182a0d068140c31090642c481da447e0820a4491311406416)) (.step 50 (.step 69 (.step 73 (.sum 16 12 0x240a404c0c3044421c12143c2048c064641824724082c092) (.sum 16 14 0x240a404c0c3044421c12143c2048c45ac064641824724082c08ac092)) (.step 66 (.sum 17 23 0x40d8187c24140c1719018883c4034220e0925020901404222e0d06048192424323a281d988fc20802042382298922a458) (.sum 19 23 0x150f8802603c304880c4110856090a41e4806829070624a1a048200c86906062061842418858911d1e03b4847e1810010212424898450))) (.sum 18 23 0x343e15038804c070c12406211084412480d0649438120082a40190141a05030c424190b124748c1da447e10200208291244c450))) (.step 55 (.step 59 (.step 50 (.sum 19 24 0x906c3d0282026024301280c111080e0911c1e02878470701a4a0204809809241914a0c0340c0c8480d0b0483b1247e0610004208924886450) (.step 69 (.step 73 (.sum 18 25 0x740025008840a581303c3049019644213048143c120d0649450120182a3116864180d068640c310b12076911f9608291247c09231140606e) (.sum 21 24 0x601b0610088c09815c3030203119108458240b43c0901a081250600913845a300320810309c858600766023f080200a8104dc08a60248be0248808a02e06e)) (.sum 17 21 0x30362207090504860c4061a0f060d01864341c224a2116bc0c8842c603b611f88100408ac248a1140c0dc9416))) (.step 69 (.step 73 (.sum 18 25 0x940221029604c0f0c12406591084c12050f04834192514048060a8c45a19060341a19030c42c491d07076911f9608291247c09231140606e) (.step 54 (.sum 19 17 0x64020305c1102868260d442038780c0d050244045a0a858491c890413608a80124601b0283706416) (.sum 19 24 0x88143013036182440618884430480a1e0c494140900c0a8422d1e4180c8343103082121042c488e8a01da423f04082909226114240360406e))) (.step 66 (.sum 18 23 0x7036030384414180b9240623078103423070649415010c45c250605c0cc1090242c491d1e876911f8608028212408a912458458) (.sum 20 24 0x1c0360143e3004c11c306c406304420bc120441e0d0340441c244943204802404364182440c484242442c6c474b4076d847e240800c084d849148450)))) (.step 59 (.step 68 (.sum 18 24 0x110fb14003d008602e4102a004c7901a04421e0d0a494a0120482a19060941a290314424290b1e076f11f9408058209c088f12454450) (.step 56 (.step 51 (.step 69 (.sum 19 24 0x906c1b00828170fc0a4e0980d0193a210443c0b0680525218331f048048b8550600a0604424060ec191f8484101088381141924478370e070) (.step 66 (.sum 19 23 0x180d81e1f444000905c14130c20305442060682125060241045c188302103222120142c300ecc11f840400a0844c114c1244383724458) (.sum 20 24 0x30036404001382e0240a7904c0b4305a406794420bc3c180341e4940c066620483c45c1e40c784243342c5a076b447e1e0800a084b44911e06e33070))) (.sum 17 22 0x506c0c0e26010c0b9209894064a210e0d06929506648240b030c848842c483b491f861001082924899140a0e0b416)) (.step 51 (.step 54 (.step 69 (.sum 17 24 0x101b050fac800182e06050a130f80c2c42081a0b25060cc48482a2d15060581878767a3f0a2005104508a7a489514160d82870) (.sum 17 20 0x81b050fa48000c303203020d049282048122e1106048186424303b311f84100208a62488914080d82070)) (.sum 19 23 0x150fb22000840a080980f0c12203044420f82431250c0330e04806054a9060320d0c40c30848901da423f040829092261140c0360c070)) (.sum 17 23 0xb0fb680054020c17090286098c4061a210a0d08928c0664024020a82834440c42120d0b180ed847e10446124508a01070)))) (.sum 21 25 0x1e43e28a010600b8808146404c5120319110851068364945002401e0a8708b84241807a0d0d9031488481a42c5123a63c1da888fc1808009041511244688a01c06e)))) (.step 26 (.step 68 (.sum 15 21 0xc3e680030390261c064884307a01a0c1c1928c120a120c2c38e8d1f944018824110d244a280c16) (.step 55 (.step 59 (.step 50 (.sum 19 23 0x90f87a050404c0186025018222101c122683c300d09a0e0349410091001911a0c0340c0c8480d0b0483b1247e0610004208924886450) (.step 69 (.step 73 (.sum 18 23 0x640009038c04c0b0c0c406311087c12050f0c03411250a04821168641809030842c301d9847e30208408861246809221140406e) (.sum 18 22 0x11038e04c0b0c0c406391087c12050f1003411250c048e11688064290b0c076611f840804020ac08a61247009221140606e)) (.sum 17 21 0x143e120705050186064061a0f180d0483824941024020a888b500642216181d988fc208a62489114060dc6416))) (.step 69 (.step 73 (.sum 18 23 0x240e301302c3031018c4421f048143c300d0449428120845a19060240c210b0c474181d9847e30208408861246809221140406e) (.sum 16 23 0xc3e140e404c0c304c0644421c1260341c945048645a1c180c0c1c2c4c748876947e18802882608a949130923450)) (.step 66 (.sum 14 20 0x30f9c06507a0345070c94412145c3060c0cd090c2c71d2876d1f8880221208ad245458) (.sum 17 23 0x90f880980c304a03111082824341e501a090706928804804150d060681864241a16251d1e0ed247e08400421249226450)))) (.step 59 (.step 56 (.step 69 (.sum 19 24 0x687c6100042073604c0586061019b22105c128006821251e0240202a0883441090721618076608fc30208e04530491208a0381b8a0380c416) (.sum 19 24 0x1287d2100022072604c0386091019322101c120c83cf00d0624a38048060546117042064042414858901da423f0c08a90922381b8603810458)) (.step 51 (.step 54 (.sum 18 23 0x543ed9000204c030c12406091080c1209078c03419250c048040a8a41819030c424481da447e08200208291244c450201b06070) (.sum 18 22 0x50fb240011028204c0b0c12406091087c1219251806610121e41819030c424481da447e18200208291244c450601b06070)) (.sum 18 23 0x443e8d000540e20130143049018844207049203419251806640120182a0d068140c31090642c481da447e0820a4491311406416))) (.sum 17 23 0x90f8481c604c061825018c8841c12601a0d2514090445c1a0c050314848142c4a3a641da48fc308008414924448a0206e)))) (.step 59 (.step 55 (.step 50 (.sum 18 23 0x30361f028204c050c04c06091089c1e030f09c1c0725010480d0126064530601c0c0d0901c2c121d8947e062000882252443450) (.step 68 (.sum 18 25 0xe8362d0005c0e200b8a84c43018ac421b0782c3c0f0705c9416120182a3b010b45a2d0b10876851f8c8802a208d08885244b450161b81416) (.step 69 (.step 73 (.sum 18 24 0x19000640211028c04c0b0c0c406311084c12050f0303411250a04821168641811030842c301d9847e30208408861246809221140406e) (.sum 20 24 0xc036084022e04c0bc30304062e4420cc120743c0a0341049420048b845a200641040c2642c300766047e10080340828c08a6049198092204501606e)) (.step 66 (.sum 17 23 0xa0d938000c0e160a0c0b9280c441e081a1107069280c04322e241905818c4241216241da48fc408418442422a4922186e) (.sum 19 25 0x90360787c310003c170404c018609101822210d41e090681d070624a0b048060546116990320c40c30858901da423f04084909226114060370d416))))) (.step 56 (.step 51 (.step 68 (.sum 15 22 0x101b5400181c40b94261c06588430f064a506630909010a2e2418484861d9a3f288031048221a48886e) (.step 69 (.sum 19 24 0x906c1b00828170fc0a4e0980d0193a210443c0b0680525218331f048048b8550600a0604424060ec191f8484101088381141924478370e070) (.step 50 (.sum 15 13 0x1036105c81312210c3c209050120321418484841b88382458) (.step 66 (.sum 18 24 0x180d83c3ee1000440e120b8104c6101814420c0d0849420121045c60190440cb1090542c601db047e2821080885822b04910c1b8c458) (.sum 17 23 0x180daa8000c0e24172e131b80cbc42181a132517090545c183211031c848542c6c3b6d1f891001884da489114050dc3070))))) (.sum 16 22 0x20364c00140e182e304c4c06344210341c94606630480c0c34242c2c4876947e188008829491345010702c16)) (.step 68 (.sum 16 22 0x20360c3ee400182e304c640634421034249440482418240c4424142c6076c47e408020822088c49144501070) (.step 51 (.step 69 (.step 54 (.sum 17 24 0x101b050fac800182e06050a130f80c2c42081a0b25060cc48482a2d15060581878767a3f0a2005104508a7a4895140c0d82870) (.sum 18 22 0x50fb240011028204c0b0c12406091087c1219251806610121e41819030c424481da447e18200208291244c450601b06070)) (.sum 17 19 0x40d8287d2400061819018106824941024091708830240c3212181d988fc208010453124448a02070)) (.sum 17 22 0x587dc4003201060b84814304c62030d10860684494603320120881884241a16301db08fc208010446124508a01070))))) (.step 69 (.step 55 (.step 73 (.sum 18 25 0x940221029604c0f0c12406591084c12050f04834192514048060a8c45a19060341a19030c42c491d07076911f9608291247c09231140606e) (.step 54 (.sum 19 17 0x64020305c1102868260d442038780c0d050244045a0a858491c890413608a80124601b0283706416) (.sum 16 21 0x104c14304c06144234120c3c1c94245a4c181c0c14242c2c4c743876947e1880088294913450c06c106e))) (.sum 17 24 0x181b070f86804302e120520131b80c8442181a132516090445c260c13031a8482c2c6e3a7e1db68fc48800c416d244a8a0206e)) (.step 66 (.sum 14 20 0x40d8c0e20b9c063078c1c32514045170c18d090c2c71d3076d1f8880221208ad245458) (.sum 17 24 0x281b030f8405c604c0a1837018c884241e081a13250e090102a1a0213060981894242616371d2d0edb47e04400621369229450)))))))))))) (.sum 12 4 0xc20c5a868c24))
  ⟨⟨⟨⟨⟨⟨M,U⟩,⟨d0,a4⟩⟩,⟨⟨W,a0⟩,⟨j,⟨N,d4⟩⟩⟩⟩,⟨⟨⟨a9,Q⟩,⟨w,e2⟩⟩,⟨⟨f3,b9⟩,⟨b1,⟨b3,s2⟩⟩⟩⟩⟩,⟨⟨⟨⟨n,x⟩,⟨rowX63,c5⟩⟩,⟨⟨p,V⟩,⟨a3,⟨b8,b4⟩⟩⟩⟩,⟨⟨⟨A,c7⟩,⟨b7,⟨b2,B⟩⟩⟩,⟨⟨J,a8⟩,⟨c8,⟨r,c4⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c6,a2⟩,⟨C,q⟩⟩,⟨⟨K,c0⟩,⟨F,⟨s4,d7⟩⟩⟩⟩,⟨⟨⟨d2,h1⟩,⟨e0,⟨f4,e1⟩⟩⟩,⟨⟨c2,e9⟩,⟨g1,⟨q2,q4⟩⟩⟩⟩⟩,⟨⟨⟨⟨r7,plusaug20⟩,⟨plusaug23,plusaug24⟩⟩,⟨⟨plusaug56,plusaug8⟩,⟨plusaug84,⟨plusbsec72,pluscross67⟩⟩⟩⟩,⟨⟨⟨pluscut0,pluscut4⟩,⟨pluseq67b17,⟨pluseq67b35,plusmn67103⟩⟩⟩,⟨⟨plusmn67136,plusnsec⟩,⟨plusrJ0,⟨plusred,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r72NrFlatSec (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (sec:ℤ) (red72:g₁=0∨zd=0) (s72:g₁-g₁%2≤sec)
 (rootLoc:(R-T)%16=0)
 (common67:d+2*min g g₁≤P)
 (strong67:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1):
 0≤1*k-1*l+1*a+5*d-1*(a%2)+10*i-3*b+4*yy+1*P-1*R+3*H+2*T+2*v+6*sec:=by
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
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 have rGG:=r.g1
 have rZD:=r.data.denominator
 have nsec:0≤sec:=by clear * - rGG s72;omega
 refine tree72NrFlatSec (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) (rJ:=((g₁)%2)) (sec:=sec) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r13;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - yr0;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r46 r7 r8;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tu;omega
 ·clear * - tw;omega
 ·clear * - ext₀;omega
 ·clear * - nc;omega
 ·clear * - nd;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ext₀;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na nb;omega
 ·clear * - eu ex nb;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - rootLoc s72 r32 r30 r18 r45 na nb;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - rootLoc s72 r32 r30 r18 r45 na nb;omega
 ·clear * - s72 nsec;omega
 ·clear * - common67;omega
 ·clear * - rootLoc s72 r32 r30 r18 r45 na nb;omega
 ·clear * - rootLoc s72 r32 r30 r18 r45 na nb;omega
 ·clear * - r18 r30;omega
 ·clear * - r45;omega
 ·clear * - na nb;omega
 ·clear * - na nb;omega
 ·clear * - s72 nsec;omega
 ·clear * - ;omega
 ·clear * - red;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
