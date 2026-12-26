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
private theorem tree70NrRoot_part0 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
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
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB)
 (j6:0≤ k-2*a-4*g₁-2*rB∨0≤ -4-k+2*a+4*g₁+2*rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 20 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e))) (.branch 18 (.branch 17 (.leaf m) (.leaf π₀)) (.branch 19 (.leaf xr) (.leaf yr)))) (.branch 23 (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf y))) (.branch 25 (.branch 24 (.leaf g₁) (.leaf zd)) (.branch 26 (.leaf P) (.leaf rB))))))
  (.branch 28 (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.var 3)))) (.branch 6 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 6)))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.branch 9 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5))))) (.branch 13 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22)))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.var 23))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 3)) (.mulL 2 (.var 5))) (.var 7)) (.var 22)))) (.leaf (.le (.num 0) (.var 14))))) (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.var 24))) (.leaf (.le (.num 0) (.var 9)))) (.branch 20 (.leaf (.le (.num 0) (.add (.neg (.var 4)) (.var 25)))) (.leaf (.le (.num 0) (.add (.var 4) (.var 25))))))) (.branch 24 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.branch 23 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.leaf (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 3 (.var 7))) (.mulL 2 (.var 16))) (.var 17)))))) (.branch 26 (.branch 25 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16))))) (.branch 27 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 3))) (.le (.num 0) (.sub (.add (.add (.neg (.num 1)) (.var 0)) (.mulL 2 (.var 7))) (.var 16)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 10)) (.var 24))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 23))))))))))) (.branch 42 (.branch 35 (.branch 31 (.branch 29 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 3) (.mulL 2 (.var 4))) (.var 7)) (.var 15)) (.var 16)) (.mulL 4 (.var 23)))))) (.branch 30 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))))) (.branch 33 (.branch 32 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19)))))) (.branch 34 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20))))))) (.branch 38 (.branch 36 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.branch 37 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.var 19))) (.le (.num 0) (.var 19)))))) (.branch 40 (.branch 39 (.leaf (.alt (.le (.num 0) (.sub (.var 20) (.var 21))) (.le (.num 0) (.add (.neg (.var 19)) (.var 20))))) (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21)))))) (.branch 41 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)) (.var 21)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)) (.var 18)) (.var 19)) (.var 21)))))))) (.branch 49 (.branch 45 (.branch 43 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 6 (.var 0)) (.mulL 4 (.var 1))) (.mulL 2 (.var 2))) (.var 3)) (.mulL 11 (.var 4))) (.mulL 4 (.var 5))) (.var 6)) (.mulL 28 (.var 7))) (.mulL 6 (.var 8))) (.mulL 3 (.var 25))))) (.branch 44 (.leaf (.le (.num 0) (.sub (.num 1) (.var 26)))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.var 9) (.var 13)) (.var 14)) (.var 21)) (.var 26)))))) (.branch 47 (.branch 46 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 3)) (.var 6))) (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 3)) (.var 6)))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 5))) (.mulL 4 (.var 7))) (.mulL 2 (.var 12)))) (.le (.num 0) (.add (.add (.add (.var 0) (.mulL 2 (.var 5))) (.mulL 4 (.var 7))) (.mulL 2 (.var 12)))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 26)))) (.le (.num 0) (.add (.sub (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 26))))))))) (.branch 52 (.branch 50 (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 23))) (.mulL 2 (.var 26)))) (.le (.num 0) (.add (.add (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 23))) (.mulL 2 (.var 26)))))) (.branch 51 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 4 (.var 0)) (.var 1)) (.mulL 5 (.var 2))) (.var 3)) (.var 4)) (.mulL 2 (.var 5))) (.var 6)) (.mulL 16 (.var 7))) (.mulL 4 (.var 8))) (.var 25)) (.var 10)) (.mulL 2 (.add (.var 13) (.mulL 2 (.var 9))))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 83 (.var 0)) (.mulL 15 (.var 1))) (.mulL 93 (.var 2))) (.mulL 22 (.var 3))) (.mulL 27 (.var 4))) (.mulL 13 (.var 5))) (.mulL 22 (.var 6))) (.mulL 299 (.var 7))) (.mulL 48 (.var 8))) (.mulL 48 (.var 9))) (.mulL 5 (.var 25))) (.mulL 8 (.var 10))) (.var 12)) (.mulL 24 (.var 13))))))) (.branch 54 (.branch 53 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1)))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.sub (.var 23) (.num 1))) (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4))))))) (.leaf (.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 3 (.var 0)) (.mulL 1 (.var 1))) (.mulL 4 (.var 2))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 1 (.var 6))) (.mulL 18 (.var 7))) (.mulL 7 (.var 8))) (.mulL 2 (.var 9))) (.mulL 2 (.var 25))) (.mulL 1 (.var 10))) (.mulL 5 (.var 11))) (.mulL 1 (.var 13))) (.num 0)))))))))
  (.step 27 (.step 53 (.step 48 (.sum 16 16 0xc54e40044140c284408a406246e7036245844101c0a1060b06a244824162426) (.step 45 (.sum 19 19 0x71500a0a03c2840810310180a091c41e0487c090f0e20d0446e1a06c1114812087005a648300b0289a3404448) (.sum 18 18 0x91532400190a00c30490181c120d0f8343c191b9403619148645630168440a0c181e06a191208416))) (.sum 17 16 0x2a0a110a048101c30320303048287c143c1237200d848a414101205391a280d42448)) (.step 27 (.step 53 (.sum 18 17 0x1454ad000140e0905054282908a8406090781c3209068846e280d80c100902a206a111904426) (.sum 18 14 0x5150340e0905094282908a8406070c8846e280d80c10891a2d06a111904416)) (.step 53 (.step 28 (.step 49 (.step 37 (.sum 17 22 0x80702440062a0d0b388006414261415023880d741c22373c0d88094243a222c0d0b8781420621a15641a888902426) (.sum 21 22 0xc0070094400422a0710b35a80024c1417214605018278247a41c26a371c00d824094054580e2170410604281402862ad835015120488c830426)) (.sum 18 20 0x300e01c54191402c2c570004c0e090501c2879018341215070646e540d82c2e2115840622d0aa106a191206426)) (.step 45 (.sum 19 23 0xa0e00a2a0145005858090501a140f4081680c030488a0f0143e02878450681a370a036048a40b01016174905a3c830090287a3403448) (.step 47 (.sum 14 8 0x30b14143078c1a30ba05a4179416) (.step 48 (.sum 18 19 0x2454170b21c002d050ac08a1019c41c211b9c036211605c2e04178640a10180442ab01a8844819058a426) (.step 39 (.step 49 (.sum 18 23 0x603805100204e051502442110b2d40007051940603048a41c151b92036151606404110b8205e11028406206181d06a151207426) (.step 46 (.sum 18 19 0x2454211402c2c630008c0e150502428a1018846e700d82c2e39158405e0a1707062290aac06a211208426) (.sum 17 20 0xa2a1114078591c003a0a050a2880ca41c120f0906888dce03606060f0b848ac385c0831581a888904426))) (.sum 19 22 0x81c044401009c051501e165ec000981c1905082145040624838411b8b01b08446028080f0b8202f02c0a10849281a8423205426)))))) (.step 28 (.step 54 (.sum 12 3 0xc0286a86c) (.step 49 (.sum 17 20 0x501c0515028a03c2c260a0f022880c2c12a20e111b9c06c34581e170506068141862b234621a888905426) (.step 37 (.step 54 (.sum 17 19 0x100e028a844501e161905068500c08a2030504888dce0361e170d02ac8d1586a703611120482c2426) (.step 26 (.sum 17 20 0x81c0310058a02c2c420a130a02860ec06520e0b1b9406d18340825030e8585c2c0a8c35021b058900c26) (.step 38 (.sum 22 21 0x9103806f10009c543130a05a04cd990185a4441770709846e1760d83704a06f0e85a44607f0285a424afd1a36f86a08919003c660c50581bc26) (.step 26 (.step 48 (.sum 19 20 0x28070291000a2a6e40668838391b9b01b1c03428094290e8722c0d40a010c41e181b2155c4687c0d4181b0722419426) (.sum 19 21 0x2e038068a8311404a070d4282e099a9018ba222a41c188dca80d8b8250bc3a2a8ac2a1809a1542468960d42c1b0622402426)) (.sum 18 23 0x100381110044500d0b0404cb1018444439070446e400d9283430128643a33040342e05158440a02189c468681a8806c111208426))))) (.sum 24 21 0x207038050c40034c540a3c2c0cec0e0edc1420ec28be0406059c120fac1c26046e2928360a104a0a3c2e0cc456066062aa5468c5b06a0fa464004c66103c26)))) (.step 45 (.sum 19 23 0xa0e00a2a0145005858090501a140f4081680c030488a0f0143e02878450681a370a036048a40b01016174905a3c830090287a3403448) (.step 46 (.step 39 (.step 49 (.sum 17 19 0x140e028a82c2c0604510184838446e701b11160a8082c2e1a050818888556468ec3511120882c5426) (.step 48 (.step 26 (.sum 16 17 0x24500c2c44141c081430a406246e8036e0340c2e240a20622060642a486a24484426) (.step 26 (.sum 16 21 0x2440404e44420c2c1414a4064420246e8036383424580c2e240a20623060a42ae468286a244824164426) (.sum 15 16 0x28a050b0618540628dd00da81a1c10285c50288311060e8d0c1a8a242426))) (.sum 16 22 0x10381440204e244214501c2c4c0e1c14242854060c12146e403614041c2e3456405a385c18607468b86a1448))) (.sum 25 22 0x24207015a44015a02700dd15023985823dc0e08c20a1c750a307080c4d846e24201b0ad111824280811cc2e03902d02f21705688496ee468f40c3506511900248cc2fc416)) (.sum 17 20 0x81c0515088a03c2c320a0d0a2880ca41c060f0306888dce0360a020f0b860b96468b03511120682c2426)))))))
  ⟨⟨⟨⟨⟨M,⟨U,d0⟩⟩,⟨⟨a4,a0⟩,⟨j,d1⟩⟩⟩,⟨⟨N,⟨d4,a9⟩⟩,⟨⟨Q,w⟩,⟨e2,b9⟩⟩⟩⟩,⟨⟨⟨b0,⟨b1,b3⟩⟩,⟨⟨a1,n⟩,⟨x,rowX63⟩⟩⟩,⟨⟨p,⟨L,d6⟩⟩,⟨⟨a3,b8⟩,⟨c1,c⟩⟩⟩⟩⟩,⟨⟨⟨⟨A,⟨c7,b7⟩⟩,⟨⟨b2,B⟩,⟨J,a8⟩⟩⟩,⟨⟨c8,⟨r,c4⟩⟩,⟨⟨a2,C⟩,⟨K,c0⟩⟩⟩⟩,⟨⟨⟨F,⟨e0,c9⟩⟩,⟨⟨e1,h5⟩,⟨g5,n4⟩⟩⟩,⟨⟨j6,⟨score61,score62⟩⟩,⟨⟨plusaug23,plusaug24⟩,⟨plusaug42,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70NrRoot_part1 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (c4:0≤ -xr+yr∨0≤ yr)
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB)
 (j6:0≤ k-2*a-4*g₁-2*rB∨0≤ -4-k+2*a+4*g₁+2*rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 20 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e))) (.branch 18 (.branch 17 (.leaf m) (.leaf π₀)) (.branch 19 (.leaf xr) (.leaf yr)))) (.branch 23 (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf y))) (.branch 25 (.branch 24 (.leaf g₁) (.leaf zd)) (.branch 26 (.leaf P) (.leaf rB))))))
  (.branch 26 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.branch 5 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 16))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5))))) (.branch 12 (.leaf (.le (.num 0) (.sub (.num 1) (.var 22)))) (.leaf (.le (.num 0) (.var 23))))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 3)) (.mulL 2 (.var 5))) (.var 7)) (.var 22)))) (.branch 15 (.leaf (.le (.num 0) (.var 14))) (.leaf (.le (.num 0) (.var 24))))) (.branch 17 (.leaf (.le (.num 0) (.var 9))) (.branch 18 (.leaf (.le (.num 0) (.add (.neg (.var 4)) (.var 25)))) (.leaf (.le (.num 0) (.add (.var 4) (.var 25))))))) (.branch 22 (.branch 20 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17)))))) (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 3))) (.le (.num 0) (.sub (.add (.add (.neg (.num 1)) (.var 0)) (.mulL 2 (.var 7))) (.var 16)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 10)) (.var 24))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 23))))))))))) (.branch 39 (.branch 32 (.branch 29 (.branch 27 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 14)) (.mulL 2 (.var 23)))) (.le (.num 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.var 16)) (.mulL 8 (.var 23)))))) (.branch 28 (.leaf (.le (.num 0) (.neg (.var 14)))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))))) (.branch 30 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.branch 31 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19)))))))) (.branch 35 (.branch 33 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.branch 34 (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))))) (.branch 37 (.branch 36 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.var 19))) (.le (.num 0) (.var 19))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.sub (.var 20) (.var 21))) (.le (.num 0) (.add (.neg (.var 19)) (.var 20))))) (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21))))))))) (.branch 46 (.branch 42 (.branch 40 (.leaf (.le (.num 0) (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)))) (.branch 41 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)) (.var 21)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)) (.var 18)) (.var 19)) (.var 21)))))) (.branch 44 (.branch 43 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 6 (.var 0)) (.mulL 4 (.var 1))) (.mulL 2 (.var 2))) (.var 3)) (.mulL 11 (.var 4))) (.mulL 4 (.var 5))) (.var 6)) (.mulL 28 (.var 7))) (.mulL 6 (.var 8))) (.mulL 3 (.var 25))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 26))))) (.branch 45 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.var 9) (.var 13)) (.var 14)) (.var 21)) (.var 26)))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4))))))) (.branch 49 (.branch 47 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 26)))) (.le (.num 0) (.add (.sub (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 26)))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 23))) (.mulL 2 (.var 26)))) (.le (.num 0) (.add (.add (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 23))) (.mulL 2 (.var 26)))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 4 (.var 0)) (.var 1)) (.mulL 5 (.var 2))) (.var 3)) (.var 4)) (.mulL 2 (.var 5))) (.var 6)) (.mulL 16 (.var 7))) (.mulL 4 (.var 8))) (.var 25)) (.var 10)) (.mulL 2 (.add (.var 13) (.mulL 2 (.var 9))))))))) (.branch 51 (.branch 50 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 83 (.var 0)) (.mulL 15 (.var 1))) (.mulL 93 (.var 2))) (.mulL 22 (.var 3))) (.mulL 27 (.var 4))) (.mulL 13 (.var 5))) (.mulL 22 (.var 6))) (.mulL 299 (.var 7))) (.mulL 48 (.var 8))) (.mulL 48 (.var 9))) (.mulL 5 (.var 25))) (.mulL 8 (.var 10))) (.var 12)) (.mulL 24 (.var 13))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8))))) (.branch 52 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.leaf (.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 3 (.var 0)) (.mulL 1 (.var 1))) (.mulL 4 (.var 2))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 1 (.var 6))) (.mulL 18 (.var 7))) (.mulL 7 (.var 8))) (.mulL 2 (.var 9))) (.mulL 2 (.var 25))) (.mulL 1 (.var 10))) (.mulL 5 (.var 11))) (.mulL 1 (.var 13))) (.num 0)))))))))
  (.step 25 (.step 51 (.step 46 (.step 24 (.sum 16 16 0xc54e40044100c244406a40424687032b0302458440c1c08105c244624122422) (.step 24 (.sum 16 16 0xc54e40044100c24a4042468703240302458440c1c08105cb066244624122422) (.sum 16 15 0x9400142424060c2c54041468403238301458240c1408085c706614461422))) (.sum 18 19 0xc436091532400190900c2c490104c0e0d0f0343a191a1403219148340c1915844080c171e066191182412)) (.step 46 (.step 24 (.sum 16 16 0xc54e40044100c244406a40424687032b0302458440c1c08105c244624122422) (.step 24 (.sum 16 16 0xc5444100c24a4042468703240302458440c1c08105cb464e066244624122422) (.sum 16 15 0x142424060c2c54041468403238301458240c1408085c7464906614461422))) (.sum 19 19 0x510d8162a0240a11848050b0c2020740e08878110e842341b032108a411030522b03c080a0b8a5192303308446))) (.step 25 (.step 51 (.sum 18 17 0x1454ad000140a0904054242907a8404090681c2e090588468280c80c0c090222066111804422) (.sum 18 14 0x5150340a0904094242907a8404070b88468280c80c0c89192d066111804412)) (.step 51 (.step 36 (.step 37 (.sum 22 21 0x9143606f0f809c54dbf000c4c2416812b664041691085dc182611a05d8320dc1201bc381691101fc08169082bf06608918003c620c50481bc22) (.step 47 (.sum 19 21 0x284360a87c091527a001a4061e095cd0107a214a4181a8d0c00c8c8240cc381a8b0310505a040685e4284d3c1986a2314422) (.sum 18 19 0x9436130f8145423141d4001f0289c24f30108c68800c89048130e1045603050805e8109b5866231184c22))) (.step 47 (.step 45 (.sum 14 5 0x24363038c0c8169414) (.step 46 (.step 37 (.sum 26 22 0x51b10d80e5454e8950007d542423881280adc2ccc390108e24420b8b03891541803690b8a3646824540c880844403691602a5408238908006d05cbd9019824a46000cd18869f422) (.step 26 (.sum 23 23 0xc850d822e2a7ec40001e8147881280e6167e44043c48841570384121e0f10343288d07880c86f0240024580f18100110800082e64f06600889c00911863a30190c22) (.sum 24 24 0x64243608b454fd84000f14020d34063c404a03942cfc84043c4442032c0e10443c0788343284683c40321bc04800445810f40800842000205cc9e06600844e00444618e460321422))) (.step 26 (.sum 24 22 0x4e243608243e055c288c5c0007440a055c0254640415640e17803410e468158032104048055c2a19e41406605e00242006605c54a06600244e06e4600024621a4422) (.step 37 (.sum 19 22 0x1621b5e4001480431090c0250342c3c808611082a071a4180a068050b83234180322488819160502d06408150bc610803c2e2a066) (.sum 21 23 0x3b10d8108a98e40021a0104d0902680c8804a07e162f9011108840d40e0ca1e0860d04c8d0880322b024079020420bc264201082e3681984c89c21422))))) (.sum 22 20 0x4e10d81043e03115011c289570003440a04700a80404119038804682a00c8200480470a8544561b10502a05e18909a380661011809c422))) (.step 36 (.step 37 (.step 38 (.sum 21 21 0x2bc360b61f04c130c08482484aa8a02047108278303946809c190681201a87024c44046040930823a8c964066026300091882582403c22) (.sum 21 21 0x2bc360b61f04c130c08481184aa8a02047108278303946809c190681201a87024c44046040930823a8c964066026300091882582403c22)) (.step 47 (.sum 19 21 0x284360a87c09150d2030f04ae68083d10a520c0d4686006464120661c0d458188282d020342f214269e8c93c1986a2314422) (.step 46 (.step 38 (.step 24 (.sum 19 21 0x84360887c051508228224001882029018221660404208d0f80cb50180804808870191587a040f85e190b8f909882231d422) (.step 24 (.sum 15 19 0x50f88261440e8089060a3440324060412061c14582810217882e5426e8c8c198a232422) (.sum 17 22 0x487c204c12201114098504c022203050b3080844688019540c04090143826151102080bc405ce23232198888c8422))) (.sum 21 21 0x2bc360b61f092130c08481184aa8a02047108278303946809c190681201a87024c44046040930823a8c964066026300091882582403c22)) (.sum 19 21 0x404360e8a83d14042052d04ae2808b5109720c0d43c1e8d0b80c8982409c382e8ac110505c2e014267e8c91c1987a2309422)))) (.step 26 (.sum 23 22 0x11b21b03643e0148a808f0a011e013de40411c81c1b00d0632340d80320d809008f0a85320a046408004840121099d323249b86600489c1291800123111a422) (.sum 24 22 0x7e24360a243e02245407ac280f8c020c6406d024041ab40e03f03429a4681f803214404807ac2a24a4140a640800e420c52464f7286600e44e09e46000e4623ea422))))))
  ⟨⟨⟨⟨⟨M,⟨U,a4⟩⟩,⟨a0,⟨j,N⟩⟩⟩,⟨⟨d4,⟨a9,Q⟩⟩,⟨⟨w,e2⟩,⟨b9,b0⟩⟩⟩⟩,⟨⟨⟨b1,⟨b3,a1⟩⟩,⟨n,⟨x,rowX63⟩⟩⟩,⟨⟨p,⟨L,d6⟩⟩,⟨⟨a3,b8⟩,⟨c1,c⟩⟩⟩⟩⟩,⟨⟨⟨⟨b4,⟨A,c7⟩⟩,⟨b7,⟨b2,B⟩⟩⟩,⟨⟨J,⟨a8,c8⟩⟩,⟨⟨r,c4⟩,⟨a2,C⟩⟩⟩⟩,⟨⟨⟨q,⟨K,c0⟩⟩,⟨⟨F,e0⟩,⟨c9,e1⟩⟩⟩,⟨⟨n4,⟨j6,score61⟩⟩,⟨⟨score62,plusaug23⟩,⟨plusaug24,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70NrRoot_part2 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P:ℤ}
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (n:0≤ yy)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ 4*i-e+4*m-π₀)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (c4:0≤ -xr+yr∨0≤ yr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (e1:0≤ -1-d)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e))) (.branch 17 (.leaf m) (.branch 18 (.leaf π₀) (.leaf xr)))) (.branch 22 (.branch 20 (.leaf yr) (.branch 21 (.leaf uu) (.leaf zz))) (.branch 24 (.branch 23 (.leaf y) (.leaf g₁)) (.branch 25 (.leaf zd) (.leaf P))))))
  (.branch 21 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 15))))) (.branch 3 (.leaf (.le (.num 0) (.var 11))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16))))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22)))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 3)) (.mulL 2 (.var 5))) (.var 7)) (.var 22)))) (.leaf (.le (.num 0) (.var 24)))) (.branch 13 (.leaf (.le (.num 0) (.var 9))) (.branch 14 (.leaf (.le (.num 0) (.add (.var 4) (.var 25)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))))) (.branch 18 (.branch 16 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.branch 17 (.leaf (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17)))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 3))) (.le (.num 0) (.sub (.add (.add (.neg (.num 1)) (.var 0)) (.mulL 2 (.var 7))) (.var 16)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 10)) (.var 24))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 23)))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 3) (.mulL 2 (.var 4))) (.var 7)) (.var 15)) (.var 16)) (.mulL 4 (.var 23)))))))))) (.branch 31 (.branch 26 (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))) (.branch 24 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.branch 25 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20))))))) (.branch 28 (.branch 27 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.var 19))) (.le (.num 0) (.var 19)))) (.branch 30 (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21))))) (.leaf (.le (.num 0) (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)))))))) (.branch 36 (.branch 33 (.branch 32 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)) (.var 21)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)) (.var 18)) (.var 19)) (.var 21))))) (.branch 34 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 6 (.var 0)) (.mulL 4 (.var 1))) (.mulL 2 (.var 2))) (.var 3)) (.mulL 11 (.var 4))) (.mulL 4 (.var 5))) (.var 6)) (.mulL 28 (.var 7))) (.mulL 6 (.var 8))) (.mulL 3 (.var 25))))) (.branch 35 (.leaf (.le (.num 0) (.sub (.neg (.num 1)) (.var 4)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 4 (.var 0)) (.var 1)) (.mulL 5 (.var 2))) (.var 3)) (.var 4)) (.mulL 2 (.var 5))) (.var 6)) (.mulL 16 (.var 7))) (.mulL 4 (.var 8))) (.var 25)) (.var 10)) (.mulL 2 (.add (.var 13) (.mulL 2 (.var 9)))))))))) (.branch 39 (.branch 37 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.branch 38 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.sub (.var 23) (.num 1))) (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4))))))))) (.branch 40 (.leaf (.le (.num 0) (.add (.num 1) (.var 5)))) (.branch 41 (.leaf (.alt (.le (.num 0) (.sub (.sub (.var 25) (.var 4)) (.mulL 2 (.var 14)))) (.le (.num 0) (.sub (.sub (.var 25) (.var 4)) (.mulL 2 (.var 23)))))) (.leaf (.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 3 (.var 0)) (.mulL 1 (.var 1))) (.mulL 4 (.var 2))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 1 (.var 6))) (.mulL 18 (.var 7))) (.mulL 7 (.var 8))) (.mulL 2 (.var 9))) (.mulL 2 (.var 25))) (.mulL 1 (.var 10))) (.mulL 5 (.var 11))) (.mulL 1 (.var 13))) (.num 0)))))))))
  (.step 38 (.sum 14 7 0xc003018c14304a444504084c) (.step 38 (.step 19 (.sum 19 19 0x71080a0703c1a4080c310100a061c4140485c090b0e209044521a04c11100120570444648200b0209a2504436) (.step 19 (.sum 20 17 0x14420240e0941a2a4060a416284042d41401c222d412084520a02600c0ab444456410034082244a04446) (.step 28 (.step 40 (.sum 16 19 0xc300c3e0c1a3c064c04341434120c52202610380c2ac4446c100c08241c3c4a204c08500c36) (.step 29 (.step 18 (.sum 19 24 0xc850110c0201d044320887c07078e2031c4043c8287904822291002638048100e0121504c0203841d1111e208044081c83820130402804436) (.step 18 (.sum 14 6 0x3050c1220924445040c48) (.sum 18 24 0xd0a02430080e82432090f82c1e39018e4043d050f4120914880261c0902038050a80c020b083a44479040240839128404c101402436))) (.sum 20 23 0x6428024300403a00c4201c1e0441a2d406284043341433412084520b0260443404c0201c20c74446241003c08044180541c2544a0685004446))) (.step 40 (.sum 22 21 0xac280110c00344201d078ae40628101011c0c2c3050b0c120811482a0260200e003c0201d082d74445f10400d4080390708e44a09c14010446) (.sum 21 22 0x1c8500243000e2100f0788680c3c40426a0a135048188a4190260201c02b008078412d4444920801b020088300b41c1da2503e1400887804446))))) (.sum 13 3 0x5111098c4e)))
  ⟨⟨⟨⟨⟨U,d0⟩,⟨a4,⟨a0,j⟩⟩⟩,⟨⟨d4,a9⟩,⟨Q,⟨e2,b9⟩⟩⟩⟩,⟨⟨⟨b1,a1⟩,⟨n,⟨rowX63,p⟩⟩⟩,⟨⟨L,⟨d6,b8⟩⟩,⟨c1,⟨c,A⟩⟩⟩⟩⟩,⟨⟨⟨⟨c7,b7⟩,⟨b2,⟨B,J⟩⟩⟩,⟨⟨c8,r⟩,⟨c4,⟨C,q⟩⟩⟩⟩,⟨⟨⟨K,c0⟩,⟨F,⟨e1,score61⟩⟩⟩,⟨⟨plusaug20,⟨plusaug23,plusaug42⟩⟩,⟨plusaug8,⟨pluscross67,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70NrRoot_part3 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (c4:0≤ -xr+yr)
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ d)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB)
 (j6:0≤ k-2*a-4*g₁-2*rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 20 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e))) (.branch 18 (.branch 17 (.leaf m) (.leaf π₀)) (.branch 19 (.leaf xr) (.leaf yr)))) (.branch 23 (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf y))) (.branch 25 (.branch 24 (.leaf g₁) (.leaf zd)) (.branch 26 (.leaf P) (.leaf rB))))))
  (.branch 28 (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.var 3)))) (.branch 6 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6))))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.var 16))) (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5))))) (.branch 13 (.leaf (.le (.num 0) (.sub (.num 1) (.var 22)))) (.leaf (.le (.num 0) (.var 23))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 3)) (.mulL 2 (.var 5))) (.var 7)) (.var 22)))) (.branch 16 (.leaf (.le (.num 0) (.var 24))) (.leaf (.le (.num 0) (.var 9))))) (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.neg (.var 4)) (.var 25)))) (.leaf (.le (.num 0) (.add (.var 4) (.var 25))))) (.branch 20 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17))))))) (.branch 24 (.branch 22 (.leaf (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17)))) (.branch 23 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))))) (.branch 26 (.branch 25 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 10)) (.var 24))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 23)))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 14)) (.mulL 2 (.var 23)))) (.le (.num 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.var 16)) (.mulL 8 (.var 23))))))) (.branch 27 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 3) (.mulL 2 (.var 4))) (.var 7)) (.var 15)) (.var 16)) (.mulL 4 (.var 23))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))))))) (.branch 42 (.branch 35 (.branch 31 (.branch 29 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.branch 30 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))))) (.branch 33 (.branch 32 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21))))) (.branch 34 (.leaf (.le (.num 0) (.add (.neg (.var 18)) (.var 19)))) (.leaf (.alt (.le (.num 0) (.sub (.var 20) (.var 21))) (.le (.num 0) (.add (.neg (.var 19)) (.var 20)))))))) (.branch 38 (.branch 36 (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21))))) (.branch 37 (.leaf (.le (.num 0) (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)) (.var 21)))))) (.branch 40 (.branch 39 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 6 (.var 0)) (.mulL 4 (.var 1))) (.mulL 2 (.var 2))) (.var 3)) (.mulL 11 (.var 4))) (.mulL 4 (.var 5))) (.var 6)) (.mulL 28 (.var 7))) (.mulL 6 (.var 8))) (.mulL 3 (.var 25))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 26))))) (.branch 41 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.var 9) (.var 13)) (.var 14)) (.var 21)) (.var 26)))) (.leaf (.le (.num 0) (.var 4))))))) (.branch 49 (.branch 45 (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 3)) (.var 6))) (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 3)) (.var 6))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 5))) (.mulL 4 (.var 7))) (.mulL 2 (.var 12)))) (.le (.num 0) (.add (.add (.add (.var 0) (.mulL 2 (.var 5))) (.mulL 4 (.var 7))) (.mulL 2 (.var 12)))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 26)))) (.le (.num 0) (.add (.sub (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 26)))))))) (.branch 47 (.branch 46 (.leaf (.le (.num 0) (.sub (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 23))) (.mulL 2 (.var 26))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 4 (.var 0)) (.var 1)) (.mulL 5 (.var 2))) (.var 3)) (.var 4)) (.mulL 2 (.var 5))) (.var 6)) (.mulL 16 (.var 7))) (.mulL 4 (.var 8))) (.var 25)) (.var 10)) (.mulL 2 (.add (.var 13) (.mulL 2 (.var 9)))))))) (.branch 48 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 83 (.var 0)) (.mulL 15 (.var 1))) (.mulL 93 (.var 2))) (.mulL 22 (.var 3))) (.mulL 27 (.var 4))) (.mulL 13 (.var 5))) (.mulL 22 (.var 6))) (.mulL 299 (.var 7))) (.mulL 48 (.var 8))) (.mulL 48 (.var 9))) (.mulL 5 (.var 25))) (.mulL 8 (.var 10))) (.var 12)) (.mulL 24 (.var 13))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7))))))))))) (.branch 52 (.branch 50 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.branch 51 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.var 22) (.num 1)))))))) (.branch 54 (.branch 53 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.sub (.var 23) (.num 1))) (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4))))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.var 25) (.var 4)) (.mulL 2 (.var 14)))) (.le (.num 0) (.sub (.sub (.var 25) (.var 4)) (.mulL 2 (.var 23))))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.sub (.var 7) (.num 1))) (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.alt (.le (.num 0) (.sub (.num 1) (.var 16))) (.alt (.le (.num 0) (.neg (.var 22))) (.alt (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1))) (.le (.num 0) (.sub (.var 5) (.var 16))))))))))) (.leaf (.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 3 (.var 0)) (.mulL 1 (.var 1))) (.mulL 4 (.var 2))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 1 (.var 6))) (.mulL 18 (.var 7))) (.mulL 7 (.var 8))) (.mulL 2 (.var 9))) (.mulL 2 (.var 25))) (.mulL 1 (.var 10))) (.mulL 5 (.var 11))) (.mulL 1 (.var 13))) (.num 0)))))))))
  (.step 34 (.step 35 (.step 24 (.step 50 (.sum 17 16 0x6264900048242c242204290188834246e381809140481c1c0a0a2d2c19048802414) (.sum 17 18 0x28680c4c1209070906810a40612371c0c048a014041a070702828b4b46298320910048281422)) (.step 24 (.step 50 (.sum 18 18 0x513214000f048642435079940619068342e151b8d0300d1400c0e0d0281c5a641903440051704414) (.sum 18 14 0x5130340c0904894242907a8406070b8846e280c00c0e8918ad064111704414)) (.step 50 (.step 43 (.step 25 (.sum 16 24 0x143810469400242430447406243c141c30321418146e403014420c36243e145034521056140a0c5a3420442670643414) (.sum 18 26 0xd0d054381c11814288d000942424111f406090f0541c040c85418151b940300d1081c36250f8142a0a158540a3908134268c1905448110501422)) (.sum 22 25 0xc4340bd0e04704600d0e8034289750000c40c1f1090440447e90182941a1711b85903005d1080bc361110f80940400d0a826856039028584207d01901444800d1782d422)) (.sum 20 25 0xe43410438140460443a03c280e40c2642410044904061846e380300c442064361043e0ac0403c2a0240a184202e42688462a6064084480845c0c41402422)))) (.step 24 (.step 50 (.sum 17 16 0x6264900048242c242204290188834246e381809140481c1c0a0a2d2c19048802414) (.sum 17 18 0x28680c4c1209070906810a40612371c0c048a014041a070702828b4b46298320910048281422)) (.step 24 (.step 50 (.sum 18 18 0x513214000f048642435079940619068342e151b8d0300d1400c0e0d0281c5a641903440051704414) (.sum 18 14 0x5130340c0904894242907a8406070b8846e280c00c0e8918ad064111704414)) (.step 50 (.step 25 (.sum 16 22 0x143810469400242410447406143c241a2032146e403014420c36143e14502452140a0c5a2420342670642414) (.step 43 (.sum 18 26 0xd0d054381c11814288d000942408111f406090f0541c040c85418151b940300d1081c36250f8142a0a158540a3908134268c1905448110501422) (.sum 23 23 0x1110d04521c11404600e8980670a3f6e00019c022268497710181101912c46e3300603410f822228019c2a12c0ac1d50281122d114420c740c80b11700322f0e6422))) (.sum 19 25 0x743410870301180e140840c26849110180a0e0142e02830311b8e018044420486c310f82e0201c2a208405909a2231540640889011170320a01422))))) (.step 24 (.step 50 (.sum 17 16 0x6264900048242c242204290188834246e381809140481c1c0a0a2d2c19048802414) (.sum 17 18 0x28680c4c1209070906810a40612371c0c048a014041a070702828b4b46298320910048281422)) (.step 24 (.step 50 (.sum 18 18 0x513214000f048642435079940619068342e151b8d0300d1400c0e0d0281c5a641903440051704414) (.sum 18 14 0x5130340c0904894242907a8406070b8846e280c00c0e8918ad064111704414)) (.step 50 (.step 44 (.step 43 (.step 35 (.step 53 (.sum 17 24 0x121a090e01850c400120408112c80c243c1237200c0c884343612280701018550452302b0902820b104267032101a848808414) (.sum 15 23 0x90d0a1c1046287430a3a00740628dd00c0a210c3628a07010615245220ac502842c5426e0c881a8a202414)) (.step 25 (.sum 15 22 0xa1c2046e80090908227406287880c8a374030288430d8a1f145088a44158a05242010b1509b8324414) (.sum 19 25 0xa434228706c1181a1477400448498d0181c1901c2e228dd100c03a2103c362287c291401a1508452070ac450291210050587e84ddc1903a241f414))) (.step 35 (.step 48 (.step 52 (.sum 17 17 0x4434061471000485944062237400c088a00c2a220508161c84c4060e0321e1a088808422) (.step 52 (.sum 16 19 0xc4c1428f4000c24a406246e703024503404142a10561c0a145a14264060b064b06824402422) (.sum 17 24 0x221c1011888740c28b20019023880d041a2237400c08884243622280701018542056220508161c84c2060e032101a088808422))) (.step 48 (.sum 20 20 0x5c3403c4c05c2886c0036c080842c964065b41a1e46e710301e45005c2a070561ac0a0f0584d42628860bd0641e44031c22) (.step 48 (.sum 15 21 0x143428704118a1d0c28e801d018a374030288430d8a281c041854902842c342620c1c190a202422) (.sum 15 18 0xa1a1438208c50eaa002408e80c51ba0181442186c514042c542620c1c190a202422)))) (.sum 23 23 0xc10d02e21c0b804600489801b0a2602000b042476c80c0190680b2170be46e18c0602290f817228029c0400d85414c1581c2050b842002e0b10181900322f0a8422))) (.step 43 (.step 53 (.sum 18 24 0x190d04438070a22400090204044b1018443c111b90030311086436111404c04070a9c45228158440a09169a42670190806a11100c414) (.step 35 (.step 54 (.sum 18 25 0xa434110e04046110e82c2895000140c71018141c05060446e400c04442090d844500b0a820560d028245a39099c064201a8786c111002414) (.step 54 (.sum 17 21 0x6434121c0811848741c2812063901848dc80301221050d848a04c040e150916820b044267032101ab00d82440) (.step 54 (.sum 18 24 0x290d0443810118443a0b0a2640071018446e400c04442090d844501f0102c2a11148205611028245a39099c064201a8206c111004414) (.step 54 (.sum 18 25 0xa434110e04046110e82c2895000440c71018141c05060446e400c04442090d844501f0102c2a08158245a39099c064201a8306c111002414) (.step 54 (.sum 13 12 0x61a30a3800c08a0e506185545282b31690b186c) (.step 54 (.sum 18 25 0xa434110e04046110e82c2895000140c71018141c111b90030111082436111407c040b0a820560d028245a39099c064201a8106c111002414) (.step 54 (.sum 18 24 0x290d0443810118443a0b0a2640009031c406111b90030111082436111407c040b0a8445208158240a09168e42670190806a101b04440) (.sum 17 13 0x14342e141300918109c1c4e0c170a848a540560a2d04162484d506c)))))))) (.sum 15 22 0x121a1438208c30a3a00740648389060a374030288430d8a1f1c0418546158a052420a84dc1910351448))) (.step 35 (.step 52 (.step 53 (.sum 18 23 0x6434090e01c2891000240c081116406090f0441a091b88030191083436091401c2a111484416151684058381904868101a82440) (.sum 17 21 0x6434121c0811848741c28c20009031c80c246e401809108286c24500e150916820b044267032121a080d42440)) (.step 52 (.step 53 (.sum 16 21 0x1438b40024081044b406143c146e403034421c36145044161056140a1c5a105814267064a068206a1440) (.sum 16 22 0x243424382046243a244a0c28e400e406246e8030244214361c040c2a24161056240a6426e0648068406a2440)) (.step 54 (.step 48 (.sum 17 24 0xa1a090e0408c243a0a1461001c80ce41a1237200c0488414361228050a860ac240a162d0616060c0e06430340c1b048804422) (.step 48 (.sum 17 19 0x110d04851c4002212050b1480c641a1237200c048a0242a12290902878b4285838303819040d82440) (.step 48 (.sum 16 22 0x143414381046143a144a1428a400340c7406146e403014420c36142a0856140a306070641068306c14402422) (.sum 15 20 0x286850e0823143a2895d003a03146e8060510861b144e20ac2161a131060e0c881a0a202422)))) (.step 54 (.sum 17 23 0x90d048702046121d091281850240c7203091b9006024420a1b070101854244e102b04160884ce0642034401b048804422) (.step 54 (.sum 17 23 0x90d048702046121d09128185144007203091b9006024420a1b070101854644e202b0902860b0e0644034181b048804422) (.step 54 (.step 42 (.sum 12 3 0xc0c85486c) (.sum 16 21 0x243424382046243a244a0c28e400e406246e8030244214361c040c2a105620546426e064206824404422)) (.step 54 (.sum 17 24 0xa1a0d0e0608c343a1a25050a3a8015406820d0d1b9806034420e1b050a8489c58561a050916860b1506458340c1b068806422) (.step 54 (.step 51 (.step 48 (.sum 17 25 0x24381023090e85851f4000a063901b0834541c1237200c04884143612280b0a82814445a182c28181c0c878665034141b048804422) (.step 48 (.sum 19 21 0xd4340c8515100062120342c3c80c390680a0e0646e300601914032150640a158b41e160a0302a0640e0cc081a0083606440) (.step 48 (.sum 16 22 0x143414381046143a144a1428a400340c7406146e403014420c36142a0856140a306070643066106814402422) (.sum 15 20 0x286850e0823143a2895d003a03146e8060510861b144e20ac2161a131060e0c881a0a202422)))) (.step 51 (.sum 18 21 0x24380912a440011090804489018843c79068246e200c0c442190d8244e19148240a171686858381914066281a02440) (.sum 12 2 0x86686c))) (.step 54 (.sum 12 2 0x86886c) (.sum 19 24 0x14868210e040230843a0c894290a39200034247080cc906842372003010884110d812280a42a108143b1686c2c380643c0d0781b042200d422)))))))))) (.sum 21 24 0x3a1a0810e06408c01c28cca00025030aa849524061120d0050b87c8dc3e0300722101d0d86487c05c0400e1506c1581281440420a9032039120048bc1d422)))) (.step 53 (.sum 20 23 0x1e434144380244c07c281a408dc4062c41a1c46e6c03028442144361c45016c0407c2a0c4161a40a0e45a4e426b8462d60641406a1c4401e422) (.step 35 (.sum 16 21 0x243414381046143a0c287406146e403014420c3614501c040c2a140a0c5a342674629064106a14401422) (.sum 25 24 0x12421a03050e030408c02444c04921402d903017c848dca40608320e04190605848dc25903009e21f011914036c80809242a011a2d0609081afc8c51b306418ec3501c91700228bc075c22)))))))
  ⟨⟨⟨⟨⟨M,⟨U,d0⟩⟩,⟨⟨a4,a0⟩,⟨j,N⟩⟩⟩,⟨⟨d4,⟨a9,Q⟩⟩,⟨⟨w,e2⟩,⟨b9,b0⟩⟩⟩⟩,⟨⟨⟨b1,⟨a1,n⟩⟩,⟨⟨x,rowX63⟩,⟨p,L⟩⟩⟩,⟨⟨d6,⟨a3,b8⟩⟩,⟨⟨c,b4⟩,⟨A,c7⟩⟩⟩⟩⟩,⟨⟨⟨⟨B,⟨J,a8⟩⟩,⟨⟨c8,r⟩,⟨c4,a2⟩⟩⟩,⟨⟨C,⟨q,K⟩⟩,⟨⟨F,e0⟩,⟨c9,e1⟩⟩⟩⟩,⟨⟨⟨h5,⟨g5,n4⟩⟩,⟨⟨j6,score61⟩,⟨score62,plusadv12⟩⟩⟩,⟨⟨plusaug23,⟨plusaug24,plusaug40⟩⟩,⟨⟨plusaug42,pluscross67⟩,⟨pluslocal67,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70NrRoot_part4 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (c4:0≤ yr)
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ d)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB)
 (j6:0≤ k-2*a-4*g₁-2*rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(d+2*R+P)∨0≤ (d+2*R+P)-(2))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 20 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e))) (.branch 18 (.branch 17 (.leaf m) (.leaf π₀)) (.branch 19 (.leaf xr) (.leaf yr)))) (.branch 23 (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf y))) (.branch 25 (.branch 24 (.leaf g₁) (.leaf zd)) (.branch 26 (.leaf P) (.leaf rB))))))
  (.branch 29 (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.var 3)))) (.branch 6 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 6)))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.branch 9 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5))))) (.branch 13 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22)))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.var 23))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 3)) (.mulL 2 (.var 5))) (.var 7)) (.var 22)))) (.leaf (.le (.num 0) (.var 14))))) (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.var 24))) (.leaf (.le (.num 0) (.var 9)))) (.branch 20 (.leaf (.le (.num 0) (.add (.neg (.var 4)) (.var 25)))) (.leaf (.le (.num 0) (.add (.var 4) (.var 25))))))) (.branch 25 (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17))))) (.branch 24 (.leaf (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17)))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))))) (.branch 27 (.branch 26 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 10)) (.var 24))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 23))))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 14)) (.mulL 2 (.var 23)))) (.le (.num 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.var 16)) (.mulL 8 (.var 23)))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 3) (.mulL 2 (.var 4))) (.var 7)) (.var 15)) (.var 16)) (.mulL 4 (.var 23)))))))))) (.branch 43 (.branch 36 (.branch 32 (.branch 30 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.branch 31 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))))) (.branch 34 (.branch 33 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20))))) (.branch 35 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21))))))) (.branch 39 (.branch 37 (.leaf (.le (.num 0) (.var 19))) (.branch 38 (.leaf (.alt (.le (.num 0) (.sub (.var 20) (.var 21))) (.le (.num 0) (.add (.neg (.var 19)) (.var 20))))) (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21))))))) (.branch 41 (.branch 40 (.leaf (.le (.num 0) (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)) (.var 18)) (.var 19)) (.var 21))))) (.branch 42 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 6 (.var 0)) (.mulL 4 (.var 1))) (.mulL 2 (.var 2))) (.var 3)) (.mulL 11 (.var 4))) (.mulL 4 (.var 5))) (.var 6)) (.mulL 28 (.var 7))) (.mulL 6 (.var 8))) (.mulL 3 (.var 25))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.var 9) (.var 13)) (.var 14)) (.var 21)) (.var 26)))))))) (.branch 50 (.branch 46 (.branch 44 (.leaf (.le (.num 0) (.var 4))) (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 3)) (.var 6))) (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 3)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 5))) (.mulL 4 (.var 7))) (.mulL 2 (.var 12)))) (.le (.num 0) (.add (.add (.add (.var 0) (.mulL 2 (.var 5))) (.mulL 4 (.var 7))) (.mulL 2 (.var 12)))))))) (.branch 48 (.branch 47 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 26)))) (.le (.num 0) (.add (.sub (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 26)))))) (.leaf (.le (.num 0) (.sub (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 23))) (.mulL 2 (.var 26)))))) (.branch 49 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 4 (.var 0)) (.var 1)) (.mulL 5 (.var 2))) (.var 3)) (.var 4)) (.mulL 2 (.var 5))) (.var 6)) (.mulL 16 (.var 7))) (.mulL 4 (.var 8))) (.var 25)) (.var 10)) (.mulL 2 (.add (.var 13) (.mulL 2 (.var 9))))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 83 (.var 0)) (.mulL 15 (.var 1))) (.mulL 93 (.var 2))) (.mulL 22 (.var 3))) (.mulL 27 (.var 4))) (.mulL 13 (.var 5))) (.mulL 22 (.var 6))) (.mulL 299 (.var 7))) (.mulL 48 (.var 8))) (.mulL 48 (.var 9))) (.mulL 5 (.var 25))) (.mulL 8 (.var 10))) (.var 12)) (.mulL 24 (.var 13)))))))) (.branch 54 (.branch 52 (.branch 51 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)))))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8))))) (.branch 53 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.var 22) (.num 1)))))))) (.branch 56 (.branch 55 (.leaf (.alt (.le (.num 0) (.sub (.sub (.var 25) (.var 4)) (.mulL 2 (.var 14)))) (.le (.num 0) (.sub (.sub (.var 25) (.var 4)) (.mulL 2 (.var 23)))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.add (.var 4) (.mulL 2 (.var 10))) (.var 25)))) (.le (.num 0) (.sub (.add (.add (.var 4) (.mulL 2 (.var 10))) (.var 25)) (.num 2)))))) (.branch 57 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.sub (.var 7) (.num 1))) (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.alt (.le (.num 0) (.sub (.num 1) (.var 16))) (.alt (.le (.num 0) (.neg (.var 22))) (.alt (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1))) (.le (.num 0) (.sub (.var 5) (.var 16))))))))))) (.leaf (.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 3 (.var 0)) (.mulL 1 (.var 1))) (.mulL 4 (.var 2))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 1 (.var 6))) (.mulL 18 (.var 7))) (.mulL 7 (.var 8))) (.mulL 2 (.var 9))) (.mulL 2 (.var 25))) (.mulL 1 (.var 10))) (.mulL 5 (.var 11))) (.mulL 1 (.var 13))) (.num 0)))))))))
  (.step 26 (.step 52 (.sum 19 17 0x1c5284800110505e14044085c80c050e8523911034048a009120220804c0a5a0d009118223006416) (.sum 17 18 0x28700c52120a070a06810a40612391c0d048a814041a080702828bcb466983409118482c1426)) (.step 26 (.step 52 (.sum 18 18 0x514a14000f0506428350899406190703432151c8d0340d1500c100d0281c5e641a03446051804416) (.sum 18 14 0x5148340e0905094282908a8406070c88472280d00c108919ad068111804416)) (.step 44 (.step 52 (.step 45 (.step 37 (.step 27 (.sum 16 21 0xc52f4002c28584aa4065c421c1e58361c1a247270343c4424541c56085a1c0a145e5c242c2ab0685c16) (.step 54 (.sum 24 23 0x343800c45292840019041451804a03043078040651844220f41e001836104c3220f41a1804720180345184446f645628805a01440a51842473806828c06c0104621d5416) (.step 38 (.sum 22 25 0x79c381850f8c204c0a30b35740044412a7b40613d108cac1e0a20d8cac1a1fd1c94203444511028c2e52d1588805a14d0296042457d0ab190683d01b04f44e00918892416) (.sum 22 25 0x79c381850f8c204c0a30b35740013c12a7b40613d108cac1e0a20d8cac1a1fd1c94203444511028c2e52d1588805a14d0296042457d0ab190683d01b04f44e00918892416)))) (.step 55 (.step 46 (.step 27 (.step 54 (.sum 22 20 0x5d14aa2400019038a004a0270c29e4062811081cc120ad0f0500362191c8a00341291200245609d028024248601a08506c00913842460) (.sum 19 20 0x487c0f14b7a001804ac880c61109a01b144726a06871120622a1b4561981418170ea1567068330d831118223028416)) (.step 54 (.sum 21 21 0xc3804e294510001f8040dc08210250110c22680c4244201e090490f01006c374722101a07912025814014246e0340da1b00289c1b460) (.step 38 (.sum 18 23 0x94381d0f8704c1d100342cfd00324060c0d8a472640d0744811150342e25158740a08171442ae81a1186c021b844460d1806416) (.sum 19 24 0x26870410f900260642ce0801410181a0f06836038640d068823940034208884115032174e456200b44102902120805c90855c01a1003637416)))) (.step 54 (.step 27 (.sum 22 20 0x5d14aa2400019038a004a0270c29e4062811081cc120ad0f0500362191c8a00341291200245609d028024248601a08506c00913842460) (.sum 21 21 0xc3804e294510001f8040dc08210250110c22680c4244201e090490f01006c374722101a07912025814014246e0340da1b00289c1b460)) (.step 50 (.sum 14 8 0x30b241e9069c0430ba05a90aa064) (.step 50 (.sum 14 13 0xc3850b0c02b02341ed06942e515b05a317885c90ab864) (.step 50 (.step 56 (.sum 18 22 0x230e0143e0f0b36400410381c30790180c1e030686472380d024480f0b83456081602424281922068281b0f070091382460) (.step 56 (.sum 19 19 0x550e0122906c2c3281c050c322030441e08834511c8d01a16c040d85c241604032580683a0d8141bbd8380a460) (.step 56 (.sum 18 21 0x8c38050f83c2cdb0001c30790186472380d024483d0103c2e15158e40a09090a064881a0a06c421c0244e091801416) (.step 56 (.sum 12 3 0xc0e858870) (.step 56 (.sum 13 9 0xc2ca0f5069808c2e82d502a0c9070) (.step 56 (.step 53 (.sum 18 22 0x230e0143e0f0b36400410381c30790180c1e191c8e034091203c2e0d158205809090a064881a0f06a281b00870091382460) (.step 53 (.sum 15 9 0xc2c18003038e090c2e30b450a8432606a) (.sum 12 2 0x86a870))) (.step 56 (.step 27 (.sum 17 18 0x18a5740022071012a880c4442401b111c8a06844485a2b0a160285510682c36041b8c0e02460) (.sum 18 21 0x4c38110f814521f0b39c007703a84061e0d88472780d084481f0baf456121608424481932068601b0b06e5c1c0844e)) (.sum 16 14 0xc38542c2408741e741a542e1456e85a4c0a0c5e085c942a4864f070)))))))) (.sum 17 15 0x110e018a53400a203111c8a0683456142c150a880c910682c36041b848c02416)))))) (.step 54 (.step 27 (.sum 17 19 0x70fa580024080c2533018388428361639140d098900c560e05030907854d8680c360a1b8189c1460) (.sum 20 20 0x1043e01c2cdbc000dc021e4080a04aa04060a4420603620472300342a44801c2e0e4181040a2042aa00681a06c1606e10460)) (.step 38 (.sum 18 20 0x190e0443e081302440070b24400510184472400d06448130101c2e110284424310a9c068101b0406e111382416) (.sum 17 23 0x90e0487c804c061659000409464061221050e848e4803412281911038080c2e422b04168481484243215381a080dc6416))))) (.step 27 (.sum 18 16 0xd0f80c52e9000140ec901814201c0d8a472380d0644821060705a0f02af06815180dc26) (.step 37 (.step 38 (.sum 23 24 0x888702290f88a026007452033859fb70000ce011134282280957710181101b12c4723300683411102222a019c2e12c0b41d50281122f114424c740d00b1180032310e6426) (.sum 23 23 0x1110e04521f11404c00e8a40670b3f6e00019c022268517710181101b12c4723300683411102222a019c2e12c0b41d50281122f114424c740d00b1180032310e6426)) (.step 54 (.sum 21 21 0xc3804e294510001f8040dc08210250110c22680c4244201e090490f01006c374722101a07912025814014246e0340da1b00289c1b460) (.step 38 (.sum 24 23 0x13943812a43e0e604c0e6440061c2cebb40006540e17d428b1840604d03623847225603416e44803dc04061c2e0d205a04740a088424c2806827b06c08844e01246201e426) (.sum 23 23 0x1110e04521f11404c00e8a40670b3f6e00019c022268517710181101b12c4723300683411102222a019c2e12c0b41d50281122f114424c740d00b1180032310e6426)))))) (.step 54 (.step 27 (.sum 19 19 0x190f80a2903c2c0481c0f00b22030e4121c06c511c8e01a0c4480785c410603a050e42abc8cdde1a0d8360a460) (.sum 19 19 0x190f80a2903c2c158041502322030ac120706c511c8e01a0c4480785c410604a050e42abc8cdde1a0d8360a460)) (.sum 19 21 0xe4380487c071481e160a40e7880c311c8c81a04448158080f0b83a2b03858088482d0a9da334d0681f0d811138223008416))) (.step 46 (.step 45 (.step 37 (.step 54 (.sum 25 24 0x6fa1c01f514a04d800136c144fb02545890193ec88467dc1e10ae1919f70686f48e437c03447622204291501be808387c0c27a42d11221613ec84808505c1aaa1542211989f60d801a462) (.step 52 (.sum 19 23 0x490e01a2904c2c8c8001103828253c4060a884311c9501a074541b808130b8142d05058148480e170c215420681e0d815138122316416) (.sum 22 22 0x2d90e01443e0591482dc2c15903ae44062511c95c0340a11201c4542230102dc2e0a10900e05c2990aae8466e381a0be06c0a11381c4460a11806c416))) (.step 54 (.step 52 (.step 27 (.sum 19 19 0x190f80a2903c2cef800090381e01644061c824380d8a2391c034188900f0b8820c070581c855781a0d8360a460) (.sum 19 19 0x190f80a2903c2cef8002b00b22030ac120706c511c8e01a0c4480a8180f0b8820c0e0581c855781a0d8360a460)) (.step 27 (.sum 19 19 0x190f80a2903c2c0481c0f00b22030e4121c06c511c8e01a0c4480785c410603a050e42abc8cdde1a0d8360a460) (.sum 19 19 0x190f80a2903c2c158041502322030ac120706c511c8e01a0c4480785c410604a050e42abc8cdde1a0d8360a460))) (.step 52 (.step 27 (.sum 19 20 0x487c0f14b7a001804ac880c61109a01b144726a06871120622a1b4561981418170ea1567068330d831118223028416) (.step 38 (.sum 17 22 0x8870443e20261110038599c000e0151018406c4472801a1112088a8440c0e172016040b8e42ae034201b0888c4416) (.sum 19 24 0x26870410f900260642ce0801410181a0f06836038640d068823940034208884115032174e456200b44102902120805c90855c01a1003637416))) (.sum 22 22 0x2d90e01443e0591482dc2c15903ae44062511c95c0340a11201c4542230102dc2e0a10900e05c2990aae8466e381a0be06c0a11381c4460a11806c416)))) (.step 52 (.step 27 (.sum 18 16 0xd0f80c52e9000140ec901814201c0d8a472380d0644821060705a0f02af06815180dc26) (.sum 22 24 0xe10e03c43e04114815c2cc4700019c029b10181e0361f11c9d00341e11200445403103015c2e0410606405a1e016078424008170b242ac101a07844e011118c8426)) (.step 27 (.sum 27 22 0x1bc21f009545200238580459038008e013a2a406008c82420180d85d1239100c0340de089000470b84ab20c07e205a08260b00009091b582334385868000489c16e11800012310fc3426) (.sum 23 22 0x40a1c08243e04a8a40bb0b00fe0160440607206c4d11c9e601a1044480228180bb0b82920c0f805a1e80b04110909021572e466ef50d0411138012311ef426)))) (.step 52 (.step 45 (.step 54 (.step 27 (.sum 19 19 0x190f80a2903c2cef800090381e01644061c824380d8a2391c034188900f0b8820c070581c855781a0d8360a460) (.sum 19 19 0x190f80a2903c2cef8002b00b22030ac120706c511c8e01a0c4480a8180f0b8820c0e0581c855781a0d8360a460)) (.step 37 (.step 38 (.sum 17 24 0x421c110f900981c2cf20009039809544062221290784864a41a2239400d188886c040e171816840b104249215701a100d8444e) (.sum 17 24 0x421c110f900981c2cf20009038809544062221290784864a41a2239400d188886c040e171816840b104249215701a100d8444e)) (.step 27 (.sum 19 20 0xa87c0714bc2000240e22095a50188a210e41e5606c39068aa391f034368901e1600a120e42ac40d06e1b00a270a460) (.step 38 (.sum 19 23 0x2f0e0521f0604c0c880110b28e0001c027880c1b078241b06c1a188e4980d072240442e068ac2816042121c42a980d0581b0422702460) (.sum 17 24 0x221c110f980981c2cce000700880954406222131078406cc41a2239400d18888440c0e171816900b104249215701a100d8444e))))) (.step 27 (.sum 18 16 0xd0f80c52e9000140ec901814201c0d8a472380d0644821060705a0f02af06815180dc26) (.sum 22 24 0x1210e04c43e0511481bc2cf9f0001fc02c31018260362711ca48034261120044540310301bc2e0610608005a2501600245e261090da42af301a09844e011118fc426))) (.step 37 (.step 38 (.sum 18 25 0x3c38110f8804c030b03c0e1b0a0a04a7901824420d0781c320d0686472380d0a4440d0100c2e02160c424290aa2466a61a0244e091803c26) (.sum 18 25 0x3c38110f8804c030b03c0e1b0a0204a7901824420d0781c320d0686472380d0a4440d0100c2e02160c424290aa2466a61a0244e091803c26)) (.step 54 (.step 27 (.sum 19 19 0x190f80a2903c2c0481c0f00b22030e4121c06c511c8e01a0c4480785c410603a050e42abc8cdde1a0d8360a460) (.sum 19 19 0x190f80a2903c2c158041502322030ac120706c511c8e01a0c4480785c410604a050e42abc8cdde1a0d8360a460)) (.step 27 (.sum 18 19 0x243e03148140e1812a840619108541e400d8541a211c8b0342912014560a160542a9519ae0682a1b04460) (.step 38 (.sum 17 21 0x3c38121f081304880142c120751018183c0836060d111c8c06824480e02050b868ac442aa233681a0c0d82460) (.sum 18 22 0x210e0443e201302c2c51018441e080d8441a111c90034111104454070102c2e10160445e21090205c190a9c466b01a0806c))))))))))
  ⟨⟨⟨⟨⟨M,⟨U,d0⟩⟩,⟨⟨a4,a0⟩,⟨j,d1⟩⟩⟩,⟨⟨N,⟨d4,a9⟩⟩,⟨⟨Q,w⟩,⟨e2,b9⟩⟩⟩⟩,⟨⟨⟨b0,⟨b1,b3⟩⟩,⟨⟨a1,n⟩,⟨x,rowX63⟩⟩⟩,⟨⟨⟨p,L⟩,⟨d6,a3⟩⟩,⟨⟨b8,c⟩,⟨b4,A⟩⟩⟩⟩⟩,⟨⟨⟨⟨b7,⟨b2,B⟩⟩,⟨⟨J,a8⟩,⟨c8,r⟩⟩⟩,⟨⟨c4,⟨a2,C⟩⟩,⟨⟨q,c0⟩,⟨F,c9⟩⟩⟩⟩,⟨⟨⟨e1,⟨h5,g5⟩⟩,⟨⟨n4,j6⟩,⟨score61,score62⟩⟩⟩,⟨⟨⟨plusadv12,plusaug23⟩,⟨plusaug24,plusaug40⟩⟩,⟨⟨pluscross67,pluscut3⟩,⟨pluslocal67,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70NrRoot_part5 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (c4:0≤ -xr+yr∨0≤ yr)
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ d)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB)
 (j6:0≤ k-2*a-4*g₁-2*rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(d+2*R+P)∨0≤ (d+2*R+P)-(2))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 rcases c4 with c4|c4
 ·exact tree70NrRoot_part3 M U d0 a4 a0 j N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p L d6 a3 b8 c b4 A c7 B J a8 c8 r c4 a2 C q K F e0 c9 e1 h5 g5 n4 j6 score61 score62 plusadv12 plusaug23 plusaug24 plusaug40 plusaug42 pluscross67 pluslocal67 bad62
 ·exact tree70NrRoot_part4 M U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c b4 A b7 b2 B J a8 c8 r c4 a2 C q c0 F c9 e1 h5 g5 n4 j6 score61 score62 plusadv12 plusaug23 plusaug24 plusaug40 pluscross67 pluscut3 pluslocal67 bad62

set_option maxHeartbeats 14000000 in
private theorem tree70NrRoot_part6 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (c4:0≤ -xr+yr∨0≤ yr)
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ d)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB)
 (j6:0≤ -4-k+2*a+4*g₁+2*rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(d+2*R+P)∨0≤ (d+2*R+P)-(2))
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 20 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e))) (.branch 18 (.branch 17 (.leaf m) (.leaf π₀)) (.branch 19 (.leaf xr) (.leaf yr)))) (.branch 23 (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf y))) (.branch 25 (.branch 24 (.leaf g₁) (.leaf zd)) (.branch 26 (.leaf P) (.leaf rB))))))
  (.branch 30 (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.var 3)))) (.branch 6 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 6)))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 16)))) (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5))))) (.branch 14 (.leaf (.le (.num 0) (.sub (.num 1) (.var 22)))) (.leaf (.le (.num 0) (.var 23))))))) (.branch 22 (.branch 18 (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 3)) (.mulL 2 (.var 5))) (.var 7)) (.var 22)))) (.branch 17 (.leaf (.le (.num 0) (.var 14))) (.leaf (.le (.num 0) (.var 24))))) (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.neg (.var 4)) (.var 25))))) (.branch 21 (.leaf (.le (.num 0) (.add (.var 4) (.var 25)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))))) (.branch 26 (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17))))) (.branch 25 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))))) (.branch 28 (.branch 27 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 3))) (.le (.num 0) (.sub (.add (.add (.neg (.num 1)) (.var 0)) (.mulL 2 (.var 7))) (.var 16)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 10)) (.var 24))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 23))))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 14)) (.mulL 2 (.var 23)))) (.le (.num 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.var 16)) (.mulL 8 (.var 23)))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 3) (.mulL 2 (.var 4))) (.var 7)) (.var 15)) (.var 16)) (.mulL 4 (.var 23)))))))))) (.branch 45 (.branch 37 (.branch 33 (.branch 31 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.branch 32 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))))) (.branch 35 (.branch 34 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20))))) (.branch 36 (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21))))))) (.branch 41 (.branch 39 (.branch 38 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.var 19))) (.le (.num 0) (.var 19))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.sub (.var 20) (.var 21))) (.le (.num 0) (.add (.neg (.var 19)) (.var 20))))) (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21))))))) (.branch 43 (.branch 42 (.leaf (.le (.num 0) (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)) (.var 21))))) (.branch 44 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.num 1) (.var 9)) (.var 13)) (.var 14)) (.var 18)) (.var 19)) (.var 21)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 6 (.var 0)) (.mulL 4 (.var 1))) (.mulL 2 (.var 2))) (.var 3)) (.mulL 11 (.var 4))) (.mulL 4 (.var 5))) (.var 6)) (.mulL 28 (.var 7))) (.mulL 6 (.var 8))) (.mulL 3 (.var 25))))))))) (.branch 53 (.branch 49 (.branch 47 (.branch 46 (.leaf (.le (.num 0) (.sub (.num 1) (.var 26)))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.var 9) (.var 13)) (.var 14)) (.var 21)) (.var 26))))) (.branch 48 (.leaf (.le (.num 0) (.var 4))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 3)) (.var 6))) (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 3)) (.var 6))))))) (.branch 51 (.branch 50 (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 5))) (.mulL 4 (.var 7))) (.mulL 2 (.var 12)))) (.le (.num 0) (.add (.add (.add (.var 0) (.mulL 2 (.var 5))) (.mulL 4 (.var 7))) (.mulL 2 (.var 12)))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 26)))) (.le (.num 0) (.add (.sub (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 26))))))) (.branch 52 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 23))) (.mulL 2 (.var 26))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 4 (.var 0)) (.var 1)) (.mulL 5 (.var 2))) (.var 3)) (.var 4)) (.mulL 2 (.var 5))) (.var 6)) (.mulL 16 (.var 7))) (.mulL 4 (.var 8))) (.var 25)) (.var 10)) (.mulL 2 (.add (.var 13) (.mulL 2 (.var 9)))))))))) (.branch 57 (.branch 55 (.branch 54 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 83 (.var 0)) (.mulL 15 (.var 1))) (.mulL 93 (.var 2))) (.mulL 22 (.var 3))) (.mulL 27 (.var 4))) (.mulL 13 (.var 5))) (.mulL 22 (.var 6))) (.mulL 299 (.var 7))) (.mulL 48 (.var 8))) (.mulL 48 (.var 9))) (.mulL 5 (.var 25))) (.mulL 8 (.var 10))) (.var 12)) (.mulL 24 (.var 13))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7))))))))) (.branch 56 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))))) (.branch 59 (.branch 58 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.sub (.var 23) (.num 1))) (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4))))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.var 25) (.var 4)) (.mulL 2 (.var 14)))) (.le (.num 0) (.sub (.sub (.var 25) (.var 4)) (.mulL 2 (.var 23))))))) (.branch 60 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.add (.var 4) (.mulL 2 (.var 10))) (.var 25)))) (.le (.num 0) (.sub (.add (.add (.var 4) (.mulL 2 (.var 10))) (.var 25)) (.num 2))))) (.leaf (.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 3 (.var 0)) (.mulL 1 (.var 1))) (.mulL 4 (.var 2))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 1 (.var 6))) (.mulL 18 (.var 7))) (.mulL 7 (.var 8))) (.mulL 2 (.var 9))) (.mulL 2 (.var 25))) (.mulL 1 (.var 10))) (.mulL 5 (.var 11))) (.mulL 1 (.var 13))) (.num 0)))))))))
  (.step 27 (.step 56 (.step 50 (.step 26 (.sum 16 16 0xc58e40044140c284408a40624787036b034245c44101c0a1064244a24162426) (.step 26 (.sum 16 16 0xc58e40044140c28a406247870364034245c44101c0a1064b070244a24162426) (.sum 16 15 0x9400142824080c305406147840363834145c2410140a08647070144a1426))) (.sum 18 18 0x91632400190a00c30490181c120d100343e191e1403619158645a31178440a0c191e070191288416)) (.step 50 (.step 26 (.sum 16 16 0xc58e40044140c284408a40624787036b034245c44101c0a1064244a24162426) (.step 26 (.sum 16 16 0xc5844140c28a406247870364034245c44101c0a1064b46ee070244a24162426) (.sum 16 15 0x142824080c305406147840363834145c2410140a0864746e9070144a1426))) (.sum 21 20 0x722c0811504881c3a42800e18359018098241c41e04a200250f838834324785601b049158e48b47445e1c8324291bbb40e03244a))) (.step 27 (.step 56 (.sum 18 17 0x1458ad000140e0905054282908a8406090781c32090688478280d80c100902a2070111a04426) (.sum 18 14 0x5160340e0905094282908a8406070c88478280d80c10891bad070111a04416)) (.step 56 (.step 38 (.step 58 (.sum 18 18 0x13108145823151d4001f0389c28f30188c78800d8904c130f1045a030608466810ab5870121d08c4a) (.step 40 (.step 57 (.step 49 (.sum 17 25 0x643a222110140888844540e1661000881dc406120f0906888f100362026090f0385c445a222f0818848cd242ae038121c900e8444a) (.step 48 (.sum 16 16 0xc5824543400440ea40624787036645a145e106228603466542ab0702874244a) (.sum 15 20 0x28844140a221454a801d01920e1478806c413061e145a483041888300c666855c1c0a252426))) (.step 57 (.sum 15 21 0x144220a05110a2a2400281dd018a0f141a28f100d88260c3c68b49060e33542ae0e081c903a144a) (.sum 15 21 0x144220a05110a2a2400281dd018a0f141a28f100d88260c3c68b4719aa15707040e441d0a251426))) (.step 59 (.step 48 (.sum 17 17 0xc5852001d03a880c141e0a0d111e0a06c845a3a2f1618088cc542a8838161d020ec2468) (.step 49 (.sum 19 24 0x3487421108122c06c2c948003903b82031841e30834411e1e01b1004c108784f01036170c45a200c41919882124242ac80e0881d0403b10452) (.sum 17 19 0x910818b15400161471019e8384478781b101304878441820310e1808848742ac838081d888a46426))) (.sum 15 19 0x51090281454b8003038a145406183c3068a3c4036289091686051466484910ab8381076)))) (.step 58 (.sum 22 19 0x1044203116011c2c9570003440e04700a80406119048804782a00d82004c0470b85445a1b10602a4661890aa380702701d040468) (.step 59 (.step 48 (.sum 17 17 0xc5852001d03a880c141e0a0d111e0a06c845a3a2f1618088cc542a8838161d020ec2468) (.step 49 (.step 40 (.step 39 (.sum 17 24 0x421d1110900a01c2cf20009039809d44062223290784864a41a223c400d988906c040e171818840c104249215701c100e84452) (.step 28 (.sum 19 20 0xa88407163c2000240e2209da50188a230e41e5607039068aa3c1f036360981e1800a120e42ac40e06e1d00a290a468) (.sum 18 24 0x190e884421014044440b0b34c001300a8406190784038190688478800d8c04c0b0b8445a111788060091988424690ab8070401d08452))) (.step 39 (.sum 17 24 0x421d1110900a01c2cf20009038809d44062223290784864a41a223c400d988906c040e171818840c104249215701c100e84452) (.step 28 (.sum 19 20 0xa88407163c2000240e2209da50188a230e41e5607039068aa3c1f036360981e1800a120e42ac40e06e1d00a290a468) (.sum 17 25 0x44426028030b218004c02202751018888cc41e101c3106888f100366224030b908b4845e30311018088cd0424b215701c100e84452)))) (.sum 22 20 0x7310811458b4b0002a40ebcd01836c1c25d1e0fc8360e41306345a1f90607d06205018031c660e5092ff0700e51481146800b1a8ddc26))) (.sum 19 22 0x521d08442048b00b0b252000e40ea080c21078420d104787806c401303e0202c2e388b43919882123242ac80e0481d0403b10452)))) (.step 38 (.step 40 (.step 57 (.sum 12 3 0xc02870872) (.step 50 (.step 26 (.sum 16 21 0x244230503444145434003408c406242024788036e034104c0c3c145c240a24662864b42a244a14164426) (.step 26 (.sum 15 19 0x51088281444e80c9070a3c40364068413061e145c28143198832542ae8dcc1c0a252426) (.sum 17 22 0x4884205012221115098584c022204050c3080c4478801b540d04098143c26171102888cc4064e237321c088948426))) (.step 48 (.step 54 (.sum 18 23 0x243a0910820500911024540b0b1640e110a0e406091e0803608130143c1f0102c2e39169845e501807064201b0e46e901c0244a) (.step 54 (.sum 16 19 0x1454142c540e140224280c305406441c14784036142e645ac45e40603064586c746ed070144a) (.step 58 (.step 39 (.sum 22 23 0x30c4200b1606240e2190a05304edd10185344615b0708a47815a0d86104c0c30f0534481891691745e10a180534240c4192a346ee9e1c05a07406d1a003c6a) (.sum 17 24 0x121d0910848a80c2c52070813ac80c2446123c200d8c098343c0e02030b948b5045e220c20180a0c8442a7237601c080e8244a)) (.step 54 (.sum 17 22 0x6874244210280911048a82c2c4207050a1c80c2478401b0813028787c04161705028e0d8e46eb038081d048941426) (.sum 15 20 0x48745108828144428a9d018a3c4036209830f0a2d245e20c02192a15206ce8ddc1c103a144a))))) (.step 58 (.sum 15 17 0xc4218a830a2603241c18f080d88260c3c18183060830242a78dcc1c043a0c4a) (.step 49 (.sum 15 23 0x90e8a211050288851506160c0ee80c307860d1478806c413061e1c04185c2188430442ae8dde1c103a144a) (.step 57 (.sum 15 20 0x28844140a221454e80c51e201b104c1878516920c106220c03199a15746ea0e181c903a144a) (.sum 16 21 0x243a24422050244424540c2ce40624788036204c143c1c040c2e10622060642ae46ee0702072244a4426))))))) (.step 48 (.sum 19 24 0xe87421108602801c2c1281c510a2220301432188f0700d820260243c18890170100e170245e020c041090b2154446eaa0e011148223408416) (.step 58 (.sum 15 17 0xc4218a830a2603241c18f080d88260c3c18183060830242a78dcc1c043a0c4a) (.sum 25 25 0x1ba43a0a2221089014000e8b006ec2c03820709750a1fb880c14a41e0a520d0c111e03ac06c06404c01921e089112029780806ec2e0128300a21091f648dd38607014483a01911480388d4081426)))) (.step 58 (.sum 22 19 0x1044203116011c2c0d103811c02a01018464122011e0a803608013011c2e1511686c4180a91986242a8e11ba558702701d040468) (.step 28 (.sum 17 20 0xe1d091081858240ea20303048383c60380e0d111e0c06c404c0a02030b868bc442aa237681c0c0e82468) (.step 40 (.sum 17 21 0x3c3a1221081404888142c120751018183c0838060d111e0c06c204c0e02050b868bc442aa237681c0c0e82468) (.step 48 (.sum 19 21 0xe43a04884071601e160a40e7880c311e0c81b0404c158080f0b83a2f03860088482d0a9da374d0701f0e811148223408416) (.sum 17 22 0x387424422028030b0281c3c28a2030707810701c1a223c180d888900c2e0830110908855446ec838081d048d00c26)))))))))
  ⟨⟨⟨⟨⟨M,⟨U,d0⟩⟩,⟨⟨a4,a0⟩,⟨j,d1⟩⟩⟩,⟨⟨⟨N,d4⟩,⟨a9,Q⟩⟩,⟨⟨w,e2⟩,⟨b9,b0⟩⟩⟩⟩,⟨⟨⟨b1,⟨b3,a1⟩⟩,⟨⟨n,x⟩,⟨rowX63,p⟩⟩⟩,⟨⟨⟨L,d6⟩,⟨a3,b8⟩⟩,⟨⟨c1,c⟩,⟨b4,A⟩⟩⟩⟩⟩,⟨⟨⟨⟨c7,⟨b7,b2⟩⟩,⟨⟨B,J⟩,⟨a8,c8⟩⟩⟩,⟨⟨⟨r,c4⟩,⟨a2,C⟩⟩,⟨⟨q,K⟩,⟨c0,F⟩⟩⟩⟩,⟨⟨⟨⟨e0,c9⟩,⟨e1,h5⟩⟩,⟨⟨g5,n4⟩,⟨j6,score61⟩⟩⟩,⟨⟨⟨score62,plusadv12⟩,⟨plusaug23,plusaug24⟩⟩,⟨⟨plusaug42,pluscross67⟩,⟨pluscut3,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70NrRoot_part7 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (c4:0≤ -xr+yr∨0≤ yr)
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ d)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB)
 (j6:0≤ k-2*a-4*g₁-2*rB∨0≤ -4-k+2*a+4*g₁+2*rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(d+2*R+P)∨0≤ (d+2*R+P)-(2))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 rcases j6 with j6|j6
 ·exact tree70NrRoot_part5 M U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c b4 A c7 b7 b2 B J a8 c8 r c4 a2 C q K c0 F e0 c9 e1 h5 g5 n4 j6 score61 score62 plusadv12 plusaug23 plusaug24 plusaug40 plusaug42 pluscross67 pluscut3 pluslocal67 bad62
 ·exact tree70NrRoot_part6 M U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c1 c b4 A c7 b7 b2 B J a8 c8 r c4 a2 C q K c0 F e0 c9 e1 h5 g5 n4 j6 score61 score62 plusadv12 plusaug23 plusaug24 plusaug42 pluscross67 pluscut3 bad62

set_option maxHeartbeats 14000000 in
private theorem tree70NrRoot_part8 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (c4:0≤ -xr+yr∨0≤ yr)
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB)
 (j6:0≤ k-2*a-4*g₁-2*rB∨0≤ -4-k+2*a+4*g₁+2*rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(d+2*R+P)∨0≤ (d+2*R+P)-(2))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 rcases e1 with e1|e1
 ·exact tree70NrRoot_part2 U d0 a4 a0 j d4 a9 Q e2 b9 b1 a1 n rowX63 p L d6 b8 c1 c A c7 b7 b2 B J c8 r c4 C q K c0 F e1 score61 plusaug20 plusaug23 plusaug42 plusaug8 pluscross67 bad62
 ·exact tree70NrRoot_part7 M U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c1 c b4 A c7 b7 b2 B J a8 c8 r c4 a2 C q K c0 F e0 c9 e1 h5 g5 n4 j6 score61 score62 plusadv12 plusaug23 plusaug24 plusaug40 plusaug42 pluscross67 pluscut3 pluslocal67 bad62

set_option maxHeartbeats 14000000 in
private theorem tree70NrRoot_part9 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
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
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB)
 (j6:0≤ k-2*a-4*g₁-2*rB∨0≤ -4-k+2*a+4*g₁+2*rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(d+2*R+P)∨0≤ (d+2*R+P)-(2))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 rcases A with A|A
 ·exact tree70NrRoot_part1 M U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c1 c b4 A c7 b7 b2 B J a8 c8 r c4 a2 C q K c0 F e0 c9 e1 n4 j6 score61 score62 plusaug23 plusaug24 bad62
 ·exact tree70NrRoot_part8 M U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c1 c b4 A c7 b7 b2 B J a8 c8 r c4 a2 C q K c0 F e0 c9 e1 h5 g5 n4 j6 score61 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug40 plusaug42 plusaug8 pluscross67 pluscut3 pluslocal67 bad62

set_option maxHeartbeats 140000000 in
private theorem tree70NrRoot {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC Pay rem67:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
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
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB)
 (j6:0≤ k-2*a-4*g₁-2*rB∨0≤ -4-k+2*a+4*g₁+2*rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(d+2*R+P)∨0≤ (d+2*R+P)-(2))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m):
 0≤3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v:=by
 by_contra! bad62
 rcases d6 with d6|d6
 ·exact tree70NrRoot_part0 M U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c1 c A c7 b7 b2 B J a8 c8 r c4 a2 C K c0 F e0 c9 e1 h5 g5 n4 j6 score61 score62 plusaug23 plusaug24 plusaug42 bad62
 ·exact tree70NrRoot_part9 M U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c1 c b4 A c7 b7 b2 B J a8 c8 r c4 a2 C q K c0 F e0 c9 e1 h5 g5 n4 j6 score61 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug40 plusaug42 plusaug8 pluscross67 pluscut3 pluslocal67 bad62

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r70NrRoot (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (Pay:ℤ) (rootLoc:R-T-(R-T)%4≤Pay)
 (common67:d+2*min g g₁≤P)
 (strong67:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1):
 0≤3*k-1*l-4*s+1*a+2*d+1*o-1*(a%2)+18*i-7*b+2*yy+2*P-1*R+5*H+1*v:=by
 have score61:=row_r61 r pr
 have score62:=row62r r pr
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
 refine tree70NrRoot (Pay:=Pay) (rem67:=((R-T)%4)) (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33 r5;omega
 ·clear * - r18 r25;omega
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
 ·clear * - tu;omega
 ·clear * - tw;omega
 ·clear * - ext₀;omega
 ·clear * - nc;omega
 ·clear * - nd;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - nc;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex nb;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·simp only[grade61] at score61;linarith only[score61]
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - common67;omega
 ·clear * - rootLoc r32 r30 r18 r45 na nb;omega
 ·clear * - strong67 r7 r18 r15 r13 r0;by_contra! bad;have b67:=strong67 (by omega) (by omega) (by omega) d (by omega) (by omega);omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
