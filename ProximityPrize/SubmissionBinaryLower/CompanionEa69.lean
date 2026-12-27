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
set_option maxHeartbeats 14000000 in
private theorem tree69ea_part0 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rD rE rF rG:ℤ}
 (e5:0≤ i)
 (M:0≤ -i+e)
 (n:0≤ H)
 (P:0≤ a)
 (h:0≤ a-z)
 (g0:0≤ z)
 (k2:0≤ 1-z)
 (e8:0≤ m)
 (a3:0≤ 2*o+4*g-m)
 (E:0≤ k+2*i-m)
 (a6:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (b6:0≤ g)
 (e0:0≤ s)
 (y:0≤ yy)
 (f:0≤ -l+2*s-o)
 (D:0≤ k+3*i+T)
 (G:0≤ -2*l+4*i+3*m)
 (e6:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (a8:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (a7:0≤ l+2*a-o+4*R-2*g+2*yr)
 (p:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (L:0≤ a-o+2*R-T-2*g+uu)
 (B:0≤ a-o-yy+R-g+zz)
 (c0:0≤ -a+o+yy-R+g-zz)
 (e4:0≤ xr-yr∨0≤ xr)
 (h5:0≤ -xr+yr∨0≤ yr)
 (C:0≤ -xr∨0≤ -yr)
 (b0:0≤ yr-uu∨0≤ yr-zz)
 (S:0≤ 2-R-T+2*v)
 (c8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (p6:0≤ 9*k-l-2*s+3*a+3*d-2*o-z+33*i-5*b+yy+8*v)
 (W:0≤ 3*k-4*s+2*a+2*d-4*z+12*i)
 (j:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (U:0≤ 2-rD)
 (x:0≤ 2-rE)
 (u:0≤ 2*w+yr+rD)
 (c7:0≤ 2-rF)
 (a5:0≤ 2*w+xr+rF∨0≤ 2*w+yr-zz+rE)
 (w2:0≤ rG)
 (d3:0≤ 2-rG)
 (c5:0≤ -1-d∨0≤ d)
 (j6:0≤ -2-yy+g∨0≤ yy-g)
 (e3:0≤ -yr+zz∨0≤ -2+yr-zz)
 (f8:0≤ -4-xr+rD∨0≤ xr-rD)
 (c2:0≤ -a+z∨0≤ -2+a-z)
 (b8:0≤ -k-2*z∨0≤ -4+k+2*z)
 (s1:0≤ -yy+g+xr-yr-rG∨0≤ -4+yy-g-xr+yr+rG)
 (h4:0≤ -4-k+2*z+2*zz∨0≤ k-2*z-2*zz)
 (v5:0≤ -4-4*R-xr+rD∨0≤ 4*R+xr-rD)
 (old62:0≤ 2*k-l+a-z+6*i-R+2*H+v+2*w)
 (plusaug30:0≤ -b)
 (plusaug49:0≤ rD)
 (plusred:0≤ -g∨0≤ -yy)
 (bad62:2*k-1*l+1*a+2*d-1*o-1*z+8*i-2*b-1*R+3*H+1*v+2*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g))) (.branch 17 (.leaf e) (.branch 18 (.leaf m) (.leaf xr)))) (.branch 22 (.branch 20 (.leaf yr) (.branch 21 (.leaf uu) (.leaf zz))) (.branch 24 (.branch 23 (.leaf rD) (.leaf rE)) (.branch 25 (.leaf rF) (.leaf rG))))))
  (.branch 28 (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 16)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))) (.branch 6 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6))))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.var 17))) (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 17)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7))))) (.branch 13 (.leaf (.le (.num 0) (.var 15))) (.leaf (.le (.num 0) (.var 2))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.var 9))) (.branch 16 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))))) (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 17))))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 15))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 15))) (.mulL 2 (.var 16))) (.var 17)))))) (.branch 20 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))))) (.branch 24 (.branch 22 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19))))) (.branch 23 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 15))) (.var 20)))))) (.branch 26 (.branch 25 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 21)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 21))))) (.branch 27 (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.var 18)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.var 19))) (.le (.num 0) (.var 19))))))))) (.branch 42 (.branch 35 (.branch 31 (.branch 29 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 10)) (.var 12)) (.mulL 2 (.var 13))))))) (.branch 33 (.branch 32 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 9 (.var 0)) (.var 1)) (.mulL 2 (.var 2))) (.mulL 3 (.var 3))) (.mulL 3 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 33 (.var 7))) (.mulL 5 (.var 8))) (.var 9)) (.mulL 8 (.var 13)))))) (.branch 34 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.mulL 3 (.var 0)) (.mulL 4 (.var 2))) (.mulL 2 (.var 3))) (.mulL 2 (.var 4))) (.mulL 4 (.var 6))) (.mulL 12 (.var 7))))) (.leaf (.le (.num 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 27 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 9 (.var 3))) (.mulL 6 (.var 4))) (.mulL 3 (.var 5))) (.mulL 5 (.var 6))) (.mulL 86 (.var 7))) (.mulL 28 (.var 13)))))))) (.branch 38 (.branch 36 (.leaf (.le (.num 0) (.sub (.num 2) (.var 22)))) (.branch 37 (.leaf (.le (.num 0) (.sub (.num 2) (.var 23)))) (.leaf (.le (.num 0) (.add (.add (.mulL 2 (.var 14)) (.var 19)) (.var 22)))))) (.branch 40 (.branch 39 (.leaf (.le (.num 0) (.sub (.num 2) (.var 24)))) (.leaf (.alt (.le (.num 0) (.add (.add (.mulL 2 (.var 14)) (.var 18)) (.var 24))) (.le (.num 0) (.add (.sub (.add (.mulL 2 (.var 14)) (.var 19)) (.var 21)) (.var 23)))))) (.branch 41 (.leaf (.le (.num 0) (.var 25))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 25)))))))) (.branch 49 (.branch 45 (.branch 43 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4)))) (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 2)) (.var 9)) (.var 15))) (.le (.num 0) (.sub (.var 9) (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.var 21))) (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 19)) (.var 21))))))) (.branch 47 (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 4)) (.var 18)) (.var 22))) (.le (.num 0) (.sub (.var 18) (.var 22))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 3)) (.var 6))) (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 3)) (.var 6)))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6)))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.add (.neg (.var 9)) (.var 15)) (.var 18)) (.var 19)) (.var 25))) (.le (.num 0) (.add (.add (.sub (.sub (.add (.neg (.num 4)) (.var 9)) (.var 15)) (.var 18)) (.var 19)) (.var 25)))))))) (.branch 52 (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 21)))) (.le (.num 0) (.sub (.sub (.var 0) (.mulL 2 (.var 6))) (.mulL 2 (.var 21)))))) (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.neg (.num 4)) (.mulL 4 (.var 10))) (.var 18)) (.var 22))) (.le (.num 0) (.sub (.add (.mulL 4 (.var 10)) (.var 18)) (.var 22))))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.add (.sub (.mulL 2 (.var 0)) (.var 1)) (.var 3)) (.var 6)) (.mulL 6 (.var 7))) (.var 10)) (.mulL 2 (.var 11))) (.var 13)) (.mulL 2 (.var 14))))))) (.branch 54 (.branch 53 (.leaf (.le (.num 0) (.neg (.var 8)))) (.leaf (.le (.num 0) (.var 22)))) (.branch 55 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.neg (.var 9))))) (.leaf (.lt (.add (.add (.add (.sub (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 1 (.var 6))) (.mulL 8 (.var 7))) (.mulL 2 (.var 8))) (.mulL 1 (.var 10))) (.mulL 3 (.var 11))) (.mulL 1 (.var 13))) (.mulL 2 (.var 14))) (.num 0)))))))))
  (.step 42 (.sum 15 8 0x280cf050637405418083198a341416) (.step 47 (.step 26 (.sum 16 14 0x1c120c2214283414142a2418285e446e205420343400540a44668468) (.step 45 (.sum 12 3 0xc4683485a) (.step 48 (.sum 16 15 0x1c120c2214283414142a285e446e20543400540a4466846820602450241c) (.step 28 (.step 39 (.step 29 (.sum 19 21 0x290383684023048da170a4060209c6505036131b03a388dc05130320d284001181c6c168ba0401444dc8086d0b1c2341b44a) (.sum 21 20 0x1b2180dc0e0b08243804e1920a06b0986c0740385e1c2370e11306c8a40c41a322001610384e81002444892020d90b0e08d036060)) (.step 44 (.sum 21 20 0x1b2181610487009c324140d61300e178708dc364520620d00816002068644002c20709d02004889124041b2161c11a06c0c038448) (.sum 19 20 0x6c860340e10209034423809c1b0982c2f1e46e600a849068d02c2a4004081c0511382020246636858f11a0e2243641c))) (.step 29 (.step 54 (.step 18 (.sum 23 19 0x5180e026e110184460bc8843a30407821422a46e8f4800cb00907920f1e005a0248880990312d2020324660b28591511a3c00361f844a) (.sum 21 20 0x1501c02b0887e804324060662108d0a0b28dc0c0545fa0007e0904183c4605a03e0400b110b280813466072162c91a2300d84644a)) (.sum 12 6 0x838c18c5283486c860)) (.sum 21 21 0x984309781c02f1082f8509803a7ba0c0e11b91e0a89845203a0d23c0d0d280019c1e1c02d009110948081cc2c38234085059300c03844a)))))) (.step 39 (.step 45 (.step 29 (.sum 16 21 0x4420242e243c54461442204e24140c26203a185e446e2054244c8400241e305a3408e404242c8468244a) (.sum 21 20 0x512181ed118a809c13c265101d1aa178a88dc9a0542a22604906b388007b05a0a20400d1120c8194a40428a162a11a00482ca241c)) (.step 28 (.step 29 (.sum 18 21 0x1303831080c42e08138b4140b098c03a14178e46e0c150244c850001c1e301690c0803110540cd1010c42c711a0c44a) (.sum 19 19 0x610c0981c0e04e0584c600e8882f0f46e360a8391323a0001c1e09810031114a0635404028cc310b0f2341841c)) (.step 29 (.step 27 (.sum 20 20 0x3f0381f4201f42e02c421c414054261f03a0a05e2a46e0e0545440009c1e2a05a2cc083403601c44924041f42c544682a44a) (.step 54 (.step 18 (.sum 23 19 0x5180e026e110184460bc8843a30407821422a46e8f4800cb00907920f1e005a0248880990312d2020324660b28591511a3c00361f844a) (.sum 22 20 0x1380e019c222650083e4060571084d428048178bf46e7650004c8240ef0789a05a13302005c442fd010254660990b17e468ac01b09a44a)) (.step 46 (.step 50 (.sum 17 17 0x603806111911828841c102a0a0d0a8684c746e702e08150483ca40c9a021d199c8d06064) (.step 43 (.step 49 (.sum 16 21 0x50387420542e1406243c444614423c14503a4c6e4432241e440820622056cc040c66242c9468206c444a) (.sum 16 20 0x543014202406143c14460c28346e6054f400340a28622036105654041466242c6468244a1064641c)) (.step 18 (.sum 20 20 0x4c2203c420dc10204280d85e4046e05054bc4005c0240f41e2705a45408d2056404042042c0844058468da06c4044a19064) (.sum 21 21 0x2a03807a111690081080c06c4216214036178e28dcfd40016812061078b00b44e408cb02b1c5010328cc1742c05a202ad1a3420d85844a)))) (.sum 18 18 0x1c0e074201d0b8e4461d050703a391b8f05c201500c3e5d0006c1e110280c44a9010742c6d1a0e44a)))) (.step 50 (.step 46 (.sum 17 17 0x603806111911828841c102a0a0d0a8684c746e702e08150483ca40c9a021d199c8d06064) (.sum 21 20 0x262182600e0e488c05c4209a141300e9308dc6885c6482a01b0f9888005f41e1302d5f10104c8581344062234009059308943941c)) (.sum 20 20 0x444302a03801442154284403a1385e2a46e4b054c240006c1e0e85a45c0801c442a4042242c54468014162a44a1b8644441c))))) (.sum 18 17 0xe4300b108e04e1c178f46e5815294001b0784c0803110b40cad01014661d0b1e46839120e41c))))
  ⟨⟨⟨⟨⟨e5,⟨M,n⟩⟩,⟨⟨P,h⟩,⟨g0,k2⟩⟩⟩,⟨⟨e8,⟨a3,E⟩⟩,⟨⟨a6,q⟩,⟨b6,e0⟩⟩⟩⟩,⟨⟨⟨y,⟨f,D⟩⟩,⟨⟨G,e6⟩,⟨a8,a4⟩⟩⟩,⟨⟨a7,⟨p,L⟩⟩,⟨⟨B,c0⟩,⟨e4,h5⟩⟩⟩⟩⟩,⟨⟨⟨⟨C,⟨b0,S⟩⟩,⟨⟨c8,p6⟩,⟨W,j⟩⟩⟩,⟨⟨U,⟨x,u⟩⟩,⟨⟨c7,a5⟩,⟨w2,d3⟩⟩⟩⟩,⟨⟨⟨c5,⟨j6,e3⟩⟩,⟨⟨f8,c2⟩,⟨b8,s1⟩⟩⟩,⟨⟨h4,⟨v5,old62⟩⟩,⟨⟨plusaug30,plusaug49⟩,⟨plusred,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree69ea_part1 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rD rE rF rG:ℤ}
 (M:0≤ -i+e)
 (b1:0≤ 1-e)
 (n:0≤ H)
 (P:0≤ a)
 (h:0≤ a-z)
 (g0:0≤ z)
 (k2:0≤ 1-z)
 (e8:0≤ m)
 (a3:0≤ 2*o+4*g-m)
 (E:0≤ k+2*i-m)
 (a6:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (b6:0≤ g)
 (e0:0≤ s)
 (y:0≤ yy)
 (f:0≤ -l+2*s-o)
 (D:0≤ k+3*i+T)
 (G:0≤ -2*l+4*i+3*m)
 (d0:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (e6:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (a8:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (a7:0≤ l+2*a-o+4*R-2*g+2*yr)
 (p:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (L:0≤ a-o+2*R-T-2*g+uu)
 (B:0≤ a-o-yy+R-g+zz)
 (c0:0≤ -a+o+yy-R+g-zz)
 (e4:0≤ xr-yr∨0≤ xr)
 (h5:0≤ -xr+yr∨0≤ yr)
 (C:0≤ -xr∨0≤ -yr)
 (b0:0≤ yr-uu∨0≤ yr-zz)
 (S:0≤ 2-R-T+2*v)
 (c8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (p6:0≤ 9*k-l-2*s+3*a+3*d-2*o-z+33*i-5*b+yy+8*v)
 (W:0≤ 3*k-4*s+2*a+2*d-4*z+12*i)
 (j:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (U:0≤ 2-rD)
 (x:0≤ 2-rE)
 (u:0≤ 2*w+yr+rD)
 (c7:0≤ 2-rF)
 (a5:0≤ 2*w+xr+rF∨0≤ 2*w+yr-zz+rE)
 (w2:0≤ rG)
 (d3:0≤ 2-rG)
 (c5:0≤ -1-d∨0≤ d)
 (j6:0≤ -2-yy+g∨0≤ yy-g)
 (e3:0≤ -yr+zz∨0≤ -2+yr-zz)
 (f8:0≤ -4-xr+rD∨0≤ xr-rD)
 (c2:0≤ -a+z∨0≤ -2+a-z)
 (b8:0≤ -k-2*z∨0≤ -4+k+2*z)
 (s1:0≤ -yy+g+xr-yr-rG∨0≤ -4+yy-g-xr+yr+rG)
 (h4:0≤ -4-k+2*z+2*zz∨0≤ k-2*z-2*zz)
 (v5:0≤ -4-4*R-xr+rD∨0≤ 4*R+xr-rD)
 (old62:0≤ 2*k-l+a-z+6*i-R+2*H+v+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug49:0≤ rD)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plusred:0≤ -g∨0≤ -yy)
 (bad62:2*k-1*l+1*a+2*d-1*o-1*z+8*i-2*b-1*R+3*H+1*v+2*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g))) (.branch 17 (.leaf e) (.branch 18 (.leaf m) (.leaf xr)))) (.branch 22 (.branch 20 (.leaf yr) (.branch 21 (.leaf uu) (.leaf zz))) (.branch 24 (.branch 23 (.leaf rD) (.leaf rE)) (.branch 25 (.leaf rF) (.leaf rG))))))
  (.branch 31 (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 16)))) (.branch 2 (.leaf (.le (.num 0) (.sub (.num 1) (.var 16)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))) (.branch 6 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.var 17))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 17))))) (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 15)))) (.branch 14 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.var 9))))))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 17))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.mulL 3 (.var 17)))) (.both (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 3) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 15))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.sub (.add (.neg (.var 3)) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 15))) (.var 17)))))))) (.branch 21 (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 15))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 15))) (.mulL 2 (.var 16))) (.var 17))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))) (.branch 22 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19)))))))) (.branch 27 (.branch 25 (.branch 24 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 15))) (.var 20))))) (.branch 26 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 21)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 21)))))) (.branch 29 (.branch 28 (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.var 18)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.var 19))) (.le (.num 0) (.var 19))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21)))))))))) (.branch 46 (.branch 38 (.branch 34 (.branch 32 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 10)) (.var 12)) (.mulL 2 (.var 13))))) (.branch 33 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 9 (.var 0)) (.var 1)) (.mulL 2 (.var 2))) (.mulL 3 (.var 3))) (.mulL 3 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 33 (.var 7))) (.mulL 5 (.var 8))) (.var 9)) (.mulL 8 (.var 13))))))) (.branch 36 (.branch 35 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.mulL 3 (.var 0)) (.mulL 4 (.var 2))) (.mulL 2 (.var 3))) (.mulL 2 (.var 4))) (.mulL 4 (.var 6))) (.mulL 12 (.var 7))))) (.leaf (.le (.num 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 27 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 9 (.var 3))) (.mulL 6 (.var 4))) (.mulL 3 (.var 5))) (.mulL 5 (.var 6))) (.mulL 86 (.var 7))) (.mulL 28 (.var 13)))))) (.branch 37 (.leaf (.le (.num 0) (.sub (.num 2) (.var 22)))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 23))))))) (.branch 42 (.branch 40 (.branch 39 (.leaf (.le (.num 0) (.add (.add (.mulL 2 (.var 14)) (.var 19)) (.var 22)))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 24))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.add (.add (.mulL 2 (.var 14)) (.var 18)) (.var 24))) (.le (.num 0) (.add (.sub (.add (.mulL 2 (.var 14)) (.var 19)) (.var 21)) (.var 23))))) (.leaf (.le (.num 0) (.var 25))))) (.branch 44 (.branch 43 (.leaf (.le (.num 0) (.sub (.num 2) (.var 25)))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 2)) (.var 9)) (.var 15))) (.le (.num 0) (.sub (.var 9) (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.var 21))) (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 19)) (.var 21))))))))) (.branch 54 (.branch 50 (.branch 48 (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 4)) (.var 18)) (.var 22))) (.le (.num 0) (.sub (.var 18) (.var 22))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 3)) (.var 6))) (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 3)) (.var 6)))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6)))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.add (.neg (.var 9)) (.var 15)) (.var 18)) (.var 19)) (.var 25))) (.le (.num 0) (.add (.add (.sub (.sub (.add (.neg (.num 4)) (.var 9)) (.var 15)) (.var 18)) (.var 19)) (.var 25))))))) (.branch 52 (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 21)))) (.le (.num 0) (.sub (.sub (.var 0) (.mulL 2 (.var 6))) (.mulL 2 (.var 21)))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.neg (.num 4)) (.mulL 4 (.var 10))) (.var 18)) (.var 22))) (.le (.num 0) (.sub (.add (.mulL 4 (.var 10)) (.var 18)) (.var 22)))))) (.branch 53 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.add (.sub (.mulL 2 (.var 0)) (.var 1)) (.var 3)) (.var 6)) (.mulL 6 (.var 7))) (.var 10)) (.mulL 2 (.var 11))) (.var 13)) (.mulL 2 (.var 14))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 16)) (.var 7)) (.var 17))) (.alt (.le (.num 0) (.neg (.var 17))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.var 6)) (.var 16)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.var 6)) (.var 16)) (.var 7))))))))))) (.branch 58 (.branch 56 (.branch 55 (.leaf (.le (.num 0) (.add (.num 1) (.var 5)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7))))) (.branch 57 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.le (.num 0) (.sub (.var 7) (.num 1)))))) (.branch 60 (.branch 59 (.leaf (.le (.num 0) (.var 22))) (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.num 1)))))))) (.branch 61 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.neg (.var 9))))) (.leaf (.lt (.add (.add (.add (.sub (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 1 (.var 6))) (.mulL 8 (.var 7))) (.mulL 2 (.var 8))) (.mulL 1 (.var 10))) (.mulL 3 (.var 11))) (.mulL 1 (.var 13))) (.mulL 2 (.var 14))) (.num 0)))))))))
  (.step 51 (.step 46 (.step 27 (.step 47 (.sum 16 18 0xa44814441410242c34280c7ab85e4036140e241e505c7c0ccc040c68bc6e14700c165066) (.sum 16 15 0x242064122422243e84484414447a405e4036385cc40484706472444c0866)) (.sum 12 3 0xc4883685c)) (.step 40 (.step 45 (.step 49 (.step 47 (.step 29 (.sum 16 19 0x803a1444242c34280c7a2434985e205a241e485c5c0ccc040c68bc6e14700c16206248662452) (.step 59 (.sum 12 2 0xc70876) (.step 59 (.sum 13 6 0x1828c7a60231a28e5076) (.step 59 (.sum 19 19 0x1080e886110544413820390a8c20a1342c388f435079402e034080288c71011c23808472500ec11058e2260c066) (.step 48 (.sum 15 10 0x101d0c22182050b0830205e20b911b883b1066) (.step 43 (.sum 17 13 0x203a0611091201820c4140a16050a200ac44044237041d8882c2066) (.step 19 (.step 60 (.sum 21 17 0xf44418a151bd1e8018812602616e0f1881700788c1440c37a020351a06285cdd47078a396201e07e82c6244c) (.step 44 (.step 18 (.sum 16 18 0x603a1c226448342c3428247ac05e405608244058c40ce4042468846e447030766066441c) (.step 28 (.sum 14 9 0x103a30a0860417885c40e240c9010866) (.sum 14 17 0xc2030f944851e985660908265021038216340450ba47091c98765130c1c))) (.sum 20 20 0x5422014480f4100dc2a0f8602c47a0805e520260341e1b05c01446aa0583e40c2e404104680e42e5847096472aa0781c44c))) (.step 60 (.sum 21 20 0xb01d02b0887e8000e42a078301091e8140bc1f82601a0f0c61700288c3f40c212020991a00685c84470562394081e03889815866) (.step 44 (.step 18 (.sum 16 18 0x603a1c226448342c3428247ac05e405608244058c40ce4042468846e447030766066441c) (.step 28 (.sum 14 9 0x103a30a0860417885c40e240c9010866) (.sum 19 21 0xc4200a800310f8da240341403850611e9002b280240504c61020c01c0c0589c808610b98238294724b0ec6113018330c41c))) (.sum 21 21 0x2a03a09e111d50003c8541b0603f23d0ea0980e83c5e85c00a23798160d28187e404212340250b808884e84709e2397a81e07889822866)))))))))) (.step 43 (.sum 14 6 0x705085e8158c0a31b8c16) (.step 59 (.sum 12 2 0xc70876) (.step 59 (.sum 13 6 0x1828c7a60231a28e5076) (.step 59 (.sum 21 21 0x5cc2232a15190141668286542c6623d1910d14e0bc1a056322271901681683c5440a01a231a11a0048858e4709d2394561d8cc0c466452) (.step 29 (.sum 16 15 0x403a24202422243e40504414447a405e444e085cc4048470647260760866) (.sum 16 15 0x403a24202422243e44484414447a405e085cc404847064726076444c0866))))))) (.step 60 (.step 19 (.sum 21 17 0xf44418a151bd1e8018812602616e0f1881700788c1440c37a020351a06285cdd47078a396201e07e82c6244c) (.sum 20 21 0x1c221e4000742a060502147a0644e00c400f0260ac0e06c1e0f85c00c460b40c21404134680442e414704c472800780844c07866)) (.step 29 (.step 30 (.sum 19 24 0x2a074250805609094300e0a0350502e140903c208f41d138322a0ac0e0483c2c1707204464041885c09108b2380e472100f0181884a2602066) (.sum 20 21 0x124321903a27c12200501a4140bc281203c2047a2044e1e45427c0e0441e1b4080140c8e4041842e044422c4702d472100781e062)) (.sum 12 7 0x83ac18c5485cc74878862)))) (.step 29 (.sum 19 20 0x6c864a40e91e091c0504d8281b0a0e23d1c44e0c834d81691e0713c080288c0f03372021b42e708e0d71c86e0b3641c) (.sum 22 21 0x2e4432a880e80bc1220b0407242a50b0509847a003102e405a2390381841e39017084c0c1b50b8134423411c154c721311d0c8c16261132d141c))) (.step 29 (.step 49 (.step 43 (.sum 15 11 0x40e8609341418510158607085c480891b8a0b0866) (.step 59 (.sum 12 2 0xc70876) (.step 59 (.sum 13 6 0x1828c7a60231a28e5076) (.step 59 (.sum 20 22 0x384322603a30c223a42a38050034143142c7847ade0560641e1305c024462e40c40468f0470d2472918769a062130669a4523844ad241c) (.sum 19 22 0xe2191303a12844701400e141c47a640ac0f0381a0f0985c0288c5d032d2020642e708e0a51c8f43b10062130cc41148e2252c41c))))) (.step 43 (.sum 15 11 0x40e8609341418510158607085c480891b8a0b0866) (.step 60 (.sum 20 23 0x1e4321503a3cc121e0502641411c282c47a1c4543cc0e0541e0e05c24408014460140cca4042442e024424e4704f4720e0781c0620e44c1e44a) (.step 45 (.sum 20 22 0x1243227c12200501a4140bc282047a1e4540e05a27c0e0441e0705c1b4080140c8e4041842e044422c4702d47207474100781e0622044a) (.sum 19 20 0x6c864340e91e091c0500d850791e9b02b0641a340b48f03832040144622819c101012341b42e788e11d1c8e2253641c))))) (.step 50 (.step 48 (.step 59 (.sum 12 2 0xc70876) (.step 59 (.sum 13 6 0x1828c7a60231a28e5076) (.step 59 (.sum 19 19 0x1080e886110544413820390a8c20a1342c388f435079402e034080288c71011c23808472500ec11058e2260c066) (.sum 22 21 0x3ba03a4fb0887ec101650a90e0506a1050fd42c4fc181c047a0c1079c605c21c19010446f71012ec46ee011c33d076061058b244c4501990e44a)))) (.step 53 (.sum 17 20 0x1219080e848401c22121f1014098284c023830111e820c9440c6202050b890d48470c239030588894241c) (.step 53 (.sum 17 18 0x807424201211090f880a044144030111e810b844081032510318808606a4238491c810cc444a) (.step 53 (.sum 16 21 0x2432203a24201c22243e40504c144c022860447a4c081064b40cc404142e486a8470f4720c16444a241c) (.sum 22 23 0x144322300e980c126030004644828014090c1408d0a0500602811e80b4402090782cc081181926c4040290b8144426021a8c647005b1c82fc16118198a044a))))) (.sum 21 22 0x27886401412082110bd040118546f05061a0a2011e82083c3785c2ea0519a192bc8084042e082212c11c2a68e45b41608a2609a198de8952c41c))))) (.step 27 (.step 43 (.step 44 (.step 53 (.sum 19 21 0x44200d844110f812240c42a57828150b09e012047a180ac480d842040a058308d04e1aa0238584720b82c2113030330a41c) (.step 53 (.sum 19 20 0x88401b08872030443e04890310a9020a0542c408f4480d842040a058308d04e1a82a3640470948e42113030330a41c) (.step 53 (.step 30 (.sum 17 20 0x5a1003088e860cc06221f0912078548414381e0700908f410364e0429010e85c186a82386f1c908986066) (.sum 21 21 0x384320421012d0181087c26c2a2e60a0e00f0bc8f41e03600e0f06f0200188c404680e2170771b1788e12d47208a3a0791305e0cc3841c)) (.step 59 (.sum 12 2 0xc70876) (.step 59 (.sum 13 6 0x1828c7a60231a28e5076) (.step 59 (.sum 16 16 0xc221400142a4414142c447a2036140a20584468106a146c847084722876241c) (.sum 12 4 0xc00c0a86a876))))))) (.step 60 (.sum 14 5 0xc105052056303a078) (.sum 14 6 0x30414148158c0e8162078))) (.step 53 (.sum 24 21 0x8e4200a242208e43e047448157c2a29b41405f42c1e64020be41832647a0f5056005c401da03603741e116c0820a4681e606a64147099547211c44c0d5066) (.step 53 (.sum 19 19 0x1108036110e4060887c0912062151b4140a85829061023d0a0562406c21020c2341386a808e1291c8422606066) (.step 53 (.step 30 (.sum 17 20 0x5a1003088e860cc06221f0912078548414381e0700908f410364e0429010e85c186a82386f1c908986066) (.sum 21 21 0x384320421012d0181087c26c2a2e60a0e00f0bc8f41e03600e0f06f0200188c404680e2170771b1788e12d47208a3a0791305e0cc3841c)) (.step 59 (.sum 12 2 0xc70876) (.step 59 (.sum 13 6 0x1828c7a60231a28e5076) (.step 59 (.sum 24 20 0x2cac0001544812cc2a25441410d42c21a41845e47a35405601ec40244036135c1e2c6c0a001c464344682ca86a87f4708d74722ca87602a44c015066) (.sum 12 4 0xc00c0a86a876)))))))) (.step 40 (.step 30 (.sum 16 17 0x642044308406243e0c48242a4414403c447a083644084404442e8470e472444c3866) (.sum 18 20 0x210c8242039018243e190a8405049050803c411e8444e020d84408311a0442e811c304721f1d024161e198841c)) (.step 30 (.sum 16 17 0x642044308406243e0c48242a4414403c447a083644084404442e8470e472444c3866) (.sum 18 20 0x210c8242031018243e190a8405041050403c411e8483611020c468110b8446c811c324721f1d0786611128841c)))))
  ⟨⟨⟨⟨⟨M,⟨b1,n⟩⟩,⟨⟨P,h⟩,⟨g0,k2⟩⟩⟩,⟨⟨⟨e8,a3⟩,⟨E,a6⟩⟩,⟨⟨q,b6⟩,⟨e0,y⟩⟩⟩⟩,⟨⟨⟨⟨f,D⟩,⟨G,d0⟩⟩,⟨⟨e6,a8⟩,⟨a4,a7⟩⟩⟩,⟨⟨⟨p,L⟩,⟨B,c0⟩⟩,⟨⟨e4,h5⟩,⟨C,b0⟩⟩⟩⟩⟩,⟨⟨⟨⟨S,⟨c8,p6⟩⟩,⟨⟨W,j⟩,⟨U,x⟩⟩⟩,⟨⟨⟨u,c7⟩,⟨a5,w2⟩⟩,⟨⟨d3,c5⟩,⟨j6,e3⟩⟩⟩⟩,⟨⟨⟨⟨f8,c2⟩,⟨b8,s1⟩⟩,⟨⟨h4,v5⟩,⟨old62,plusadv12⟩⟩⟩,⟨⟨⟨plusaug14,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩,⟨⟨plusaug49,plusboost63⟩,⟨plusred,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree69ea_part2 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rD rE rF rG:ℤ}
 (e5:0≤ i)
 (M:0≤ -i+e)
 (b1:0≤ 1-e)
 (n:0≤ H)
 (P:0≤ a)
 (h:0≤ a-z)
 (g0:0≤ z)
 (k2:0≤ 1-z)
 (e8:0≤ m)
 (a3:0≤ 2*o+4*g-m)
 (E:0≤ k+2*i-m)
 (a6:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (b6:0≤ g)
 (e0:0≤ s)
 (y:0≤ yy)
 (f:0≤ -l+2*s-o)
 (D:0≤ k+3*i+T)
 (G:0≤ -2*l+4*i+3*m)
 (d0:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (e6:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (a8:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (a7:0≤ l+2*a-o+4*R-2*g+2*yr)
 (p:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (L:0≤ a-o+2*R-T-2*g+uu)
 (B:0≤ a-o-yy+R-g+zz)
 (c0:0≤ -a+o+yy-R+g-zz)
 (e4:0≤ xr-yr∨0≤ xr)
 (h5:0≤ -xr+yr∨0≤ yr)
 (C:0≤ -xr∨0≤ -yr)
 (b0:0≤ yr-uu∨0≤ yr-zz)
 (S:0≤ 2-R-T+2*v)
 (c8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (p6:0≤ 9*k-l-2*s+3*a+3*d-2*o-z+33*i-5*b+yy+8*v)
 (W:0≤ 3*k-4*s+2*a+2*d-4*z+12*i)
 (j:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (U:0≤ 2-rD)
 (x:0≤ 2-rE)
 (u:0≤ 2*w+yr+rD)
 (c7:0≤ 2-rF)
 (a5:0≤ 2*w+xr+rF∨0≤ 2*w+yr-zz+rE)
 (w2:0≤ rG)
 (d3:0≤ 2-rG)
 (c5:0≤ -1-d∨0≤ d)
 (j6:0≤ -2-yy+g∨0≤ yy-g)
 (e3:0≤ -yr+zz∨0≤ -2+yr-zz)
 (f8:0≤ -4-xr+rD∨0≤ xr-rD)
 (c2:0≤ -a+z∨0≤ -2+a-z)
 (b8:0≤ -k-2*z∨0≤ -4+k+2*z)
 (s1:0≤ -yy+g+xr-yr-rG∨0≤ -4+yy-g-xr+yr+rG)
 (h4:0≤ -4-k+2*z+2*zz∨0≤ k-2*z-2*zz)
 (v5:0≤ -4-4*R-xr+rD∨0≤ 4*R+xr-rD)
 (old62:0≤ 2*k-l+a-z+6*i-R+2*H+v+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug49:0≤ rD)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plusred:0≤ -g∨0≤ -yy)
 (bad62:2*k-1*l+1*a+2*d-1*o-1*z+8*i-2*b-1*R+3*H+1*v+2*w<0) : False:=by
 rcases plusaug30 with plusaug30|plusaug30
 ·exact tree69ea_part0 e5 M n P h g0 k2 e8 a3 E a6 q b6 e0 y f D G e6 a8 a4 a7 p L B c0 e4 h5 C b0 S c8 p6 W j U x u c7 a5 w2 d3 c5 j6 e3 f8 c2 b8 s1 h4 v5 old62 plusaug30 plusaug49 plusred bad62
 ·exact tree69ea_part1 M b1 n P h g0 k2 e8 a3 E a6 q b6 e0 y f D G d0 e6 a8 a4 a7 p L B c0 e4 h5 C b0 S c8 p6 W j U x u c7 a5 w2 d3 c5 j6 e3 f8 c2 b8 s1 h4 v5 old62 plusadv12 plusaug14 plusaug26 plusaug29 plusaug30 plusaug49 plusboost63 plusred bad62

set_option maxHeartbeats 14000000 in
private theorem tree69ea_part3 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rD rE rG:ℤ}
 (e5:0≤ i)
 (M:0≤ -i+e)
 (b1:0≤ 1-e)
 (n:0≤ H)
 (P:0≤ a)
 (h:0≤ a-z)
 (g0:0≤ z)
 (k2:0≤ 1-z)
 (e8:0≤ m)
 (a3:0≤ 2*o+4*g-m)
 (E:0≤ k+2*i-m)
 (a6:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (b6:0≤ g)
 (e0:0≤ s)
 (y:0≤ yy)
 (f:0≤ -l+2*s-o)
 (D:0≤ k+3*i+T)
 (G:0≤ -2*l+4*i+3*m)
 (d0:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (e6:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (a8:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (a7:0≤ l+2*a-o+4*R-2*g+2*yr)
 (p:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (L:0≤ a-o+2*R-T-2*g+uu)
 (B:0≤ a-o-yy+R-g+zz)
 (c0:0≤ -a+o+yy-R+g-zz)
 (e4:0≤ xr-yr∨0≤ xr)
 (h5:0≤ -xr+yr∨0≤ yr)
 (C:0≤ -xr∨0≤ -yr)
 (b0:0≤ yr-uu∨0≤ yr-zz)
 (S:0≤ 2-R-T+2*v)
 (c8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (p6:0≤ 9*k-l-2*s+3*a+3*d-2*o-z+33*i-5*b+yy+8*v)
 (W:0≤ 3*k-4*s+2*a+2*d-4*z+12*i)
 (j:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (U:0≤ 2-rD)
 (x:0≤ 2-rE)
 (u:0≤ 2*w+yr-zz+rE)
 (w2:0≤ rG)
 (d3:0≤ 2-rG)
 (c5:0≤ -1-d∨0≤ d)
 (j6:0≤ -2-yy+g∨0≤ yy-g)
 (e3:0≤ -yr+zz∨0≤ -2+yr-zz)
 (f8:0≤ -4-xr+rD∨0≤ xr-rD)
 (c2:0≤ -a+z∨0≤ -2+a-z)
 (b8:0≤ -k-2*z∨0≤ -4+k+2*z)
 (s1:0≤ -yy+g+xr-yr-rG∨0≤ -4+yy-g-xr+yr+rG)
 (h4:0≤ -4-k+2*z+2*zz∨0≤ k-2*z-2*zz)
 (v5:0≤ -4-4*R-xr+rD∨0≤ 4*R+xr-rD)
 (old62:0≤ 2*k-l+a-z+6*i-R+2*H+v+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug49:0≤ rD)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plusred:0≤ -g∨0≤ -yy)
 (bad62:2*k-1*l+1*a+2*d-1*o-1*z+8*i-2*b-1*R+3*H+1*v+2*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf w))) (.branch 16 (.leaf g) (.branch 17 (.leaf e) (.leaf m)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 23 (.branch 22 (.leaf zz) (.leaf rD)) (.branch 24 (.leaf rE) (.leaf rG))))))
  (.branch 30 (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 16)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 16)))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.var 3)))) (.branch 6 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 6)))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 17)))) (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 17)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7))))) (.branch 14 (.leaf (.le (.num 0) (.var 15))) (.leaf (.le (.num 0) (.var 2))))))) (.branch 22 (.branch 18 (.branch 16 (.leaf (.le (.num 0) (.var 9))) (.branch 17 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))))) (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 17))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.mulL 3 (.var 17)))) (.both (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 3) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 15))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.sub (.add (.neg (.var 3)) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 15))) (.var 17))))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 15))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 15))) (.mulL 2 (.var 16))) (.var 17))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))))) (.branch 26 (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19)))))) (.branch 25 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 15))) (.var 20)))))) (.branch 28 (.branch 27 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 21)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 21))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.var 18)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.var 19))) (.le (.num 0) (.var 19))))))))) (.branch 45 (.branch 37 (.branch 33 (.branch 31 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.branch 32 (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 10)) (.var 12)) (.mulL 2 (.var 13))))))) (.branch 35 (.branch 34 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 9 (.var 0)) (.var 1)) (.mulL 2 (.var 2))) (.mulL 3 (.var 3))) (.mulL 3 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 33 (.var 7))) (.mulL 5 (.var 8))) (.var 9)) (.mulL 8 (.var 13)))))) (.branch 36 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.mulL 3 (.var 0)) (.mulL 4 (.var 2))) (.mulL 2 (.var 3))) (.mulL 2 (.var 4))) (.mulL 4 (.var 6))) (.mulL 12 (.var 7))))) (.leaf (.le (.num 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 27 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 9 (.var 3))) (.mulL 6 (.var 4))) (.mulL 3 (.var 5))) (.mulL 5 (.var 6))) (.mulL 86 (.var 7))) (.mulL 28 (.var 13)))))))) (.branch 41 (.branch 39 (.branch 38 (.leaf (.le (.num 0) (.sub (.num 2) (.var 22)))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 23))))) (.branch 40 (.leaf (.le (.num 0) (.add (.sub (.add (.mulL 2 (.var 14)) (.var 19)) (.var 21)) (.var 23)))) (.leaf (.le (.num 0) (.var 24))))) (.branch 43 (.branch 42 (.leaf (.le (.num 0) (.sub (.num 2) (.var 24)))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 2)) (.var 9)) (.var 15))) (.le (.num 0) (.sub (.var 9) (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.var 21))) (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 19)) (.var 21))))))))) (.branch 53 (.branch 49 (.branch 47 (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 4)) (.var 18)) (.var 22))) (.le (.num 0) (.sub (.var 18) (.var 22))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 3)) (.var 6))) (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 3)) (.var 6)))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6)))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.add (.neg (.var 9)) (.var 15)) (.var 18)) (.var 19)) (.var 24))) (.le (.num 0) (.add (.add (.sub (.sub (.add (.neg (.num 4)) (.var 9)) (.var 15)) (.var 18)) (.var 19)) (.var 24))))))) (.branch 51 (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 21)))) (.le (.num 0) (.sub (.sub (.var 0) (.mulL 2 (.var 6))) (.mulL 2 (.var 21)))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.neg (.num 4)) (.mulL 4 (.var 10))) (.var 18)) (.var 22))) (.le (.num 0) (.sub (.add (.mulL 4 (.var 10)) (.var 18)) (.var 22)))))) (.branch 52 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.add (.sub (.mulL 2 (.var 0)) (.var 1)) (.var 3)) (.var 6)) (.mulL 6 (.var 7))) (.var 10)) (.mulL 2 (.var 11))) (.var 13)) (.mulL 2 (.var 14))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 16)) (.var 7)) (.var 17))) (.alt (.le (.num 0) (.neg (.var 17))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.var 6)) (.var 16)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.var 6)) (.var 16)) (.var 7))))))))))) (.branch 57 (.branch 55 (.branch 54 (.leaf (.le (.num 0) (.add (.num 1) (.var 5)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7))))) (.branch 56 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))))) (.branch 59 (.branch 58 (.leaf (.le (.num 0) (.var 22))) (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.num 1)))))))) (.branch 60 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.neg (.var 9))))) (.leaf (.lt (.add (.add (.add (.sub (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 1 (.var 6))) (.mulL 8 (.var 7))) (.mulL 2 (.var 8))) (.mulL 1 (.var 10))) (.mulL 3 (.var 11))) (.mulL 1 (.var 13))) (.mulL 2 (.var 14))) (.num 0)))))))))
  (.step 56 (.step 42 (.sum 15 8 0x2810f05863c4054180c31988381418) (.step 47 (.step 28 (.sum 19 19 0x310d0b2160bc162085cb1069882f40478ab0a80b109601c19c003584169031a23301c44e70e03113862260ac1e) (.step 48 (.sum 19 19 0x310d0b2160bc162085cc417a023c558540588467000d6105a40c688cc071139c382c0601889cb1140622636c1e) (.step 44 (.sum 21 20 0x1b21a1610506482c1ac2a01c2f0e11e06c8a40c41c0102c0040e0c88005841013a050091222480c36430380380d81807089c3844c) (.step 30 (.sum 19 20 0x6c868340f1020a034460d85416178f23c30054248386816152002041002891c101812331b430780e071138e2263641e) (.sum 23 21 0x2aa4348d70781750b056e0b46bc1a0680bc1f11e080c2a004c425358a41e50711702c3548380518001b30c007e220a18701ae830a6a1803e22707c44c))))) (.sum 18 17 0xe4340b118705e3d1e16054a50006c20130280c482d03ab406051987430781c0e44e39130e41e))) (.step 28 (.step 50 (.step 30 (.step 47 (.step 44 (.step 45 (.step 42 (.sum 17 14 0x28280c24222503049882c142e0a15401504070205a2203211b088302064) (.step 49 (.sum 22 20 0x50512859c2c1f10b8f841a352179c2478a08150224427d00e16f42037e1687e062025122544063191983e46cd011b8fc44e186190fc44c) (.sum 21 21 0x7e43407a2504b0b0a48341885e5a23c4981500a884340381f21003c18a5480c544660b218031112448dd220703022703c190c08987241e))) (.step 42 (.sum 15 11 0x40f060a341618550150608085a480c91b0a0c0864) (.step 46 (.sum 17 17 0xc03c2a17050a94834685e4a3c36171e0a80c42501c15080c0b4d4064a331d1b228dc6064) (.sum 19 20 0x2c8681b0b0102f31478470b90415016211a0583e8403416bba03014661686019111fa373f0701a8e4c113982261041e)))) (.sum 20 21 0xa44344403c13c1413c121542c4a4162041a0b85e1c4780641c880586e03827410014481b4303846e32070314181c44e1c44ca441e)) (.sum 20 21 0x284341d83c144221444013c4a3141618c2a3685e2847802442144209340eda406144304c46e910700f4182844e138642844c2841e)) (.step 44 (.step 48 (.step 45 (.step 42 (.sum 17 14 0x28280c24222503049882c142e0a15401504070205a2203211b088302064) (.step 49 (.sum 24 22 0x63244a0f842e01142a50e4780b64366200540684424d603849442044e85a26b06280a40ed924060ee46608444427846c6b846e13a06042044e1e386413a45042044c) (.sum 23 22 0xf9a1a0934221268800751281361613741a46a8f0fc81500a22106a03819084019a18822a073e740621e8cc1790c2212375ad07024c89c074190932261f341e))) (.step 47 (.step 43 (.sum 20 21 0x304343e03c40c1415c24474160742e1685e30478064201f05a0340c3e05690406064443d46c4246e204183044e1f0643044c6841e) (.step 49 (.step 58 (.sum 12 2 0xc6e874) (.step 58 (.sum 13 6 0x182cc78603319a0e1074) (.step 58 (.sum 20 21 0x2803c13424044461a42c664162e42e0f05e684782e43606038084200885a1706268466d046e5207039074024182e060088642e450) (.sum 23 23 0x8d80f0712120294120b28583510588221712505e1c08f02c90d80c2100b685a1920c40211209e20343e46c3808dc9f41d00620c0b20601c089c2da190592280e044c)))) (.sum 23 22 0x1bd21a07ec242f78242590b0d420b1c04781740b00c1080b0c2d10440c2740c4041121bd02b2e8406106860e011bb4703812c4720308307011381ac321c044c))) (.step 52 (.sum 18 21 0x8434080f044220b090444003048a4161d010c05e211e0140a7d03984060d0c07068411baf07009060844e21130841e) (.step 52 (.sum 17 17 0x2422121209100882c605e223c1016010b4440a620731018c0d0846e90381113810c8444c) (.step 52 (.sum 19 19 0x710d02a1221c161e80838178e23c0342037814051213607544061c8603c1a1c2375e8701183071138e2261c41e) (.sum 20 19 0x5043447c1447c025bc162805e50478024421e4204cc0af0406284300a444478686a46eb187020c185044e5044c4641e)))))) (.sum 23 21 0x34843402b88c499048542162fb4166908f00ab109a422949803824c8208b908118e0501e448e7080c3f10c31da3763b070144830d20181a422734844c)) (.sum 20 21 0xa44344403c0841413c121542c4a4162041a1c4780641c880582a0381bc10014481740e1b4303846e49070314181c44e1c44ca441e))) (.step 44 (.step 45 (.step 42 (.step 43 (.step 52 (.sum 19 23 0x210d0221108c240888009128621661c161285c67011023c4c054340700816842051a056308cc661a2023740070378302113842262241e) (.step 52 (.sum 19 22 0x421a04422118481110012250c42c4482c250b9023c1a038040b421028d02b18466330d0351aa023740070048302113842262241e) (.step 52 (.sum 19 23 0x510d052110842414880190b2620b18404288f100150601c0285a5881430159220304430300d0a11b99038184182889c0a190a2262041e) (.step 58 (.sum 12 2 0xc6e874) (.step 58 (.sum 13 6 0x182cc78603319a0e1074) (.step 58 (.sum 16 17 0xc2414020c08142c4c16142e44782038140c205644661068846e787028740c18241e) (.sum 12 4 0xc02c0c868874))))))) (.step 59 (.sum 14 5 0xc12505a0543042076) (.sum 14 6 0x30494168150c10815a076))) (.step 49 (.sum 17 19 0x19088c880144632160905988f0c0540a21300e18840485a9a0518189880d646e80383113890c8c44c) (.step 58 (.sum 12 2 0xc6e874) (.step 58 (.sum 13 6 0x182cc78603319a0e1074) (.step 58 (.sum 17 20 0x321a09088784824402a160d058685cc41a623c481514070240a08312119b08ddc070543a111388898641e) (.sum 15 18 0x1a1a142218485100a0d247880a85040a050862c80c50c2237607050e89139226341e)))))) (.step 29 (.step 49 (.step 31 (.sum 18 22 0x4908904325d0202440370b10c16400f92478080e01c201e16a1c0a241880c48410c01c6a911baf070651c9244e46191244c) (.sum 20 21 0x184341b4081ac2c4cc162203e4e4781803801c2023c0a0c06200c48404660c4300dc6a9c46ec50701d4720e44e1d0640e44c1841e)) (.sum 17 21 0x84341211290204880342c220b111e040b0785a12060c188c07444302235211bb40e0c4722227121908898841e)) (.step 49 (.step 31 (.sum 18 22 0x4908904325d0202440370b10c16400f92478080e01c201e16a1c0a241880c48410c01c6a911baf070651c9244e46191244c) (.sum 20 21 0x184341b4081ac2c4cc162203e4e4781803801c2023c0a0c06200c48404660c4300dc6a9c46ec50701d4720e44e1d0640e44c1841e)) (.sum 17 21 0x84341211310204880342c320b111e040b0185a12060c188c07444304237601c0c8e424182227121908898841e)))) (.sum 20 22 0x544341840807c121d42c394163c4780641c380581e03807c101740a01448204661b4302a46a7846eca0701c4721c44e1c0641c44c5441e))) (.step 50 (.step 45 (.sum 12 3 0xc4a83885a) (.step 30 (.step 48 (.step 42 (.sum 15 11 0x40f060a341618550150608085a480c91b0a0c0864) (.step 58 (.sum 12 2 0xc6e874) (.step 58 (.sum 13 6 0x182cc78603319a0e1074) (.step 58 (.sum 20 22 0x384342603c30c243a42c034163142e78478de054064201305a024482e40e40466f046ed2070918749a0603844e130649a4503844cd241e) (.sum 19 22 0xe21a1303c12848070a8e23c32054078200d0804c2d014482e81d6901832183846e520e07a1d080301c44e130c841140e2262c41e))))) (.step 46 (.step 42 (.sum 15 11 0x40f060a341618550150608085a480c91b0a0c0864) (.step 20 (.step 59 (.sum 15 12 0x48f0817102a202810b49039203246688dd01c103b0864) (.step 44 (.sum 20 21 0x1243427c141a4160bc2a204781e4520e0580703827c10044201b40a0140e8e40618430044442c46e2d070100761e0602044e2044c) (.sum 19 20 0x6c868340f11e0a06c2a3c8f0d8150320e1a05847820190280a241140ee080c09198da183c46e8e0e071138e2263641e))) (.step 59 (.sum 15 13 0x140228f041704140c1010b45038a03146648dc81c203b0864) (.step 44 (.sum 20 21 0x1243427c141a4160bc2a204781e4520e0580703827c10044201b40a0140e8e40618430044442c46e2d070100761e0602044e2044c) (.sum 19 20 0x6c868340f11e0a06c2a3c8f0d8150320e1a05847820190280a241140ee080c09198da183c46e8e0e071138e2263641e))))) (.sum 20 20 0x1c4342a41419c160d42a1c4781385c1a4520641c2a4100144803c0e884061b4303846e3587000c181a0601c44e1c44c0241e))) (.step 44 (.step 47 (.step 48 (.step 43 (.sum 20 21 0x304343e03c40c1415c24474160742e1685e30478064201f05a0340c3e05690406064443d46c4246e204183044e1f0643044c6841e) (.step 49 (.step 58 (.sum 12 2 0xc6e874) (.step 58 (.sum 13 6 0x182cc78603319a0e1074) (.step 58 (.sum 20 21 0x2e03c13424044461a42c664162e42e0f05e684782e43606038084200885a1706268466d046e5207039074024182e060088642e450) (.sum 23 23 0x8d80f0712120294120b28583510588221712505e1c08f02c90d80c2100b685a1920c40211209e20343e46c3808dc9f41d00620c0b20601c089c2da190592280e044c)))) (.sum 23 22 0x1bd21a07ec242f78242590b0d420b1c04781740b00c1080b0c2d10440c2740c4041121bd02b2e8406106860e011bb4703812c4720308307011381ac321c044c))) (.sum 26 23 0x14d643482b80f042744620af04818942c45910594d647802071094d64525fa00e082bc103e6308046305a02fb12385e40611fd0c28a946e5c741c047541853581814d644e118c1914d644c)) (.step 52 (.sum 18 21 0x8434080f044220b090444003048a4161d010c05e211e0140a7d03984060d0c07068411baf07009060844e21130841e) (.step 52 (.sum 17 17 0x2422121209100882c605e223c1016010b4440a620731018c0d0846e90381113810c8444c) (.step 52 (.sum 19 19 0x710d02a1221c161e80838178e23c0342037814051213607544061c8603c1a1c2375e8701183071138e2261c41e) (.sum 20 19 0x5043447c1447c025bc162805e50478024421e4204cc0af0406284300a444478686a46eb187020c185044e5044c4641e))))) (.sum 20 21 0xa44346e03c0841413c121542c4a4162041a1c4780641c880582a0381bc10014481740e1b4303846e49070314181c44e1c44ca441e)))) (.step 19 (.step 49 (.step 31 (.sum 17 19 0x19088886484081220110b1082c403e423c0a0e1081420622233110c208dd60702e3911138b0c8444c) (.sum 18 20 0x210d02422310202440190b10416100f90478120e0440a311984430111aa046ec81c07c7211138786411130841e)) (.step 43 (.sum 17 21 0x134341a110709068802c2c420b191e0304c50383a061a188e0ac84061a18251a988ddf070120c19138c899a41e) (.sum 16 21 0x543414220c242408144024121c2c2416247820380c10140c186250561430446eb0701472244e1064244c))) (.step 43 (.step 49 (.sum 21 23 0x141089448285044027a16271059408f052436042212880989f07050420c52051e4188a40aca4406282184c11b90c0e04ec720a20c2811389d0c8a044c) (.sum 18 21 0x164340d0881c240d100142c2705864781209c20382903080621c158e4060d0c07c6a311ba20700f060644e19131d41e)) (.sum 23 22 0x6921a0234243dc8103490b0c620b1a44780018841a409c4ec1c01bc2015881401f1206902b0d24660d28600651a9a3a3757307020d8e4349138834320d244c))))))
  ⟨⟨⟨⟨⟨e5,⟨M,b1⟩⟩,⟨⟨n,P⟩,⟨h,g0⟩⟩⟩,⟨⟨⟨k2,e8⟩,⟨a3,E⟩⟩,⟨⟨a6,q⟩,⟨b6,e0⟩⟩⟩⟩,⟨⟨⟨y,⟨f,D⟩⟩,⟨⟨G,d0⟩,⟨e6,a8⟩⟩⟩,⟨⟨⟨a4,a7⟩,⟨p,L⟩⟩,⟨⟨B,c0⟩,⟨e4,h5⟩⟩⟩⟩⟩,⟨⟨⟨⟨C,⟨b0,S⟩⟩,⟨⟨c8,p6⟩,⟨W,j⟩⟩⟩,⟨⟨⟨U,x⟩,⟨u,w2⟩⟩,⟨⟨d3,c5⟩,⟨j6,e3⟩⟩⟩⟩,⟨⟨⟨⟨f8,c2⟩,⟨b8,s1⟩⟩,⟨⟨h4,v5⟩,⟨old62,plusadv12⟩⟩⟩,⟨⟨⟨plusaug14,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩,⟨⟨plusaug49,plusboost63⟩,⟨plusred,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 140000000 in
private theorem tree69ea {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG:ℤ}
 (e5:0≤ i)
 (M:0≤ -i+e)
 (b1:0≤ 1-e)
 (n:0≤ H)
 (P:0≤ a)
 (h:0≤ a-z)
 (g0:0≤ z)
 (k2:0≤ 1-z)
 (e8:0≤ m)
 (a3:0≤ 2*o+4*g-m)
 (E:0≤ k+2*i-m)
 (a6:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (b6:0≤ g)
 (e0:0≤ s)
 (y:0≤ yy)
 (f:0≤ -l+2*s-o)
 (D:0≤ k+3*i+T)
 (G:0≤ -2*l+4*i+3*m)
 (d0:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (e6:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (a8:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (a7:0≤ l+2*a-o+4*R-2*g+2*yr)
 (p:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (L:0≤ a-o+2*R-T-2*g+uu)
 (B:0≤ a-o-yy+R-g+zz)
 (c0:0≤ -a+o+yy-R+g-zz)
 (e4:0≤ xr-yr∨0≤ xr)
 (h5:0≤ -xr+yr∨0≤ yr)
 (C:0≤ -xr∨0≤ -yr)
 (b0:0≤ yr-uu∨0≤ yr-zz)
 (S:0≤ 2-R-T+2*v)
 (c8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (p6:0≤ 9*k-l-2*s+3*a+3*d-2*o-z+33*i-5*b+yy+8*v)
 (W:0≤ 3*k-4*s+2*a+2*d-4*z+12*i)
 (j:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (U:0≤ 2-rD)
 (x:0≤ 2-rE)
 (u:0≤ 2*w+yr+rD∨0≤ 2*w+yr-zz+rE)
 (c7:0≤ 2-rF)
 (a5:0≤ 2*w+xr+rF∨0≤ 2*w+yr-zz+rE)
 (w2:0≤ rG)
 (d3:0≤ 2-rG)
 (c5:0≤ -1-d∨0≤ d)
 (j6:0≤ -2-yy+g∨0≤ yy-g)
 (e3:0≤ -yr+zz∨0≤ -2+yr-zz)
 (f8:0≤ -4-xr+rD∨0≤ xr-rD)
 (c2:0≤ -a+z∨0≤ -2+a-z)
 (b8:0≤ -k-2*z∨0≤ -4+k+2*z)
 (s1:0≤ -yy+g+xr-yr-rG∨0≤ -4+yy-g-xr+yr+rG)
 (h4:0≤ -4-k+2*z+2*zz∨0≤ k-2*z-2*zz)
 (v5:0≤ -4-4*R-xr+rD∨0≤ 4*R+xr-rD)
 (old62:0≤ 2*k-l+a-z+6*i-R+2*H+v+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug49:0≤ rD)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plusred:0≤ -g∨0≤ -yy):
 0≤2*k-1*l+1*a+2*d-1*o-1*z+8*i-2*b-1*R+3*H+1*v+2*w:=by
 by_contra! bad62
 rcases u with u|u
 ·exact tree69ea_part2 e5 M b1 n P h g0 k2 e8 a3 E a6 q b6 e0 y f D G d0 e6 a8 a4 a7 p L B c0 e4 h5 C b0 S c8 p6 W j U x u c7 a5 w2 d3 c5 j6 e3 f8 c2 b8 s1 h4 v5 old62 plusadv12 plusaug14 plusaug26 plusaug29 plusaug30 plusaug49 plusboost63 plusred bad62
 ·exact tree69ea_part3 e5 M b1 n P h g0 k2 e8 a3 E a6 q b6 e0 y f D G d0 e6 a8 a4 a7 p L B c0 e4 h5 C b0 S c8 p6 W j U x u w2 d3 c5 j6 e3 f8 c2 b8 s1 h4 v5 old62 plusadv12 plusaug14 plusaug26 plusaug29 plusaug30 plusaug49 plusboost63 plusred bad62

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r69ea (r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ea k l s a d o i b yy P R H T v):
 0≤2*k-1*l+1*a+2*d-1*o-1*(a%2)+8*i-2*b-1*R+3*H+1*v+2*w:=by
 have old62:=row_f r pr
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩⟩:=he
 subst zd
 refine tree69ea (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf ni;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - nd nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ex na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - old62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - ;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - red;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
