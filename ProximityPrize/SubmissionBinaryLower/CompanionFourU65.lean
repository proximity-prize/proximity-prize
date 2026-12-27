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
private theorem tree65fourU {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee:ℤ}
 (w:0≤ i)
 (D:0≤ -i+e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (y:0≤ a-z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (x:0≤ g)
 (f:0≤ yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (b1:0≤ 1+4*T+π₀)
 (S:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (h6:0≤ -2*l+4*i+3*m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (Q:0≤ -xr∨0≤ -yr)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (n4:0≤ -k+2*z+xr∨0≤ -4+k-2*z-xr)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (l7:0≤ -4-k-2*z+R-T∨0≤ k+2*z-R+T)
 (e2:0≤ -4-k+2*z+R-T∨0≤ k-2*z-R+T)
 (plusadv40:0≤ -8-(xr-2*zz)∨0≤ (xr-2*zz)-(0))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut30:0≤ (8)-(4*d-2*uu)∨0≤ (4*d-2*uu)-(12))
 (plusmiX:0≤ (xr)∨0≤ -(xr)-8)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusplG:0≤ -(g-yy)∨0≤ (g-yy)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy):
 0≤1*k-1*s+1*a-3*z+6*i-4*b+1*R+2*H:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 22 (.leaf zz) (.branch 23 (.leaf rA) (.leaf fee))))))
  (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_11 row68_7)) (.branch 4 row68_9 (.branch 5 row68_32 row68_4))) (.branch 9 (.branch 7 row68_5 (.branch 8 row68_17 row68_13)) (.branch 10 row68_10 (.branch 11 row68_2 row68_26)))) (.branch 18 (.branch 15 (.branch 13 row68_0 (.branch 14 row68_35 row68_1)) (.branch 16 row68_36 (.branch 17 row68_20 row68_39))) (.branch 21 (.branch 19 row68_15 (.branch 20 row68_95 row68_81)) (.branch 22 row68_29 (.branch 23 row68_14 row68_24))))) (.branch 36 (.branch 30 (.branch 27 (.branch 25 row68_22 (.branch 26 row68_40 row68_28)) (.branch 28 row68_37 (.branch 29 row68_70 row68_86))) (.branch 33 (.branch 31 row68_456 (.branch 32 row68_210 row68_156)) (.branch 34 row68_643 (.branch 35 row68_644 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 8)) (.sub (.var 18) (.mulL 2 (.var 21))))) (.le (.num 0) (.sub (.sub (.var 18) (.mulL 2 (.var 21))) (.num 0))))))))) (.branch 42 (.branch 39 (.branch 37 row68_163 (.branch 38 row68_12 row68_16)) (.branch 40 row68_31 (.branch 41 row68_102 row68_334))) (.branch 45 (.branch 43 (.leaf (.alt (.le (.num 0) (.var 18)) (.le (.num 0) (.sub (.neg (.var 18)) (.num 8))))) (.branch 44 row68_62 row68_813)) (.branch 47 (.branch 46 row68_487 row68_57) (.branch 48 row68_79 (.leaf (.lt (.add (.add (.sub (.add (.sub (.add (.sub (.mulL 1 (.var 0)) (.mulL 1 (.var 2))) (.mulL 1 (.var 3))) (.mulL 3 (.var 6))) (.mulL 6 (.var 7))) (.mulL 4 (.var 8))) (.mulL 1 (.var 10))) (.mulL 2 (.var 11))) (.num 0)))))))))
  (.step 33 (.step 19 (.sum 14 10 0x3048c6050108422098c0e9130c1c3000c0a) (.step 19 (.step 17 (.sum 18 13 0x12412100882c20070201c1e21180841847010a04220098a40e81130440a) (.sum 16 12 0x2412082214080c1e24602418540420422026844c241c240a)) (.sum 14 8 0x31814042108826913141c3058c0a))) (.step 42 (.step 32 (.step 17 (.step 28 (.step 43 (.sum 12 2 0xc4c856) (.step 43 (.step 19 (.sum 16 13 0x4c121c0218381822142c1c1e2460384020261c0e8056ac0c2c0a) (.step 19 (.sum 15 13 0x2412280420e08110c2c283c5180c201418204d015aa06140a) (.sum 16 15 0x24121402183810220c2c141e24602840240420268056940c241c2416240a))) (.step 43 (.sum 14 11 0x141230088382088c2c307a406610144a215b40c) (.step 43 (.sum 13 7 0x3049070840607512a0ad40a) (.step 43 (.sum 13 4 0x41c21010ad40c) (.step 43 (.sum 13 4 0x609303a894856) (.sum 14 9 0x141220e0c2c9019840503a056903140a))))))) (.step 43 (.sum 12 2 0xc4c856) (.step 43 (.sum 20 15 0x1542e094120441a2a0380d42c0443a20460084141a0400ac1006c24800568040c184000840a) (.step 43 (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 20 15 0x1542e094120441a2a0380d42c0443a20460084141a0400ac1006c2480050080568840c18400) (.step 40 (.sum 14 10 0x3048c022088c2c307a4064100850215a40c) (.sum 15 9 0x142e407050b2203204018203090828440c)))) (.step 43 (.sum 15 10 0xa171412407050b220320401820309202b440a) (.step 43 (.step 45 (.sum 13 4 0x42021590b540c) (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 20 15 0x1542e094120441a2a0380d42c0443a20460084141a0400ac1006c24800508040c184000840a) (.step 40 (.sum 13 10 0x1044c2c604307b80c8408282169818c0a) (.sum 15 9 0x142e407050b2203204018203090828440c))))) (.step 43 (.sum 13 4 0x609303a894856) (.sum 14 9 0xc1230b24064100c0e815940c500140a)))))))) (.step 45 (.sum 15 11 0x9048a0108221858307920328406894616a206140a) (.step 28 (.sum 12 2 0x83885a) (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 20 15 0x1542e094120441a2a0380d42c0443a20460084141a0400ac1006c24800508040c184000840a) (.step 40 (.sum 15 14 0xa172038204490b1204141ec80c81006080c24a0a08169206240a) (.sum 15 9 0x142e407050b2203204018203090828440c))))))) (.step 39 (.step 19 (.sum 16 9 0xc2a2460284064042026804e1854c400140a) (.step 19 (.sum 15 9 0xc2a28c06100a0c4404204d013842a6400) (.step 34 (.sum 14 9 0xc602111404209a04e903141c3058c0a) (.step 45 (.sum 15 10 0x6151460208821022021026809c216b2001416) (.step 28 (.sum 12 2 0x83885a) (.step 20 (.step 17 (.sum 16 17 0x142e1412141a203810220c2c142024600840141024044026804e185a540c74002416) (.step 46 (.sum 21 19 0xc50b85083462038120110800a052858244201220410118020828170400261224009a0009c6905a1a42e209031bc8001040a) (.step 35 (.step 47 (.sum 19 19 0x50b80e010342a040700608860140143a0384041180420a0a040528081809a00270405a0c0b840178ca0642c00) (.sum 17 16 0x609030a8605044600e0a090d94808402608234013810ba205e56061107158001c0a)) (.sum 16 14 0xc02142a08220c202460304024188404243420261046804e205ccc00)))) (.step 46 (.sum 20 18 0xd42e064021a038030280342c204600143c084141404406c2432404140268004e0605a0585c3240c884000440a) (.step 35 (.step 47 (.sum 18 15 0x74020e0a0342c31180143c250501c1029013004e18168505d60179e40c95000440a) (.step 31 (.sum 21 18 0x5f85c0840210e0d17c0e00805011c2c0721d12518048828474361120211a0f84708d2404e0202e91c17a248182c40a) (.sum 20 16 0x342e0240204c2a06038010280343a2446000c3c09414504040903e9004e0105d4540c6b4000b40a))) (.step 17 (.sum 16 17 0x142e1412141a203810220c2c142024600840141024044026804e185a540c74002416) (.sum 16 14 0xc02142a08220c202460304024188404243420261046804e205ccc00)))))))))) (.step 19 (.sum 16 9 0xc2a2460284064042026844cc04e1854140a) (.step 19 (.sum 15 9 0xc2a28c06100a0c4404204d11330270854) (.step 17 (.step 34 (.sum 14 11 0x14122088c2c308240681108407129854b030c0a) (.sum 16 14 0x1412142a08220c20346010442040a4043026c44ce84e2c0c34160c0a)) (.step 46 (.step 34 (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 14 9 0xc602111404209a050903141c3058c0a) (.step 40 (.sum 15 11 0x3008811142c28403021e0340446081014282a240a) (.step 35 (.step 41 (.step 20 (.step 47 (.sum 17 16 0xe01110c830448028161607081480ca0443c201613840a4c854102e601788818140a) (.step 36 (.sum 12 3 0xc0284884e) (.step 36 (.sum 15 10 0xa192028208850d88200846a0902148c2a105e) (.sum 17 18 0x3804142a0c11100a038406460121b04102080860260823081230899384e302808179c818240a)))) (.step 47 (.sum 17 14 0x980444320411080a038580c203203181109080484e10291e15300bc340a) (.step 44 (.sum 17 15 0x13008886408221014070b018406406302212100909c20523c2a6016300bc340a) (.sum 15 14 0x60108221840518082214184808409a226084e40a04162206140a)))) (.step 31 (.sum 16 15 0x1c021822242c1c202430840624144044403e8c4a60501052e40c4416240a) (.step 28 (.sum 15 11 0x30a841c146088084108813083e8899813a2061416) (.sum 18 18 0x90b81c02090a8241a100e0182207080946069010704234098403e91133184e08172040c25058140a)))) (.sum 17 18 0x3804182206160708088c020442c2011060c808443420130811a0899384e242a081708818140a))))) (.step 28 (.sum 15 10 0x615083828c041104204404204d11330271416) (.sum 25 12 0x32d230065a173f8409d96844c32d02219680e065a85c65a0260cb6121969058cb4818cb4404))) (.step 34 (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 14 9 0xc602111404209a050903141c3058c0a) (.step 40 (.sum 15 11 0x3008811142c28403021e0340446081014282a240a) (.step 41 (.step 20 (.step 35 (.step 47 (.sum 16 12 0xc022432082240280c2040444040084e10524054205cc05e) (.sum 17 18 0x28040c2a08110c0a0284044600e0a090d948084026082341131709c4850042e8817958181c0a)) (.sum 16 14 0xc02142a08220c202460304024188404243420261046844cc84e205c)) (.step 47 (.sum 17 14 0x980444320411080a038580c203203181109080484e10291e15300bc340a) (.step 44 (.sum 17 15 0x13008886408221014070b018406406302212100909c20523c2a6016300bc340a) (.sum 15 14 0x60108221840518082214184808409a226084e40a04162206140a)))) (.step 31 (.sum 16 15 0x1c021822242c1c202430840624144044403e8c4a60501052e40c4416240a) (.step 45 (.sum 15 11 0x30a8a3044042084409841f444cc09c216a2061416) (.step 20 (.sum 19 17 0xdc021b0442c0a016160dc202c8c0170510022224042c04c0c0fac22630850100b416173360615c0a) (.sum 17 16 0x1a010808810500c2c1210111802828404432021009a0898304e3c280416a0818440a)))))))) (.step 28 (.sum 15 10 0x615083828c041104204404204d11330271416) (.step 45 (.sum 15 10 0x61514602088210220210268899813842d1416) (.step 35 (.step 20 (.step 47 (.sum 17 17 0xc020a150208880500c202230090506080c404201341132509c105a102e10178c818241c) (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 18 16 0x3008242a0208840280308084600905040406101080267a13a005008170e40c19070240a) (.step 40 (.sum 16 19 0x8226028242c0c200c0824603c063414a43620265046844c684e9050905a705da05e340c340a) (.sum 17 18 0x28040c2a08110c0a0284044600e0a090d948084026082341131709c4850042e8817958181c0a))))) (.step 47 (.sum 16 16 0x2c02082220281c2c0c2024082460441408402026844c884e385ae05e440c140a) (.step 44 (.sum 19 19 0x6b00814110c028148580b08052301440630828090d8501301046508991a13aa02c1505a040bb58178c2060640a) (.step 36 (.sum 12 3 0xc0284884e) (.step 36 (.sum 12 3 0xc18848858) (.step 40 (.sum 12 2 0xc4c850) (.step 40 (.sum 20 16 0x342e0240204c2a06038010280343a2446000c3c0904050404090486b04e900500105d4540c0b40a) (.step 40 (.sum 16 17 0x822242c0c200c0824603c06a436241820265046844c384ec050c058905aa05d640a) (.step 31 (.sum 16 14 0x140208281c2c64064436503e20461048544a3850405d405e840c240a) (.sum 17 15 0x90081854102204140508088c0a4042013040f82091044c70270e1410818240a)))))))))) (.sum 16 14 0xc02142a08220c202460304024188404243420261046844cc84e205c))))))))))) (.step 39 (.step 19 (.sum 16 11 0x2c120c2a2460640420262c0e804e1054540c7400140a) (.step 19 (.sum 15 11 0x70486151460283110108131c0e809c4151a063400) (.sum 15 12 0x182430a8a30440420844098607404e20a95032a001416))) (.step 19 (.sum 16 11 0x2c120c2a2460640420262c0e844c704e1054540c140a) (.step 19 (.sum 15 11 0x70486151460283110108131c0e8898c13882a340c) (.sum 15 12 0x182430a8a30440420844098607444ca09c4152a061416))))))
  ⟨⟨⟨⟨⟨w,⟨D,j⟩⟩,⟨c6,⟨b3,y⟩⟩⟩,⟨⟨t,⟨p9,f3⟩⟩,⟨C,⟨d6,x⟩⟩⟩⟩,⟨⟨⟨f,⟨J,u⟩⟩,⟨b7,⟨b1,S⟩⟩⟩,⟨⟨h6,⟨n,rowX63⟩⟩,⟨I,⟨a0,A⟩⟩⟩⟩⟩,⟨⟨⟨⟨c0,⟨N,k6⟩⟩,⟨e4,⟨Q,a5⟩⟩⟩,⟨⟨d3,⟨n4,e7⟩⟩,⟨l7,⟨e2,plusadv40⟩⟩⟩⟩,⟨⟨⟨plusaug0,⟨plusaug26,plusaug29⟩⟩,⟨plusaug30,⟨plusboost63,pluscut30⟩⟩⟩,⟨⟨plusmiX,⟨plusone62,plusplG⟩⟩,⟨⟨plusplX,pluspolar62⟩,⟨plusred,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65fourU (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .four false (k+4*H) o l a g yy R T v fee):
 0≤1*k-1*s+1*a-3*(a%2)+6*i-4*b+1*R+2*H:=by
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
 have na:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃,a₄,⟨a₅,a₆,a₇⟩⟩:=det
 refine tree65fourU (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tz;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r40;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r20 r8;omega
 ·clear * - red;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
