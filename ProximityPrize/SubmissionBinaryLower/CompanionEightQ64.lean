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
private theorem tree64eightQ {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz fee creditW restG restX restE:ℤ}
 (d4:0≤ b)
 (n:0≤ -i+e)
 (a0:0≤ 1-e)
 (w:0≤ H)
 (r:0≤ 1-i-H)
 (c1:0≤ -H+e)
 (a1:0≤ a)
 (V:0≤ z)
 (d2:0≤ m)
 (b6:0≤ 2*o+4*g-m)
 (y:0≤ k+2*i-m)
 (A:0≤ -2*d+o)
 (b8:0≤ 1+2*d-o)
 (a7:0≤ -a-2*d+3*o+i)
 (b4:0≤ g)
 (a9:0≤ yy)
 (v:0≤ -l+2*s-o)
 (W:0≤ k+3*i+T)
 (b1:0≤ -2*l+4*i+3*m)
 (c2:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (D:0≤ 2*a+2*i+4*R+m)
 (S:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (M:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (P:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (a4:0≤ -k+2*a+4*R-4*H+2*xr)
 (E:0≤ k-2*a-4*R+4*H-2*xr)
 (d0:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d6:0≤ a-o+2*R-T-2*g+uu)
 (d1:0≤ -a+o+yy-R+g-zz)
 (d3:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (b2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (c9:0≤ 17*k-l-20*s+5*a+10*d-3*o-3*z+56*i-8*b+yy+2*R+4*H)
 (K:0≤ 22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+yy+4*R+4*H)
 (I:0≤ -R+T∨0≤ -8+R-T)
 (b5:0≤ -1-d∨0≤ d)
 (old62:0≤ 7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+H+R)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(8)∨0≤ (R-T)-(16))
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug21:0≤ a+R+zz-o-g-yy)
 (plusaug26:0≤ 1-i)
 (pluscongrestG2:0≤ restG-(g-yy)+(-8)∨0≤ (g-yy)-restG-(0))
 (pluscongrestG3:0≤ restG-(g-yy)+(0)∨0≤ (g-yy)-restG-(8))
 (plusex8152:0≤ (-8)-(xr+yr+g-yy-restE+(-2)*(g-yy))∨0≤ (xr+yr+g-yy-restE+(-2)*(g-yy))-(0))
 (plusex822:0≤ (4)-(zz)∨0≤ (zz)-(8))
 (plusex860:0≤ (-8)-(xr-restX+(-2)*(xr))∨0≤ (xr-restX+(-2)*(xr))-(0))
 (plusex872:0≤ (-8)-(xr-restX+(-2)*(zz))∨0≤ (xr-restX+(-2)*(zz))-(0))
 (plusex88:0≤ (-4)-(yr)∨0≤ (yr)-(0))
 (plusex881:0≤ (0)-(xr-restX+(-2)*(g-yy))∨0≤ (xr-restX+(-2)*(g-yy))-(8))
 (plushirestE:0≤ 4-restE)
 (plushirestG:0≤ 4-restG)
 (plushirestX:0≤ 4-restX)
 (pluslorestE:0≤ restE)
 (pluslorestG:0≤ restG)
 (pluslorestX:0≤ restX)
 (plusmixB:0≤ 4*fee+restX+yr∨0≤ 4*fee-zz+yr+restG)
 (plusmixE:0≤ 4*fee+restE∨0≤ 4*fee-uu+yr+restG)
 (plusnewg:0≤ creditW-g+yy+restG)
 (plusnnI:0≤ i)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (pluszz0:0≤ -zz∨0≤ zz-4):
 0≤2*k-1*l-1*s+1*d+6*i+2*yy-1*R+1*creditW+4*fee:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf g) (.branch 15 (.leaf e) (.leaf m))) (.branch 17 (.leaf π₀) (.branch 18 (.leaf xr) (.leaf yr)))) (.branch 22 (.branch 20 (.leaf uu) (.branch 21 (.leaf zz) (.leaf fee))) (.branch 24 (.branch 23 (.leaf creditW) (.leaf restG)) (.branch 25 (.leaf restX) (.leaf restE))))))
  (.branch 32 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 row68_27 row68_133) (.branch 3 row68_140 row68_7)) (.branch 6 (.branch 5 row68_9 row68_230) (.branch 7 row68_8 row68_18))) (.branch 12 (.branch 10 (.branch 9 row68_65 row68_157) (.branch 11 row68_141 row68_2)) (.branch 14 (.branch 13 row68_3 row68_33) (.branch 15 row68_166 row68_0)))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 row68_35 row68_1) (.branch 19 row68_158 row68_646)) (.branch 22 (.branch 21 row68_195 row68_239) (.branch 23 row68_403 row68_311))) (.branch 28 (.branch 26 (.branch 25 row68_143 row68_132) (.branch 27 row68_212 row68_240)) (.branch 30 (.branch 29 row68_349 row68_350) (.branch 31 row68_60 row68_86))))) (.branch 48 (.branch 40 (.branch 36 (.branch 34 (.branch 33 row68_312 row68_458) (.branch 35 row68_263 row68_45)) (.branch 38 (.branch 37 row68_268 row68_502) (.branch 39 row68_721 row68_61))) (.branch 44 (.branch 42 (.branch 41 row68_330 row68_498) (.branch 43 row68_12 (.leaf (.alt (.le (.num 0) (.add (.sub (.var 23) (.sub (.var 13) (.var 9))) (.neg (.num 8)))) (.le (.num 0) (.sub (.sub (.sub (.var 13) (.var 9)) (.var 23)) (.num 0))))))) (.branch 46 (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.sub (.var 23) (.sub (.var 13) (.var 9))) (.num 0))) (.le (.num 0) (.sub (.sub (.sub (.var 13) (.var 9)) (.var 23)) (.num 8))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 8)) (.add (.sub (.sub (.add (.add (.var 17) (.var 18)) (.var 13)) (.var 9)) (.var 25)) (.mulL (-2) (.sub (.var 13) (.var 9)))))) (.le (.num 0) (.sub (.add (.sub (.sub (.add (.add (.var 17) (.var 18)) (.var 13)) (.var 9)) (.var 25)) (.mulL (-2) (.sub (.var 13) (.var 9)))) (.num 0)))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.sub (.num 4) (.var 20))) (.le (.num 0) (.sub (.var 20) (.num 8))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 8)) (.add (.sub (.var 17) (.var 24)) (.mulL (-2) (.var 17))))) (.le (.num 0) (.sub (.add (.sub (.var 17) (.var 24)) (.mulL (-2) (.var 17))) (.num 0))))))))) (.branch 56 (.branch 52 (.branch 50 (.branch 49 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 8)) (.add (.sub (.var 17) (.var 24)) (.mulL (-2) (.var 20))))) (.le (.num 0) (.sub (.add (.sub (.var 17) (.var 24)) (.mulL (-2) (.var 20))) (.num 0))))) row68_368) (.branch 51 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.sub (.var 17) (.var 24)) (.mulL (-2) (.sub (.var 13) (.var 9)))))) (.le (.num 0) (.sub (.add (.sub (.var 17) (.var 24)) (.mulL (-2) (.sub (.var 13) (.var 9)))) (.num 8))))) row68_486)) (.branch 54 (.branch 53 row68_234 row68_425) (.branch 55 row68_119 row68_21))) (.branch 60 (.branch 58 (.branch 57 row68_38 (.leaf (.alt (.le (.num 0) (.add (.add (.mulL 4 (.var 21)) (.var 24)) (.var 18))) (.le (.num 0) (.add (.add (.sub (.mulL 4 (.var 21)) (.var 20)) (.var 18)) (.var 23)))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.add (.mulL 4 (.var 21)) (.var 25))) (.le (.num 0) (.add (.add (.sub (.mulL 4 (.var 21)) (.var 19)) (.var 18)) (.var 23))))) (.leaf (.le (.num 0) (.add (.add (.sub (.var 22) (.var 13)) (.var 9)) (.var 23)))))) (.branch 62 (.branch 61 row68_6 row68_329) (.branch 63 row68_348 (.branch 64 row68_814 (.leaf (.lt (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 2))) (.mulL 1 (.var 4))) (.mulL 6 (.var 7))) (.mulL 2 (.var 9))) (.mulL 1 (.var 10))) (.mulL 1 (.var 22))) (.mulL 4 (.var 21))) (.num 0))))))))))
  (.step 45 (.step 49 (.step 34 (.step 43 (.step 62 (.step 35 (.sum 14 5 0x20463049418304207c) (.step 57 (.step 63 (.sum 17 20 0x607070685849e41c482303061490054362a08030f02800a4520e2a5015bc8d0a46a5039291d940fccc14) (.step 21 (.sum 18 22 0xcc0a8c40e750303430110f89418892001c36a10ea34101816990621919a2468891aa2072891d8a4783c1f2807e730823414) (.step 21 (.sum 13 6 0x2054c34a1d418a0fcc20) (.sum 16 21 0x7044802a14221c30441c141824801434543a4c10305a106234662468246a20722476507e342064064c14)))) (.sum 18 18 0x30381c1a0b091e41c241180c18292005436150400c3c05000a452071514056a11a0a072291d8cc14))) (.sum 12 4 0xc1c856c6887c)) (.step 57 (.step 48 (.step 21 (.step 62 (.sum 15 20 0xa0549030618241e2830920061b243a98208158830106268d481c923b347860f870812034c14) (.step 23 (.sum 17 20 0x4417580aa0808ac0c261803068383024808205210d2487490609031091a168d42072123b2f1e200f8a420) (.sum 17 20 0x4417580aa0808ac0c261803068383024808205030da487490600831091a168d42072123b2f1e200f8a420))) (.step 21 (.sum 16 16 0x248024762072246a406220561434602a0c242420a41e241c241a341844142c10) (.sum 16 17 0x248024762072246a5062205680441c34902a14223c20441ec41c341a441834143410))) (.step 40 (.sum 19 20 0x1486419038720d5041e0d848090f83e091441828900b90282a1b06402680a0a1148a02b14060140c4501c8a23b0c414) (.step 40 (.sum 21 23 0x9d0c80881c3441aa120f0770900c8381bc12282400550d8088780840028028281148a00ac0205a28030090188048cc500722823b2411e1388103d414) (.sum 21 23 0xb50c81a81c17c0c3d60d7f90780584807c1247e0c1e12005a86c0d43c0d200168141e08a4780560f02d1e01803c8cc780723c23b1d71e16881046420)))) (.step 35 (.step 23 (.step 21 (.sum 17 19 0x100b9405504041e060f069083c0c240e09130604901040a1a1a0914880ac80621039091d8d8f04420) (.step 21 (.sum 16 14 0x402a241ac41e0c24341824802c102452405620622072247614204414) (.sum 16 17 0x8044802a441a841ec0462c12b418248014346c102452405640622072247634204414))) (.step 21 (.sum 19 17 0x402e1805471030e20d0841ec008c0704a6a0c024800286c07040122904056040e4091d8820405420) (.step 21 (.sum 16 14 0x402a241ac41e0c24341824802c102452405620622072247614204414) (.sum 16 17 0x8044802a441a841ec0462c12b418248014346c102452405640622072247634204414)))) (.step 23 (.step 21 (.sum 17 19 0x100b9405504041e060f069083c0c240e09130604901040a1a1a0914880ac80621039091d8d8f04420) (.step 21 (.sum 16 14 0x402a241ac41e0c24341824802c102452405620622072247614204414) (.sum 16 17 0x6044702a1422341a841e841c441824800c343410245240563062207224762c203414))) (.step 48 (.step 21 (.sum 21 21 0x7082e8e81500703a1c80872c0c16a18075068bc08c2d4808720505b0d90e87401c3c01a00168158b40c05a46a168390b51d94c8f087420) (.step 21 (.sum 14 9 0x82e80a8c3030d243a418106251a9420) (.sum 16 17 0x6044702a1422341a841e841c441824800c343410245240563062207224762c203414))) (.step 37 (.sum 20 21 0x7c320502e0c40e1741abe41e0ac240443e320460a418284803e40a144360c4024a04a46452500560f0600f47028072284761fc14) (.step 37 (.sum 21 19 0xc0b80881c0c41aa020f0570909c08c01418282400a10d8418200443c04200128128a08a4a0056280391411d81881061414) (.step 21 (.sum 15 16 0x105cc0aa20f5046290030d8e08204a28a481588391476a8f09020a101c14) (.step 21 (.sum 16 14 0x402a241ac41e0c24341824802c102452405620622072247614204414) (.sum 15 13 0x202a48451078a0e3046290030d8825145240ac41c8a3b0c20)))))))))) (.step 57 (.step 43 (.sum 22 22 0x340110b140e341088a640c04d0c00cc240ed0f8f841c0970483e4185a1200a14363c91518e05609816826466bd91a16846a5a01c96847619502073420) (.step 21 (.sum 14 15 0x204480aa422903241e30914189201436304246891aa07291da414) (.step 21 (.sum 15 13 0x20446054908aa0f0c182900713882b106228d441c8a3b1420) (.step 61 (.sum 17 17 0x4044601541088c819041e0e121106109003436322a2015840c4846a4039211d830f42420) (.sum 14 16 0x80aa422303241e3090c185200c343151056818946a41c947661e8c20))))) (.step 43 (.sum 19 18 0xa070341a0a848a907026090a41828900290d876080143c04800511481a2a28056a08d0501c8a23b19414) (.step 63 (.step 61 (.step 48 (.step 23 (.sum 14 5 0x82e30c106051aa07e) (.step 21 (.sum 19 21 0x2582ebe0540303ad2022e40c1e86047068be0c0f480b48141f0d96a1d00c3c0280078158f0301e46a1e0e43d1d97e3c2d420) (.step 21 (.sum 14 9 0x82e80a8c3030d243a418106251a9420) (.sum 16 19 0x82e902a9422340c1c30a41e241844802436243a144e345480563060346a407244762c204406)))) (.step 23 (.sum 19 23 0x290c860220302e0281c310882e0616c1af083c15090ee0c144801486c050f012003c452500ac50180a23814072288ecaf1e0283d34408) (.step 35 (.step 40 (.sum 14 6 0x3030c1a8119c183008850) (.step 40 (.sum 14 5 0xc0c306a0466140c54) (.sum 20 21 0xcc3200c0e30c0c4b41a5a41e02c24c3046b04180a4800543600c3c014001e0503c4521405619060194700a0720a4760287a32408))) (.step 37 (.sum 20 21 0x7c320502e0c40e1741abe41e0ac240443e320460a418284803e40a144360c4024a04a46452500560f0600f47028072284761fc14) (.step 37 (.sum 21 19 0xc0b80881c0c41aa020f0570909c08c01418282400a10d8418200443c04200128128a08a4a0056280391411d81881061414) (.step 21 (.sum 15 16 0x105cc0aa20f5046290030d8e08204a28a481588391476a8f09020a101c14) (.step 21 (.sum 16 14 0x402a241ac41e0c24341824802c102452405620622072247614204414) (.sum 15 13 0x202a48451078a0e3046290030d8825145240ac41c8a3b0c20)))))))) (.step 23 (.sum 18 22 0x20110482e03038842243010541a8d0787c2423060a480430285434030f01400651494062511a0a072291d9687a3c1f81c08) (.sum 23 21 0x1cc04406905c053038e6211094c0c0f58351450784761210a4183349002c70d80a61e02940056e8a40dc1899a23419a0723348ec6ae1e88e83f0d2408))) (.sum 20 21 0xbc0e1ec0c02c303741e08418554800cc362d43a0bc3c17400414540a0560505a3706205466a046855072554768207e48c200a406))))) (.step 57 (.step 43 (.sum 17 21 0x4c0e12060f0c0387c841c120c29200c86ca410362a44158e0b490623a336d1a148d4a072523b0b081380ca414) (.step 23 (.step 63 (.sum 20 23 0x3d02e0240e46c042b43034c1ae741e00c3e39c180f48046c0a0ec3600c3c01400734520f0565605a64062564660f46a0f0720f4767307e03408) (.step 21 (.step 47 (.sum 17 18 0x8864d02a320615069683c641812400f0d120b5105e4a33091a268d42072123b5d1e208105c20) (.sum 17 18 0x1305cd02a3206170c0a834b41e320c092007868905a102f2519848d02072123b5d1e208105c20)) (.step 21 (.sum 18 19 0x982e400a874301d06a041e03090841809200643438168e466091a0246a081c82476291e0a4081d0801c14) (.sum 17 21 0x102eb8155d08928184430a20f1506149003c36421d2515140ac805a28312119948d4a072523b201f8d840c406)))) (.step 63 (.sum 20 22 0x3d02e0240e2b43034c1ae741e00c3e39c180f4804bc3600c3c01400734520f0565605ade062564660f46a0f0720f47646c787307e49c08) (.step 21 (.sum 19 20 0x2205cc80a8be060543013834330603240014362c87418158502d06062148cc191a8303906476958f0581f9820416420) (.step 21 (.sum 18 21 0x982e8c0a874301d06a041e0309084180920064344d0e8e05a391982468091a82072091d8a4784c1f8a408430801c14) (.sum 17 21 0x102eb8155d08928184430a20f1506149004c36421d2515140ac805a38312119948d4a072523b201f8d840c406)))))) (.step 43 (.sum 19 18 0xa070341a0a848a907026090a41828900290d876080143c04800511481a2a28056a08d0501c8a23b19414) (.step 44 (.step 34 (.step 62 (.sum 20 22 0x440e12c300741ac441e1341828480274360144042c100143c0a4002845206454500562505a4b0622546628072284767307c4640642c14) (.step 48 (.step 47 (.sum 12 7 0x85885a85e862c66c68c6a) (.step 23 (.step 21 (.sum 17 21 0x1882eb8154101168194c300a0c0920208148c34a21d5016260b4b05e58304d19b08d02072123b311e260f8ac20) (.step 21 (.sum 13 12 0x81740aa860c34a1d41620b485e430519a8d0c20) (.sum 13 11 0x411205d02aa1830d287505a42f21828ccc20))) (.step 21 (.sum 17 20 0x78175c0aa0808b40c5a18050604901040a361b510e820b0b05e58302c188a8d02072123b311e260f8ac20) (.step 21 (.sum 13 7 0x20ba054c30a1d21790c0c20) (.sum 13 10 0x28dc86042f415a08943a61820ba054c20))))) (.sum 20 23 0x54320140e1f41a9a41e00c2426418144801343612c100143c024004c452280561205a1c06024062124661c4701407214476114781440814414))) (.sum 20 20 0x4604402c420340e4642208c0cd4c1e10418554803ec360343c514003ec4e554520cc542d056280627d46855072554760a408)) (.sum 17 18 0x181c1c1af20f0b090a830a4802a1b150401878140026272914838a8a0585234281c948eccc14))))) (.step 57 (.step 48 (.step 63 (.sum 19 23 0x90385a180dc1e1a83819060a24013c36018808d040061e054001a8a40d150982d29060288d0f51a89a3614072288ed7c1f9520323414) (.step 43 (.step 62 (.step 47 (.step 34 (.step 46 (.step 40 (.sum 19 22 0x3e190340e22834090900a1f5041c058245106052402140a0a86c0d009202828452640aca0170782f3c468328d4281c8523b03c14) (.step 40 (.step 21 (.sum 17 20 0x2e14170c9005564041a0911202c814243610281114900ac405c582f311a1e8d44072223b211e048402c14) (.step 21 (.sum 16 17 0x3c281c32402a64041424841c4480640a243620508056305ec468746a407244766c14) (.sum 17 20 0xe190611040540c22260d5107029000c3628282314930ac885c182f2b1a088d410720a3b191e0c8100c20))) (.sum 12 2 0x85087c))) (.step 22 (.sum 17 23 0xd05858501c32481609038c80894803205130d8c875040012240c158c0b8305e6234311a920e49476603e0902058402c14) (.sum 19 22 0xba0b05c281e864340b01a070440c0584841200d205084360288021000782b1e05e3e8d0b91a88039104763e8f1641f1320402420))) (.step 22 (.sum 21 22 0x2c82c0cc32258221a40b01781c4b42207e0601f0902d8248248020a1b02f0f02e800820560c82f4111a1368d4820724123b1041f06481032420) (.sum 19 22 0xba0b05c281e864340b01a070440c0584841200d205084360288021000782b1e05e3e8d0b91a88039104763e8f1641f1320402420))) (.step 50 (.step 23 (.sum 13 6 0x105cc3082b21790c9468) (.sum 13 9 0x82e61830da0ad05a82f41928d146c)) (.sum 20 21 0xf428054420240e0440c02c303741c07c12044185a4802d436234100243c9a4000a4542f85e2a8645a4685a0725a4760a4082ac14))) (.sum 12 4 0xc1c856c6887c)) (.step 58 (.step 47 (.step 19 (.sum 20 21 0x2c28324320240e0e40c3c41e0f4240e418284802f8260a4360243c04400280561405a5005e144665046a2807428476b4478c8408) (.step 21 (.sum 16 20 0xc32a02a24048c0c2c185480240a98262c36c43a7056105e646a246e507254761c78c07e2c209c14) (.step 21 (.sum 14 16 0x30a302a303241e3061480609b43a3151056519907451db07e5082414) (.step 34 (.sum 18 21 0xac28070cb0044c00a8640c810708418412014026b10e9c0560c17904660d1a8c46e401d10476b01f8640841081ec14) (.step 46 (.sum 23 23 0x5cc110142210b902a02d81c8b1088a7e0605dc303ed83c0c90616fa4016fc3600f8802e50ea762001b64545be0acb7c16b3d82e39a0607348d4b7c1d16fa3b0b8406) (.step 38 (.sum 20 20 0xc160a42804c423c02a0ec0c1dc1e3e4800f0265a43a874003c04c05c543e0565a05c3e4663e0743e4761240815c2019414) (.step 61 (.sum 17 20 0x3219101114054e4228a021d032883c2c242a0c292022814f0262a1b2815980bd646a5039291d8f0f47408) (.step 49 (.sum 14 16 0x80aa422303241e3090c185200c343151056818946a41c947661e8c20) (.step 50 (.sum 17 20 0x80155d08928183430a20f15061490074360a1d1c13128a8086020311619148d1046a5039291d86840c406) (.step 62 (.sum 24 22 0x6a44209c40e3d842225040cfca41e05fc2411ec12030418834480387436034440e0c4003d804c14845483405612646670e46a70e072126074834476b8807c278408) (.step 22 (.sum 16 21 0x1c16702c802a84221c0c0c30448008262436643a1c54306020644468546a40724476607c242024060c14) (.step 44 (.sum 20 23 0x28480a787c1c07b2847628072a746828064270627f0581d04c00c4001c3c27c36144321c02c1d4222b4160340e1c40c3440a1e4080440207400) (.sum 18 21 0x14428c0aa34224103054307d0786418692007c36510e9e40049151a05828180b466651a8f0722c1d1a476270810406))))))))))))) (.sum 20 21 0x2342802c32054420340e0b40c5541e0b4186e480414361bc100343c9c4006e0568205a7d05e1446c7d4706e0746e4761e4083ec14)) (.step 34 (.sum 22 22 0x1470a1540440491081840e0c5030a641e011061544802a90d8084406790e842c10971001544380151510a0566791a1540745511d99e07e1a102094414) (.step 47 (.step 21 (.sum 14 15 0x204480aa422903241e30914189201436304246891aa07291da414) (.step 21 (.sum 15 13 0x10444054908aa0f0c18290030d8a1c1c4e40ac41d0a3b0c20) (.step 19 (.sum 17 19 0x190c88088a02a721145010e819441e1612150614901140a3c13150d940acc05eb235281c948ec7408) (.step 61 (.sum 17 20 0x3219101114054e4228a021d032883c2c242a0c292022814f0262a1b2815980bd646a5039291d8f0f47408) (.step 49 (.sum 14 16 0x80aa422303241e3090c185200c343151056818946a41c947661e8c20) (.step 35 (.step 62 (.sum 14 5 0x20463049418304207c) (.sum 17 23 0x140a908447c0c161840119383034800413090d9887434383e2a04168c0c064683235051b060e83476503e05081480c0c14)) (.step 46 (.sum 15 19 0x21114155c22381830c3e0f28465900b0d961c1c54a0ac8170830286228d4a1d163b2406) (.step 38 (.sum 18 21 0x8c2807109402a29031ec1e15061f48052098fc36f50ead4007d0e3304c1d153e056f4171f0747d1d8640809081d414) (.step 50 (.sum 16 19 0x582a8422340c14307c1e08461c183c802c36284c3454186220643c685c6a38723c7614204406) (.step 22 (.step 62 (.sum 21 22 0xc682c044328c01601d0392284477c1e3c2401df0d8018803443a02e1e03d00122098780560d0301dc188440c87046a3c0391e11dbee0f812408) (.sum 16 21 0x1c16702c802a84221c0c0c30448008262436643a1c54306020644468546a40724476607c242024060c14)) (.step 62 (.sum 20 22 0x35416194322302c0540e244222340c0143e3248040c0a23026314360243c0440005c022404c3205630062320643207232476d007c26c08) (.step 44 (.sum 20 23 0x28480a787c1c07b2847628072a746828064270627f0581d04c00c4001c3c27c36144321c02c1d4222b4160340e1c40c3440a1e4080440207400) (.sum 19 24 0x1884100a80e0716c2219818030c25e0f07c242e08c9d2009e1b0243a0387849000961c124544e0b004180963415c6a290e44a1d13a3b16c14))))))))))))) (.sum 16 23 0x80441c0edc22740c2430bc1e2c18a4809c360c4044005c388c54b056905ad05e4c68946c8c7048725874a4766406)))))) (.step 43 (.sum 19 23 0x150a04e190140e46808310682a124e41c098244d060a2402340a1486c050f0120026452740ac4c18272340146a280e4511d81a040fc14) (.step 35 (.sum 24 21 0x39c2809143200f44200740e24d40c35c41a47941e0054249ba046048c1284c41812248009143600743c1d0400244452122056122060122072122476280408) (.step 47 (.step 44 (.step 58 (.step 34 (.step 50 (.step 40 (.sum 19 22 0x3e190340e228352d07812120143e0a8380b048a20c0a48042814150d81a0124050508a428158142f140600f0c8281c8523b03c14) (.step 40 (.step 21 (.sum 19 22 0x3e14104322c055010105a0d2c41e0c08c1f04842404040a0286c30140f22908056040b43c178783006466100e8211d8b23c07420) (.step 21 (.sum 17 19 0xb0c84054a4043a0d6d0781848541c124029028286c805072290815830bc70601c32081c848ec1c14) (.sum 17 20 0x1a190c110805414224a0d79079483824800a1b2814228a42056102f2218090c82072123b311e188101420))) (.step 21 (.sum 17 21 0x1c282619240aa4808140c220d3d079608c348092052414128a43056242f1218068cc30741a3b211e068401c14) (.step 21 (.sum 17 19 0xb0c84054a4043a0d6d07818488418124029028286c505072290815830bc70601c32081c848ec1c14) (.sum 16 21 0x1c281c325044602a1422341a741e44182480905034522056185e18602466207424766478640824201c14))))) (.step 21 (.sum 16 18 0x2c282432402a140c0c121418248014364056105e3064246e20722476b478840814202414) (.step 21 (.sum 17 20 0x4614110c98054141a820f0b091083864185240110d940ac80641233201c840e8a476823c4102028410414) (.sum 17 21 0x8c28221930111805504040a0d110785849441c320c2920208144436502b2019048cc8072103a291d828410414)))) (.step 21 (.sum 14 15 0x204480aa422903241e30914189201436304246891aa07291da414) (.step 21 (.sum 15 14 0x1822482a6844303060d7c1e508c720062a185638cc61d0e3b1c20) (.step 61 (.sum 23 24 0x2d8502d10c88702201240e21c844a590100220606741ab0483c169090e502316848052c8142d10d80921e0244005a08a4528158b403001e4682d00e45a11d830c3d03a408) (.step 50 (.sum 18 21 0x343214110802a35088c4041d06ba41e09090e0461106084803102844366d1488056361807864091a88072211d8607a) (.step 46 (.sum 21 24 0x196191c01100d81c704225b60208506a8e83c20c2424a0913b06104900b6c0a20a1b01b0f01a8010d4524102b434170ca0c81d46a410392091d8310f413c08) (.step 38 (.sum 20 20 0x3e4800f07b3e4763e0743e4665a05c3e05605c543c04c04c425a43a3c02a0a42815c201dc1e00c16194140ec0c1240887400) (.sum 22 24 0x1990c83640e3a10894e41e10f090cac121190614048024d0d812440241000e804c661149780583301801a466ae11a05a46a4981c81a0745011d9aa47878102014420)))))))) (.step 34 (.sum 19 22 0xa192804404884050382a061641ae883c03090ca0c284802a86c4b0400a1e3e4005087140158102d0246c500e8a11d8620414414) (.step 61 (.sum 23 24 0x2d8502d10c88702201240e21c844a590100220606741ab0483c169090e502316848052c8142d10d80921e0244005a08a4528158b403001e4682d00e45a11d830c3d03a408) (.step 50 (.sum 19 24 0xa86414110060705422258082f06a320f02c241208c2b060524012c0a0a86c030f00a0023452140ac461803c320a072148ec141e80e0402c14) (.step 38 (.step 46 (.sum 21 24 0x196191c01100d81c704225b60208506a8e83c20c2424a0913b06104900b6c0a20a1b01b0f01a8010d4524102b434170ca0c81d46a410392091d8310f413c08) (.sum 21 24 0x3320b0150c81488406c0e0a6066e107819848ff046732401cd0d9a487406c3c9ca003710e1b8099c20566902e028190140e4dc0747323b1901ec7881089c14)) (.sum 21 24 0x36140cd0c83681c744226aa0229d0783d8486241211a0c281201aa8145043604a20121000e8098cc4525e02c198182b88d03a46a500392811d8368100a420)))))) (.sum 17 21 0x2c281619050386835e41e402305061490054360a1e0900148a4a0582830151a940e4a4763a3c29020a8402c14)) (.sum 21 23 0x50c81e81c1941acf20f0830910808c8c48023a1b011100898200343c13200231148028a88c0560102d1181788c0c00246c460392311d828810a6414))))) (.step 43 (.sum 19 18 0xa070341a0a848a907026090a41828900290d876080143c04800511481a2a28056a08d0501c8a23b19414) (.step 49 (.sum 20 21 0xa4320640e0ec0c20c1aaa41e27c18324800f4360643c0c400324525a0561405a280620a4681446c320723247607c782840823420) (.step 34 (.step 58 (.step 47 (.step 19 (.sum 20 21 0x2c28324320240e0e40c3c41e0f4240e418284802f8260a4360243c04400280561405a5005e144665046a2807428476b4478c8408) (.sum 22 22 0x6f0c8054420230385ec0c26d06b6b41e333060dc4802bc098af4360230f0a740000b138dc4526e01583705e2081883746a3701c8dc476209020af414)) (.sum 20 21 0x2342802c32054420340e0b40c5541e0b4186e480414361bc100343c9c4006e0568205a7d05e1446c7d4706e0746e4761e4083ec14)) (.sum 19 22 0xa192804404884050382a061641ae883c03090ca0c284802a86c4b0400a1e3e4005087140158102d0246c500e8a11d8620414414)) (.sum 20 20 0x4604402c420340e4642208c0cd4c1e10418554803ec360343c514003ec4e554520cc542d056280627d46855072554760a408))))))
  ⟨⟨⟨⟨⟨⟨d4,n⟩,⟨a0,w⟩⟩,⟨⟨r,c1⟩,⟨a1,V⟩⟩⟩,⟨⟨⟨d2,b6⟩,⟨y,A⟩⟩,⟨⟨b8,a7⟩,⟨b4,a9⟩⟩⟩⟩,⟨⟨⟨⟨v,W⟩,⟨b1,c2⟩⟩,⟨⟨D,S⟩,⟨M,P⟩⟩⟩,⟨⟨⟨a4,E⟩,⟨d0,c3⟩⟩,⟨⟨d6,d1⟩,⟨d3,b2⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c9,K⟩,⟨I,b5⟩⟩,⟨⟨old62,plusaug0⟩,⟨plusaug105,plusaug14⟩⟩⟩,⟨⟨⟨plusaug2,plusaug21⟩,⟨plusaug26,pluscongrestG2⟩⟩,⟨⟨pluscongrestG3,plusex8152⟩,⟨plusex822,plusex860⟩⟩⟩⟩,⟨⟨⟨⟨plusex872,plusex88⟩,⟨plusex881,plushirestE⟩⟩,⟨⟨plushirestG,plushirestX⟩,⟨pluslorestE,pluslorestG⟩⟩⟩,⟨⟨⟨pluslorestX,plusmixB⟩,⟨plusmixE,plusnewg⟩⟩,⟨⟨plusnnI,pluspolar62⟩,⟨plusred,⟨pluszz0,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64eightQ (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v)
 (det0:BonusSite64 .eight true true (k+4*H) o l a g yy R T v w fee):
 0≤2*k-1*l-1*s+1*d+6*i+2*yy-1*R+1*w+4*fee:=by
 have old62:=row_l r pr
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
 have na:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail64,Bool.false_eq_true,ite_false,ite_true] at det
 obtain ⟨a₀,a₁,a₂,⟨a₃,a₄,a₅,a₆,a₇⟩⟩:=det
 refine tree64eightQ (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (fee:=fee) (creditW:=w) (restG:=((g-yy)%8)) (restX:=((xr)%8)) (restE:=((xr+yr+g-yy)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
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
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r21 r8;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pb;omega
 ·clear * - pe;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - ez;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r0;omega
 ·clear * - r20 r8;omega
 ·clear * - red;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
