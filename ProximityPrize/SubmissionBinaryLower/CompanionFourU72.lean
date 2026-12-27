import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.TopFour72
set_option linter.all false
set_option Elab.async false
section
open ProximityPrize.SubmissionBinaryLower.IntSum67
private def Za:Proof:=0x18708161205140ea8248169431446c30f090a078a
private def Zb:Proof:=0x309a0b0c4881951f0685
private def Zc:Proof:=0xb0e8890103d098440d0790e0220a829200a8161910284d070550385512191048a816a71090f0188141a0511b8841c079190a14
private def Zd:Proof:=0x30920a8c4281851e8685
private def Ze:Proof:=0xa61c11c041e8482c0c8b61b058280981890152d60502c4a3683035039221f5f412d8844b4171483124064488e0911e0994
private def Zf:Proof:=0xd444160a0b05a120b8b450251f02c2c410387442310483422071312408540c0a468191a9841aa9098912
private def Zg:Proof:=0x14526169c5031f1c0e304940860c146a21b141ad09870c
private def Zh:Proof:=0x5058612245240b4d140a3e142c281c3109a101412481100c1235147a48355098791
private def Zi:Proof:=0x7c380221a04c0c8390501545203a3f1401593c0b00e40e32a1f05510a5e8441e4080402f0540c04c0c40f064328330391b0ca8e46547a1f20d0bd040a97
private def Zj:Proof:=0x5059c0430d082f415b05850fb422902105e618906651c947a7069c003040711
private def Zk:Proof:=0x3650e1052121404442908a43611f8152260bc40e29087c5111080e60a03644a47482503908804e1504e4082900cc5191a8a42391b20762908f4649068b95
private def Zl:Proof:=0xc30611512207543681551b8687
private def Zm:Proof:=0x185c8139204140ca820814142b446030d4909078a
private def Zn:Proof:=0xb0c0b088d0f030b8306851c140e9303150d8a1499041408200a89188e1a8f060d0927000812
private def Zo:Proof:=0x104c6151c4a31c1c0c304140660a94625063424300070c
private def Zp:Proof:=(.d 21 0x1860c22a1b40aa8d947083941d0688 0x1860c22a1b513a05546ca3841c8688)
private def Zq:Proof:=0xc30611513a07d43a81541d0687
end
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part0 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (g6:0≤ -g)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (e8:0≤ l+o+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d∨0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (d5:0≤ 2-d∨0≤ -3+d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0))
 (plusuu0:0≤ -uu∨0≤ uu-4)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycx k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yo (YC XKd (Yi (YH (YJ (YI XaV X1) (YO Xei XaK)) (Yw (Yy Xx Xde) Xma)) (Yh (Yl (YB Xe3 XcF) (Yj XfE Xb0)) (Yf (Ys Xcc XeC) (Ym Xdb XgY))))) (YP (Yr (Yk XNo (Yx (Yg XEj XeD) (Yn Xd0 Xq8))) (YA (Yq (Yp Xey Xyy) (Yu Xue Xaf)) (YK (YE (Yd (Ye Xjk (Yc Xa (Ya XX Xi)))) (Yd (Ye (Yc Xa (Ya Xen Xi)) (Yc Xa XnH)))) (YL Xjw XDh)))) (Y5 (YV (YS (YN (Yd (Ye (Yc Xa (Ya Xcv Xi)) (Yc Xa (Yb XfP Xi)))) Xxv) (YU Xe6 XaU)) (Y2 (YZ Xxp (Yd (Ye (Yc Xa (Ya (.neg Xn6) Xa)) (Yc Xa (Yb Xn6 Xah))))) Xon)) (Yab (Y8 (Y6 X8 XEN) (Yaa Xaw Xx7)) (Yae (Yac Xxz (Yd (Yc Xa (Ya (.neg (Ya (Yb Xi Xe) Xc)) Xa)))) (Yaf (Yd (Yc Xa (Ya (.neg (Ya XcO (.mulL (-1) XnH))) Xa))) (Yag (Yd (Ye XkV (Yc Xa (Yb Xg XD)))) XuD))))))))
  (.d 43 0x8158c189090c165078705 (.d 52 (.d 56 (.d 63 (.d 45 0x37068c44a91148d42019201843e03138141290168b40837058c070601f9b41e19190b400c1088911 (.d 59 (.d 44 0x190e9b84d7056c22a2520300b0444e22071f121c82434245204301a240e0641e1a32250a0891 (.d 26 0x1b0f1603431150448010160144e05070140e1b12064124016b0424190208070341d8f42805000911 (.d 60 (.d 49 Za (.d 21 (.d 46 0xf86c530f05c150645404900d016006276705c0881c81121d02d69424428103c1882038290767183c6d040992 (.d 48 (.d 35 0x443a6225070e080546060322911200887c144ea02e1a11870c418684038101f948508400821105040893 0x443a6225070e080546060322911200887c144ea02e1a11870c480684038101f948508400821105040893) 0xb0e8a44a2c0a9a06069150c4800d139940e231212412310912408141a1346c601c1e41eb50a0911)) (.d 46 (.d 51 0x30f082a816205c512205a90914064199076507870b (.d 51 0xc3c20aa058817140e512205a909106651b1076507870c (.d 51 (.d 25 0x3098c3c60a9c5432020584172c48e16b424d019408a0cb06641c1076907bc00b040713 (.d 25 Zb 0xd43c0e068320a84a2a03480300b0b8170320719c48420b58d090220306408120644819830381a0762483c3d040993)) (.d 24 0x7068d01070d8d0f020c181638170d121816b90919020c188c19981d9d078d000d040811 0xfc041b0d854260f0f0144c3e0c53058c41709c484c16b94245d020d0623e19870765b078fc001f040912)))) (.d 48 (.d 25 0x1c54320105c7038c12616940860c9070507b428300070c (.d 25 Zb 0x1c4a30c071486401c3e80b830706091408306441c0c3f34281801308878f)) 0x64043d098c44a0c0d0182a48181245429200544e390390c485104b642429020846c501c0e41e3d0a0912)))) 0x3c3a18894360d0721c1b40c089005d0280a271141c0881c17120320970424098581c1a040381c0780285055000993))) 0xc874dc26c2255c1592900444e22071f121c82434245204481c180ec641e1a32250a0890)) 0x488741306922133044a60880a0158924009c4e0a81c7d048c212114080982d201a120383007e1883c19190992) (.d 45 (.d 25 0x70eb20d1c2668958159a2914801830504982d2408c065b059834246ee0e05088791 (.d 25 0x3c3a220d1709868a844200a40091202824b05a1204380c8882c70681237041c1c8f8741e121445088893 0x1e1d11068784c344a5a291108029001412582d09021406444163834091b820e0741e121445088892)) (.d 47 0x1e1d13098c87010560a260915029002c2eca053017848902c18102d1d090e0d0246e0a3255050892 (.d 44 0x70d8d09991511201816031389038c178d12150499093502211bb41c210799190810 (.d 35 (.d 59 (.d 21 0x288745b0e15815124540c900281628a0501c4e2881c5d1204a091c05a0c848b41186237400700a0ec3d078992 (.d 26 0x4d0f1080d0030e0791503920030160071384d12015048a816a39090041185d020711b85c1c09c1d831190890a0a12 (.d 49 Zc (.d 25 0xe426050f03c3819150248048160a40a3d121805a81090f8462218a2032111bb0070461d8641e3d040912 (.d 25 Zb (.d 48 0x6404050d8644a050f03034060a86060191482480161782c4859090a046210206862180c8446e801c0c076050a0914 0xcc3a0e1010cac261991281c03403d0e00e02a264180994541552003744e179038cc44830d04a434240781183f46c2a91b805076165078b14)))))) (.d 48 0x2b874570998a2501c38b00ac7c180fa291d4800989c0c1195a043a46e740e0a01d87a0f2646424850ad088992 0x3c3a5b098e44a34180d45425200644e2103944480706154129d0900c2c19020b46c491b870763d078912)) (.d 59 (.d 21 0x288745b0e15815124540c900281628a0501c4e2881c5d1204a091c05a0c848b411940340c46e800e03d078992 (.d 26 0x4d0f1080d0030e0791503920030160071384d12015048a816a39090041185d020711b85c1c0981d831190890a0a12 (.d 49 Zc (.d 25 0x9426050f0143819150248020160285e29120e05a59090d046221898032111ba6070081d8641e29040912 (.d 25 Zb (.d 48 0x6404050d8644a050f03034060a86060191482480161782c4859090a046210206862180c8446e801c02076050a0914 0x5901079098611282c0d0150e0160a890180911505120029138710388f120a104a5109028118191b0a11b849078650a0a13)))))) 0x31a1d2b9099e089427438282401790286289c1640e3c22410f06164825384240b616138119408dc360706303b239078a92)))))) (.d 26 (.d 25 0x2d068c8942c3c301a09200585c2c4812094109088106032460b141a088dc341e0a1421000891 (.d 25 0x15068b0f180d191509200b0b8b120904a9091102180c8b05941a111b991f0d079d0a09000812 0x150699128b0f180d09200b0b8b120904a9091102180c8b05941a111b8d079d0a09000811)) (.d 60 (.d 56 (.d 45 (.d 25 0x31069912850f111489200f0b850385120904901691091102180ca305881a101c19079d000812 (.d 25 0x2083414043213090f01068c45422401f0b908904412602d21023006494162034201c308f8b41e421415000894 0x1041a0a023112848780834622911200f85c24482209301690810c0324a0b101a100e0b41e421415000893)) (.d 44 0x12c1a110f3045449201042ec01603c4e4503844484d0490424750202c16201a24070b10786464a10a0912 (.d 49 Za (.d 25 0x309861e345429008162207144828254169a122408806441a1038341ec8505000791 (.d 25 Zb 0x6c3639128343c1115064800d120405a990208862480c86068301c048784907a24283100064222d040912))))) (.d 46 0x641a25010644a0d0f0483411200a05c050383448c109084082b0586068211b9007015078646409040912 (.d 45 0xd068d010d12860d0d14892004170c16b10911021305911ba01c05078d1905050810 (.d 44 0x141a2202030f040686454224018160281c0c48921221020682c106842372c1c0a83c64642a1409040893 (.d 49 Za (.d 25 0x309861e345429008162207144828254169a122408806441a12371070683d90a0791 (.d 25 Zb 0xb0d9912850f0920051239021218980c881a111ba01c021e19079105290a09088d040811))))))) 0x1844a03878280d05a1c1440c10900230b862050244e1081c0b120620958424018580c1a08237160782685021000993))))
  ⟨⟨⟨⟨⟨⟨w,m2⟩,⟨D,g9⟩⟩,⟨⟨j,c6⟩,⟨b3,e0⟩⟩⟩,⟨⟨⟨y,f7⟩,⟨t,p9⟩⟩,⟨⟨f3,C⟩,⟨d6,r⟩⟩⟩⟩,⟨⟨⟨⟨b6,x⟩,⟨g6,J⟩⟩,⟨⟨u,a1⟩,⟨h6,c1⟩⟩⟩,⟨⟨⟨a9,n⟩,⟨rowX63,I⟩⟩,⟨⟨a0,A⟩,⟨P,c0⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨N,k6⟩,⟨e4,h7⟩⟩,⟨⟨e8,L⟩,⟨a5,d3⟩⟩⟩,⟨⟨⟨h,b0⟩,⟨b4,a4⟩⟩,⟨⟨c5,g0⟩,⟨d5,e7⟩⟩⟩⟩,⟨⟨⟨⟨a7,j0⟩,⟨score62,plusadv12⟩⟩,⟨⟨plusaug125,plusaug199⟩,⟨plusaug26,plusaug29⟩⟩⟩,⟨⟨⟨plusaug30,plushirestZ⟩,⟨pluslorestU,plusmiY⟩⟩,⟨⟨plusplX,plustail2⟩,⟨plustail75,⟨plusuu0,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part1 {k l s a d o z i b yy R H T v g m xr zz rA restZ:ℤ}
 (w:0≤ i)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (f:0≤ yy)
 (g6:0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (e8:0≤ l+o+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestZ:0≤ restZ)
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0))
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.YcC k l s a d o z i b yy R H T v g m xr zz rA restZ)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YO (YT (Y7 (Y9 XAw (Y0 XaE XaR)) (Y1 XCs (YR XbV (YW (Yd (Yc Xa (Yb Xso Xw))) XfL)))) (YG (YY XAA (YM XC (YQ Xli XaK))) (YC (YD Xx (Yd (Ye Xw0 (Yc Xa (Ya (Yb XsE XN) XaP))))) (YI Xgx (YJ (Yd (Ye (Yc Xa (Yb Xso XcE)) (Yau (Yc Xa (Ya (Yb XgH XN) Xw)) (Yc Xa (Yb (Ya XpK XN) Xw))))) XcF))))) (Yh (YF (Yy (YH (Yd (Yc Xa (Ya XuX Xbu))) (Yd (Yc Xa (Yb XsG Xbu)))) (Yw (Yd (Yc Xa (Ya XFy XG))) (Yd (Yc Xa (Yb XvC XG))))) (YB (Yi XEj XeD) (Yl XaL (Yj (Yd (Yc Xa (Ya XsF Xl))) (Yd (Yc Xa XeY)))))) (Yt (Yf (Ys (Yd (Ye (Yc Xa (Ya Xcv Xl)) (Yc Xa (Yb XfP Xl)))) (Yd (Ye (Yc Xa (Ya Xd7 XI)) (Yc Xa (Yb XdV XI))))) (Ym XaH (Yo (Yd (Ye (Yc Xa (Ya (.neg (Ya (Yb XG Xg) XlG)) XaS)) (Yc Xa (Yb (Ya (Yb XG Xg) XlG) Xa)))) Xz))) (Yv (Yz XH (Yd (Yc Xa XLO))) (Yk Xgb (Yg (Yd (Yc Xa (Ya (.neg (Ya XcO (.mulL (-1) (Yb Xa7 Xl)))) Xa))) XuD)))))))
  (.d 28 0x90da038303a41830324485048707 (.d 18 0x181c343418285129e03140a4804c0912213c12c838300078c (.d 15 0xb40f234361e070f10d0a225334062d85c5d0296a0c2840206864a110112212d448898252d070990 (.d 18 0x504060d203868685128a101406185cd058a052402804850f1221144868255070791 (.d 17 0x607921b20382044d0d0a253406385c5028a0c240260489101221144888259070791 (.d 29 (.d 31 0x3040c282088c149013416902903a50a8c3c40f9444304870d 0xc86c3080a03242c181d906101f1440488cd04878a) 0x3426190c0181eb90d830232d050244a110181c2e41008603a180904442a1048941c29020910))))))
  ⟨⟨⟨⟨⟨w,j⟩,⟨c6,e0⟩⟩,⟨⟨y,f7⟩,⟨p9,⟨f3,C⟩⟩⟩⟩,⟨⟨⟨r,b6⟩,⟨f,⟨g6,J⟩⟩⟩,⟨⟨u,a1⟩,⟨c1,⟨a9,n⟩⟩⟩⟩⟩,⟨⟨⟨⟨I,a0⟩,⟨k6,e4⟩⟩,⟨⟨e8,L⟩,⟨p7,⟨b4,a4⟩⟩⟩⟩,⟨⟨⟨a7,j0⟩,⟨plusaug14,⟨plusaug198,plusaug26⟩⟩⟩,⟨⟨plusaug29,plushirestZ⟩,⟨pluslorestZ,⟨plustail75,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part2 {k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr)
 (e8:0≤ l+o+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (d5:0≤ 2-d∨0≤ -3+d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0))
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycr k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Ym (YD (YR XBF (YY XKl (YQ XjW XsV))) (YF (YO (YI (YC X1 XC) (YJ Xli XaK)) (Yy (YH Xx Xde) (Yw XO X9))) (Yj (YB (Yi Xe3 XcF) (Yl XfE Xb0)) (Ys XIy (Yf Xdb Xrd))))) (YL (Yn (Yv (Yt (Yo Xlm Xln) (Yz XEj XeD)) (Yg (Yk XaL XiQ) (Yx Xq8 Xey))) (Yu (Yp (Yr (Yd (Yc Xa (Yb XD Xk))) Xyc) (Yq Xdc (Yd (Ye Xmj (Yc Xa XnU))))) (YE (YA Xjw XDh) (YK (Yd (Ye (Yc Xa (Ya Xcv Xk)) (Yc Xa (Yb XfP Xk)))) Xxv)))) (Y3 (YU (YN (YP Xe6 XaU) (YS Xxp (Yd (Ye (Yc Xa (Ya (.neg Xn5) XaS)) (Yc Xa (Yb Xn5 Xa)))))) (YZ (YV (Yd (Ye (Yc Xa (Ya (.neg Xn5) Xa)) (Yc Xa (Yb Xn5 Xah)))) Xz) XJR)) (Yaa (Y6 (Y5 Xm3 XdR) (Y8 Xaw Xx7)) (Yac (Yab Xxz (Yd (Yc Xa (Ya (.neg (Ya (Yb Xk Xc) Xi)) Xa)))) (Yae (Yd (Yc Xa (Ya (.neg (Ya XcO (.mulL (-1) (Yb Xa7 Xk)))) Xa))) XuD)))))))
  (.d 54 (.d 50 (.d 24 0x90e078484444121b4d14868a0447c12070710928404440221e240c080c8806c22370d1e8a8bc74267a0005040895 (.d 24 0x291493140307071f0303b70807048d02130f120c12190c1b131b931ea50985000810 0x131129148307071f0303b70807048d02130f120c12190c1b131ba5098500080f)) (.d 25 (.d 24 0x121c0f090c06424365a291d14088f8340e221f0b108682514220a2611101206040642238111e068f4345e2a132d000896 (.d 24 0xc380b0584424340c80c36851497450251f02c2c050385c4235048244c0510104086c0c0206c5d1ea342611000914 0x2c166e064211490a280b47c058580f0390a1f00c481b8258f0889e0416030420c8481b10a38214786e84c15000993)) (.d 44 (.d 42 0xee0b0ec36348a509140b23e1dc2c840a875028e82c0344806844ad1a0a0362c41a8484c55040990 (.d 23 (.d 45 0x9a020642413064610da602d0447c0785880152c20513418600b04110bc2110644c04854a10083a346c47a8c82829040994 (.d 24 0xc38210903436701692450191f1805469038743e141607c42710881440880c07064301b074701d1e0747a4906a642611040916 (.d 24 Zd 0x35110b4362c168482e2d140947c370b1a40a581601c420d0881c4c540c1c468181b1841a41053542641040913))) 0xb058b01060c8b0d900b8303101527028d06110f941631089019111c111e210509040811)) (.d 42 (.d 49 0x1f0e01c343d092045291140c47c901505c4a1d03830581f109d4124d020f062601b0941a55098911 (.d 24 0xb05850e850d9914091f0b0b08151503821605108d0491088b10180c1218901b111e9906a10991000814 (.d 24 0x1d05830e870da5140d1f1d0b24150503890f861603108d0819049310240c16188819181b091ca506a10995000816 0x1f0582404030d0443a040c98450211f08c2c60150c40e041604442290492408600c08062401b1641aa1098913))) (.d 20 (.d 46 0x3a90e013a020034240270647810d94c8141384501a48f8930152ee2051bf40e4bc8857a104a6121109f44c00d854751100f602e3544027088f4445068b95 0xaa438285110464364580a0b84502791f01244a15d038b843e2b310aa942210313154440320170c84022e0190b84702e11e13541a395000b341e135040b16) (.d 46 (.d 49 Ze (.d 45 0xb691100f343a11000c831dc3608800a250a05a220103028a45009911f039a41809ad0381508580fdd10802a4481e7d04a986422039113078bc400ea10089718629e511e8d15 (.d 23 (.d 24 0xe1c1b090486d505a6228111f200a9440e3a1f15108c82554221a20041732060706440361d1c0e8f0c41aba131d000896 (.d 24 Zd Zf)) 0x31f0585d0100d0d2951114b0e82e0ca7514b4c0b8dd1f0d3038181614b1081f121a30481f0895302294188c81b0a5068a13))) (.d 43 (.d 48 0x1050815102b143e18851088a03106020c851c0a3c147a2834907878e (.d 48 0x470e0150d8980a079140311f0781500912829038ad0f85f10a610880d1308d1006417130180ac190ad1c0ad1e0451e86906839001f107871040a17 (.d 48 (.d 24 0xf87033090121b0a450088f8381509a1f0644280844051307a200b05c420604c1909a38134780a8f4290681a13294003683c41040996 (.d 24 Zd (.d 23 0xd43408c190840a00905c184500423e1b8151d40ac7443e10a215b9088888101a05c0c01808c180e80c81006c3a2381d11e0248f46a41a0820013d040a97 0xa0c89050282e2628071f0c0a8d056561f1310bf84444061a04120c120c0a86418362b1c158f0641a1a001f040895))) (.d 23 0x943836808130901a1b0b02e0c8180d1f1082a440561881c850f8aa096c4220989849100602e1e402420c0841910a3821478448341d078997 0x5059c0430d082f415305650fb422902105c618106451c14787069c003040711)))) (.d 49 (.d 45 0x24d0e01b2022c44440360640890d806c140e005a1c089c5a11f00e2254ac056069884c19048ba2110ba44c0968808410200382e3004021b60c45ed098b95 (.d 59 0x130d1244430168c450291f02c4a28159040e3d04a14082d1a1406c241d9441aa909890f (.d 51 (.d 24 0x30e0a120c3660b4d140a3e4056681c310842e503020c481b0c3b141aa84d1000791 (.d 24 Zd 0x388831f202b0c1898403048a041c3c306061988361c6e684c300078e)) 0x16870390103e12124440e0640e0a0da280f47c0a89469038da1f19412a284451020b0311b0660e8d0781b0da381b4782a834b5098996))) (.d 24 0x14382a12050d8c8a0247c402b06160888464224a2016172006070622036191e848344426d20019040893 (.d 24 Zd 0x2404250d18444110e81032020a0847c101604c42d1020e05c600c08062401b1641a9d09a240031040912)))))))))) (.d 50 (.d 45 0x30e00612284440186d81149202d034502e8f80712a8a100144052810a10f140322e46a5c0d8a11b93a3d0541a348bcb9098995 (.d 20 0x5b0e0b61b2d0280a8a478168f2280a47c8c81467038b6210bc125a880071188a353206c2e8343d098991 (.d 24 Zg (.d 24 Zh (.d 23 Zf (.d 46 0xc1630d945220b8c1c902b420904905c50f106451b870c 0xa1a251101051245208178d1f018855420520408170e87890303832191a8c0d8746e8a1305040892)))))) (.d 25 (.d 45 0x9090b03205148b05a1d140647c1d0f83c420504a342207130c4081c190b06c1d1c074782d1e8541a21178913 (.d 23 (.d 24 Zg (.d 24 Zh 0x880c8405a060b98450211f01c2c1d039443e091088412f1088142a41021803050191046a041b14470511e0741ac1098915)) 0x541601848780c832290502e2a8a01d1f012071543e018840512062094042212810541903235154702a8f051098993)) (.d 42 (.d 44 0xee0b0ec36348a509140b23e1dc2c840a875028e82c0344806844ad1a0a2352c41a8484c55040990 0x1f0d0d45285140b47c84150ac0e3c1601c48c30481c22b3020a46a5c1b1641a8509890f) (.d 20 0xd90e0d90d9a00a0c5140491f05c152f9028c9038410f8d31080912085049bd0880b131b1100401923c1b0411c0411e0e11e8ad0692d078a16 (.d 46 (.d 49 Ze (.d 45 0x690103a2202c3a1a064290d834146f05a108a0291f0a205064181281c2f1082a097c4220589851100c8313406cee8f429178995 (.d 23 (.d 24 Zg (.d 24 Zd Zf)) 0x6560b0e90108488852c3a0e81939e0b8c68a03747c3320718d0f8a588407c482e6094c308891810a50623183206b1a0648d46347031a3c153068a96))) (.d 58 (.d 43 0x424040a30d0210320420a02145002d1f0e705480c1590843e04310801c48c67088b0c08144171080640291a85906c4211c1084783710680141423b040b16 (.d 45 0xc10e00382c334040221a3fd110330640d8286682d1f1138d88f80fc4aad02b259088458986044064a041a0170788050b06c28a3d20d098a95 (.d 51 (.d 24 Zg (.d 24 Zd 0xa1a251101874347c902b0310aa840a408102e1d0f1206070663235181b0e8dc10748a1305040892)) 0x1a4042150d1a84440340c8068281a1140b047c1a10f806c4206112150422bf10210a05c1a0198a046a6281b0684701a11e1ae41a04105203426371040b16))) 0xaec38099011b3424361110130320260a1444502d11f02344a2d90394443e4391082d44876d04bf94221050214406440d1a1444705741d1444784a5068b16)))))))
  ⟨⟨⟨⟨⟨w,⟨m2,D⟩⟩,⟨⟨g9,j⟩,⟨c6,b3⟩⟩⟩,⟨⟨⟨e0,y⟩,⟨f7,t⟩⟩,⟨⟨C,d6⟩,⟨r,b6⟩⟩⟩⟩,⟨⟨⟨⟨x,f⟩,⟨g6,J⟩⟩,⟨⟨u,a1⟩,⟨h6,c1⟩⟩⟩,⟨⟨⟨a9,n⟩,⟨rowX63,I⟩⟩,⟨⟨a0,A⟩,⟨P,k6⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨e4,h7⟩,⟨e8,L⟩⟩,⟨⟨p7,f4⟩,⟨d3,h⟩⟩⟩,⟨⟨⟨b0,b4⟩,⟨a4,c5⟩⟩,⟨⟨d5,e7⟩,⟨a7,j0⟩⟩⟩⟩,⟨⟨⟨⟨score62,plusadv12⟩,⟨plusaug125,plusaug198⟩⟩,⟨⟨plusaug199,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩⟩,⟨⟨⟨plushirestZ,pluslorestU⟩,⟨pluslorestZ,plusmiY⟩⟩,⟨⟨plusplX,plustail2⟩,⟨plustail75,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part3 {k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr)
 (e8:0≤ l+o+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (d5:0≤ 2-d∨0≤ -3+d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0))
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycr k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yo (YC (YW XiD (YM (YX XwY Xhj) (YG XfW (YD XaV X1)))) (Yi (YH (YJ (YI XC Xli) (YO XaK Xx)) (Yw (Yy Xde XO) (YF X9 Xe3))) (Yh (Yl XBo (Yj Xb0 Xcc)) (Yf (Ys XeC Xdb) (Ym Xrd Xlm))))) (YP (Yr (Yk (Yz (Yt XbK XEj) (Yv XeD XaL)) (Yx (Yg Xd0 XiQ) (Yn Xq8 Xey))) (YA (Yq (Yp (Yd (Yc Xa (Yb XD Xk))) Xyc) (Yu Xdc (Yd (Ye Xmj (Yc Xa XnU))))) (YK (YE Xjw XDh) (YL (Yd (Ye (Yc Xa (Ya Xcv Xk)) (Yc Xa (Yb XfP Xk)))) Xxv)))) (Y5 (YV (YS (YN Xe6 XaU) (YU Xxp (Yd (Ye (Yc Xa (Ya (.neg Xn5) XaS)) (Yc Xa (Yb Xn5 Xa)))))) (Y2 (YZ (Yd (Ye (Yc Xa (Ya (.neg Xn5) Xa)) (Yc Xa (Yb Xn5 Xah)))) Xz) (Y3 XH X8))) (Yab (Y8 (Y6 Xm3 XdR) (Yaa Xaw Xx7)) (Yae (Yac Xxz (Yd (Yc Xa (Ya (.neg (Ya (Yb Xk Xc) Xi)) Xa)))) (Yaf (Yd (Yc Xa (Ya (.neg (Ya XcO (.mulL (-1) (Yb Xa7 Xk)))) Xa))) XuD)))))))
  (.d 46 (.d 50 (.d 51 0x2d0904a2206436960b831148320e0847e1081443108320a0d4120389c090a862201e43c0488c78198f2385747c2a8341d000995 (.d 43 0x1f0e09424050da54541c1718452291f9f0560d13044425104854220b138244029020f0640518094261d078913 (.d 47 (.d 25 0xf0e1920c80d0d852170bb148511f86a15815061170f807128a104bc50880f13853020181781c19116199171c9171e8611f01b180c9098a16 0x890e065010490904e0c8a90d89017039030311f8d015a09028610605d038d10fa7104b190880d1381b0a95017910190d0198d11c8d11e8911f079180a18) (.d 44 (.d 20 0x3f0d8b78281c51482a47e42c1580144c8641605440e1c50f8be44201112a6f42201b1388ac401ae178710661c51c87147a42d1f16fc1a229040b15 (.d 49 0x1050815902c143e18851088a03106220cc51c8a3d147c2834907878e (.d 25 0x106485642c30fb84486663931e8688 (.d 55 (.d 24 0x410902c3639148547e4c158543e4310ac422031393c403a17ad03014198606e151c8547a711f0e41a2509b74005d040915 (.d 49 0xb61b3080a12c8a43847e4602b02d1304487ccb442bc211025139778808e85ec2031088198500dc224721123d4011f100834704008820f2f5040a96 (.d 24 0x30920acc4281851f0685 (.d 49 Zi (.d 23 0x4a1c2440409848250d9e82e1602e3c8180d1f8482b400581287d850882627394404e0bc7900a103112064120cc251c84a3d3d47c40834a9000998 Zj))))) 0x4ba1c1484042588882900c81d61b0520286180b81091485423f01344c36087dce108822a27157c4008081038a1786c20112e0643600cca601b8d82391b047a33c8f81b5040b98)))) 0x670e1bd110030d8a0170a1140d91f815132f8161b1048cd0886713813101810200e17981008cc190190691d098cd078a13)))) 0xd90588d4441090e96905c1611488a47e0d90b03a40e27b1080244a53504a7c4221731390a408781008840641cd1a9c147c37d068b13) (.d 24 0x14546171c5231f9c0e304940860c146c506b426300070c (.d 24 0x5058612245440b8d148a3f142c281c3109a101412481100c1236147c48355098791 (.d 20 0x14161d1109028441711452251f8142c4d038ac42310483422071392408540c0d46a191b1841aa5098912 (.d 23 0xd444160a0b05c120b8b452251f82c2c410387442310483422071392408540c0a46a191b1841aa9098912 (.d 50 (.d 51 (.d 55 0x131129150307071f8303b70807048d02130f120c12198c1b931c25098500080f (.d 47 0xc1630d945420b8c1c902b420904905e50f106651c070c 0xa1a251101051245408178d1f818855420520408178e87890303833191b0c0dc74708a1305040892)) (.d 43 (.d 47 (.d 45 0x2821c169090c486c10454072240c1148208fc2842cd32050c10f8ed0b4184421420a011129288444d85e500320c0198288d4304721823d011040a96 (.d 55 0x1f0e01c343d092045491148c47e901585c4c1d038305a1f109d4124d020f064601b8941a55098911 (.d 59 0x248681b0e982291047e600ac51039202d06c4202895750480a116340834060611b1f8370d0765a834f5098992 Zk))) 0x1870430d00a121f454968a4651fa582b00c42078940f08b16042105e020c8591b18a0d4a426648005f040992) (.d 47 (.d 25 0xf0e01d059800c8090d80e0a09d148351f86815831061050f8051286904b110883502010178440c01c19104198491b1051c9051e8e1098a16 0xa61c11c041e8482c0c8b61b05828098189015ad60502c4c3683035039221f5f412d8844b4179483224066488e4911e8994) (.d 59 (.d 60 0x1510d023424325110d105c511148be47e4b90387343e0e71081944a5a10499f42205b13a4f4081cc1991a46a1cd1c8a80781cd1e9c241a9ad098b15 (.d 49 0x4f0e8090d9580a38017241148c11f940159a71080d128fd0480d08ab101925021380c2b0189211b09c1d8101e21d06bad09885000a15 (.d 49 0xe1d0c43648050f417042290347e6a0aca90291207264420284403138102f07030900c4091b0183b1a0781083439000994 (.d 52 (.d 44 (.d 25 0x106485642c30fb84486663931e8688 (.d 49 Zi Zj)) (.d 55 0x388831fa02c0c1898403048a041c3c306061a08371c70684c300078e 0xa1a251101874347e902c0310aa840a408102f1d0f1206070683236181b8e8e010768a1305040892)) 0xb50e1e7091291113d148cd1f8110b0b10393d0f933108110504912a3504bfd08831020a9009681913c1a14d1a93d1c93d1e98d068a15)))) Zk)))) 0x9f05984444b0e9e82e211f8942c290392c4203128ac1203088dc08340c25064131a8c46c5b068911))))))
  ⟨⟨⟨⟨⟨⟨w,m2⟩,⟨D,g9⟩⟩,⟨⟨j,c6⟩,⟨b3,e0⟩⟩⟩,⟨⟨⟨y,f7⟩,⟨f3,C⟩⟩,⟨⟨d6,r⟩,⟨b6,x⟩⟩⟩⟩,⟨⟨⟨⟨f,g6⟩,⟨J,u⟩⟩,⟨⟨a1,h6⟩,⟨c1,a9⟩⟩⟩,⟨⟨⟨n,rowX63⟩,⟨I,a0⟩⟩,⟨⟨A,P⟩,⟨k6,e4⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨h7,e8⟩,⟨L,p7⟩⟩,⟨⟨a5,f4⟩,⟨d3,h⟩⟩⟩,⟨⟨⟨b0,b4⟩,⟨a4,c5⟩⟩,⟨⟨d5,e7⟩,⟨a7,j0⟩⟩⟩⟩,⟨⟨⟨⟨score62,plusadv12⟩,⟨plusaug125,plusaug198⟩⟩,⟨⟨plusaug199,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩⟩,⟨⟨⟨plushirestZ,pluslorestU⟩,⟨pluslorestZ,plusmiY⟩⟩,⟨⟨plusplX,plustail2⟩,⟨plustail75,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part4 {k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (e8:0≤ l+o+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (d5:0≤ 2-d∨0≤ -3+d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0))
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 rcases h7 with h7|h7;exact tree72fourU_part2 w m2 D g9 j c6 b3 e0 y f7 t C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P k6 e4 h7 e8 L p7 f4 d3 h b0 b4 a4 c5 d5 e7 a7 j0 score62 plusadv12 plusaug125 plusaug198 plusaug199 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 bad62;exact tree72fourU_part3 w m2 D g9 j c6 b3 e0 y f7 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 d5 e7 a7 j0 score62 plusadv12 plusaug125 plusaug198 plusaug199 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 bad62

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part5 {k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (e8:0≤ l+o+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d∨0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (d5:0≤ 2-d∨0≤ -3+d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0))
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 rcases a4 with a4|a4;exact tree72fourU_part1 w j c6 e0 y f7 p9 f3 C r b6 f g6 J u a1 c1 a9 n I a0 k6 e4 e8 L p7 b4 a4 a7 j0 plusaug14 plusaug198 plusaug26 plusaug29 plushirestZ pluslorestZ plustail75 bad62;exact tree72fourU_part4 w m2 D g9 j c6 b3 e0 y f7 t f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 d5 e7 a7 j0 score62 plusadv12 plusaug125 plusaug198 plusaug199 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 bad62

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part6 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (e8:0≤ l+o+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d∨0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (d5:0≤ 2-d∨0≤ -3+d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0))
 (plusuu0:0≤ -uu∨0≤ uu-4)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 rcases g6 with g6|g6;exact tree72fourU_part0 w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x g6 J u a1 h6 c1 a9 n rowX63 I a0 A P c0 N k6 e4 h7 e8 L a5 d3 h b0 b4 a4 c5 g0 d5 e7 a7 j0 score62 plusadv12 plusaug125 plusaug199 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU plusmiY plusplX plustail2 plustail75 plusuu0 bad62;exact tree72fourU_part5 w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 d5 e7 a7 j0 score62 plusadv12 plusaug125 plusaug14 plusaug198 plusaug199 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 bad62

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part7 {k s a d o z i b yy R H T v g m xr uu zz rA restU restZ:ℤ}
 (w:0≤ i)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (u:0≤ k+3*i+T)
 (c1:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (e8:0≤ -2*yy-2*R+2*T+2*g)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d∨0≤ d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0))
 (plusuu0:0≤ -uu∨0≤ uu-4)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.YcB k s a d o z i b yy R H T v g m xr uu zz rA restU restZ)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YH (YX (Y4 (Y9 (Yad Xa0 Xrv) (Y0 (Yd (Yc Xa (Yb Xr6 Xd))) (Y7 XaN Xm7))) (YR (Y1 Xpe X1) (YW (Yd (Yc Xa (Yb Xsn Xv))) (YT Xm0 Xlk)))) (YD (YM (YY (Yd (Yc Xa (Ya (Ya (Yb Xgj X0) XeU) XB))) XeF) (YQ Xdl (YG (Yd (Ye Xev Xep)) Xuf))) (YI (YC (Yd (Yc Xa (Ya (Ya (Ya Xbv Xaa) XaF) Xv))) (Yd (Ye (Yc Xa Xet) (Ye (Yc Xa (Yb (Yb Xet Xal) XK)) (Yc Xa (Yb (Yb Xet XR) XE)))))) (YJ (Yd (Yc Xa (Ya (Yb (Ya (Ya XaB Xbv) XaF) Xat) XaP))) (YO (Yd (Yc Xa (Yb (Ya (Yb Xsb XaF) Xat) XaP))) (Yd (Yc Xa (Ya Xvf XI)))))))) (Yf (YB (Yw (Yy (Yd (Yc Xa (Yb (Ya (Ya (Yb (Ya Xgj Xt) XaJ) XR) XM) XI))) (Yd (Yc Xa (Ya XFx XG)))) (YF (Yd (Yc Xa (Yb XGI XG))) (Yi (Yd (Yc Xa (Ya (Ya (Yb (.mulL (-2) Xal) XaJ) XaT) XM))) (Yd (Yc Xa (Ya (Ya (Ya (Yb (Ya (Yb (Ya (Ya (Yb Xpj (.mulL 22 XQ)) XhE) Xfw) XuQ) (.mulL 58 XB)) XeX) Xal) XaJ) XdT)))))) (Yj (Yl (Yd (Yc Xa (Ya XvL Xl))) Xke) (Yh (Yd (Ye (Yc Xa (Ya Xn2 Xw)) (Yc Xa (Yb XlR Xw)))) (Ys (Yd (Yc Xa (Ya (Ya (Ya (Ya (Ya Xzk XS) Xp) Xq) XlD) Xb))) XmV)))) (Yv (Yo (Ym (Yd (Ye (Yc Xa (Ya (.neg (Ya (Yb XG Xk) (.mulL (-2) (Yb XE Xal)))) XaS)) (Yc Xa (Yb (Ya (Yb XG Xk) (.mulL (-2) (Yb XE Xal))) Xa)))) X3) (Yt Xz (Yz (Yd (Ye Xqz Xhn)) (Yd (Yc Xa (Yb XD Xk)))))) (Yx (Yk Xgb (Yg Xi2 (Yd (Yc Xa (Ya (.neg (Ya XzC Xg)) Xa))))) (Yn (Yd (Yc Xa (Ya (.neg (Ya (Yb XE Xal) (.mulL (-1) (Yb XLZ Xl)))) Xa))) (Yr (Yd (Ye XcU (Yc Xa (Yb XI XD)))) (Yd (Yah (Ya (Ya (Yb (Ya (Ya (Yb (Ya (Ya (Yb Xg7 Xdr) Xg3) Xfw) X2) Xbc) (.mulL 19 XB)) Xbk) Xs) Xdm) Xa)))))))))
  (.d 30 (.d 16 0x2e4107e21917d050a88a0c940620e173b50600a8606d40a47a011e50a91c0402e40c3c81e201100f2888fc44ca62095d5070a93 (.d 16 0xe190c1418a0301a60c0c0a280470a8c10143a30785100e221c4c4824d070790 0xd0c850505140501870ba506050289008d0a8c08090e8c0f09100d110d13110499070811)) (.d 33 (.d 26 (.d 13 0x80d0c0e8068c0c5048705 0xc0683078a03242c181d806901e143e4890d04878a) (.d 39 0xa08760d1d86464506213330b948300c302a0527008281880427626301387871041c3a0037058892 (.d 13 0x70820350a21219164503983c1d0197a17194180686095029b00d1d402378185010a12260d04e7282465070992 (.d 16 0x1104090a190c891407079501850b89029006910098080b031010991308139904a1070d000812 (.d 16 0x9040a14343228a07078a030c2e28305029201302018188109a26104e68251070791 0x9040a14343228a07078a03242e28305029201302018188109a26104e68251070791))))) (.d 27 (.d 26 0x3040309200d090503078901040d890f99048902080a (.d 13 0x406080e3090d0069084322c2281df078dc80871036452170310c0180340940c5321f14110210898b04127e20e139020a92 0x7704076121a0348486459140ee0f1d4043a06c850b81a180301a5687c5110212262c4128483855020991)) (.d 13 0x670405f088b10c859140210b0bc0d8a10b84d060050c18d0289006a1500867030200f09110214108211182112891130d1048590e0a15 0x1b040ae11424322c8a0550186a162b0364285c0d0c3da051d01ae68041b030681e1444090084351186a253544c72824d5070995))))
  ⟨⟨⟨⟨⟨w,j⟩,⟨c6,⟨e0,y⟩⟩⟩,⟨⟨f7,p9⟩,⟨f3,⟨C,r⟩⟩⟩⟩,⟨⟨⟨b6,x⟩,⟨f,⟨g6,u⟩⟩⟩,⟨⟨c1,n⟩,⟨I,⟨a0,c0⟩⟩⟩⟩⟩,⟨⟨⟨⟨N,k6⟩,⟨e4,⟨e8,f4⟩⟩⟩,⟨⟨b4,a4⟩,⟨e7,⟨score62,plusaug14⟩⟩⟩⟩,⟨⟨⟨plusaug198,plusaug26⟩,⟨plusaug29,⟨plusaug30,plushirestZ⟩⟩⟩,⟨⟨pluslorestU,⟨pluslorestZ,plustail2⟩⟩,⟨plustail75,⟨plusuu0,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part8 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (e8:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d∨0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (d5:0≤ 2-d∨0≤ -3+d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0))
 (plusuu0:0≤ -uu∨0≤ uu-4)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 rcases e8 with e8|e8;exact tree72fourU_part6 w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P c0 N k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 g0 d5 e7 a7 j0 score62 plusadv12 plusaug125 plusaug14 plusaug198 plusaug199 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 plusuu0 bad62;exact tree72fourU_part7 w j c6 e0 y f7 p9 f3 C r b6 x f g6 u c1 n I a0 c0 N k6 e4 e8 f4 b4 a4 e7 score62 plusaug14 plusaug198 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU pluslorestZ plustail2 plustail75 plusuu0 bad62

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part9 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (C:0≤ k+2*i-m)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -uu+zz∨0≤ -yr+zz)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d∨0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ (g-yy+(-1)*(R-T-rA))-(8))
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycx k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yh (YG (YR (Y0 XsN XwH) (YX XKh (YM (YY XaX Xaz) Xqd))) (Yy (YI (YD X1 (YC XC XbY)) (YO (YJ XaK Xx) (YH Xde X9))) (Yi (Yw XcF (YF Xb0 Xcc)) (Yl (YB XeC XgY) (Yj Xda Xhy))))) (Yq (Yv (Ym (Ys Xe5 (Yf XqJ XeD)) (Yt (Yo XaL Xd0) (Yz XiQ Xq8))) (Yx (Yk Xey (Yg Xyy Xue)) (Yr (Yn Xaf (Yd (Ye Xjk (Yc Xa (Ya XX Xi))))) (Yp (Yd (Ye (Yc Xa (Ya Xen Xi)) (Yc Xa XnH))) XDh)))) (YN (YE (Yu (Yd (Ye (Yc Xa (Ya Xcv Xi)) (Yc Xa (Yb XfP Xi)))) (YA Xxv Xe6)) (YL (YK Xxp XaH) (YP (Yd (Ye (Yc Xa (Ya (.neg Xn6) XaS)) (Yc Xa (Yb Xn6 Xa)))) Xz))) (YZ (YU Xqt (YV XEN Xaw)) (Y3 (Y2 Xxz (Yd (Yc Xa (Ya (.neg (Ya (Yb Xi Xe) Xc)) Xa)))) (Y5 (Yd (Yc Xa (Yb (Ya XcO (.mulL (-1) XnH)) Xah))) XuD)))))))
  (.d 29 0x31230ca0eb0db1b8605 (.d 16 (.d 47 0x2f0c06241618d0f00444018d1205a41a0991c01703a83d0780244212d040ff02001f118364062150d0624142701789c46618d1b8af418005000b15 0xda185d105adc8791c44803a0d2711c1558503603a4421b031109bc8211c0200da233f1019938285205e292341491b2dc8dd694181822c169000a96) (.d 28 (.d 47 (.d 40 0x342180d9058a4844ea43c1a2173a9120d7834684701b2141a00e84b818a441e412083a81402c88c680380821f1a0178d08cd36c181122c023000a96 (.d 45 0x34c30698452d0f07a174b44846834651c052040840cd283c89040f0281e0381287d2c1687a2e20462d28dd4d060993 (.d 19 0x2310c0f10f12d0ba30098f11233f0280b068511c2300e8d3020ff032310d85d041401433f012580e00d0f8281688918a311b8d7060a15 (.d 21 0x1d0c2d058708990f050b960999120906891c300ea103310d850789041c14080e240a9118b51ba1060d000815 (.d 21 0x12185c16687830b90133448283451c0e14303a2818d0daa0f141040a040e18152462a8dd1060794 Zl))))) 0x104306282c0f08a921e1042e32890951c18a14054440c818e50da2208720201988c800e0d2013905e728d0e51b292374a418088b01d070997) (.d 43 (.d 40 (.d 38 0x50c030583088b0f2a130b120d06891c030a080e8f03090d83040a140c0803119101b1060b160813 0x54300e0b310f0185ce04c6224211c03850a03a521b4104180a140202a23040e1c80d8402320c09160893) (.d 38 (.d 53 (.d 39 (.d 42 0x2c3006160708ab098485426251906888e0503a48271f030a86c0c10381005119480c106ac20c17160893 0x3c0a879128523819c0c7182051018b42b01c3e058b9051808a311686a33830f109098e) Zm) (.d 41 0x305830ba0130906830a09020414891819060903880a (.d 21 Zn (.d 21 0x70b0343c98130a41a051c0a40c12148341e2904084060c0a82462061aa04180d09090f Zl)))) (.d 39 (.d 42 0x54300e0b030b9c098c0546225211c03850a03ac027290da082140202a23040e1c80d8402320c09160893 (.d 21 Zo (.d 21 0x305904c4151c4a31c0c282138c0c7078c10501982a5189418b09070f Zl))) (.d 53 Zm (.d 19 (.d 42 (.d 41 (.d 21 0x14305088c2e902a03a90d8852808240480a886a503870c (.d 21 (.d 50 0x90c1105910f0b0b88098912891c110a100e9902110d8a1489078814180a90190a1a990621090d038814 0xa183c16687890b88132054489051c1e14203ac81090d8429141e6054918b032386a68305090794) Zl)) (.d 21 Zn (.d 21 0xa182416687830b88132054489051c1214203a486ca148a0f641060549189c35341828499000794 Zl))) (.d 21 Zo (.d 21 0x70c0305830f060990151112871c030a0c0e8f030d0d870787040d01920a89180d18930623090813 Zl))) (.d 21 0x1c30d059c3c609904c7120c70c0e9c0cd0d8c10614140660a9462d1b94183000712 (.d 21 0x2c30c82cd0f1413204c689051c0a14503a281950d9a0f141040a090198152462a8dc9060793 Zl))))))) (.d 40 0xbc3013a1618d0f008880634480620d0991c02e074174360122118c1405004007c461d81c349019120ac6141863a0944d000a93 (.d 53 (.d 38 (.d 21 0x3858190f260261441a048e029030241c0a4060f0ac180a82231404180c8483503898e (.d 21 0x70b0343c98130a41a051c0240c0d07818382101848560c0a824628106034242103890f Zl)) (.d 50 (.d 21 0xc2c4878c1316251c7050a060e2a0328569054c191a0c7424f800f03878f (.d 21 0x5858143c30262112868e0941e40284101870ac902a3032061a8c8311424320011038890 Zl)) (.d 21 0xe16190f080982470241c29018f0ac602a2231501908830a41232120d03888e (.d 21 0x70b0d0f0813051c0d07860e210192158c0a8918a819090621048d09080e Zl)))) (.d 21 0x943025088c43c070b8241a111c1203a490d9202009018a856780a88462361a8e41831092640045038912 (.d 21 0x70b0d0f0306851c0d07a10192158c0a8918861a8f061f048d0927000303880f Zl))))))))
  ⟨⟨⟨⟨⟨w,⟨m2,g9⟩⟩,⟨⟨j,c6⟩,⟨b3,e0⟩⟩⟩,⟨⟨y,⟨f7,t⟩⟩,⟨⟨p9,C⟩,⟨r,b6⟩⟩⟩⟩,⟨⟨⟨x,⟨f,g6⟩⟩,⟨⟨J,u⟩,⟨a1,c1⟩⟩⟩,⟨⟨n,⟨I,a0⟩⟩,⟨⟨A,c0⟩,⟨k6,e4⟩⟩⟩⟩⟩,⟨⟨⟨⟨h7,⟨c4,L⟩⟩,⟨⟨p7,a5⟩,⟨f4,d3⟩⟩⟩,⟨⟨h,⟨b0,b4⟩⟩,⟨⟨a4,c5⟩,⟨g0,e7⟩⟩⟩⟩,⟨⟨⟨a7,⟨j0,score62⟩⟩,⟨⟨plusaug125,plusaug14⟩,⟨plusaug198,plusaug26⟩⟩⟩,⟨⟨⟨plusaug29,plusaug30⟩,⟨plushirestZ,pluslorestU⟩⟩,⟨⟨plusplX,plustail2⟩,⟨plustail75,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part10 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -uu+zz∨0≤ -yr+zz)
 (e8:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d∨0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (d5:0≤ 2-d∨0≤ -3+d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0)∨0≤ (g-yy+(-1)*(R-T-rA))-(8))
 (plusuu0:0≤ -uu∨0≤ uu-4)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 rcases plustail75 with plustail75|plustail75;exact tree72fourU_part8 w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P c0 N k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 g0 d5 e7 a7 j0 score62 plusadv12 plusaug125 plusaug14 plusaug198 plusaug199 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 plusuu0 bad62;exact tree72fourU_part9 w m2 g9 j c6 b3 e0 y f7 t p9 C r b6 x f g6 J u a1 c1 n I a0 A c0 k6 e4 h7 c4 L p7 a5 f4 d3 h b0 b4 a4 c5 g0 e7 a7 j0 score62 plusaug125 plusaug14 plusaug198 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU plusplX plustail2 plustail75 bad62

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part11 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -uu+zz∨0≤ -yr+zz)
 (e8:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d∨0≤ d)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestU:0≤ 4-restU)
 (pluslorestZ:0≤ restZ)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ (rA-restZ+restU)-(8))
 (plustail35:0≤ -(yr+(-1)*(uu-restU))+(0)∨0≤ (yr+(-1)*(uu-restU))-(8))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0)∨0≤ (g-yy+(-1)*(R-T-rA))-(8))
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycx k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yf (YD (YR (Y0 XsN XwH) (YY (YT XCK Xqa) (YQ Xob XsV))) (Yw (YJ (YC XC (YI XbY XaK)) (YH (YO Xx Xde) (Yy X9 XcF))) (Yl (Yi (YF Xb0 Xcc) (YB XeC Xdb)) (Yh (Yj XgY Xhx) (Ys Xda Xhy))))) (YE (Yg (Yt (Ym Xe5 (Yo XqJ (Yd (Ye (Yc Xa (Ya (Ya Xfz XJ) XN)) (Yc Xa (Ya (Ya (Yb XkC Xs) XJ) XN)))))) (Yv (Yz XeD XaL) (Yk Xd0 XiQ))) (Yp (Yn (Yx Xq8 Xey) (Yr Xyy Xue)) (Yu (Yq Xaf (Yd (Ye (Yc Xa (Ya Xen Xi)) (Yc Xa XnH)))) (YA (Yd (Ye (Yc Xa (Ya Xcv Xi)) (Yc Xa (Yb XfP Xi)))) Xxv)))) (YV (YP (YK Xe6 (YL Xxp XaH)) (YS (YN (Yd (Ye (Yc Xa (Ya (.neg Xn6) XaS)) (Yc Xa (Yb Xn6 Xa)))) (Yd (Ye (Yc Xa (Ya (.neg Xn6) Xa)) (Yc Xa (Yb Xn6 Xah))))) (YU Xz XH))) (Y5 (Y2 (YZ X8 Xm3) (Y3 X5 Xxz)) (Y8 (Y6 (Yd (Yc Xa (Yb (Ya (Yb Xi Xe) Xc) Xah))) (Yd (Ye (Yc Xa (Ya (.neg (Ya Xl (.mulL (-1) XGa))) Xa)) (Yc Xa (Yb (Ya Xl (.mulL (-1) XGa)) Xah))))) (Yaa (Yd (Ye (Yc Xa (Ya (.neg (Ya XcO (.mulL (-1) XnH))) Xa)) (Yc Xa (Yb (Ya XcO (.mulL (-1) XnH)) Xah)))) XuD)))))))
  (.d 58 (.d 32 (.d 57 (.d 16 (.d 21 (.d 41 0x8148c168080c145068705 (.d 52 (.d 46 0x370c09830dc229221490da00a5244e323b0f1284818d41048101501860544c14482e301a248d9247090390d068895 0x90c310609089910990d9913891d8b0a0d03090420081101a80aa7050817101a191b191c181c9906a5000815) 0xd0c31060d089910990d90149913891d870a0d03090418081101b00aab051119ac1a191b191c181c91068815)) Zp) (.d 21 0x1f0c1f08bd10bd0d951db10319043c082901a80a85112119bd1b3d1c3c1cbc1d3106bd090812 Zp)) 0x30ca868840a3541c8685) 0x21028d546ca3841d0685) (.d 31 0x313b0d20fb0ea1d0605 (.d 16 (.d 41 0x8148c168080c145068705 (.d 49 0x3a8600d060661134442880a505138fa3b3a03e06894b50e9f2084102021898e101a3201034141a0c4351a86a38340742083421168996 0x6d0c2e88316e442b722701d071388ecaac281b01f2210e818890de4108e01006d131f880cc9c14290311491b2dc0e96941a1822d169000a95)) (.d 30 (.d 48 (.d 21 0xc64302e30888d4423190b98c44e57307038476aa1020c9c0cdbd078554100371318c03c3fd0e1bb02a009110ff0603fd1a8ff4702341d1e3c1aec3000b16 (.d 21 0x50c050605088710850b89138907031d850a0d0223078304080f070e0e0a86180519871a871c021d0f0685090f000817 Zq)) (.d 41 0xc0a430a0a06243a182d8081030146448d8d06878a (.d 46 0x12b0c0fd089a5108170ba20149a5138b91d90a0f843129650e971040d00802f1302c0f0950191e1705a1805b1b1a41d02506829168a15 0x1a90c193c18a3110888c2ea311380c40a4811d993c280e90202240c6e10e814448961043840200310106a44c4440f1b04020f4171b80606e11b28c074941068b17))) (.d 44 (.d 42 (.d 41 0x50c030603088b10aa148b138d07091d830a080f8f03090e83040a150c0803131101b1068b168813 0x54300e0c31108185ce0526227211d83850a03e521d4104180a940202a26040f1c80d8402320d09168893) (.d 55 0x61724082819504102a285888c891a9236186e48e0909078c (.d 21 0x7c303e110d108685ca40a060e051d9e07c9c0c7a1d05041e040a404901509198c0dc3c1a1a1227000893 (.d 21 (.d 43 (.d 41 0x43060622107c2ef00a43015862272041c088ec430a0b2041a40c1883c110406015084661e0dda1068991 (.d 19 (.d 52 0x90c1b0619108f0b880990159113a902891d9b0a100f910e890789042901180a901a1c1b9906890909000815 0x90c1b0619108f0b880990159113891d9b0a100fa902110e89078904180a9119b01a1c1b990689090814) 0x2c30c830d1094132052689c51d8a14503e281950e9a0f141040a890198152466a0e89068793)) 0x3060c42415945031d8c283031c1e304140660a8c5e5199c1ab09070f) Zq)))) (.d 42 0xbc3013a1618d1080888c6344e0620e0991d82e07c1743a0122418c1505004007c4c1d81e349019120b06141a63a0944d000a93 (.d 55 (.d 41 (.d 21 0x38581910a60291441c048ec29030241e0a4060f0b0180a822334041a0c8483503898e (.d 21 0x70b0344298148a41c051d8240c0d078183c2101848580c0a824668106834242103890f Zq)) (.d 52 (.d 21 0xc2c4884c1496281c7650a860f2a0328589054c1a1a0d7424f800f03878f (.d 21 0x5858144230292114068ec941e402a4101870b0902a3034061b8c8351424320011038890 Zq)) (.d 21 0xe161910880a42476241e29018f0b0602a2233501a08834a41232120d03888e (.d 21 0x70b0d108814851d8d07860f210192160c0a8919a81a0906a1048d09080e Zq)))) (.d 21 0x943025088c442070b8241c111d9203e490e9202009018a858780a88466361b8e41a31092640045038912 (.d 21 0x70b0d108307051d8d07a10192160c0a8919861b8f069f048d0927000303880f Zq)))))))))
  ⟨⟨⟨⟨⟨w,⟨m2,g9⟩⟩,⟨⟨j,c6⟩,⟨b3,e0⟩⟩⟩,⟨⟨⟨y,f7⟩,⟨t,p9⟩⟩,⟨⟨f3,C⟩,⟨r,b6⟩⟩⟩⟩,⟨⟨⟨f,⟨g6,J⟩⟩,⟨⟨u,a1⟩,⟨c1,n⟩⟩⟩,⟨⟨⟨I,a0⟩,⟨A,P⟩⟩,⟨⟨c0,N⟩,⟨k6,e4⟩⟩⟩⟩⟩,⟨⟨⟨⟨h7,⟨c4,e8⟩⟩,⟨⟨L,p7⟩,⟨a5,f4⟩⟩⟩,⟨⟨⟨d3,h⟩,⟨b0,b4⟩⟩,⟨⟨a4,g0⟩,⟨a7,j0⟩⟩⟩⟩,⟨⟨⟨score62,⟨plusaug125,plusaug14⟩⟩,⟨⟨plusaug198,plusaug199⟩,⟨plusaug26,plusaug29⟩⟩⟩,⟨⟨⟨plusaug30,plushirestU⟩,⟨pluslorestZ,plusplX⟩⟩,⟨⟨plustail2,plustail35⟩,⟨plustail75,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 140000000 in
private theorem tree72fourU {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -uu+zz∨0≤ -yr+zz)
 (e8:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d∨0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (d5:0≤ 2-d∨0≤ -3+d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestU:0≤ 4-restU)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0)∨0≤ (rA-restZ+restU)-(8))
 (plustail35:0≤ -(yr+(-1)*(uu-restU))+(0)∨0≤ (yr+(-1)*(uu-restU))-(8))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0)∨0≤ (g-yy+(-1)*(R-T-rA))-(8))
 (plusuu0:0≤ -uu∨0≤ uu-4):
 0≤6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v:=by
 by_contra! bad62
 rcases plustail2 with plustail2|plustail2;exact tree72fourU_part10 w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P c0 N k6 e4 h7 c4 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 g0 d5 e7 a7 j0 score62 plusadv12 plusaug125 plusaug14 plusaug198 plusaug199 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 plusuu0 bad62;exact tree72fourU_part11 w m2 g9 j c6 b3 e0 y f7 t p9 f3 C r b6 f g6 J u a1 c1 n I a0 A P c0 N k6 e4 h7 c4 e8 L p7 a5 f4 d3 h b0 b4 a4 g0 a7 j0 score62 plusaug125 plusaug14 plusaug198 plusaug199 plusaug26 plusaug29 plusaug30 plushirestU pluslorestZ plusplX plustail2 plustail35 plustail75 bad62

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r72fourU (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .four false (k+4*H) o l a g yy R T v fee):
 0≤6*k-3*s+3*a+6*d-2*o+1*(a%2)+19*i-2*b+2*H+3*v:=by
 have score62:=row62k r pr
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
 refine tree72fourU (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) (restU:=((uu)%8)) (restZ:=((zz)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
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
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tv;omega
 ·clear * - la;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pd;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
