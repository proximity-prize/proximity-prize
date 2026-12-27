import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.TopFour72
set_option linter.all false
set_option Elab.async false
section
open ProximityPrize.SubmissionBinaryLower.IntSum67
private def Za:Proof:=0x241802178c1714140311a50d060b8c0b070a8208870507020500880d
private def Zb:Proof:=0x3060310090e8501050c050c83020911051e8a170b138303120b03188f1b0f1ca21d070811078813
private def Zc:Proof:=0x483044042a182106b48381c26260a40180a8f4a438182e0d140288ca4544c2b2817a881970741a3c65078894
private def Zd:Proof:=0x4a0c090eaf8081430460d55070286424442e3d2617138a0540c48161518998e568740e103b078892
private def Ze:Proof:=0x706090e8b039501030683040910851e8304841705140815900b0702951cae1d050805078812
private def Zf:Proof:=0xd0605039f010b069d07071e8e170f1404158c0b0518931ca21d03081307880f
private def Zg:Proof:=0x506150e8501050c070c8d020d11051e8508851484179c0b0419841a091b151ca41d0b080812
private def Zh:Proof:=0x1c90ea148081542e0902c085020178681703c262210991e8228441605c0b228021118268a41305e042062b80a8220581706e4283a02b080a95
private def Zi:Proof:=0x1d1e868765a1d11472041a0f06619188b05e2d148f444950e87c32090c1902c680a86c2423080341c05060640c35021b4041b000917
private def Zj:Proof:=0x31e10742150c4c31090347078c1a30594123038c08f00070d
private def Zk:Proof:=0x81aa0190a16020e080d040b850a89090906950489031d01080c
private def Zl:Proof:=0x247840d4819042c20544898910841c6034605cd0ab212641a2824d01078f
private def Zm:Proof:=0xd923c11519a6e0c81f44a052220c80e3c406804c3204e181d00b8e8855e2424322114250694a824ea4083a202051008a92
private def Zn:Proof:=0x71e101d0615071307108c0d030c8d09170783069104830387022f00080e
private def Zo:Proof:=0x247810392817900b020541227100d0505c2c2c22114105048202c0c26042100088f
private def Zp:Proof:=0x18f107643941790b085462770a2834c10604501068c
private def Zq:Proof:=0x768f0701cac0321f05e0e0b0071281e222644206080070f9001b27034d285029088fa0d3b408ee8081d008992
private def Zr:Proof:=0xc7841c885431390347078c1a30594123038c08f00070c
private def Zs:Proof:=0x51e10391054289c80d06192424683c506860b24122811900078d
private def Zt:Proof:=0x163c201c810a80c4e122104100187450342a112b07908241c0e26045b00088e
private def Zu:Proof:=0x21da1a8602
private def Zv:Proof:=0x2d478180d890190802f0105805894031105221050400587d040d020170442c76851190885a092d4081880c05008993
private def Zw:Proof:=0x1247838191e05e60160144a05118444208100143e680d0782e1f0b1c422890505410490207c04a7000912
private def Zx:Proof:=0x3711e0340d868064018310561600c8940d444442210301000c87c01c3c3b01b2400d230850264226b204069008a91
private def Zy:Proof:=0x1037446640bc20b8616241c88287018788
private def Zz:Proof:=0x86ee332179850c1c60d3010687
end
section ProofsCompanionQa65
set_option linter.all false
set_option Elab.async false
section UnitCompanionTilt65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65tilt {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (f:0≤ i-b)
 (p:0≤ H)
 (M:0≤ a)
 (q:0≤ a-z)
 (a1:0≤ 1-z)
 (f8:0≤ m)
 (c4:0≤ k+2*i-m)
 (a6:0≤ 1+2*d-o)
 (B:0≤ -a-2*d+3*o+i)
 (b0:0≤ g)
 (L:0≤ yy)
 (h:0≤ -l+2*s-o)
 (y:0≤ k+3*i+T)
 (I:0≤ -2*l+4*i+3*m)
 (d0:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (r:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (n:0≤ -k+2*a+4*R-4*H+2*xr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ 2+2*w)
 (u:0≤ 2+2*w-xr+yr)
 (d9:0≤ -1-w∨0≤ w)
 (old62:0≤ 2*k-2*l+a-z+10*i-b+2*w)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug86:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusaug95:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusde:0≤ -s∨0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusparK:0≤ -k-2∨0≤ k):
 0≤2*k-2*l+1*a-1*z+10*i-2*b+2*w:=by
 by_contra! bad62
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Yct k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YD (YR (Y0 (Yad row68_69 (Y9 row68_7 row68_8)) (Y4 (Y7 row68_4 row68_5) (Y1 row68_17 row68_10))) (YY (YT (YW row68_3 row68_33) (YX row68_26 row68_0)) (YQ (YM row68_35 row68_1) (YG row68_15 row68_19)))) (YF (YO (YI (YC row68_47 row68_95) (YJ row68_29 row68_23)) (Yy (YH row68_453 row68_533) (Yw row68_626 row68_651))) (Yj (YB (Yi row68_12 row68_16) (Yl row68_78 row68_252)) (Ys (Yh row68_588 row68_567) (Yf row68_107 (Yd (Yah (Ya (Yb (Ya (Yb (Ya Xu6 Xcd) Xce) Xgd) Xb8) XM) Xa))))))))
  (.d 15 0x207b0f30b0603 (.d 25 0xc103010c26303a43c5032c00502941670b2032301870c (.d 16 0x20ca080602 (.d 27 0x20ca0d8602 (.d 29 (.d 26 (.d 21 (.d 28 0x30f0815142ca85c80c841a1037207040e8789 (.d 16 0x9050c265021c3c5030c1c9000c0a505942c20d1038808070d 0x309a41230f141650b943040e103a301a020906070b)) 0xc1a61e703205543041d3018687) 0xc1a61330f381943041a20e8687) (.d 15 0xc1a309981eb0f340090b103a3018708 (.d 16 0x30424143098c08303881e90f0c1cb00141670b083a808070d 0xc1a607943c9000c163090c2290094064081428506070c)))))))
  ⟨⟨⟨⟨f,⟨p,M⟩⟩,⟨⟨q,a1⟩,⟨f8,c4⟩⟩⟩,⟨⟨⟨a6,B⟩,⟨b0,L⟩⟩,⟨⟨h,y⟩,⟨I,d0⟩⟩⟩⟩,⟨⟨⟨⟨a9,r⟩,⟨n,j⟩⟩,⟨⟨Q,u⟩,⟨d9,old62⟩⟩⟩,⟨⟨⟨plusaug26,plusaug29⟩,⟨plusaug86,plusaug95⟩⟩,⟨⟨plusde,plusintO2⟩,⟨plusparK,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65tilt (r:Cell .tilt o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .tilt k l s a d o i b yy P R H T v):
 0≤2*k-2*l+1*a-1*(a%2)+10*i-2*b+2*w:=by
 have old62:=row_h r pr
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni,nj,nk⟩:=he
 subst zd
 refine tree65tilt (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - na nb nc nd ne nf ni;omega
 ·clear * - na nb nc nd ne nf nj;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - ;omega
 ·clear * - r47;omega
 ·clear * - ;omega
 ·clear * - r32;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionTilt65

section UnitCompanionQa65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65qa {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (a9:0≤ -2*l+4*i+3*m)
 (d4:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (rowX63:0≤ -d∨0≤ -1+d)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug48:0≤ -rC∨0≤ rC-1)
 (plusaug84:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (pluscut4:0≤ (2)-(d)∨0≤ (d)-(3))
 (pluscut8:0≤ (2)-(k-4*g)∨0≤ (k-4*g)-(4))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusqhero29:0≤ (2)-((R-T)-3*(g-yy-rA))∨0≤ ((R-T)-3*(g-yy-rA))-(4))
 (plusqhero30:0≤ (4)-((R-T)-3*(g-yy-rA))∨0≤ ((R-T)-3*(g-yy-rA))-(6))
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA):
 0≤2*k-1*l+1*a+2*d-1*o+9*i-3*b+4*yy+1*T+2*v:=by
 by_contra! bad62
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.YcF k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YB (YM (Y1 (Y0 (Yad row68_6 (Y9 row68_104 row68_7)) (Y7 row68_9 (Y4 row68_8 row68_4))) (YT (YR row68_18 (YW row68_109 row68_105)) (YX row68_2 (YY row68_3 row68_33)))) (YJ (YD (YQ row68_65 (YG row68_0 row68_35)) (YC row68_1 (YI row68_116 row68_709))) (Yy (YO row68_190 (YH row68_129 row68_130)) (YF (Yw row68_135 row68_237) (Yi row68_446 row68_523))))) (Yx (Ym (Yh (Yl row68_60 (Yj row68_223 row68_119)) (Ys row68_73 (Yf row68_496 (Yd (Ye (Yc Xa (Yb Xvz Xf)) (Yc Xa (Ya Xy6 Xf))))))) (Yz (Yo row68_55 (Yt row68_576 row68_497)) (Yk (Yv row68_267 row68_12) (Yg row68_16 row68_31)))) (YA (Yp (Yn row68_716 (Yr (Yd (Ye Xw6 (Yc Xa (Yb Xf Xr)))) row68_112)) (Yq (Yd (Ye XqE (Ye Xep (Ye Xxh (Yc Xa (Yb Xzh Xr)))))) (Yu (Yd (Ye XKH (Yc Xa (Yb Xt XeK)))) (Yd (Ye (Yc Xa (Yb Xu (Yb XF XbA))) (Yc Xa (Yb (Yb XF XbA) XD))))))) (YL (YE row68_293 (YK (Yd (Ye (Yc Xa (Yb Xu XFT)) (Yc Xa (Yb XFT XD)))) (Yd (Ye (Yc Xa (Yb XD XFT)) (Yc Xa (Yb XFT XbG)))))) (YN (YP row68_575 row68_134) (YS row68_332 (Yd (Yah (Ya (Ya (Ya (Yb (Ya (Yb (Ya (Ya Xnv Xcd) X2) Xbc) XrP) Xg4) XaF) Xd3) XM) Xa)))))))))
  (.d 41 0x3122148602 (.d 37 (.d 44 0x1b0503080519090d09020303870583028812a2160918890685040310880e (.d 29 (.d 24 0x241e500e8503005050a4640b0900c320f029504a2c1614462c90682c1011108541c55000910 (.d 22 0x541e500e8283019050502c0b098a464030c84408290104c0a0b0a9304a5118a841a15108541c3d000912 (.d 17 0x3283cf00e83c18164141e0580b080f232014320f044490204a0507c2a88094f118bc20d0a44214838c9000992 (.d 38 (.d 47 0x17078b02c050816c64070c8340e1d0285c2abe12ad04c16161605eb518ad41a23108f41cbf000911 0x2c1e2900834143c0b16c64070c85022270208c0a1f0aac84ab4130505eb518ad41a29108f41cb5000912) (.d 45 0x307860c07190608830583028e1298130e160c168d18b106870403108f00080f (.d 23 (.d 48 0x20ea132183068604 (.d 47 0x51909189018101788168c12a10d020b8c0b070a890785048d00080d (.d 31 0x241e19009a03e21051102c0519324340c08894081e0b88c2a0c129005a0c17ae06009188910 (.d 46 0x3078418203e18c83048411184a40984170a31441a1820700078d (.d 40 Za (.d 43 0xe0f20c18c9434604612a0a0856a31506868a (.d 42 0x9008c0b0519090d04088502020b870a8c1288150815841789188906a100080f 0x19078900860c0c0b0d19190d04088d02070aa4128815041799189906a100080f))))))) 0x203a50d082e4168704)))))) (.d 24 0xac9061d603a0dc0c06341400b080b446406f0933e4340310c80b40808d0384e40a540129684621691087841c515000b11 (.d 23 (.d 43 0x1c418700e8841403080e464e10d0240c090c884081c0b81c0e98128205671189441c61000910 (.d 22 0x120f6418407420c0a0a102c184c519221a1408480830a9825085648c4d000790 (.d 47 0x3b079d418740e8d02c07080ec64e90d00c0c030c84c0e1b0aaa84a1c159a05e75188541ce1000911 0x1d07868048418401d060c02828302c061011192086844080e153012820ac185e423135000891))) 0x8e90617603a0e80c05041422919018c24a290d0084320c40b818c0e0150584640a3c8129144621391085041c3c9000b11)))) (.d 34 0x300a112128603 (.d 29 (.d 24 (.d 41 0x803a10180f050284044640a1203020182c240a3c252014908c5441a22080910888f (.d 41 0x1403a140c08c14291902c24030c82c161302934484612818525118b241a0b040544215070910 0x803a10180f050284044640a1203020182c240a42241e12880a48462a20d0910888f)) (.d 22 (.d 34 0x7078a0c303a206040b06131c6418109010a050c2a2088b1210253462c8345108791 0x707981d1030282840b06131c6418109010a050c2a2088b1210253462c8345108791) (.d 38 (.d 47 0x590782c8284202c046102591901486419c0e1b2050850aa5c8912e04a9602621017a588c52c41a20221191070a91 0x19078d008a0c05050c0b030815190d020902870aad122c12a8130617a918a90689108811) (.d 48 0x20ea132183068604 (.d 44 (.d 32 0x8183c1428505190a122434880c8100a072436182c702ac2c246248347108790 0x905121c202c284c519121a0c0840811010605142a4891612942c246248343108791) (.d 45 0x707860c0719030903028f120e128c130a1608168d18a50683040310880e (.d 23 (.d 47 0x51909189018101788168c128d12210d020b8c0b070a89078504880d (.d 32 0x220f0d00888501c24621a41018682424084020210d82094405a0c2f3018088e (.d 17 (.d 46 0x19079801d0e8301a828240b01210174640c0445102826151d4483a09450130302e2e462e083451108991 0x49079803a0e0c094141c0b01420251903022290203c2a6d121104a0817124629106890f) (.d 41 0x19078900860c0c0b0d19190d04088d02070aa012a4148816041799189906880f (.d 31 (.d 41 0x500940f87050c0b250d0208860b870a831186148c168217a418080d (.d 39 0x200f9505140b09098519210d0902060b901021010b0a8d12241290138816901809188811 (.d 30 0xa01203e185080b321a240620445020817103c28544138429205a10bd8180790 0x681f250510870902c22130d191886834080c17410110078140a26151d1228094205a323105108892))) (.d 46 0x3078418203e18c830484111c483094813082e14628834304078d (.d 40 Za (.d 41 0x19078900860c0c0b0d19190d0408870aa512201288140c14841799189906880f 0x1c1e2804c0b0e32343440447020e154c4880944140c29085e68c4d06878f)))))))) 0x203a50d082e4168704))))))) (.d 24 0xac9061d603a0dc0c06341400b080b446406f0933e4340310c80b40808d0384e40a5411214504a5a11885a4421e1070b11 (.d 44 0x1106100e840c110503080919210d0703890289120812981611188910880e (.d 23 (.d 22 (.d 34 0x707ba0c303a206040b06131c64c8683021202140a18544111624204a68c45108791 0x707981d1030282840b06131c64c8683021202140a1855c111624204a68c45108791) (.d 47 0x6220c3100e85805803c20312326210d0108640b02e056070790282c854ca44865025058160b00bcc446213221141070a92 0x320f0d0094830a03a14180505060580c202a32510d06810240a0e152d1216094185e523109108892)) 0x707a506140e860c07190309210d040b83028f120e128a160d1883040310880f)))))))
  ⟨⟨⟨⟨⟨vb65,⟨I,f⟩⟩,⟨c5,⟨d6,h2⟩⟩⟩,⟨⟨c6,⟨f0,r⟩⟩,⟨d3,⟨a0,h⟩⟩⟩⟩,⟨⟨⟨M,⟨q,u⟩⟩,⟨F,⟨a9,d4⟩⟩⟩,⟨⟨c0,⟨b6,a4⟩⟩,⟨⟨j,a7⟩,⟨e1,Q⟩⟩⟩⟩⟩,⟨⟨⟨⟨d1,⟨c2,g8⟩⟩,⟨a2,⟨P,g2⟩⟩⟩,⟨⟨rowX63,⟨e7,score62⟩⟩,⟨⟨plusaug2,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩⟩⟩,⟨⟨⟨plusaug42,⟨plusaug48,plusaug84⟩⟩,⟨plusboost62,⟨pluscut4,pluscut8⟩⟩⟩,⟨⟨plusintD,⟨plusqhero29,plusqhero30⟩⟩,⟨⟨plusqrr,plusred⟩,⟨plusv1,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65qa (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v):
 0≤2*k-1*l+1*a+2*d-1*o+9*i-3*b+4*yy+1*T+2*v:=by
 have score62:=row62c r pr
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 subst zd
 refine tree65qa (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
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
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ty;omega
 ·clear * - la;omega
 ·clear * - la;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - score62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 na;omega
 ·clear * - r32 r30 na;omega
 ·clear * - r32 r30 na;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 na;omega
 ·clear * - r32 r30 na;omega
 ·clear * - ;omega
 ·clear * - op;omega
 ·clear * - op;omega
 ·clear * - r41 r19 r43 r8;omega
 ·clear * - red;omega
 ·clear * - op;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionQa65
end ProofsCompanionQa65

section ProofsCompanionHb68
set_option linter.all false
set_option Elab.async false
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
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Yct k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Ym (YD (YR (Y0 (Yad row68_11 (Y9 row68_25 row68_7)) (Y4 (Y7 row68_9 row68_8) (Y1 row68_4 row68_18))) (YY (YT (YW row68_5 row68_17) (YX row68_13 row68_10)) (YQ (YM row68_2 row68_3) (YG row68_33 row68_26)))) (YF (YO (YI (YC row68_0 row68_35) (YJ row68_1 row68_20)) (Yy (YH row68_15 row68_19) (Yw row68_47 row68_95))) (Yj (YB (Yi row68_29 row68_14) (Yl row68_24 row68_23)) (Ys (Yh row68_22 row68_28) (Yf row68_37 row68_72))))) (YK (Yx (Yz (Yo row68_43 (Yt row68_454 row68_629)) (Yk (Yv row68_630 row68_181) (Yg row68_209 row68_287))) (Yq (Yr (Yn row68_228 row68_180) (Yp row68_537 row68_124)) (YA (Yu row68_631 row68_117) (YE row68_55 row68_398)))) (Y2 (YS (YP (YL row68_538 row68_534) (YN row68_45 row68_724)) (YV (YU row68_54 (Yd (Ye (Yc Xa (Ya XuV Xy)) XKQ))) (YZ row68_725 row68_489))) (Y8 (Y5 (Y3 row68_61 row68_164) (Y6 row68_12 row68_16)) (Yab (Yaa row68_31 row68_367) (Yac row68_6 (Yd (Yah (Ya (Ya (Yb (Ya (Yb (Ya (Ya (Ya (Yb (Yb Xnv Xbv) Xcd) X2) XW) XgD) XLe) XLh) Xs) Xnf) Xgf) Xa)))))))))
  (.d 46 (.d 52 (.d 58 (.d 31 0x2a8303d1003a1d2440407860450680a040a434078281d110523d0144c3686c0f0a1882e1b03e6289c11030d8342a0744a8f129078996 (.d 48 0xe5c180ee2013b010078605f41a21e0402f0d00e889080600963d05d0e0038982485c0f01f0931381a818074621dc3a1cb078a93 0xdc184b8811901016181541a1786815110e83010c7a2e870aa170e01f02c465589c031281e064b874908f1f3078993)) (.d 22 Zb (.d 22 0x941827100243a5f0101430230681432091105c7a2e170bc4e15030902c15188cc725a1d01c208f078912 0x64181a200d0e888081c30220d070c858283444123d0b0a220b9144e58162c1a148e4a0741e1059078893))) (.d 58 (.d 22 0xbc180a202d0e8a8607c1a2a193b02148881442223d0d08960b8b44ed0160c1a280e9fc784a1041078893 (.d 22 0x1c183880b010a0d0c0818f45088c2e1c4e405841a143a24781841707878f (.d 43 0x3060c4050eac04302144231ea422a171056b13a40c80b146ca1d0c20f078711 (.d 59 0x35060f43a250903404170c0841a170c8b44411108547aa81704856a9139f02c250285068641d09076651e0ac20bd078915 (.d 59 (.d 48 (.d 30 0x116418052200710e8fc8080e42e2c20d1090201c8681c03c0e2215981801c8f400c4c09211046158240582140a2103a061078a93 0x379060348800a448322021510687a8100a4340a01e418180288f400c4c0302e00e1580c89c1940c2b03a0d1078a91) (.d 53 0x3880b01060d206018f45089c2e3c4e405841a943a2c781841707878e (.d 30 (.d 44 0xa0c1c3a980830b882c1408186840f0e210c7a384440b0435287438f03078790 0x30607100d0eaf01050b88160702050d080f0d10871e91088e170f13900b1e1d191e03081b078813) (.d 45 (.d 50 0x14418308800709052180c41a0884c211e812141a422500b85016942271002c280c8401a9403a018769083c4b008993 (.d 50 0x88484c3022040908850ac905a2a054019240d4407622004901888c (.d 50 0xa44183c9100224480350909e40426f0c08741a0910989c47a03f1303cc121030a13705a2901903406a9b81d00d0760c90818e41e25d008b14 0x1841854881210109e181f41a040c0791e832260ac120485029089382d20c0c110c8281ab303a08c003c84121078993))) 0xc106108440007093204040c90b83441a1e10d0f003c1a01807847a031130064120890886405a0c10302806a7e01d001876a471e001c00601078b15)))) 0x1418310143a3092c043068c08505144231ea85cb13a02ca1d087691e0c20f078712))))) (.d 22 Zb (.d 22 0x14183880b01060d0c7a28446170e27202c20d051b163928741841707878f (.d 59 0x4418310e87c24190c0643203020c444111e82422a0172844e700b04068411b144725e1d0787611018a420b1078914 (.d 59 (.d 21 (.d 30 0x2c180e20190ea9808242e1e04090d080786442163d1d08870b83c4e6415180b020d0907406101f078893 0x69060cb1021301063068370d06c0f06b1e809130050885e1705f13855031360a835188041a0151b17e1d193078a12) (.d 21 0x4418310e87c24190c0643221020c444111e82422a0172844e780a9c02c101a1046c511c978741e1d87c0011018a420b1078916 (.d 43 0x5060d0e8909070c070c89020d11051ea8171e15a913bd03200a9c0b041a111b251c151c881d890005018b082d078817 (.d 30 0x5060510090e83090503a501050b850d080f0910851e841704158513880a880b0502951c9a1d021d83000d078816 (.d 53 0x1106171033010f06830d040f0b1e9e1704159f138c0b09188c1a9b1cb21d3f078810 (.d 50 0x5061c403092c043068c3440f0c7a6171c4e40a902c419106ab1ca87421dbc1e3008713 (.d 50 0x4106031100f90e8f7090690107d0c1f1020590d0f9111a80f0791e80513031030800b02118bd8193581a9d91c90e1d0f61d8f7000a9078a16 (.d 50 0xaea0c33a4400d7849c210106ca0d0d24343480785a11e806a260b341226c05825918818a050fb0640f00d53791cb5003a06b87694483c23f008b94 0x30320aa193000604)))))))) 0x3060c4050e8c24b0114145108c7aa172c4e80b146cb1ca87421d8c20f078711)))))) (.d 52 (.d 43 (.d 31 (.d 58 (.d 48 0x47418288085d0688a0404434138200b052e0300447a1086c1d048502e0a4501007c031280a0608068240e811078993 (.d 47 0xa47a991e2a074501a0505e58170545259140144c500f8a43a510d8a4340b0bb241c2d068f4182705014122b040440cf1010916 Zc)) (.d 22 0x6418210e93404110c0441a050c87c1021110747a190d87c12201708450180f8540c3c0b05462181a14472b41d034201d078916 (.d 22 Zd 0x12830243abe02050c11835e41c1222171e8486c985c4e28080f8a818702c2a31241a198e56874061017078894))) (.d 47 (.d 58 0x2a0c0a43aa08081f0b80a0d0a41c148683f040760a0a47a0289805048b02e164502807c3d148782f0440c540e8991e0994 0x350611c875f240409e17051068348381a43402e080e9110a88f405c4c02e09170170b88a06e03e30a29184178a08183a462652394a01d0a95) (.d 48 0x951060914040290c0d641a25d0201b4340ab042e60600951e84a4380ab0484105c1051403603e0511500444a0501781240c0291888b47220d078b15 (.d 58 Zc (.d 22 0x91eb81d1d1c85189017841711150514110e090c140b050829078d0691060b048b04050309010813 (.d 22 Zd 0x74186e02050c0d835441c1e3d090e0b0b85c50122a081786818502c1a31141a118e4e87406101f078893)))))) (.d 58 (.d 31 0xa4182a07650110835e41c2a1a03040a8f40c4c521b0304960b8b450501f0e15940d15074d23c15078893 0x520c1503b2808841aa20e150d01820547a521c031301824b05c5a28280f870ad5074d23c3d078892) (.d 22 Ze (.d 22 Zf 0xd0605039f010b06a907071e8e170f1404158c0b05188c1a131ca21d030807078810)))) (.d 47 (.d 30 (.d 43 (.d 31 (.d 58 (.d 48 0x8aa0c1310e9648080ec2e2b60d1b90201e8681083c19a215a4180328f40dc36076110381701c8a00d83e02a23033148190bc0540c008341cc1d0a96 (.d 51 0x690eae404030c0e41c2902014340b0987c1405111944220180a47a0d0d894220c0f824464415a440c281986068b81d0915 (.d 22 0x1a3d691e1e0e8306818332018060bc34524a223d0e898643430a8160d088f840141a52040d010892 (.d 22 0x5062a1d7404185c50706192408288851ea211205c48a06159229205e681940b2034507438409078795 (.d 44 (.d 55 0x51e941d301b841a0c1988179a1589148d111d0e870c830c1c0b21088b080d070506350311020d0131000815 (.d 55 0x1243a890103c2e30160b408090d0403c31108447a4108848560d148305e25030c02c081984068281b9407409080914 0x190eb101030b8d0211109018091ea108881709140e15851484179d03200b281ba81d09080812)) 0x12874d4041218210704865105822221510898f414220c2e2305838a01c46482b4f030205938741e1013078894))))) (.d 51 0x1410ebdf010310b803068310d011040600f141108a11e811048031180d128870306d188a01981b1b1a91ca661d0a12 (.d 53 (.d 22 Zg (.d 22 Zd (.d 55 0x21ba1d3000603 (.d 55 (.d 44 (.d 59 0x891e87a1d9aa1d1411c8281b8101a13819879188e017830160e114921112e10e8910c8210c1d80b07b090a1080790308702229010a15 (.d 59 (.d 21 Zh (.d 21 Zi 0x1310e83f092f1010590b8f0160b9020450d0880f0e1108511e810170111402914828178f80a8b80b0401a0c81b9911c9161d03e1d83f0000d080a17)) (.d 21 Zh (.d 21 0x891e87a1d9aa1d1411c8281b8101a13819879188e017830160e114921112e10e8910c8210c1d80b0f40a87b090a1080790308702229010a16 0x111e83876361d14472281b8406808178c05809148c442180f1043a0d0d0442e280b0c02a0f0901420150406c0891010915)))) (.d 59 0x911e8720eca907449a390641a0168c40705e7702c01d148c28886f43a186190b50c1a00583942402a111270802c83d2341c2f20b02d030a95 (.d 59 (.d 21 0x70ea701030ba9071c16030d040f0710871e8f088c1709058d141e0a940b061a9e1d050807078813 (.d 21 Zi 0x643a0f0926404090ba841c701602434100f06442191e8c05c21058c450380a9402c181a9e472861d038760f000442019078916)) (.d 21 0x50e8c24b01341c81614145108c7a2170c16314282a80b287421d8c203078711 (.d 21 0x1223d0e41d9520e8934720c83402d1880e0bcee05803a29185110de87430c3216a183400b0e40543942402a111270802c83d2341c2f20b02d030a96 0x50e8c24b01341c816144231e885c3058c5040aa02cb1ca87421d8c203078711))))) (.d 59 0x847a1d0ec5a1d142394806e100d01017822291844440874310c852183802c1d84819088a2100c41a2883047020993 (.d 59 (.d 21 0x1d0605c3a75010142e090680c44151e80c362d088e85c3b140083e0b148285e640a9402c261a8b46cb41b9907415080915 (.d 21 Zi 0x151e83876561d19472381b8205e14170245215140a442180f0e43a0d0d0442e380b0e02a0f09024200507854181d02294040f000917)) 0x27060b43a17091a404050c03c1a2d0505444191e8543634170d450140f834520c179802c1c1a8b46cd81b9e472781d0587619080917)))))) (.d 22 Zg (.d 22 Zd (.d 59 0x1106388746c246202090c188389c086222111e9886c6422601f2114900bd002c6033101aa88e4a874343b11080895 (.d 59 (.d 21 0x3e0c23c3ad5808230b86a0408c34220788f1087a3d0dc22090b813140162302c0c8c054200b02c3536874038403d078994 (.d 21 0x4418e21d1b09188082430620e410218888447a621b19089807c8452402f680aa0058c0662035511c950e86876360011080897 0x2830d0e8a127404185c90712040c342078d108a3d1856681900a9816106aa8e441d083b140018405078796)) 0xd06168743c249a02050b908383c08061a1d050207894421a3d0514820bcb02c18353d1c970e83876161005078895))))))) 0x19060a21d564040885c49020721a104441c8f40513102111005c208a0b00f8942b00c4a308a460179520620068788e429078995) (.d 58 (.d 22 0x2418321d2103a08081c2e0a1a080f08884247a102e09140b0ac1452082f180b06814a074c23c05080893 (.d 22 0x19061943ad10105c2e2d0700c3205110647a39089105c45140385631148c05e640b0740a381a1e074791e06c201d078915 (.d 53 0x510605c8748a40e822020830b86c8381a4341a01e051108348f40144c1902e0c91408f0ac0d4520682f0800b0028142006a3d03a4111e0a95 (.d 59 0x2418421d0b090d81cc404061719070c884247a242b0514820bc802c1605081a940e82876863c09080893 (.d 59 (.d 55 (.d 50 0x2830d0e8612140ee80830b920e0c342078d108a3d242210acc0b1032106a30dd41d043b647818405078796 (.d 50 0x906210e87091101070c1907090c890991110910891e8a1585148417900b1502b019081aa81d061daf1e07000816 (.d 50 0x15060c43a0f090740ea5010442e290704434200f0c442151e8305c0d140c02c1d028e064081a8a86e641d03876811e0142015078917 0x10830810ebf2020c42e1886849050c01e20442208f411088502e0a4500488c3a15806250402c1081448192503a5c4782480041078996))) (.d 55 0xd43ad10105c2e310705c342c0f0d442191e8e4221417054500e158d02c1d028106a181b9e074791e00c2019078914 0x6418350eb4404170b85c342c0f0d442191e8e4221417054500e158d02c1d028106a301b9e074791e00c2019078914)) 0xa0c343a2849d010617241c1868905081e344228f42159816140a20d541d083b547818405078794))))) (.d 22 Ze (.d 22 Zf 0x3418390e8540edd010542e150d0a03c39108747a11088305c0d140585603128402c09188340a6d1ca60741d078914)))) 0x2690606910ea7610101a50b83610702090204bd0d00c30989780f06911e80a51302470485d1088e40170e411403491483481782e10300511885d01a1ac11c96c91e0c16) (.d 43 (.d 30 (.d 58 0x51060c43041068841c050d034100b098203c291e9a4382b048642209119a45448159a05e990306068b81d08478f9078915 0x1d06248080c302a0d0907088682410401e0510888f4843812090908928a80c4a482f0503040d12472883a59078895) 0xb50600e875b440401e18025068768105a4341960801d111760785a47a04a260cb04992844bf05c5fa2823615a7e818c9068bd239169078a95) (.d 30 (.d 58 0x13060381da4040e170b06888680c10401e1510888f40c1212111515040ac0c4a282f0702840d120749e3c39078895 0x4c18090e8ac0e95010342e0b0685434280f06442151e80c4c041701450111506856101780c0a551c9f87435078914) (.d 59 0x13060c43a370915404190c00c1a3d020943431111e03c251e80c4c24170945003128340cd81a27472361d9547825078915 (.d 59 0x420c03c24b480809068721a1c03c248f43904832112a05c548a009128420604462280d1191c81c3b4dc780780049078994 0x3ec180110e841c249a5010024300330687d4340e9050044443f80f07d47a0331304941243c1710f45006e1580540a4181a20d4721061da0d4781f5078b16)))))))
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
end ProofsCompanionHb68

section ProofsCompanionEa66
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree66ea {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG:ℤ}
 (e5:0≤ i)
 (c3:0≤ b)
 (M:0≤ -i+e)
 (b1:0≤ 1-e)
 (n:0≤ H)
 (Q:0≤ 1-i-H)
 (j0:0≤ -H+e)
 (P:0≤ a)
 (h:0≤ a-z)
 (g0:0≤ z)
 (k2:0≤ 1-z)
 (e8:0≤ m)
 (a3:0≤ 2*o+4*g-m)
 (E:0≤ k+2*i-m)
 (K:0≤ -2*d+o)
 (a6:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (b6:0≤ g)
 (y:0≤ yy)
 (f:0≤ -l+2*s-o)
 (D:0≤ k+3*i+T)
 (v9:0≤ 1+4*R-e+π₀)
 (b9:0≤ 1+4*T+π₀)
 (d8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (G:0≤ -2*l+4*i+3*m)
 (b3:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (e6:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (t:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (a8:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (a7:0≤ l+2*a-o+4*R-2*g+2*yr)
 (C:0≤ -xr∨0≤ -yr)
 (S:0≤ 2-R-T+2*v)
 (c8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (W:0≤ 3*k-4*s+2*a+2*d-4*z+12*i)
 (w0:0≤ 6*k-3*s+2*a+d+22*i-4*b+5*v)
 (j:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (c4:0≤ 2-rA)
 (h6:0≤ -R-T+2*v+rA)
 (U:0≤ 2-rD)
 (q1:0≤ -g∨0≤ -1+g)
 (t3:0≤ -4-R+T+rA∨0≤ R-T-rA)
 (c2:0≤ -a+z∨0≤ -2+a-z)
 (b8:0≤ -k-2*z∨0≤ -4+k+2*z)
 (u3:0≤ -2*k+xr+rD∨0≤ -4+2*k-xr-rD)
 (p9:0≤ -4+4*g-xr+rD∨0≤ -4*g+xr-rD)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug103:0≤ -(k)+(-2)∨0≤ (k)-(0))
 (plusaug110:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug49:0≤ rD)
 (plusaug98:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusintI:0≤ -i∨0≤ i-1)
 (pluspar13:0≤ (-4)-(k+T+o-2*d-z)∨0≤ (k+T+o-2*d-z)-(-2))
 (pluspar14:0≤ (-2)-(k+T+o-2*d-z)∨0≤ (k+T+o-2*d-z)-(0))
 (pluspar15:0≤ (0)-(k+T+o-2*d-z)∨0≤ (k+T+o-2*d-z)-(2))
 (pluspar20:0≤ (0)-(k+R+o-2*d-z)∨0≤ (k+R+o-2*d-z)-(2))
 (pluspar52:0≤ -s∨0≤ (4)-(R+s-g)∨0≤ (R+s-g)-(6)):
 0≤3*k-2*s+1*a+2*d-1*o+9*i+1*H+2*v:=by
 by_contra! bad62
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycy k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yf (YD (YR (Y0 (Yad row68_6 (Y9 row68_27 row68_104)) (Y4 (Y7 row68_167 row68_7) (Y1 row68_9 row68_306))) (YY (YT (YW row68_8 row68_4) (YX row68_18 row68_5)) (YQ (YM row68_115 row68_109) (YG row68_105 row68_2)))) (Yw (YJ (YC row68_3 (YI row68_33 row68_65)) (YH (YO row68_0 row68_35) (Yy row68_1 row68_281))) (Yl (Yi (YF row68_342 row68_520) (YB row68_116 row68_190)) (Yh (Yj row68_224 row68_191) (Ys row68_521 row68_129))))) (YE (Yg (Yt (Ym row68_130 (Yo row68_151 row68_307)) (Yv (Yz row68_226 row68_60) (Yk row68_447 row68_448))) (Yp (Yn (Yx row68_283 row68_124) (Yr row68_524 row68_192)) (Yu (Yq row68_308 row68_610) (YA row68_142 row68_117)))) (YZ (YN (YL (YK row68_615 row68_452) (YP row68_301 (Yd (Ye (Yc Xa (Ya XaB Xy)) (Yc Xa (Yb XF Xa)))))) (YU (YS row68_807 row68_267) (YV row68_12 row68_68))) (Y6 (Y3 (Y2 row68_78 row68_495) (Y5 (Yd (Ye (Yc Xa (Yb XX Xve)) (Yc Xa (Yb Xve Xy)))) (Yd (Ye (Yc Xa (Yb Xy Xve)) (Yc Xa (Yb Xve Xa)))))) (Yaa (Y8 (Yd (Ye (Yc Xa (Yb Xa Xve)) (Yc Xa (Yb Xve Xu)))) (Yd (Ye (Yc Xa (Yb Xa (Yb (Yb (Ya (Ya XF Xd) Xq) X2) XB))) (Yc Xa (Yb (Yb (Yb (Ya (Ya XF Xd) Xq) X2) XB) Xu))))) (Yab (Yd (Ye Xcq (Ye (Yc Xa (Yb XD (Yb (Ya Xd XS) Xw))) (Yc Xa (Yb (Yb (Ya Xd XS) Xw) XbG))))) (Yd (Yah (Ya (Ya (Ya (Yb (Ya (Ya (Yb XdF Xbv) Xcd) X2) Xbc) XrP) Xgc) XM) Xa)))))))))
  (.d 42 (.d 26 (.d 23 (.d 58 (.d 44 0x7478203a08160e0a8744c3a21380d05864202e12150d07b68354c163a040901088f 0xa3c285820a85130a2120341864507860d54142811d00078c) Zj) (.d 58 0x5478203a14150a8985442501a030c8605c342a0a0f4d068d82c44102a041901088f Zj)) (.d 26 (.d 23 (.d 58 (.d 44 (.d 53 0x7478203a381a840b070543a261d1085864202e12150d07b68354c163a040901088f (.d 32 (.d 50 (.d 28 Zk 0x11a3c04074980c850160162503c4404080050e8501c07c262884435079a2090140c968081d008990) (.d 50 (.d 28 Zl Zm) (.d 54 (.d 28 0x63c0874c0d861a8c2c08541898310841c2834305c70a9612341a58247030790 0x1c11e02c1d3981b0fc190f8160211282d1101c1000f0e87e0e00c0d05f0980d090b107a9104859008a10) (.d 28 (.d 43 (.d 56 0x111e101c2015211311108a0e200d070c980b990aa1093706910519029901080f 0x91e1038606c40d481592210838c068b0cb212441e7834505878d) 0xe3c206c10ac6150e261c421070c0d1017242a6848707a20d0c1218149010790) 0x2f1e040d8a0645c2a2f1302888bc422020090e8a07030341618120b898543424460f4306828240c0a260209008895)))) (.d 28 (.d 50 Zk (.d 50 Zl 0x5b1e140640216168545b13024445b1094040290f86038140d05430220b88c2a150910c1e81068341207030740411008915)) (.d 50 0x11a3c04074980c850160162503c4404080050f8481c07c262884435079a2090140c968081d008990 (.d 50 Zm 0x5b1e140640216168545b13024445b1088040110f86038140d05430220b88c2a150910c1e81068341207030740411008915))))) 0xc7842c2151898c4281a20b985542460f506a828c0ca04500068f) Zn) (.d 58 (.d 53 0x5478203a281a8a0a8544c2a21030c8605c342a0a0f4d068d82c44102a041901088f (.d 44 0xa8f01074183502160a0a8544c2a21340d05864382e1e1535090883d0c1a2a041d010890 0x14782161054513144280d0c3220b8c2a909141eb06941450324085000710)) Zn)) (.d 23 0x31e30a9c4c62140d105cc2aa11307b834c16606502068d 0x1478c15344c510a03430c882e30aa422507b41a305940c902070e))) (.d 50 (.d 57 (.d 26 0x18f0872832215189d034e14306982cc10604501068c (.d 26 (.d 44 0x28f041ca032085820a8513901a0c3268509090e0d14162811101078e 0xd1e0839185860a8d13b01a1c32e851909120f1c1a8828d02078d) (.d 44 0x31e0872c1908582150c4e40d2c285088c123038c08d01070d (.d 23 0x38f041c8c2c1854389cc0d0c171c2c2850d08860f341a8828702078e (.d 32 (.d 41 (.d 43 (.d 47 0x247810391e19140bc8058402b08150489c403414170b0b08845a41412044900088f (.d 47 Zo (.d 47 0x291e0a0727e192a05e08150244e211084040090e940342a0b8ac2c5108ae41419041240819000911 (.d 59 Zp (.d 59 0x91e101d881cb81796160415901489108c10070e910a3906990339022101080f 0xb1e021d8a1ca41904178b108410030e960d2b0a19088506870413022901080f))))) 0xb1e061c981906158215031389108410030e940d270a1508850793021901080f) 0x247810b101492211040187500d3214241e2821102078b) (.d 47 0x1f91e0b01cb46190a81781d128091180511071108381001d0fad80d02a0b82b0b3510a311088e1079f9022c901009008a13 (.d 47 Zo (.d 47 0x723c241cbd0c9e05e122305111c88470401e1f1c0d0f05c7c2c1e133908bc828e408420209008892 (.d 41 (.d 27 Zq (.d 49 (.d 59 Zp (.d 59 0x51e083b107220c50178c2c1442187440d1a14441a6811101078d 0xb1e021d8a1ca419041884178b10830e960d2b0a19088506870413022901080f)) 0x20c8418842f4052187820d8a0e0c124818301078a)) (.d 27 Zq 0xf478281ca806410178a05209120a442041000c3e080d99034b50a00c260906864103d023040421008912)))))))))) (.d 26 Zr (.d 26 Zs (.d 32 Zt (.d 27 0xac78541c838540f13814460311074421c0d87034670799c122b0201402e700090e 0x168f0781c8082a0144e0288c2910810200143e0306c480d00618084224a83c8904822070340c1c81149000992))))) (.d 50 (.d 53 0xc7883521910a8c4ea14306982cc0e604300068b (.d 26 0x21aa0d0602 (.d 26 0x51e1064415144e80d0c3290a24245068c16502070b (.d 32 (.d 44 (.d 54 0x186c4352161068c286115048687 (.d 55 0x63c186ec8cc216042a0c4e2068f0a0a11141c1820302078c 0x163c201bad0d8a864042a0313848841040061d140d0a84484120e071302088e)) (.d 59 Zu (.d 59 (.d 58 0x147820e86160a211040187480d1a1424228828d02078b (.d 56 (.d 54 0x21c30d8c2860e3050685 0x211e100ec6074c0363819090b0844228200b0e9006904281a084902088d) 0x211e0303b12070340c82616042210704007874280d02211014102c8112100098d)) (.d 54 0xb1e021d861b0a190b108410030e960d210a190887039302080c (.d 55 0xb1e021d861b991984190b108410030e960d270a190887041302080d 0x91e0c0dd206c40320216048841040061d100d0884454120a071102088d))))) (.d 23 (.d 28 0x2311e0fb199881902912811110781003d0f83c0e2580d0960b8970b01509ad10892d068d9048030394102021008a12 0x2311e0fb1998819029128111103c0e2580d0960b8970b01509ad10892d068d9048030394102021008a10) (.d 54 (.d 44 0x186c4352161068c286115048687 (.d 49 (.d 47 Zv (.d 47 Zw (.d 47 0x2611e1b81906018a681780912891119f1108981004d0f8310ead80d09a0b89b0b2610a04509b7108b21021cf018a12 (.d 59 Zu (.d 59 0x147841d9064418b05e616144230e903490a341ad023404d00070e 0xb1e021d861b0a1904188b10830e960d210a190887039302080c))))) (.d 47 Zv (.d 47 Zw (.d 47 (.d 43 0x447840c9817902b244688848100a1f2034305c70b0a1344228811301878f (.d 27 Zx 0x2a478260c81c188e42f110560289405118e221020400287c0f0f04c1b4a0341305c270b2021402c14388100b000993)) (.d 27 Zx (.d 41 0x20d8418882f4052187820d8a0e0c1a2824903078a 0xf478281b0a06408178a05209120a442041000c3e080d990348d0a00c2609048640e3d020640421008912))))))) (.d 41 (.d 49 (.d 48 (.d 28 0x234788c8cc44190c83002c4a0788850100521f0a0380f84c5108882090240e0a8141d00898f 0x8d1e2323311064320c00b1281e220a0380f84c5108882090240e0a8141d00898d) (.d 55 (.d 44 0x106ed19886021614285070706 (.d 59 Zu (.d 59 0x147820ec41b88311858288430e881a34288828d02078b 0xb1e021d861b9919841904188b10830e960d270a190887041302080d))) 0x91e0c0dd206c40320418810c02442061d100d0884464120a071102088d)) (.d 55 (.d 47 0x20d1e09c1ba7d1990419008188b81781f12807110691083c1001f0f8050f2ec0d02e0b82f0b3390a329089fd0208b0180d008a14 (.d 47 0x14c88f065c06e8930314efa17817c89400dc4604ae2217c81005f287c89343c23801a16690c823b8602b302e159a1629890883b58217e840a159a0204ad008c94 (.d 47 Zy Zz))) (.d 59 Zu (.d 59 0x68f010764837681b180c834420820030f8c0680c32061311088183094120a070d020890 (.d 27 0x11c780d0ec741ba943622864040c4071108e210143c1e06c2e0d01a111ec121b8100d00898f 0x523c02076240ddd61b0c0315805214884310f0701b160340705c0f0b092090640e4c8147f010990))))) (.d 44 0x491e1ac663e190705880148144a111082040050f9e034890a00c204d0487c0e4902090f (.d 58 0x2068f070074e7a33114190020b14c0520962501f110700801c43e8a01a4510a01384c0e41081a0403d008a90 (.d 55 (.d 47 0x91e103a206e40c8817a0292442806820b861664284810701878d (.d 47 0x2478103a101b950d8a05e402c101484884403414170b0b20828241012040b01088f (.d 47 Zy Zz))) 0x291e0f06ea01b160642814814442910850400b0f850340b099041209038a4080900890f)))))))))) (.d 57 (.d 48 (.d 26 0x51e0860415144e80d24285079c1a705940e502070b (.d 26 (.d 43 (.d 55 0x51e106ed199054513a03430cb428909141a3059414502070d (.d 53 0x51e206a2181054513a4285079c1a705940e502070b 0x28f081ba035206040ac4150a27603438659091a0f341a382c502078e)) (.d 23 0x14782159054513a03420b8c2a90a2424507941a3049408301070e 0x147891990604159054513a03420b8c2a90a2424507a41a50494085010710)) 0x31e1c6641908602150c4e40d24283078c0e302070b)) (.d 53 0x31e10e506a430215189dc286083020689 (.d 32 (.d 26 0x21aa0d0602 (.d 26 (.d 44 0x147841ca0602161054513904030ea034d0a2424d02070c 0xa3c107230b04150a271040187480d1a1424248828d02078c) (.d 58 0xe3c087460c84180e2110401874c0d2614141e1820f02078c 0x163c0874a0c8b1088200c3aa069f0a1a0f0c12381d302078c))) (.d 26 0x21aa0d0602 (.d 26 0x70c78660c8521811c2a23c4e0b89413111982019c3ecc068290c23a14664240384151078f20d20412e181025008993 (.d 23 0x71e0835406410c06150e274034305c70b0a141c1e6834702078d (.d 44 (.d 58 0x1191e0801d225199b81900e1601512828100150f9b80d00d0c9b90a05d078030680b0602503919020a10 0xc7843a41910b0c4281a70a283dc12607302068b) (.d 47 0x1a11e380190d81782816011128c110860100310fb200d0360b8370b3090a0210982908199079a1020a3018a11 (.d 47 Zo (.d 47 (.d 27 0x3d1e2019201783128511831121108410030f980db40d080b890b350a210785053d02190185008813 0x2611e1f0192681780912891119f1108981004d0f8300dad80d0a60b8a70b2310a0450995907a6102163018a11) (.d 45 (.d 46 0xe478ca3314178b0b8785a3c2c35140289420400a1f050f2c06964285a0f1306818305410520415010893 (.d 54 0xc51e05c1cae41b0e01901c1781c170541681c160391400f128091181311070100390f8390f05d0a02b0981d0681d03025008a14 (.d 55 Zz (.d 58 0x391e12074441ba6064101784058051289040130f9d034310a03c2611080e41e11068e40811010911 0x601d0b01b118190781786e1710216874160951401111140100a10f8b90f0a10983107879062e10287901021008a12)))) (.d 54 (.d 27 0xf478201ca006c20190105e031281446031108442041000c3e180d8d034750a0141a3d020140405008912 0xf478281ca806c28190405e09120a442041000c3e080d99034b50a00c260906864103d020840421008912) (.d 27 0x1047850360d1a040c8305a042c0511208841c3a501b300d38850841eb2040900888f (.d 46 (.d 59 Zu (.d 59 0xe3c087630d8217042d1c421874a0d22141c1e181cf02078c 0xb1e021d87198819041705140b10830e960d210a0b0787039302080d)) (.d 55 Zz 0x91e0606e981b0746810178705c0216024420f0f04036100d0941205038c40a3101090f))))))))))))))) (.d 26 Zr (.d 26 Zs (.d 32 Zt 0x391e1507238190244605110e4421c1003c3e1c0d03c2679079e412390202402d100090f)))))))
  ⟨⟨⟨⟨⟨e5,⟨c3,M⟩⟩,⟨⟨b1,n⟩,⟨Q,j0⟩⟩⟩,⟨⟨⟨P,h⟩,⟨g0,k2⟩⟩,⟨⟨e8,a3⟩,⟨E,K⟩⟩⟩⟩,⟨⟨⟨a6,⟨q,b6⟩⟩,⟨⟨y,f⟩,⟨D,v9⟩⟩⟩,⟨⟨⟨b9,d8⟩,⟨G,b3⟩⟩,⟨⟨rowX63,e6⟩,⟨t,a8⟩⟩⟩⟩⟩,⟨⟨⟨⟨a4,⟨a7,C⟩⟩,⟨⟨S,c8⟩,⟨W,w0⟩⟩⟩,⟨⟨⟨j,c4⟩,⟨h6,U⟩⟩,⟨⟨q1,t3⟩,⟨c2,b8⟩⟩⟩⟩,⟨⟨⟨⟨u3,p9⟩,⟨plusadv12,plusaug103⟩⟩,⟨⟨plusaug110,plusaug2⟩,⟨plusaug26,plusaug49⟩⟩⟩,⟨⟨⟨plusaug98,plusintI⟩,⟨pluspar13,pluspar14⟩⟩,⟨⟨pluspar15,pluspar20⟩,⟨pluspar52,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66ea (r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ea k l s a d o i b yy P R H T v):
 0≤3*k-2*s+1*a+2*d-1*o+9*i+1*H+2*v:=by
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
 refine tree66ea (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pc;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ex na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf r32;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r32;omega
 ·clear * - r32 r30 na nb nc nd ne nf;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionEa66
