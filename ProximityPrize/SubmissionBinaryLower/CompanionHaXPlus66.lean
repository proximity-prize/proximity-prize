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
private theorem tree66bhaX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (t:0≤ yy)
 (b2:0≤ -g∨0≤ -yy)
 (c5:0≤ -s∨0≤ l-2*s+o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (j0:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (J:0≤ 2+yy+v-g)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g3:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v)
 (j2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (a3:0≤ 2-rE)
 (b6:0≤ -1-d∨0≤ d)
 (e1:0≤ -s∨0≤ -1+s)
 (c3:0≤ -rA∨0≤ -2+rA)
 (P:0≤ -i∨0≤ -1+i)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ yy-R+T-g+2*zz+rA∨0≤ -4-yy+R-T+g-2*zz-rA)
 (n0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA)
 (n8:0≤ yy-R+T-g+xr+rA-rE∨0≤ -4-yy+R-T+g-xr-rA+rE)
 (p0:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA)
 (s3:0≤ 4+yy-R+T-g+xr+rA-rE∨0≤ -8-yy+R-T+g-xr-rA+rE)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug101:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug51:0≤ -rE∨0≤ rE-2)
 (plusaug87:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):
 0≤3*k-5*s+1*a+3*d+1*o+12*i+2*yy+1*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e))) (.branch 19 (.branch 18 (.leaf m) (.leaf π₀)) (.branch 20 (.leaf xr) (.leaf yr)))) (.branch 25 (.branch 23 (.branch 22 (.leaf uu) (.leaf zz)) (.branch 24 (.leaf rA) (.leaf rB))) (.branch 27 (.branch 26 (.leaf rD) (.leaf rE)) (.branch 28 (.leaf rF) (.leaf fee))))))
  (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_27 row68_104)) (.branch 4 row68_167 (.branch 5 row68_7 row68_8))) (.branch 9 (.branch 7 row68_4 (.branch 8 row68_18 row68_109)) (.branch 11 (.branch 10 row68_105 row68_2) (.branch 12 row68_3 row68_33)))) (.branch 20 (.branch 16 (.branch 14 row68_0 (.branch 15 row68_134 row68_206)) (.branch 18 (.branch 17 row68_1 row68_116) (.branch 19 row68_709 row68_191))) (.branch 23 (.branch 21 row68_129 (.branch 22 row68_130 row68_135)) (.branch 25 (.branch 24 row68_179 row68_152) (.branch 26 row68_153 row68_237))))) (.branch 40 (.branch 33 (.branch 30 (.branch 28 row68_344 (.branch 29 row68_231 row68_60)) (.branch 31 row68_346 (.branch 32 row68_287 row68_21))) (.branch 36 (.branch 34 row68_124 (.branch 35 row68_192 row68_45)) (.branch 38 (.branch 37 row68_128 row68_402) (.branch 39 row68_63 row68_52)))) (.branch 47 (.branch 43 (.branch 41 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.sub (.var 9) (.var 10)) (.var 12)) (.var 15)) (.mulL 2 (.var 22))) (.var 23))) (.le (.num 0) (.sub (.sub (.add (.sub (.add (.sub (.neg (.num 4)) (.var 9)) (.var 10)) (.var 12)) (.var 15)) (.mulL 2 (.var 22))) (.var 23))))) (.branch 42 row68_710 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.sub (.add (.sub (.var 9) (.var 10)) (.var 12)) (.var 15)) (.var 19)) (.var 23)) (.var 26))) (.le (.num 0) (.add (.sub (.sub (.add (.sub (.add (.sub (.neg (.num 4)) (.var 9)) (.var 10)) (.var 12)) (.var 15)) (.var 19)) (.var 23)) (.var 26))))))) (.branch 45 (.branch 44 row68_569 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.sub (.add (.sub (.add (.num 4) (.var 9)) (.var 10)) (.var 12)) (.var 15)) (.var 19)) (.var 23)) (.var 26))) (.le (.num 0) (.add (.sub (.sub (.add (.sub (.add (.sub (.neg (.num 8)) (.var 9)) (.var 10)) (.var 12)) (.var 15)) (.var 19)) (.var 23)) (.var 26)))))) (.branch 46 row68_301 row68_252))) (.branch 50 (.branch 48 row68_99 (.branch 49 row68_12 (.leaf (.alt (.le (.num 0) (.neg (.var 26))) (.le (.num 0) (.sub (.var 26) (.num 2))))))) (.branch 52 (.branch 51 row68_112 row68_327) (.branch 53 row68_328 (.leaf (.lt (.add (.add (.add (.add (.add (.add (.sub (.mulL 3 (.var 0)) (.mulL 5 (.var 2))) (.mulL 1 (.var 3))) (.mulL 3 (.var 4))) (.mulL 1 (.var 5))) (.mulL 12 (.var 7))) (.mulL 2 (.var 9))) (.mulL 1 (.var 13))) (.num 0)))))))))
  (.step 15 (.step 35 (.sum 19 10 0x11a0c21c0a6e08c791a8a00f0fc0e018747d0083e1f4c416) (.sum 20 10 0x1d41818c0a8b0465a46a3c01e2ec0e4c40001c3a5d40216c3e)) (.step 14 (.sum 15 11 0x304a00e246a203c5038a0014101844900861f1416) (.step 27 (.step 26 (.step 36 (.sum 17 18 0xc81064121a100d0b85830440a3e35070a2303c340e181a0412048441c3c1a1625008e82c3036) (.sum 17 17 0x164085a102d0b82814746a2e1448078681cb0345024050f168588402061f1105908c0b036)) (.step 40 (.step 35 (.step 42 (.step 41 (.step 18 (.step 36 (.sum 19 10 0xf235140486e08c1f0f8061d234189882c3f0390e051f402) (.sum 16 19 0x9412342e3442301c340ad046346a3432981e1c10404844221c2c18243054b416146034663036)) (.sum 17 20 0xa350519848c05052882305110a88450365a19150b858580c2838120a079e038a4161e090f04088142408)) (.sum 17 18 0x68d43466182a0814a608c1442081b050c0285c0c2c1e111e07868344418920b250483820640a)) (.sum 15 19 0x190226104c2e68890071e05604628d470a2a19281e1068b0b102a4c1638c051990284836)) (.step 18 (.sum 19 17 0x5a46ae808c3d0f8321e2d0365a068b50b96a16168240f844b5083300f0a4185481c4102b02011a400) (.step 45 (.step 41 (.sum 21 24 0x48235069198760b4580520d2221611083b87c0843a2c01b3290c8b085c2c42c06a141dc0905803d0801c2520b003048778204340e1a2040ed0190c80457400) (.step 42 (.sum 21 20 0x762353b1199a80a8d4052d402306111060874760345e2180ed0b01885019c223700f6a1068048304cc10182070c1020c080548400) (.sum 19 24 0x8c8d48c169082a0b050b008c85110b22007c3e10878a80da201a164325485cdd0b086142302480841bc0782a0c1f40e848108d01a72011f400))) (.step 45 (.sum 19 12 0xb48d4b416bb82316c3e038743d088f00f134185d81c3b02aea011a400) (.step 41 (.step 19 (.sum 15 20 0x48103049a10542e48850098a22601c181451a86145432503c700060a2c2c10488148a335036) (.step 45 (.sum 16 22 0x546a5466885a205254442442b036e0349432b42ecc2c2c282026a8249420c81e601c3c168c0ca4084c06a400) (.step 44 (.step 37 (.sum 17 19 0x9049a841942e2413680711814546a60254d0c9903cac000e0a330b0d04870522a331416128099036) (.step 43 (.sum 17 19 0x9049a841942e62211209b40388c0a2a354d0c9903cac000e0a330b0d04870562a331416128099036) (.step 50 (.step 42 (.step 49 (.sum 19 22 0xa235144661a0c42e168382a0f0522c885900d992196442e648581b0a05c134e4206403cd00703a0b0bc0e448146902116021d400) (.step 39 (.sum 19 21 0x17c120d854c90b992210f826d0038450285235404323203c89000d02710414328589c090d829170541a0c429198fa0232036) (.sum 19 22 0xa23514466170b41c15078291a04e1a8885910b201b32432c885cc90b036140b8269c840c8079a00e074161781c8902916021d400))) (.step 38 (.sum 17 20 0x82041d0492098542e2a2121113a038b40a0a35110a32864281e16161c09180a470548a0b7c19028cc5036) (.sum 17 19 0x490227840184c6e17251111814546a2614181282864c81e5c1a330b080a87c16102b151994834d836))) (.sum 17 19 0x11021a860a4201a170911068d4142838251e078c800c034220a1f0b100ad10641a3304162e8343036)))) (.step 43 (.sum 17 19 0x31022482418263222080711814546a1a141d0c9903c4c00c81a330b270484c16082b1519820b03404) (.sum 17 19 0x490227840dc2e4a2223028a8d44c280a19320783800b83466161f05840ac54663220101614834d836))))) (.step 42 (.sum 21 20 0x762353b1199a80a8d4052d402306111060874760345e2180ed0b01885019c223700f6a1068048304cc10182070c1020c080548400) (.step 44 (.step 47 (.sum 17 19 0x490227840dc2e4a2223028a8d44c280a19320783800b83466160814880a8785e2a33191014834d836) (.step 52 (.sum 15 15 0x91a8434105e808c30f841b1834185c50b0c120c20203c50392011400) (.step 38 (.step 45 (.sum 17 22 0x248108c0c5a10150b928888c062a35130a02864c81e5200500d198588824102910150f82c885a2a331910148345036) (.step 49 (.sum 17 19 0x49021b82464204605151a898501432640f070032068cc2c6c120814880a87c16483115198c880a41a) (.step 39 (.step 46 (.sum 15 16 0x88605080615504638008139029185a30b8a178831186828804162a0d1c04) (.sum 17 20 0x92044f081b85c94442a35130a02864c81e4607070017068cc2c102910150f82c885c2a33191014834d836)) (.sum 17 19 0x37048c84094444605151a898501432640f070032069204e66163609040a440543e0b15198c880a41a)))) (.sum 17 19 0x151a8a8cc1054402918131e08c64444a20240da0068b4304a17330b068512420640f650688814c408)))) (.sum 17 19 0x49021b82464204a2223028a8d44c280a19320783801903466163609040a47c162a331910080b0a41a)))))))) (.sum 15 19 0x51a8a33205028889100c1b3834686070b96160c287840a07b20d1418582c70292040c00))) (.step 40 (.step 35 (.step 36 (.sum 19 10 0xf235140486e08c1f0f8061d234189882c3f0390e051f402) (.step 18 (.sum 16 12 0x64303418e046401e80480c22342c1824a4168460641a6036) (.sum 17 18 0x48103c12721819060288950460a35030a0f03c3c1050241f0b0e0492416423005199e834f036))) (.step 18 (.sum 19 16 0x3c86049062c0233c46a2803c7d038da0002c22028743d0b1f201078241e87c05058f20d1e036) (.sum 17 20 0x42040b0494860441822227011a48d42428380f2103988002c100a1d1d0b2080450241e1f11199c834e036))) (.sum 23 19 0xca91a88702810e44005087c2090f00e21d32a036a8c8606550b00b61110e420aa003d9510697720c4704160878205c1038802053e4402)))))
  ⟨⟨⟨⟨⟨d3,⟨j,x⟩⟩,⟨b1,⟨B,b5⟩⟩⟩,⟨⟨I,⟨d0,d5⟩⟩,⟨⟨C,g5⟩,⟨p,a2⟩⟩⟩⟩,⟨⟨⟨t,⟨b2,c5⟩⟩,⟨⟨L,e5⟩,⟨j0,W⟩⟩⟩,⟨⟨c0,⟨M,h⟩⟩,⟨⟨Q,F⟩,⟨c4,d4⟩⟩⟩⟩⟩,⟨⟨⟨⟨y,⟨J,g7⟩⟩,⟨g3,⟨j2,s2⟩⟩⟩,⟨⟨S,⟨a3,b6⟩⟩,⟨⟨e1,c3⟩,⟨P,e8⟩⟩⟩⟩,⟨⟨⟨x1,⟨n0,n8⟩⟩,⟨⟨p0,s3⟩,⟨plusadv12,plusaug101⟩⟩⟩,⟨⟨plusaug24,⟨plusaug26,plusaug51⟩⟩,⟨⟨plusaug87,plush1⟩,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66bhaX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤3*k-5*s+1*a+3*d+1*o+12*i+2*yy+1*v:=by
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine tree66bhaX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r47;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r21 r8;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pb;omega
 ·clear * - pd;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
