import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.TopFour72
set_option linter.all false
set_option Elab.async false
section
open ProximityPrize.SubmissionBinaryLower.IntSum67
private def Za:Proof:=0x90203050d062011030a040d030404141d059118880a
private def Zb:Proof:=0xa1020941a05102040ac4110d468290a0640e500c8143c290a8e40211058ac203a13890f
private def Zc:Proof:=0x510e0d9088d90b01710141028a8111011a059039b90706d0a8b100a29058f61185107894138d80d8a10
private def Zd:Proof:=0x287c34381211090b140886468ba000c12028541402620b07080208c341e1427080d8890
private def Ze:Proof:=0x5811a05482a0cf84ecfc0880d90f81321e17c0341a60641a70a85f2140114240c88400cd048772072f8408234804351000b91
private def Zf:Proof:=0x3c8d450121b82307c3e018748d062620b0fc0e438147d00898a
private def Zg:Proof:=0x1d88d4ec4666a02a35014b5008c184441821d1d80d1788603b42c06214067088dc03da841a0120c1330406081c3040830201521000a94
end
section ProofsCompanionHaX66
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree66haX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (e2:0≤ s)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -xr∨0≤ -yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (J:0≤ 2+yy+v-g)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g3:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (a3:0≤ 2-rE)
 (b6:0≤ -1-d∨0≤ d)
 (q9:0≤ -k-2*a∨0≤ -4+k+2*a)
 (g1:0≤ -a+z∨0≤ -2+a-z)
 (d7:0≤ -d∨0≤ -1+d)
 (n3:0≤ -4-k-2*a∨0≤ k+2*a)
 (w8:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g)
 (l5:0≤ -4+2*a-2*o-2*R∨0≤ -2*a+2*o+2*R)
 (r3:0≤ -4+R-T-xr+rE∨0≤ -R+T+xr-rE)
 (q5:0≤ 2*a-2*o-2*R∨0≤ -4-2*a+2*o+2*R)
 (u8:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv35:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*g))-8∨0≤ 6-(m-a-e+i-(2*g)))
 (plusaug120:0≤ -(g-yy)+(2)∨0≤ (g-yy)-(4))
 (plusaug123:0≤ -(R-T)+(4)∨0≤ (R-T)-(8))
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):
 0≤1*k-1*l+1*a+6*d-2*o+7*i+2*yy+1*v:=by
 by_contra! bad62
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycv k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yl (YQ (Y1 (Y0 (Yad row68_6 (Y9 row68_27 row68_104)) (Y7 row68_167 (Y4 row68_7 row68_8))) (YT (YR row68_4 (YW row68_18 row68_115)) (YY (YX row68_109 row68_105) (YM row68_3 row68_33)))) (YO (YC (YG row68_65 (YD row68_59 row68_0)) (YI row68_35 (YJ row68_1 row68_116))) (Yw (YH row68_191 (Yy row68_129 row68_135)) (Yi (YF row68_179 row68_152) (YB row68_153 row68_237))))) (Yn (Yo (Ys (Yj row68_307 (Yh row68_344 row68_231)) (Yf row68_60 (Ym row68_346 row68_209))) (Yv (Yt row68_228 (Yz row68_192 row68_45)) (Yg (Yk row68_541 row68_142) (Yx row68_55 row68_609)))) (YK (Yq (Yr row68_408 (Yp (Yd (Ye (Yc Xa (Yb (Yb XpY XW) Xs)) (Yc Xa (Ya (Ya XlH XW) Xs)))) XDt)) (YA (Yu row68_707 row68_488) (YE row68_301 row68_708))) (YN (YL (Yd (Ye (Yc Xa (Ya (.neg XjT) Xu)) (Yc Xa (Yb XjT XD)))) (YP row68_489 row68_99)) (YU (YS row68_12 row68_327) (YV row68_328 (Yd (Yah (Ya (Ya (Ya (Yb (Ya (Ya (Yb Xna XjH) Xcd) Xek) XW) Xnh) XaJ) XdS) Xa)))))))))
  (.d 34 (.d 39 (.d 27 (.d 38 0x3052814c104265188685 (.d 25 0x19020243805088142c2d060840aa81102468070a03032090a8284c99058241e040d890f (.d 40 (.d 41 0x902142230b0c185108c6830a0c3020c8c2a2142416319085220d870f (.d 26 Za 0x505050b0d061102b011051a040d050c03048309310585190414840d880e)) 0x440a808840c86151050482c2138787))) (.d 40 (.d 26 Za 0x90b91062811080d030483040414250591188907880d880b) 0x242e881481106090c1028544140a0b241e209c80d878b)) 0x2414121c210610815e0441234030401849d416120f0413888b) (.d 27 (.d 25 (.d 39 Zb (.d 36 (.d 35 Zc Zd) 0xa408050f85438071030044511a02c284903b1400140c890480b0a8d402690590c2015078910)) (.d 41 (.d 36 (.d 46 (.d 43 0x1902121c44225858d10a6052c683850b0c2e0028325855f058632285220aca0d8791 (.d 48 0x22042438684450b060c2442781491a0a144c00606490ab4302052483c40d8790 (.d 37 (.d 39 (.d 42 (.d 47 0x101020621c1c4220c85881109e0220c468208507c0c8961506416140bc3015100290c41e0d09c180d8991 (.d 44 0x2102190891109901a011111a090a110c21000c0c8909070aa105981618179119081506138812 (.d 51 0x50e142281114689000c24905905c4178866215070b (.d 44 0x10408310888442801108468110a08430030485c2421058e0583017884640819880540c138910 (.d 44 0x29020f030b0895108f0190110f1a0b0a0f0c29001c0c8f0aa3058e1604178f190e19c41506148813 0x41021482874220a162110ac08834682214050c0a064a0481a152816040b820601a3216150a0a410565202040d8895))))) 0x440a20650128615241620a82138787) (.d 35 Zc Zd)) 0xa90201d088551081310091028dd1a02b0a0250c04903a09000500c9b0128290a89100951058281704d190b50800814814158a14))) 0x9021c2270b1442702904451a0c2850c2c0020c942ab05905c519141e60d8711) 0x90214387088c2c510904451a0c28703ac0060c984850aac16414941e20d8711) (.d 19 0x308942c409a04431a0c309000c2a319085240d870b (.d 36 (.d 39 (.d 42 (.d 26 Ze (.d 48 0x3d0b0c40a28110f4683c0d0f4300503ad4001f0482c24050e8240294180f46429080f0523c0d8911 (.d 35 0x3618442e342c07381376881107ab8d02e3034099618013509021c09008743c1952011df81802658c8043c201bf42a0c841182650a40b904e0e72020b8c0d8c94 (.d 51 0x90b091a080d090c21000709190589190619881188148413880d880d (.d 44 0xd0b0381307406880880d1a01a18240322785454161383003464380ce0c1501823030522109c0c0d8991 (.d 44 0x410b03809b30110411a02c0d0410c0710900b0a91816148180411905c1504011840148aa13871010400d8a11 (.d 44 0xe061c2c104c301a0221c6838619000c191c2a382c6160e32206730a460d8790 (.d 47 0x1e78283742c08c136f41100a8d03703402a183da12001874014027b02c0c8179e80c00546407833815080960a8050528ca020dc0d8a94 (.d 40 (.d 45 0x49088c80d00442234110c0606424247024070a880a04416702c5016ac0bc4464202906138891 (.d 45 0x68450110a341430481c3090828141640b0e16a02f146420a4901078e (.d 45 0x29021510a302951a0b0a150c0303b300030e8500b7058a1695190a1995080b010810 0x1698280f42c0141353c1101e8d00f03407a182f61200387403402190282f0160640b48406007a320b419c1e8400f05247a0203c0d8a94))) 0x8c42c064099af40a30d1a00a03430d0c00d40eac90000d43a1050a81a40214a141f04160dc178c346406419c8242030c148324042300d8b14))))))))) 0x661601826058813f02906340cc301481d7f000441900c24158545100a7e0b0cc64328404815064290404e06808320d8994) (.d 35 Zc Zd)) 0xdd1a09d1905c148cc121b01104110809100f00d89d0c0f10b0790a8210a01e0980b090950885108151058ed038810203d0104100a81000a16)))) (.d 42 (.d 36 (.d 26 (.d 39 (.d 25 Zb Ze) 0x92040743e0687174110c23404c2812068d1000ac2400c3a10804450587e10090540683c06138990) 0x646806150604880110243e1c0d850341d0b8142a0d080741e1506824024100090e) 0x29020143e151081c40c011144680b0a1240ec500090480b0a8d40269058546443080541e140d8911) 0x71a082a0c3e406c90b8a15241e38391058e072c0a1805100078d)))
  ⟨⟨⟨⟨⟨d3,⟨j,x⟩⟩,⟨b1,⟨B,b5⟩⟩⟩,⟨⟨I,⟨d0,e4⟩⟩,⟨⟨d5,C⟩,⟨p,a2⟩⟩⟩⟩,⟨⟨⟨E,⟨e2,t⟩⟩,⟨q,⟨L,e5⟩⟩⟩,⟨⟨W,⟨c0,h⟩⟩,⟨⟨Q,F⟩,⟨c4,d4⟩⟩⟩⟩⟩,⟨⟨⟨⟨c1,⟨y,J⟩⟩,⟨g7,⟨g3,G⟩⟩⟩,⟨⟨a6,⟨a3,b6⟩⟩,⟨⟨q9,g1⟩,⟨d7,n3⟩⟩⟩⟩,⟨⟨⟨w8,⟨l5,r3⟩⟩,⟨⟨q5,u8⟩,⟨plusadv12,plusadv35⟩⟩⟩,⟨⟨plusaug120,⟨plusaug123,plusaug24⟩⟩,⟨⟨plusaug26,plush1⟩,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤1*k-1*l+1*a+6*d-2*o+7*i+2*yy+1*v:=by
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
 refine tree66haX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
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
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pb;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r26;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionHaX66

section ProofsCompanionHaXPlus66
set_option linter.all false
set_option Elab.async false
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
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycv k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yj (YQ (Y1 (Y0 (Yad row68_6 (Y9 row68_27 row68_104)) (Y7 row68_167 (Y4 row68_7 row68_8))) (YT (YR row68_4 (YW row68_18 row68_109)) (YY (YX row68_105 row68_2) (YM row68_3 row68_33)))) (YH (YC (YG row68_0 (YD row68_134 row68_206)) (YJ (YI row68_1 row68_116) (YO row68_709 row68_191))) (YF (Yy row68_129 (Yw row68_130 row68_135)) (YB (Yi row68_179 row68_152) (Yl row68_153 row68_237))))) (Yr (Yt (Yf (Yh row68_344 (Ys row68_231 row68_60)) (Ym row68_346 (Yo row68_287 row68_21))) (Yk (Yz row68_124 (Yv row68_192 row68_45)) (Yx (Yg row68_128 row68_402) (Yn row68_63 row68_52)))) (YL (Yu (Yp (Yd (Ye (Yc Xa (Ya (Ya Xu2 XL) Xe)) (Yc Xa (Yb (Yb XsA XL) Xe)))) (Yq row68_710 (Yd (Ye (Yc Xa (Yb (Ya (Ya Xu2 Xg) Xe) Xj)) (Yc Xa (Ya (Yb (Yb XsA Xg) Xe) Xj)))))) (YE (YA row68_569 (Yd (Ye (Yc Xa (Yb (Ya (Ya (Yb (Ya (Yb (Ya XD XK) Xd) Xb) Xw) Xg) Xe) Xj)) (Yc Xa (Ya (Yb (Yb (Ya (Yb (Ya (Yb XaS XK) Xd) Xb) Xw) Xg) Xe) Xj))))) (YK row68_301 row68_252))) (YS (YP row68_99 (YN row68_12 (Yd (Ye XKA (Yc Xa (Yb Xj Xu)))))) (YV (YU row68_112 row68_327) (YZ row68_328 (Yd (Yah (Ya (Ya (Ya (Ya (Ya (Ya (Yb XdF XhE) Xcd) XeU) Xbc) XgD) XaJ) XdS) Xa)))))))))
  (.d 15 (.d 35 0x4683087029b8231e46a2803c3f038061d1f4020f87d3105898a 0x750606302a2c119691a8f0078bb03931000070e9750085b0f8a0a) (.d 14 0xc12803891a880f140e280050406112402187c505878b (.d 27 (.d 26 (.d 36 0x3204190486840342e160c11028f8d41c288c0f0d038606810481211070f0685894023a0b0c0d8892 0x590216840b42e0a051d1a8b851201e1a072c0d14090143c5a1621008187c441642302c0d8891) (.d 40 (.d 35 (.d 42 (.d 41 (.d 18 (.d 36 Zf 0x25048d0b8d108c070d02b4118d1a8d0ca607870410121108870b06090c152d0585180d198c0d8813) 0x28d4146612301414a208c14442a21140d96864542e1616030a0e048281e780e2905878243c10220509020894) 0x1a350d19860a82052982305108206c14300a17030b07844781e1a0d11062482c94120e0819028892) 0x6408984130b9a22401c78158118a351c28a864a07841a2c2c40a93058e30146640a120d8793) (.d 18 0x1691aba0230f43e0c878b40d9681a2d42e5a8585a0903e112d420cc03c2906152071040ac080469000991 (.d 45 (.d 41 0x1208d41a4661d82d16014834888584420ee1f0210e8b006cca4322c2170b10b01a850770241600f4200709482c00c121de0810d038688103b4064320115d000a98 (.d 42 Zg 0x232352305a420a82c142c023214442c8801f0f8421e2a03688068590c952173742c218508c09202106f01e0a8307d03a1204234069c8047d000998)) (.d 45 0x2d2352d05aee08c5b0f80e1d0f4223c03c4d06176070ec0aba8046900098c (.d 41 (.d 19 0x12040c12684150b9221402628898070605146a185150c940f1c001828b0b0412205228cd40d8794 (.d 45 0x151a9519a216881495110910ac0db80d250cad0bb30b0b0a0809aa092508320798070f05a30329021301a9000816 (.d 44 (.d 37 0x24126a10650b8904da01c4605151a980953432640f2b0003828cc2c34121c148a8cc50584a02640d8893 (.d 43 0x24126a10650b988844826d00e23028a8d53432640f2b0003828cc2c34121c158a8cc50584a02640d8893 (.d 50 (.d 42 (.d 49 0x288d45119868310b85a0e0a83c148b2216403664865910b9921606c281704d39081900f3401c0e82c2f03912051a4084580875000996 (.d 39 0x5f04836153242e648843e09b400e1140a148d5010c8c80f224003409c41050ca1627024360a45c15068310a4663e808c80d8995 0x288d4511985c2d070541e0a4681386a2216442c806cc90cb22173242c0d8502e09a72103201e680381d0585e072240a4580875000996)) (.d 38 0x2081074124826150b8a8848444e80e2d02828d44428ca190a0785858702460291c152282df0640a33140d8894 0x124089e1006131b85c94444605151a89850604a0a19320797068cc2c202a1f05840ac5466520d360d8893)) 0x44086a1829080685c24441a35050a0e094781e3200300d088287c2c402b4419068cc1058ba0d0c0d8893))) (.d 43 0xc408920906098c888201c4605151a868507432640f130032068cc2c9c121305820ac5466082c0d010893 0x124089e10370b928888c0a2a35130a02864c81e0e002e0d198587c16102b15198c8804058520d360d8893)))) (.d 42 Zg (.d 44 (.d 47 0x124089e10370b928888c0a2a35130a02864c81e0e002e0d198582052202a1e178a8cc6440520d360d8893 (.d 52 0x246a10d0417a0230c3e106c60d0617142c3048308080f140e4804500078f (.d 38 (.d 45 0x9204230316840542e4a2223018a8d44c280a19320794801403466162209040a440543e0b22168a8cc6440520d140d8896 (.d 49 0x124086e09190811814546a2614050c9903c1c00c81a330b1b0482052202a1f05920c45466322029068893 (.d 39 (.d 46 0x2218142018554118e00204e40a46168c2e285e20c461a0a201058a8347010790 0x248113c206e1725110a8d44c280a1932079181c1c005c1a330b040a440543e0b22170a8cc6440520d360d8894) 0xdc123210251111814546a2614050c9903c1c00c81a481399858d824102910150f82c5466322029068893))) 0x546a2a330415100a4604c78231911128809036801a2d0c1285ccc2c1a1449081903d941a220531020893))) 0x124086e091908128888c0a2a35130a02864c81e0e00640d19858d82410291f058a8cc6440202c29068893))))))) 0x146a28cc8140a222440306ce0d1a181c2e585830a1e10281ec834506160b1c0a48103000793)) (.d 40 (.d 35 (.d 36 Zf (.d 18 0x190c0d0638119007a01203088d0b06092905a1181906980d880c 0x12040f049c86064180a225411828d40c283c0f0f04140907c2c38124905908c014667a0d3c0d8892)) (.d 18 0xf21812418b008cf11a8a00f1f40e368000b0880a1d0f42c7c8041e0907a1f014163c834780d8990 0x108102c125218110608889c0469235090a0e03c840e62000b0402874742c820114090787c4466720d380d8894)) 0x32a46a21c0a04391001421f08243c038874ca80daa321819542c02d844439082a800f65441a5dc8311c105821e0817040e200814f91008b93))))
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
end ProofsCompanionHaXPlus66
