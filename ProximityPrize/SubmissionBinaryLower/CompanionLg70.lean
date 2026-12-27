import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.TopFour72
set_option linter.all false
set_option Elab.async false
section
open ProximityPrize.SubmissionBinaryLower.IntSum67
private def Za:Proof:=0x6830d0a1a081c12680c3128c1534163810905242230202860501078e
private def Zb:Proof:=0x5090903850889040d04860b0901a90005128a0a890585068d05040d9008090b99010811
private def Zc:Proof:=0x511050199040313201283030308111588178904880a
private def Zd:Proof:=0x3002153170603
private def Ze:Proof:=0x51078644840128441a4502044721713888504d02864362d149a05689162345a291adc06ea1008911
private def Zf:Proof:=0x906aa1f140858802082205444648a09018789
private def Zg:Proof:=0x170b9540e130a8841c080e83416051c8bc4e1d0f024305d119145c8817830680a1bc903871018911
private def Zh:Proof:=0x5c2e0d0384c2a35120841c2c0e83416051c82c4e1d0f0243045172205e0c1a1206a241b0286f71018912
private def Zi:Proof:=0x5c2e0d0384c2a09120841c051c82c4e1d0f024300c159145c8817830681c1a8206c0a1bcb03871018912
private def Zj:Proof:=0xb42e0e81c230a8820e07416048e417138721e06430080ac89172182f08068160d4181b02837814182c070d9018993
private def Zk:Proof:=(.d 28 Zg (.d 54 Zh (.d 43 Zi Zj)))
private def Zl:Proof:=0x9080a42e25038643e091285c2a710701c12500e89416091c86c4e190f0c43489173905e2c1a8506f030903418a9018915
end
section ProofsCompanionLg70
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree70lg {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (b0:0≤ i)
 (b1:0≤ -i+e)
 (y:0≤ H)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (d7:0≤ -d+o-z+i)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (q:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a0:0≤ 1-rB)
 (c5:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (a7:0≤ -k-2*a-2*rB∨0≤ -4+k+2*a+2*rB)
 (xv:0≤ v-xr+rB+yr)
 (vv:0≤ v+1)
 (old62:0≤ k-l+5*i+yy+v)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug78:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug90:0≤ -(k)+(2)∨0≤ (k)-(4))
 (pluscut2:0≤ (-2)-(R)∨0≤ (R)-(-1))
 (pluscut3:0≤ (2)-(xr-rB)∨0≤ (xr-rB)-(4))
 (plusea:0≤ -g∨0≤ g-1)
 (plusintI:0≤ -i∨0≤ i-1)
 (plusnnB:0≤ b)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):
 0≤3*k-4*l+2*s+6*a-6*d+2*o-9*z+15*i+3*yy+2*H+2*v:=by
 by_contra! bad62
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycx k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YO (YT (Y7 (Y9 XfU (Y0 XaM Xap)) (Y1 XwK (YR Xaz (YW Xaj X1)))) (YG (YY (YX XC XaK) (YM Xch (YQ Xx Xag))) (YC (YD XO X9) (YI XcF (YJ XV X4))))) (Yh (YF (Yy (YH XaL Xao) (Yw (Yd (Ye (Yc Xa (Ya Xeb XL)) (Yc Xa (Yb Xeu XL)))) (Yd (Ye (Yc Xa (Yb Xis XL)) (Yc Xa (Ya XgG XL)))))) (YB (Yi (Yd (Yc Xa (Ya (Ya (Yb XE Xl) Xc) Xg))) (Yd (Yc Xa (Ya XE Xr)))) (Yl (Yd (Yc Xa (Ya (Ya (Ya XkJ Xy1) XK) XE))) (Yj Xfl XgL)))) (Yt (Yf (Ys Xa3 XcV) (Ym Xew (Yo (Yd (Ye XtA (Yc Xa (Yb Xd XA)))) (Yd (Ye (Yc Xa (Yb Xu Xvm)) (Yc Xa (Yb Xvm XD))))))) (Yv (Yz (Yd (Ye Xcp XKT)) XDL) (Yk Xdl (Yg XbC (Yd (Yah (Ya (Ya (Ya (Ya (Yb (Ya (Yb (Ya (Ya (Yb XdF XjN) Xbv) Xfw) Xek) XW) (.mulL 9 XB)) (.mulL 15 Xo)) Xb1) XaT) XM) Xa)))))))))
  (.d 16 0x7038e09640638007028a251c0c682cb050e1930201860901078d (.d 16 (.d 28 (.d 26 0x13048e010c4a3818d058e041c1e482860d181c30202860501078d (.d 22 (.d 33 0x54244903854223d048502c8101814261f028544a29030c4080b078f414280e0a04209118a42e79010912 (.d 26 0x20d2108602 0x14412d70180c26291282c0c3d05954080b0794414510c9803405118a0205101090e)) 0xd0a24824182c122513031882c6408260f21050c070c02022181101088d)) 0x381d304b2031c0038145128e063416582870c981c30201860901078e) (.d 22 0x190604848540e121109040c824202c82030b0284894440c120b15050c0400c1c221731010891 (.d 36 (.d 34 (.d 21 Za (.d 27 Zb (.d 27 0xa4182212310388844c41208165901b38001c022225140a838344408620a060d840910020421761010893 0x1212190384844641214161501ac800244a24150503048344408320a080d820908020221731010892))) 0x1906090919038908a10a1904880b21018912a90215052811021218080307110bb1010811) (.d 31 0xb091b038b08950a1f04ad0183098b128b03150599021f05140f85118a12550bbd010811 (.d 34 (.d 21 Za (.d 27 Zb (.d 27 (.d 28 (.d 32 (.d 33 (.d 30 0xb0900c0e0b088c4101f0480c260b128282a2d03114160b0787c146c0e0b03ca0110144622124542e3d010913 (.d 29 0xa212051088508503c41259e0344b0001180400c260a22502306854828088363d81d1220f0f407c8004200a230f4120440400941c142171e1010a96 0xb092f038b08950a1f04ad01950003098b128b032d021f05140e140e85118a12550bbd010812)) 0x48303090e11342838243128a0634163810705301c204060852110824a020285dd010792) 0x190604848640e32094901998000c02122503068c8280836601f1010040908020221711010891) 0x19060909190389089904b901b30003008912880a83069905020d900e08122008110bb1010812) 0x28489038a112410682420b22036400289460a920624162834d05081b4020485d9010792))) 0x21060b091f038b08a50a1f04880b33018b12a9021b050c0fb411061220080307150bbd010812))))))
  ⟨⟨⟨⟨⟨b0,b1⟩,⟨y,a8⟩⟩,⟨⟨e1,b8⟩,⟨d6,⟨Q,a3⟩⟩⟩⟩,⟨⟨⟨a5,j⟩,⟨d7,⟨A,d8⟩⟩⟩,⟨⟨r,e5⟩,⟨q,⟨V,D⟩⟩⟩⟩⟩,⟨⟨⟨⟨b4,a0⟩,⟨c5,a7⟩⟩,⟨⟨xv,vv⟩,⟨old62,⟨plusaug0,plusaug33⟩⟩⟩⟩,⟨⟨⟨plusaug58,plusaug78⟩,⟨plusaug90,⟨pluscut2,pluscut3⟩⟩⟩,⟨⟨plusea,plusintI⟩,⟨plusnnB,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r70lg (r:Cell .lg o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .lg k l s a d o i b yy P R H T v):
 0≤3*k-4*l+2*s+6*a-6*d+2*o-9*(a%2)+15*i+3*yy+2*H+2*v:=by
 have old62:=row_e r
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
 obtain ⟨na,nb,nc⟩:=op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 subst zd
 refine tree70lg (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - nb we je ex ey;omega
 ·clear * - nc;omega
 ·clear * - old62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r23 r6;omega
 ·clear * - r32 r30 na nb nc ex ey we je;omega
 ·clear * - r32 r30 na nb nc ex ey we je;omega
 ·clear * - r32;omega
 ·clear * - r32 r30 na nb nc ex ey we je;omega
 ·clear * - r32 r30 na nb nc ex ey we je;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r3;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionLg70

section ProofsCompanionQb70
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem tree70qb_part0 {k l s a d o z i b yy R H T v g e m xr yr zz rB:ℤ}
 (b1:0≤ -i+e)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (e5:0≤ 2*a+2*i+4*R+m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -a+o+yy-R+g-zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (a0:0≤ 1-rB)
 (c6:0≤ -1-d∨0≤ d)
 (c5:0≤ -4-k+2*z+2*rB)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusde:0≤ -s)
 (bad62:7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.YcB k l s a d o z i b yy R H T v g e m xr yr zz rB)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YG (YR (Y0 (Yad Xb6 (Y9 XaE XaR)) (Y4 XJl XwP)) (YX (YW Xaj (YT XP XaV)) (YM XAD (YQ Xx X9)))) (Yy (YI (YD XfY (YC Xcc XeC)) (YO (YJ Xlm (Yd (Yc Xa (Ya (Yb (Ya XjO XG) Xl) Xg)))) (YH Xfb Xaf))) (YB (YF (Yw (Yd (Yc Xa (Ya Xeb Xbd))) Xms) (Yi Xz XH)) (Yj (Yl Xdk Xa3) (Yh (Yd Xcq) XyL))))))
  (.d 20 (.d 22 0x30020b30c8603 (.d 22 0x301202860b0c2e3048705 (.d 26 0x50985019904030aa00a03030306910b880d0904880a (.d 14 0x509940630a881c90ca0349008707 0x1426501a41030aa0282070c1640b143250da402504870c)))) 0x24181d080e4241d0786404150382414110183c0a1b0202438580a0540c09068e4223505a2430e10ca443621008914)
  ⟨⟨⟨⟨b1,⟨t,P⟩⟩,⟨⟨a8,b8⟩,⟨b2,d6⟩⟩⟩,⟨⟨Q,⟨b9,u⟩⟩,⟨⟨a5,j⟩,⟨A,e5⟩⟩⟩⟩,⟨⟨⟨c9,⟨K,G⟩⟩,⟨⟨h,I⟩,⟨a0,c6⟩⟩⟩,⟨⟨⟨c5,plusaug2⟩,⟨plusaug26,plusaug29⟩⟩,⟨⟨plusaug30,plusaug58⟩,⟨plusde,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70qb_part1 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB:ℤ}
 (b1:0≤ -i+e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c9:0≤ k-2*a-4*R+4*H)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d0:0≤ -a+o-2*R+T+2*g-uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (c6:0≤ -1-d∨0≤ d)
 (c5:0≤ -4-k+2*z+2*rB)
 (d1:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (pluscut6:0≤ (-2)-(k-1*xr+rB)∨0≤ (k-1*xr+rB)-(0))
 (pluscut7:0≤ (-2)-(k-1*xr-1*uu)∨0≤ (k-1*xr-1*uu)-(0))
 (plusde:0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycr k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yj (YQ (Y1 (Y0 XAt (Y7 Xap XwK)) (YT XCE (YY (YX XaV X1) XsS))) (YH (YC (YG Xx (YD Xag XO)) (YJ (YI X9 Xa6) (YO Xyn XV))) (YF (Yy XT (Yw Xas X4)) XMW))) (Yp (Yz (Yf (Yh XaC (Ys Xai Xbt)) (Yo (Ym Xa9 XaZ) (Yt XaL XEm))) (Yg (Yv Xao (Yk (Yd (Yc Xa (Ya XvG Xc))) XqH)) (Yn (Yx Xaf (Yd (Yc Xa (Ya Xeb XL)))) (Yr (Yd (Ye (Yc Xa (Yb Xeb XL)) (Yc Xa (Ya Xeu XL)))) XEw)))) (YP (YA (Yq Xms (Yu Xc9 Xz)) (YK (YE XH Xdk) (YL XgL Xa3))) (YU (YN Xow (YS (Yd (Ye (Yc Xa (Yb Xy (Ya Xiw Xc))) (Yc Xa (Yb (Ya Xiw Xc) Xa)))) (Yd (Ye (Yc Xa (Yb Xy (Yb Xiw XdD))) (Yc Xa (Yb (Yb Xiw XdD) Xa)))))) (YZ (YV (Yd (Yau (Yc Xa (Ya Xit Xbv)) (Yc Xa (Yb Xfz Xbv)))) XoF) (Y2 Xcj XyL)))))))
  (.d 47 (.d 36 (.d 50 (.d 37 Zc (.d 39 (.d 53 0x31621a8602 (.d 53 0xa20d055108e088c020480b20b095018148801646c0f02500f0907009c0fc0c2c20403f080e0868424189c035339008a92 (.d 53 (.d 48 (.d 42 (.d 52 0x6150c5681a086a3048705 0x28342c2a2a1f051085850640e2a0a050584814146c160605020184054342e0c3d16268b4e06080340c1a8894) (.d 41 0x300214b168603 (.d 41 0x214a150602 0x28343c2a3a1f0f0a0282c1c0a0a3648128581824080a101d0d0d8307052302a4516388b52060283511010894))) 0x19068268542643e09a140111181881c264140320b0291000c8d844c4c2342701903230810064201521a095062848ac5245830030041010a95) (.d 53 0x12030c4c109c5030a10445680bd01a8788 (.d 53 0xc4c213a40841a8704 (.d 53 0x3090c0c308106a9010705 0x217a1a8602)))))) (.d 49 0x142818982138a06142040c51010787 (.d 42 (.d 28 0x168582b09830242b4442082c580e0123601c240409c390e8221706054448b1111693831120640a8cee1008992 (.d 52 0x3216054421384c59110920b0c038048d80313012180443a18864e0150c22c1045a380bc541881032420682c824e9008994 (.d 17 0x242c0f0380c260d110a41451058403803100246c090c0e43a1903044320f02210225b1683062081911068090780c1259008916 (.d 17 0xe16170f8281c0c264e2215051682c88380a36050c0209c1c3a1a191808a28b1a45a3c310419058ce8068120f31008896 0xe1605038184c34442a0a2d0586070146c0a1802138e87434320a041808a28b0e45a10310419058ce8068120f31008896)))) (.d 41 0x300214b168603 (.d 41 0x214a150602 (.d 48 0xe1302120888844160636241283848084e1e1d0706070a43054462c4516820bc5860183115008892 (.d 28 0x7a0d1dc2c1284cc0120d22220416760707904022360404e38874ed0bab82944458928b43c180903111c672482531008994 (.d 17 0x242c08120144451058403803100246c44128084e390e8640c110c82c0884088e0520a1515c5a090781c1251008914 (.d 17 0x28341c2c2a1f1d111682c80381a08051b0209c243a1a1936088e0a514586a2d28180a0c47c67260f29008894 0x90b02048051114416100e0246c48128084e390e844320d020d82238148305489161745a1519c4c1e51008913)))))))))) (.d 27 0x170b0743c2d098c0482d050141611040146c1d090b42e09020743445162145a2c1902c6705048b03669008913 0x170b0743c17098c0482d050141611040146c07090b42e09020743445162145a2c1902c6705048b03669008913)) (.d 37 Zc (.d 46 0x809051106260c2428385020a2b105c40bc901078a (.d 46 (.d 17 0x1690683243c1ad1082004814d1103a41601d1003a46c0a71305c04a00f090554080c90d020418884088474508d9008b11 (.d 17 0x8120c003072022715885c8178707 0x40911110600244c183910210115c5610b8817878a)) 0x4048a888b130612240c28395022a2b105c40bc901078b)))) 0x51114063130c24916a05e9010707)
  ⟨⟨⟨⟨⟨b1,⟨y,t⟩⟩,⟨a8,⟨e1,b8⟩⟩⟩,⟨⟨d6,⟨Q,b9⟩⟩,⟨⟨u,a3⟩,⟨a5,j⟩⟩⟩⟩,⟨⟨⟨A,⟨d8,r⟩⟩,⟨⟨e5,n⟩,⟨c9,V⟩⟩⟩,⟨⟨K,⟨G,D⟩⟩,⟨⟨d5,d0⟩,⟨d9,h⟩⟩⟩⟩⟩,⟨⟨⟨⟨w,⟨b3,d2⟩⟩,⟨⟨F,I⟩,⟨b4,J⟩⟩⟩,⟨⟨a0,⟨N,W⟩⟩,⟨⟨c6,c5⟩,⟨d1,old62⟩⟩⟩⟩,⟨⟨⟨plusaug2,⟨plusaug24,plusaug26⟩⟩,⟨⟨plusaug29,plusaug30⟩,⟨plusaug33,plusaug58⟩⟩⟩,⟨⟨plusaug84,⟨pluscut6,pluscut7⟩⟩,⟨⟨plusde,plusintD2⟩,⟨plusone62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70qb_part2 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB:ℤ}
 (b1:0≤ -i+e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c9:0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d0:0≤ -a+o-2*R+T+2*g-uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (c6:0≤ -1-d∨0≤ d)
 (c5:0≤ -4-k+2*z+2*rB)
 (d1:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (plusaug96:0≤ -(R-T)+(2))
 (pluscut6:0≤ (-2)-(k-1*xr+rB)∨0≤ (k-1*xr+rB)-(0))
 (pluscut7:0≤ (-2)-(k-1*xr-1*uu)∨0≤ (k-1*xr-1*uu)-(0))
 (plusde:0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintA:0≤ -a∨0≤ a-1)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycr k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Ys (YG (YR (Y0 XAt XJH) (YX XwS (YM Xoa (YQ X1 XC)))) (Yy (YI (YD XaK (YC Xx Xag)) (YO XA0 (YH Xa6 (Yd (Yc Xa (Yb Xn0 XN)))))) XMV)) (Yu (Yk (Yo (Yf Xai (Ym Xbt Xa9)) (Yz (Yt XaZ XaL) (Yv XEm Xao))) (Yn (Yg (Yd (Yc Xa (Ya XvG Xc))) (Yx XqH Xaf)) (Yp (Yr (Yd (Yc Xa (Ya Xeb XL))) (Yd (Ye (Yc Xa (Yb Xeb XL)) (Yc Xa (Ya Xeu XL))))) (Yq XEw Xms)))) (YS (YK (YA Xc9 (YE Xz XH)) (YP (YL Xdk XgL) (YN Xa3 Xow))) (Y2 (YV (YU (Yd (Yc Xa (Ya (.neg Xa7) Xu))) (Yd (Ye (Yc Xa (Yb Xy (Ya Xiw Xc))) (Yc Xa (Yb (Ya Xiw Xc) Xa))))) (YZ (Yd (Ye (Yc Xa (Yb Xy (Yb Xiw XdD))) (Yc Xa (Yb (Yb Xiw XdD) Xa)))) (Yd (Yau (Yc Xa (Ya Xit Xbv)) (Yc Xa (Yb Xfz Xbv)))))) (Y5 (Y3 Xdq XoF) (Y6 Xcj XyL)))))))
  (.d 37 (.d 52 (.d 38 (.d 42 Zd (.d 42 0x301a04c6150c583058705 0xa88c5408720a0b13a409814280e0808150c8b00c2222021505888c)) (.d 54 0xac440050b08441200412acb44600d06ab7c0811d0380f44211d03003472597138ab04c2410a002432265070a14580081a2eb06c899010b14 (.d 40 (.d 56 0x316a1c0602 (.d 56 0x1841e0e2222a1120100942041a1ae0400f0381f884204721582601d0a0a80a010c1043a050510915086c6741ce4838491008a93 (.d 56 0x188307c4e2026190a0f0a09410f2052116040e03422c2020905888c (.d 56 0x21b21c0602 (.d 56 0xc4e214240a41c0704 (.d 56 0x181c50a0a08207018451010786 0x130b0fd1203506025068f70201b108251c81d1383c1303f0a0250c89a140a5028fd0d8ab0704d16231168241a1201c029008a14)))))) (.d 51 0x142c189c2140a08142440cd1010787 (.d 43 (.d 29 0x1985c2b0a830252e44620834640e8123901c28040a0390f0221806056448b5111715033150680a8d6e1008992 (.d 48 (.d 55 0x3217054441385459118920d0c03a048e40313812190443c18868e0158c22d1045c380c05419810344206e2c82ce9008994 (.d 19 0x242e0f0480c2a0d118a41851068403a031082472090c8e43c1904044340f02a10265b1703066081a1106e090880c1659008916 (.d 19 0x342e35048142a2111a041859068603a091c8b428090c82050390f064347209a245ac91704066081a0546b981b89c2251010916 0xe1705048185434462a0c2d068607414720a1902140e87834340a051809a28b4e45c1033041a058d6806e121131008896))) 0x19a170a9100308580c4464b20d0430392007410c0c032390e81302485006432030281990d0cc8b52d45c600300181a01e8d64106c3620202d058a96)) (.d 42 Zd (.d 42 0x2152158602 (.d 29 0x1a42e17854dc128ba231841a68074810501a3909c282a878d10c032055c054668b53d170b83307c6b2e82c99008993 (.d 19 0x242e08128144651068403a031082472441300850390f06410110d02c0a84098e0540a1595c5c090881c1651008914 (.d 19 0x90b8204a11119441a100e82472a8130c42808140e43c110d1f82698150f0568916b645c151acac2271010913 0x90b8204a05119441a100e82472481300850390f044340d028d82638150305689169745c151ac4c2251008913)))))))))) (.d 29 (.d 42 Zd (.d 42 0x170b80c3e1b1000c2a6812a741805069183a051c994300902874362c151145a6917078680b1ac841631008913 0x861715440028554012812230341a6c074890501a390144e9a86021028aa1b79054668b535170b83407c6b3282c89008994)) (.d 42 Zd (.d 42 0x5c2e061f1b1001854884aae0c4b06a307414723e182b0d04814b0548a2d69170f0d02c6b420b31008893 0x5c2e061f1b1001854884a960d460e9682814723e182b0d0481558548a2d69170f0d02c6b420b31008893)))) (.d 54 (.d 42 Zd (.d 42 0x1920f0a012bc088c0a41af6a040ab0380e8842ac0c052393c1138aa8502d41c11a290241521c8b03345aef8363c1010a92 0x2a2354081828b138a141c1040a871624360c228808305878c)) (.d 38 0x705204c316086c3058705 (.d 43 (.d 28 (.d 48 (.d 29 0x2f078b85c4c2a442521068407414723a1e090c048143056062c4516970c02c6b481c71008891 0xac1e2e170f0a93094c41a0a04100e828e4743c221a0502880ad145a0e2e2218058d61416381c61008893) (.d 55 (.d 47 (.d 40 Ze 0x150f9004a211182418110684472050a040501508054362f149905687168645c14178a46b2e1b1a06e91008913) (.d 47 (.d 29 (.d 19 0x1a41e0e85c150f83a151204a2c8344102042390e43c0a86d4209896292d056128b8511ac3c362a06e1c071b1008993 (.d 19 0x687d004a320c110690810540022390d0a0a8403436a0133314ae0ac4458f62d1417948d6786cb03771008894 0x4d42e2e21f0a10a8640941441a0e20408b000940740e4720321e1290c0458405c43645013160159dc8b460c5c1142f08d1ac800d85c06e2801c4b1008a97)) 0x91078b10b8410f8a1100510b09812a21068410200b0002903a000e8211c8e01300b081210d22116a631700a179e8180511acb01b011058a16) (.d 29 (.d 49 (.d 19 0x2c1e587c812860d140818e4b0d860e702618a4615a62e386240d9500878f (.d 19 (.d 40 Ze 0x543e40128844609060441a111c81428101405420150d8a0262f149905687168645c14178a46b2e1b1a06e91008914) 0x2c85c710f85a151004a0883421020b01d1240c088e4590c056101c4364e04c6815a222d1ac5c150bc291ac4c361c06e2c07151008996)) 0x242e285480e921814101840e15a22c085e80c491af0370c164071100878f) 0x590b8421f1444014858a812a220d084080a81d000e822391c04c248202f081221a4445a7f8b82e17930300a46b150d809058995))) (.d 29 0x330b94412b9060841a640e814721d0a0743c650c0240a4516b445c5c181a4640b1aee06e49010911 0x741e370b874401d1103c2c69048404a05118f4189506a203a0d1c80c4e110a1b4349516a745c701800c6be01b8914))) (.d 47 0x30e175b4128c88341c4080122103d1c86e8505543c2fa100291484e0acdd45a2fa2e17c178238d64c06c2320230c0e0a92 (.d 47 (.d 19 0xc641e0bc85c3671103682507744622a83413d0200062105947207789c2f10f081e0843502613c0ac1fd1702b61106e416178070de9008b93 (.d 19 0x2b0ba704a2106824082900014721d0a0743c29082b0260c159145a49170a05e0b1ad306c050892404540e0913 0x785cb04a822321068e81034000a3921138e87834205a053c09860ac94588a2d0c17858d61422381c29008894)) 0x30ba04ad118c087138c285040c20b029c58217a40440e070d))) (.d 42 Zd (.d 42 0x2152158602 (.d 29 (.d 47 0x250b874400f0b0404a05069903a051c9e04c0f0a194301f080240a1d0da70542e159145a75170785e0b1ad240403058915 (.d 47 (.d 19 0x4a0f170b8888c841a581d051c8489d204c3a1e2d0c0c8151026902a18158e8b834641635a9008892 (.d 19 0x250b874400f0b0404a0506824081f001903a051ca004c0f0a194301f08074367809a705434159145a77170785e0b1ac506c49010917 0x13d0b93688c5841a112002780e8168e44dc4e8802604b0a09a8789e430112102c50291004d100543382b2ed168440bc214640de35891008a95)) 0x1142e1c8801d0b028251d44614834c00e81a390ec4e70098030a03a1e3043038820390811a050e4368c0a84c1599a2d0445c1c0bc1f1ac997)) 0x4483c510b8f8252144680834a00e81a3910c4e880980f0a0aa1e284344e81470150c82b3345a0f8d641008992)))))))
  ⟨⟨⟨⟨⟨b1,⟨y,t⟩⟩,⟨⟨P,a8⟩,⟨e1,b8⟩⟩⟩,⟨⟨b2,⟨d6,Q⟩⟩,⟨⟨b9,u⟩,⟨a3,a5⟩⟩⟩⟩,⟨⟨⟨j,⟨A,d8⟩⟩,⟨⟨r,e5⟩,⟨n,c9⟩⟩⟩,⟨⟨⟨V,K⟩,⟨D,d5⟩⟩,⟨⟨d0,d9⟩,⟨h,w⟩⟩⟩⟩⟩,⟨⟨⟨⟨b3,⟨d2,F⟩⟩,⟨⟨I,b4⟩,⟨J,a0⟩⟩⟩,⟨⟨N,⟨W,c6⟩⟩,⟨⟨c5,d1⟩,⟨old62,plusaug2⟩⟩⟩⟩,⟨⟨⟨plusaug24,⟨plusaug26,plusaug29⟩⟩,⟨⟨plusaug30,plusaug33⟩,⟨plusaug58,plusaug84⟩⟩⟩,⟨⟨⟨plusaug96,pluscut6⟩,⟨pluscut7,plusde⟩⟩,⟨⟨plusintA,plusintD2⟩,⟨plusone62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70qb_part3 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB:ℤ}
 (b1:0≤ -i+e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d0:0≤ -a+o-2*R+T+2*g-uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (c6:0≤ -1-d∨0≤ d)
 (c5:0≤ -4-k+2*z+2*rB)
 (d1:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (plusaug96:0≤ -(R-T)+(2))
 (pluscut6:0≤ (-2)-(k-1*xr+rB)∨0≤ (k-1*xr+rB)-(0))
 (pluscut7:0≤ (-2)-(k-1*xr-1*uu)∨0≤ (k-1*xr-1*uu)-(0))
 (plusde:0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintA:0≤ -a∨0≤ a-1)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v<0) : False:=by
 rcases c9 with c9|c9;exact tree70qb_part1 b1 y t a8 e1 b8 d6 Q b9 u a3 a5 j A d8 r e5 n c9 V K G D d5 d0 d9 h w b3 d2 F I b4 J a0 N W c6 c5 d1 old62 plusaug2 plusaug24 plusaug26 plusaug29 plusaug30 plusaug33 plusaug58 plusaug84 pluscut6 pluscut7 plusde plusintD2 plusone62 bad62;exact tree70qb_part2 b1 y t P a8 e1 b8 b2 d6 Q b9 u a3 a5 j A d8 r e5 n c9 V K D d5 d0 d9 h w b3 d2 F I b4 J a0 N W c6 c5 d1 old62 plusaug2 plusaug24 plusaug26 plusaug29 plusaug30 plusaug33 plusaug58 plusaug84 plusaug96 pluscut6 pluscut7 plusde plusintA plusintD2 plusone62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree70qb_part4 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB:ℤ}
 (b1:0≤ -i+e)
 (d4:0≤ 1-e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (a0:0≤ 1-rB)
 (c5:0≤ -4-k+2*z+2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (plusaug96:0≤ (R-T)-(4))
 (plusde:0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintA:0≤ -a∨0≤ a-1)
 (plusintD2:0≤ -d∨0≤ d-1)
 (bad62:7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycr k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yw (YY (Y4 (Y9 XsM XIK) (YW (Y1 X3 XCF) (YT XP (YX XaV X1)))) (YC (YQ XsS (YG Xx (YD Xag Xa6))) (YO (YI XfY (YJ XV XT)) (YH Xas (Yy X4 Xac))))) (Yt (Yj (Yi (YF X7 Xak) (YB XaC (Yl Xai Xbt))) (Yf (Yh Xa9 (Ys XaZ XaL)) (Ym XEm (Yo Xao (Yd (Yc Xa (Ya Xeb XL))))))) (Yn (Yk (Yz XEw (Yv XaU Xz)) (Yg XH (Yx Xdk XgL))) (Yq (Yr Xow (Yp Xi0 (Yd (Yau (Yc Xa (Ya Xit Xbv)) (Yc Xa (Yb Xfz Xbv)))))) (Yu Xdq (YA XoF XyL)))))))
  (.d 42 0xfa8342ac262aa1c0ab0936687c554140ca0b77102012874304100ca2c367100aa85c1bc1816a216a511a2089064450ba82a141010a94 (.d 39 0x2c1a586c3058a041c1018b0b0b860c0c42e8913129c27245040a9501078f (.d 25 (.d 24 (.d 43 (.d 38 0x130a25050505a40ca1040516250a8f0709028f10af119b120e13301391142314e815a9010812 (.d 38 (.d 34 0x2041a48850390d89211024164806499040122c0ac02488540f07022050e42e1c0887111912240384c6409c21140f229c00564806171010997 (.d 34 0x50a2414300203290a8c1c8111c46213204e514c70b (.d 16 Zf (.d 34 0x4850508921f203248205100e01242a18391029022444610990139229c05640611010792 0x3d06a590f83d0500d05a630000f0e8410400d1612d1001e082630302b10a621137d1183312100138311401314c8c158a13)))) 0x38850150d8721102416380649d040122c1c42a268182707022050542e09884af118a6240984c6809c21140fa29c20563806131010996)) (.d 15 0x6341a0750a0434361af0f00ec220e50581d0320190e8394580750a800c0a10d0b8194188da0783ac421bd1280d45016c1581d0309d1010b14 (.d 16 Zf (.d 38 0x1650a05687015c2404a074cd0501e82cdd03207a2c056081ba8544a41c0f2050ad0b83e884a244825026178138788a054c533602b059018a95 (.d 38 (.d 15 0x1590a0550e02b0909d03bad0500d05819020d1003040c80d1602a083050a8d1070550bb40078cd120d0131d8138311410b14c3c15180158d9018a17 0xb428310d8243805092a43e690502416390208c00600c8245855101842a23072040a390ba201e6711a24482213084501514cc05641010918) (.d 15 0x2ca140ad0e02b8480940e99a0a03d059ba0640f4580ac103750a8948381e40a15a172500783e884a244825026178138788a054c533602b059018a96 0x2d0a0c436090e01424210f9a414090585c08600c8245811101842a230706c0a390b9101e891208c4a2213084501514cc05641010917)))))) 0x78834470a2821f2841645810050e8760805458508808d0d1b6053ec46a6890dd140162982c1246060c9010992) 0x141a30a243e5059032510142c902b4464139450314c70c)))
  ⟨⟨⟨⟨⟨b1,d4⟩,⟨y,⟨t,a8⟩⟩⟩,⟨⟨e1,⟨d6,Q⟩⟩,⟨b9,⟨u,a3⟩⟩⟩⟩,⟨⟨⟨a5,j⟩,⟨A,⟨d8,n⟩⟩⟩,⟨⟨c9,⟨V,K⟩⟩,⟨G,⟨D,d5⟩⟩⟩⟩⟩,⟨⟨⟨⟨d9,h⟩,⟨w,⟨b3,d2⟩⟩⟩,⟨⟨F,⟨I,b4⟩⟩,⟨J,⟨a0,c5⟩⟩⟩⟩,⟨⟨⟨old62,⟨plusadv12,plusaug26⟩⟩,⟨plusaug29,⟨plusaug30,plusaug33⟩⟩⟩,⟨⟨plusaug84,⟨plusaug96,plusde⟩⟩,⟨plusintA,⟨plusintD2,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree70qb_part5 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB:ℤ}
 (b1:0≤ -i+e)
 (d4:0≤ 1-e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d0:0≤ -a+o-2*R+T+2*g-uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (c6:0≤ -1-d∨0≤ d)
 (c5:0≤ -4-k+2*z+2*rB)
 (d1:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (plusaug96:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (pluscut6:0≤ (-2)-(k-1*xr+rB)∨0≤ (k-1*xr+rB)-(0))
 (pluscut7:0≤ (-2)-(k-1*xr-1*uu)∨0≤ (k-1*xr-1*uu)-(0))
 (plusde:0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintA:0≤ -a∨0≤ a-1)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v<0) : False:=by
 rcases plusaug96 with plusaug96|plusaug96;exact tree70qb_part3 b1 y t P a8 e1 b8 b2 d6 Q b9 u a3 a5 j A d8 r e5 n c9 V K G D d5 d0 d9 h w b3 d2 F I b4 J a0 N W c6 c5 d1 old62 plusaug2 plusaug24 plusaug26 plusaug29 plusaug30 plusaug33 plusaug58 plusaug84 plusaug96 pluscut6 pluscut7 plusde plusintA plusintD2 plusone62 bad62;exact tree70qb_part4 b1 d4 y t a8 e1 d6 Q b9 u a3 a5 j A d8 n c9 V K G D d5 d9 h w b3 d2 F I b4 J a0 c5 old62 plusadv12 plusaug26 plusaug29 plusaug30 plusaug33 plusaug84 plusaug96 plusde plusintA plusintD2 bad62

set_option maxHeartbeats 14000000 in
private theorem tree70qb_part6 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB:ℤ}
 (b1:0≤ -i+e)
 (d4:0≤ 1-e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d0:0≤ -a+o-2*R+T+2*g-uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (c6:0≤ -1-d∨0≤ d)
 (c5:0≤ -4-k+2*z+2*rB)
 (d1:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (plusaug96:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (pluscut6:0≤ (-2)-(k-1*xr+rB)∨0≤ (k-1*xr+rB)-(0))
 (pluscut7:0≤ (-2)-(k-1*xr-1*uu)∨0≤ (k-1*xr-1*uu)-(0))
 (plusde:0≤ -s∨0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintA:0≤ -a∨0≤ a-1)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v<0) : False:=by
 rcases plusde with plusde|plusde;exact tree70qb_part0 b1 t P a8 b8 b2 d6 Q b9 u a5 j A e5 c9 K G h I a0 c6 c5 plusaug2 plusaug26 plusaug29 plusaug30 plusaug58 plusde bad62;exact tree70qb_part5 b1 d4 y t P a8 e1 b8 b2 d6 Q b9 u a3 a5 j A d8 r e5 n c9 V K G D d5 d0 d9 h w b3 d2 F I b4 J a0 N W c6 c5 d1 old62 plusadv12 plusaug2 plusaug24 plusaug26 plusaug29 plusaug30 plusaug33 plusaug58 plusaug84 plusaug96 pluscut6 pluscut7 plusde plusintA plusintD2 plusone62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree70qb_part7 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB:ℤ}
 (b1:0≤ -i+e)
 (d4:0≤ 1-e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d0:0≤ -a+o-2*R+T+2*g-uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (c6:0≤ -1-d∨0≤ d)
 (c5:0≤ -4-k+2*z+2*rB)
 (d1:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (plusaug96:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (pluscut6:0≤ (-2)-(k-1*xr+rB)∨0≤ (k-1*xr+rB)-(0))
 (pluscut7:0≤ (-2)-(k-1*xr-1*uu)∨0≤ (k-1*xr-1*uu)-(0))
 (plusde:0≤ -s∨0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintA:0≤ -a∨0≤ a-1)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v<0) : False:=by
 rcases plusaug30 with plusaug30|plusaug30;rcases c6 with c6|c6;linarith only[A,J,a0,a5,a8,b4,b8,b9,bad62,c5,c6,d6,old62,plusaug30,u,y];rcases plusaug2 with plusaug2|plusaug2|plusaug2;linarith only[A,G,I,J,K,a0,a3,a5,b1,b4,bad62,c5,c6,e1,h,j,old62,plusaug2,plusaug30,u,y];linarith only[A,G,I,J,K,a0,a3,a5,b4,bad62,c5,d6,e1,h,j,old62,plusaug2,plusaug30,r,u,y];linarith only[A,G,I,J,K,a0,a5,b4,bad62,c5,c6,d2,e1,h,j,old62,plusaug2,plusaug30,u,y];exact tree70qb_part6 b1 d4 y t P a8 e1 b8 b2 d6 Q b9 u a3 a5 j A d8 r e5 n c9 V K G D d5 d0 d9 h w b3 d2 F I b4 J a0 N W c6 c5 d1 old62 plusadv12 plusaug2 plusaug24 plusaug26 plusaug29 plusaug30 plusaug33 plusaug58 plusaug84 plusaug96 pluscut6 pluscut7 plusde plusintA plusintD2 plusone62 bad62

set_option maxHeartbeats 14000000 in
private theorem tree70qb_part8 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB:ℤ}
 (b0:0≤ i)
 (b1:0≤ -i+e)
 (d4:0≤ 1-e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (E:0≤ z)
 (e1:0≤ 1-z)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d0:0≤ -a+o-2*R+T+2*g-uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (e3:0≤ rB)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (c6:0≤ -1-d∨0≤ d)
 (c5:0≤ k-2*z-2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (plusaug93:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (plusaug96:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (pluscut6:0≤ (-2)-(k-1*xr+rB)∨0≤ (k-1*xr+rB)-(0))
 (pluscut7:0≤ (-2)-(k-1*xr-1*uu)∨0≤ (k-1*xr-1*uu)-(0))
 (plusde:0≤ -s∨0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintD2:0≤ -d∨0≤ d-1)
 (bad62:7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycr k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Ys (YG (YR XBB (YX (YW Xa0 (YT X3 Xbi)) (YM XsP XHh))) (Yy (YI XAT (YO (YJ Xag XO) (YH X9 Xa6))) XMV)) (Yu (Yk (Yo (Yf Xai (Ym Xbt Xa9)) (Yz (Yt XaZ XaL) (Yv XEm Xaw))) (Yn (Yg Xao (Yx (Yd (Yc Xa (Ya XvG Xc))) Xaf)) (Yp (Yr (Yd (Yc Xa (Yb Xeu XL))) XEw) (Yq XaU XaH)))) (YS (YK (YA Xms (YE Xc9 Xz)) (YP XCl (YN XgL Xa3))) (Y2 (YV (YU Xow Xdo) (YZ XfF (Yd (Ye (Yc Xa (Yb Xy (Ya Xiw Xc))) (Yc Xa (Yb (Ya Xiw Xc) Xa)))))) (Y5 (Y3 (Yd (Ye (Yc Xa (Yb Xy (Yb Xiw XdD))) (Yc Xa (Yb (Yb Xiw XdD) Xa)))) (Yd (Ye Xcq (Yau (Yc Xa (Ya Xit Xbv)) (Yc Xa (Yb Xfz Xbv)))))) (Y6 XoF XyL)))))))
  (.d 47 (.d 38 0xa4200b81c5111046050a41c01884b9058523902c4e5a098151187a285405e1e8319101898f (.d 49 (.d 44 0xe840331100a250341a14838250000621074720189c0d0f00e0a01436148a028161f82f00c240683119018992 (.d 50 0xd080940e1b110844a0d071d40003108347211139404c210d8941e24162505e04188a06479018911 (.d 55 0x21921b8602 (.d 28 0x2142012d0b81340e02f1103a44a12d0a8b741c2cd0000fc420a5058214720751389643c0e90d81841e7ec178290621e0190960389d9018b14 (.d 54 0x191101c2c250703c000f0583472081303432190f0dc14070981c508a17810640c1b0206f110901c1861018913 (.d 56 (.d 51 (.d 29 0x970805b0b8d31103d0705d0005a0e8051083d1c9201305b0c05b0789416250178141905e198270605a0e259018a12 0x3d080570b8cf11009128e9070ac0e80b108290583d1c80513838130a50d05f07a4c1787c190681987d06259018a12) 0x3b10803750b8d010380311281790a85d107010304a9a10580c11c80191385110f02f10c00310d8cc0178e501982f01b01e01bf4901c0057090d190606e80e0d61018c16) 0x11080342e21110441a410714400030484472310f10414d0178206f301c05c24090606038a1018911)))))) 0x6d0800581c0643e17e2201d128368382f40001221045058368e403c4e0a8260350d8518a0ee85e06831439018a91)) (.d 55 0x30811038f128b0283070705831c8b138305071183098f0d8707851523173617961b95018812 (.d 43 0x300a15a178603 (.d 20 (.d 53 0x108404111016160444a108382905842390ec140288c0b098221b4a028148a0141a82037844240483119018992 (.d 29 (.d 52 Zk (.d 28 0x551080782170d540e0e18883991283a20507842a0828383c00e8006210514160828e41cd138782180e64366de0507a81781183402d06f1e00711a9018b95 0x11080185c6444220e1105868e4143c1a0a6c0a088a0305e0834061bc28481418081c79018891)) Zl)) (.d 53 (.d 20 0x5038c2c313a4463098828417906a9020709 0xc2c5118c2620a106a9020706) (.d 29 (.d 52 Zk (.d 50 0x61080610389112891028310700704849058191c849138190f0910d84507839151991720817900190481a003090f1018a13 (.d 48 0xbb0b8aa071e44aba83415072e81d014421882c151c87a275d4303b844790d816284bc5c0d0bc76182203214068490dec9018995 (.d 48 (.d 20 0x50ba41a300a03a90c0c2280a1c5a218206441bc70b (.d 28 0xa685c4840e13222139128508142942a0120d0590703b8045403a0e20b0591c84e89c544300ee111390d8ec0512a45c61c2f076180180d01106f2901c601018a98 (.d 41 0x2c2e420e03048682c14723a1e0d0104844241038141414a28b8b05e10301c1a050de1c24281c29018893 (.d 41 0x11a17119100468589c40a2d20e0850309b8040744213a0b0511c88c8784dc222321b05107a7b0a54645c2bc2f136182440d002c244601c0f1018a96 (.d 41 (.d 38 (.d 54 0x10c2e3689061070da062103a9682c0d1cac0261543c25808190c016110b4262a0a4cd170d82f02860020d06c1a8d8360786f2c83079018997 0x10c2e1d0a9841c510304412d90583472f0131543c27010e43013088e052cd173705e121801068381b0786f3d0621038e9018916) (.d 54 0x210b83444130a94448290701c02400e8247203138604c210f0443007088602871172185e06181506a301b0206f99018915 0xc10b8491104d0a8f107009030370081d048311c890130c10f0990c03708811040bc0a2a11729617836180101a0981b0301bd800e311018a16)) 0x303b00a0a2148604))))) (.d 28 0xe10b8c9038291110112863028450a8b106831071380e869058311c881139390c0ed05077089010dae11723617876180701a0501bc880e2f1018a17 0x7c2e1988865070320600c422082c291c87a1e1441414844050407a286345c280bc28180f0340786f1e07191018993))))) Zl))))))
  ⟨⟨⟨⟨⟨b0,⟨b1,d4⟩⟩,⟨⟨y,t⟩,⟨P,a8⟩⟩⟩,⟨⟨E,⟨e1,b2⟩⟩,⟨⟨d6,b9⟩,⟨u,a3⟩⟩⟩⟩,⟨⟨⟨a5,⟨j,A⟩⟩,⟨⟨d8,r⟩,⟨e5,n⟩⟩⟩,⟨⟨⟨V,K⟩,⟨D,d5⟩⟩,⟨⟨d0,d9⟩,⟨h,w⟩⟩⟩⟩⟩,⟨⟨⟨⟨b3,⟨d2,F⟩⟩,⟨⟨I,b4⟩,⟨J,e3⟩⟩⟩,⟨⟨a0,⟨N,c6⟩⟩,⟨⟨c5,old62⟩,⟨plusadv12,plusaug14⟩⟩⟩⟩,⟨⟨⟨plusaug2,⟨plusaug24,plusaug26⟩⟩,⟨⟨plusaug29,plusaug30⟩,⟨plusaug33,plusaug58⟩⟩⟩,⟨⟨⟨plusaug84,plusaug93⟩,⟨plusaug96,pluscut6⟩⟩,⟨⟨pluscut7,plusde⟩,⟨plusintD2,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 140000000 in
private theorem tree70qb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (b0:0≤ i)
 (b1:0≤ -i+e)
 (d4:0≤ 1-e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (E:0≤ z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d0:0≤ -a+o-2*R+T+2*g-uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (e3:0≤ rB)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (c6:0≤ -1-d∨0≤ d)
 (c5:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (d1:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (plusaug93:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (plusaug96:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (pluscut6:0≤ (-2)-(k-1*xr+rB)∨0≤ (k-1*xr+rB)-(0))
 (pluscut7:0≤ (-2)-(k-1*xr-1*uu)∨0≤ (k-1*xr-1*uu)-(0))
 (plusde:0≤ -s∨0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintA:0≤ -a∨0≤ a-1)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R):
 0≤7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v:=by
 by_contra! bad62
 rcases c5 with c5|c5;exact tree70qb_part7 b1 d4 y t P a8 e1 b8 b2 d6 Q b9 u a3 a5 j A d8 r e5 n c9 V K G D d5 d0 d9 h w b3 d2 F I b4 J a0 N W c6 c5 d1 old62 plusadv12 plusaug2 plusaug24 plusaug26 plusaug29 plusaug30 plusaug33 plusaug58 plusaug84 plusaug96 pluscut6 pluscut7 plusde plusintA plusintD2 plusone62 bad62;exact tree70qb_part8 b0 b1 d4 y t P a8 E e1 b2 d6 b9 u a3 a5 j A d8 r e5 n V K D d5 d0 d9 h w b3 d2 F I b4 J e3 a0 N c6 c5 old62 plusadv12 plusaug14 plusaug2 plusaug24 plusaug26 plusaug29 plusaug30 plusaug33 plusaug58 plusaug84 plusaug93 plusaug96 pluscut6 pluscut7 plusde plusintD2 bad62

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r70qb (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qb k l s a d o i b yy P R H T v):
 0≤7*k-3*l-5*s+6*d+3*o-2*(a%2)+34*i-17*b+15*yy-3*R+10*H+1*T+7*v:=by
 have old62:=row_d r pr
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 subst zd
 refine tree70qb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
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
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - nc;omega
 ·clear * - nd;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nc;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - old62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r23 r6;omega
 ·clear * - r32 r30 r18 na nb;omega
 ·clear * - r32 r30 r18 na nb;omega
 ·clear * - ;omega
 ·clear * - r32 r30 r18 na nb;omega
 ·clear * - r32 r30 r18 na nb;omega
 ·clear * - r32 r30 r18 na nb;omega
 ·clear * - r47;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r40;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionQb70
