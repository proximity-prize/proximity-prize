import ProximityPrize.SubmissionBinaryLower.CompanionHaUDefs63
import ProximityPrize.SubmissionBinaryLower.CpPrior60
import ProximityPrize.SubmissionBinaryLower.CompanionHaUFlatLeaf63_0
import ProximityPrize.SubmissionBinaryLower.CompanionHaUFlatLeaf63_1
import ProximityPrize.SubmissionBinaryLower.CompanionHaUFlatLeaf63_2
import ProximityPrize.SubmissionBinaryLower.CompanionHaUFlatLeaf63_3
import ProximityPrize.SubmissionBinaryLower.CompanionHaUFlatLeaf63_4
import ProximityPrize.SubmissionBinaryLower.CompanionHaUFlatLeaf63_5
import ProximityPrize.SubmissionBinaryLower.CompanionHaUFlatLeaf63_6
import ProximityPrize.SubmissionBinaryLower.CompanionHaUFlatLeaf63_7
import ProximityPrize.SubmissionBinaryLower.CompanionHaUFlatLeaf63_8
import ProximityPrize.SubmissionBinaryLower.CompanionHaUFlatLeaf63_9
import ProximityPrize.SubmissionBinaryLower.CompanionHaUFlatLeaf63_10
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem haFlatTree63 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE rZ rU:ℤ}
 (hypB:0≤ H) (hypC:0≤ k+2*i-m) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (hypI:0≤ a-z) (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr)
 (hypP:0≤ -i∨0≤ -1+i) (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA)
 (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (hypXh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g) (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (hypa2:0≤ -a-2*d+3*o+i) (hypa3:0≤ 2-rE) (hypa5:0≤ -a+o-2*R+T+2*g-uu)
 (hypa6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (hypb0:0≤ 1-z) (hypb1:0≤ 1-e)
 (hypb2:0≤ -g∨0≤ -yy) (hypb6:0≤ -1-d∨0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypc1:0≤ -xr∨0≤ -yr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc4:0≤ -a+o+yy-R+g-zz)
 (hypc7:0≤ uu-zz∨0≤ -yr+uu) (hypcutoN2dA0:o-2*d≤ 0∨1≤ o-2*d) (hypcutxrNrEA2:xr-rE≤ 4∨8≤ xr-rE)
 (hypd0:0≤ z) (hypd4:0≤ -xr+yr∨0≤ yr) (hypd7:0≤ -d∨0≤ -1+d)
 (hype4:0≤ m) (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypg1:0≤ -a+z∨0≤ -2+a-z)
 (hypg4:0≤ -4-4*R∨0≤ 4*R) (hypg5:0≤ -2*d+o) (hypg7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (hypg9:0≤ -z∨0≤ -1+z) (hypj:0≤ b) (hypj3:0≤ rE)
 (hypj5:0≤ yy-g+rA∨0≤ -4-yy+g-rA) (hypj7:0≤ -g∨0≤ a+2*d-i+4*g+e-m) (hypk7:0≤ 1-d∨0≤ -2+d)
 (hyplift18cut2:xr-zz-rE+rZ≤ 0∨4≤ xr-zz-rE+rZ) (hyplift1cut0:rU-rZ+rA≤ -4∨0≤ rU-rZ+rA) (hyplift1cut1:rU-rZ+rA≤ 0∨4≤ rU-rZ+rA)
 (hypm1:0≤ 3-d∨0≤ -4+d) (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o)
 (hypp1:0≤ 5-d∨0≤ -6+d) (hypr5:0≤ -xr+rE∨0≤ -4+xr-rE) (hyprUfrom:0≤rU)
 (hyprZend:rZ≤2) (hyprZfrom:0≤rZ) (hyprZsplit:rZ≤0∨2≤rZ)
 (hypt:0≤ yy) (hypuA:rU≤0) (hypuB:rE≤0∨zz≤xr)
 (hypuC:rZ≤0∨xr≤zz) (hypv0:0≤ -12-R+T+2*zz∨0≤ 8+R-T-2*zz) (hypw8:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g)
 (hypx:0≤ -i+e):0≤13*k-26*s+11*a+22*d+2*o-9*z+52*i-2*b+52*yy+52*H+26*v:=by
 by_contra! hneg
 have hyptargetBad:13*k-26*s+11*a+22*d+2*o-9*z+52*i-2*b+52*yy+52*H+26*v≤ -1:=by clear * - hneg;omega
 rcases hyplift1cut1 with hyplift1cut1|hyplift1cut1;{rcases hypa1 with hypa1|hypa1;{rcases hypc1 with hypc1|hypc1;{exact blockHaUFlat63_0 hypB hypC hypE hypF hypF0 hypI hypL hypS hypV hypXh hypa1 hypa2 hypa5 hypa6 hypb0 hypb1 hypb6 hypc0 hypc1 hypc2 hypc7 hypd0 hype4 hypf hypg1 hypg4 hypg5 hypg7 hypj hyplift1cut0 hyplift1cut1 hypn hypp hyprUfrom hyprZend hyprZsplit hypt hyptargetBad hypuA hypw8 hypx};{exact blockHaUFlat63_1 hypB hypC hypE hypF hypF0 hypI hypL hypS hypV hypXh hypa1 hypa2 hypa5 hypa6 hypb0 hypb1 hypb2 hypb6 hypc1 hypc2 hypc7 hypd0 hype4 hypf hypg4 hypg5 hypg7 hypj hyplift1cut0 hyplift1cut1 hypn hypp hyprUfrom hyprZend hyprZsplit hypt hyptargetBad hypuA hypw8 hypx}};{rcases hypc7 with hypc7|hypc7;{exact blockHaUFlat63_2 hypB hypC hypE hypF hypF0 hypG hypI hypL hypS hypV hypW hypXh hypa1 hypa2 hypa5 hypa6 hypb0 hypb1 hypb6 hypc0 hypc1 hypc2 hypc4 hypc7 hypd0 hype4 hypg4 hypg5 hypg7 hypj hyplift1cut1 hypn hypp hyprUfrom hyprZend hypt hyptargetBad hypuC hypx};{rcases hypw8 with hypw8|hypw8;{rcases hypn with hypn|hypn;{exact blockHaUFlat63_3 hypB hypC hypE hypF0 hypG hypI hypL hypS hypV hypW hypXh hypa1 hypa2 hypa5 hypa6 hypb0 hypb1 hypb2 hypb6 hypc0 hypc2 hypc7 hypcutoN2dA0 hypd0 hypd4 hype4 hypf hypg4 hypg5 hypg7 hypj hyplift1cut1 hypn hypp hyprUfrom hyprZend hyptargetBad hypw8 hypx};{rcases hypb6 with hypb6|hypb6;{exact blockHaUFlat63_4 hypB hypC hypE hypF0 hypI hypL hypS hypV hypW hypXh hypa1 hypa2 hypa5 hypb1 hypb6 hypc0 hypc1 hypc2 hypc4 hypc7 hypd0 hypd4 hype4 hypf hypg4 hypg7 hypj hypj7 hyplift1cut0 hyplift1cut1 hypn hypp hyprUfrom hyprZend hyprZsplit hypt hyptargetBad hypuA hypuC hypx};{rcases hyprZsplit with hyprZsplit|hyprZsplit;{exact blockHaUFlat63_5 hypB hypC hypE hypF0 hypG hypI hypL hypP hypV hypW hypXh hypa1 hypa2 hypa5 hypa6 hypb0 hypb1 hypb6 hypc0 hypc2 hypc7 hypcutoN2dA0 hypd0 hypd4 hype4 hypf hypg4 hypg5 hypg7 hypg9 hypj hypj7 hyplift1cut1 hypn hypp hyprUfrom hyprZsplit hypt hyptargetBad hypw8 hypx};{rcases hyplift1cut0 with hyplift1cut0|hyplift1cut0;{exact blockHaUFlat63_6 hypB hypC hypE hypF0 hypI hypV hypW hypXh hypa1 hypa2 hypa5 hypa6 hypb0 hypb1 hypb6 hypc0 hypc2 hypc4 hypc7 hypd0 hypd4 hype4 hypg5 hypg7 hypj hyplift1cut0 hypn hypp hyprUfrom hyprZend hyprZsplit hypt hyptargetBad hypuC hypx};{rcases hypuB with hypuB|hypuB;{exact blockHaUFlat63_7 hypB hypC hypE hypF hypF0 hypG hypI hypL hypM hypP hypV hypW hypXh hypa1 hypa2 hypa5 hypa6 hypb0 hypb1 hypb2 hypb6 hypc0 hypc1 hypc2 hypc4 hypc7 hypcutoN2dA0 hypcutxrNrEA2 hypd0 hypd4 hypg1 hypg4 hypg5 hypg7 hypj hypj3 hypj5 hypk7 hyplift18cut2 hyplift1cut0 hyplift1cut1 hypm1 hypn hypp hypp1 hyprUfrom hyprZend hyprZsplit hypt hyptargetBad hypuA hypuB hypuC hypv0 hypw8 hypx};{exact blockHaUFlat63_8 hypB hypC hypE hypF hypF0 hypG hypI hypL hypM hypP hypV hypW hypXh hypa1 hypa2 hypa3 hypa5 hypa6 hypb0 hypb1 hypb2 hypb6 hypc0 hypc1 hypc2 hypc4 hypc7 hypcutoN2dA0 hypcutxrNrEA2 hypd0 hypd4 hypd7 hypg1 hypg5 hypg7 hypg9 hypj hypj3 hypj5 hypk7 hyplift18cut2 hyplift1cut0 hyplift1cut1 hypm1 hypn hypp hypr5 hyprUfrom hyprZend hyprZsplit hypt hyptargetBad hypuA hypuB hypuC hypw8 hypx}}}}}};{exact blockHaUFlat63_9 hypB hypC hypE hypF hypF0 hypG hypI hypL hypM hypS hypV hypW hypXh hypa1 hypa2 hypa3 hypa5 hypa6 hypb0 hypb1 hypb6 hypc0 hypc1 hypc2 hypc4 hypc7 hypcutxrNrEA2 hypd0 hypd4 hype4 hypg4 hypg5 hypg7 hypj hypj3 hyplift18cut2 hyplift1cut1 hypn hypp hyprUfrom hyprZend hypt hyptargetBad hypuC hypw8 hypx}}}};{exact blockHaUFlat63_10 hypS hyplift1cut1 hyprZfrom hypuA}

section
open Companion32
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row63if {W:ℤ} (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (aux:HaUAt63 true k o l a g yy R T H W):
 0≤13*k-26*s+11*a+22*d+2*o-9*(a%2)+52*i-2*b+52*yy+52*H+26*v:=by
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
 obtain ⟨J,Wprev,je,we,op⟩:=loc_old r.raw rfl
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
 have up:=aux xr yr uu zz ex ey eu ez
 simp only[HaUPoint63,ite_true,ite_false,Bool.false_eq_true] at up
 refine haFlatTree63 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rE:=((xr)%4)) (rZ:=(zz%4)) (rU:=(uu%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r34;omega
 ·clear * - r11;omega
 ·clear * - r27;omega
 ·clear * - ez;omega
 ·clear * - r3;omega
 ·clear * - pc;omega
 ·clear * - r5;omega
 ·clear * - r38;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r12 r8;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu;omega
 ·clear * - pe;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - red;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - tz;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - tu;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ty;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r15 r18;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - r3;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - r18 r19 r42 r43;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - op eu ez na;omega
 ·clear * - op eu ez na;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - r15 r18;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - nf;omega
 ·clear * - ;omega
 ·clear * - nf;omega
 ·clear * - r17;omega
 ·clear * - up;omega
 ·clear * - up;omega
 ·clear * - up;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - r0;omega
end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
