import ProximityPrize.SubmissionBinaryLower.CompanionFourDefs63
import ProximityPrize.SubmissionBinaryLower.CpPrior60
import ProximityPrize.SubmissionBinaryLower.CompanionFourActiveLeaf63_0
import ProximityPrize.SubmissionBinaryLower.CompanionFourActiveLeaf63_1
import ProximityPrize.SubmissionBinaryLower.CompanionFourActiveLeaf63_2
import ProximityPrize.SubmissionBinaryLower.CompanionFourActiveLeaf63_3
import ProximityPrize.SubmissionBinaryLower.CompanionFourActiveLeaf63_4
import ProximityPrize.SubmissionBinaryLower.CompanionFourActiveLeaf63_5
import ProximityPrize.SubmissionBinaryLower.CompanionFourActiveLeaf63_6
import ProximityPrize.SubmissionBinaryLower.CompanionFourActiveLeaf63_7
import ProximityPrize.SubmissionBinaryLower.CompanionFourActiveLeaf63_8
import ProximityPrize.SubmissionBinaryLower.CompanionFourActiveLeaf63_9
import ProximityPrize.SubmissionBinaryLower.CompanionFourActiveLeaf63_10
import ProximityPrize.SubmissionBinaryLower.CompanionFourActiveLeaf63_11
import ProximityPrize.SubmissionBinaryLower.CompanionFourActiveLeaf63_12
import ProximityPrize.SubmissionBinaryLower.CompanionFourActiveLeaf63_13
import ProximityPrize.SubmissionBinaryLower.CompanionFourActiveLeaf63_14
import ProximityPrize.SubmissionBinaryLower.CompanionFourActiveLeaf63_15
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem fourActiveTree63 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA w rU rX rZ:ℤ}
 (hypA:0≤ l+2*a-o+4*R-2*g+2*yr) (hypC:0≤ k+2*i-m) (hypD:0≤ -i+e)
 (hypE:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (hypI:0≤ -k+2*a+4*R-4*H+2*xr) (hypJ:0≤ -l+2*s-o)
 (hypK:0≤ i-b) (hypN:0≤ -a+o-2*R+T+2*g-uu) (hypONE:b≤0∨a≤0∨2≤a∨0≤k∨0≤R)
 (hypP:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypQ:0≤ -xr∨0≤ -yr) (hypS:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (hypU:0≤ -R+T∨0≤ -4+R-T) (hypX:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (hypa0:0≤ k-2*a-4*R+4*H-2*xr)
 (hypa5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H) (hypa8:0≤ -d+o-z+i) (hypb0:0≤ 4-rA)
 (hypb1:0≤ 1+4*T+π₀) (hypb2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g) (hypb3:0≤ -H+e)
 (hypb4:0≤ -R-T+v+rA) (hypb6:0≤ -a-2*d+3*o+i) (hypb7:0≤ 1+4*R-e+π₀)
 (hypc0:0≤ a-o+2*R-T-2*g+uu) (hypc1:0≤ 2*a+2*i+4*R+m) (hypc2:0≤ -a+z∨0≤ -2+a-z)
 (hypc6:0≤ 1-i-H) (hypc9:0≤ uu-zz∨0≤ -yr+uu) (hypd6:0≤ -2*d+o)
 (hypd8:0≤ -H∨0≤ -1+H) (hypd9:0≤ -i∨0≤ -1+i) (hype0:0≤ a)
 (hype7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr) (hypextra0s10:xr≤ 16∨20≤ xr) (hypextra38s2:zz-rZ≤ 0∨8≤ zz-rZ)
 (hypextra44s1:uu-2*yr-rU≤ -8∨0≤ uu-2*yr-rU) (hypextra45s0:uu-2*g-rU≤ -16∨-8≤ uu-2*g-rU) (hypextra55s7:k-2*z-xr≤ 4∨8≤ k-2*z-xr)
 (hypextra8s2:g≤ 0∨4≤ g) (hypf:0≤ yy) (hypf3:0≤ 2*o+4*g-m)
 (hypf6:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (hypf7:0≤ z) (hypg0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (hypg9:0≤ 1-e) (hyph1:0≤ -m∨0≤ -1+m) (hyph6:0≤ -2*l+4*i+3*m)
 (hyph9:0≤ -k-2*z+R-T∨0≤ -4+k+2*z-R+T) (hyphiU:rU≤4) (hyphiX:rX≤4)
 (hyphiZ:rZ≤4) (hypj:0≤ H) (hypk6:0≤ a-o-yy+R-g+zz)
 (hypl7:0≤ -4-k-2*z+R-T∨0≤ k+2*z-R+T) (hyploU:0≤rU) (hypm3:0≤ -xr+yr∨0≤ yr)
 (hypm7:0≤ -a∨0≤ -1+a) (hypn4:0≤ -k+2*z+xr∨0≤ -4+k-2*z-xr) (hypp9:0≤ m)
 (hypr:0≤ 1+2*d-o) (hypt:0≤ 1-z) (hypu:0≤ k+3*i+T)
 (hypul0:-rU≤4*w) (hypul1:xr-rX≤4*w+uu∨zz-rZ≤4*w+uu) (hypw:0≤ i)
 (hypx:0≤ g) (hypy:0≤ a-z):0≤13*k-l+5*a-3*z+43*i-8*b+2*R+T+7*v+4*w:=by
 by_contra! hneg
 have hyptargetBad:13*k-l+5*a-3*z+43*i-8*b+2*R+T+7*v+4*w≤ -1:=by clear * - hneg;omega
 rcases hypQ with hypQ|hypQ;{rcases hypm3 with hypm3|hypm3;{rcases hypd9 with hypd9|hypd9;{exact blockFourActive63_0 hypA hypC hypD hypE hypI hypJ hypK hypN hypP hypQ hypS hypa0 hypa5 hypa8 hypb0 hypb2 hypb3 hypb4 hypb6 hypb7 hypc0 hypc2 hypc9 hypd6 hypd8 hypd9 hype0 hype7 hypextra44s1 hypextra55s7 hypextra8s2 hypf hypf3 hypf7 hypg0 hyph1 hyph6 hyph9 hyphiU hypj hypk6 hypl7 hyploU hypm3 hypm7 hypn4 hypp9 hypr hypt hyptargetBad hypu hypul0 hypw hypx hypy};{exact blockFourActive63_1 hypA hypC hypD hypE hypI hypJ hypK hypN hypONE hypP hypQ hypS hypU hypa0 hypa5 hypb0 hypb1 hypb2 hypb4 hypb6 hypb7 hypc0 hypc1 hypc6 hypd6 hypd9 hype0 hype7 hypextra44s1 hypextra45s0 hypextra55s7 hypf hypf6 hypf7 hypg0 hypg9 hyph6 hyphiU hypj hypl7 hypm3 hypm7 hypn4 hypp9 hypr hypt hyptargetBad hypu hypul0 hypx hypy}};{rcases hypd9 with hypd9|hypd9;{exact blockFourActive63_2 hypA hypC hypD hypE hypI hypJ hypK hypN hypP hypQ hypS hypU hypa0 hypa5 hypb0 hypb2 hypb3 hypb4 hypb6 hypb7 hypc0 hypc2 hypd8 hypd9 hype0 hype7 hypextra44s1 hypf hypf7 hypg0 hyph1 hyph6 hyphiU hypj hypl7 hypm3 hypn4 hypp9 hypr hypt hyptargetBad hypu hypul0 hypw hypx hypy};{exact blockFourActive63_3 hypA hypC hypD hypE hypI hypK hypN hypONE hypP hypQ hypS hypa0 hypb0 hypb1 hypb2 hypb4 hypb6 hypb7 hypc0 hypc1 hypc6 hypd9 hype0 hype7 hypextra44s1 hypf hypf3 hypf6 hypf7 hypg0 hypg9 hyph6 hyphiU hypj hypl7 hyploU hypm3 hypp9 hypr hypt hyptargetBad hypu hypul0 hypx hypy}}};{rcases hypm3 with hypm3|hypm3;{rcases hypd9 with hypd9|hypd9;{exact blockFourActive63_4 hypA hypC hypD hypE hypI hypJ hypK hypN hypP hypQ hypS hypU hypa0 hypa5 hypa8 hypb0 hypb1 hypb2 hypb3 hypb4 hypb6 hypb7 hypc1 hypc2 hypc9 hypd6 hypd8 hypd9 hype0 hypextra44s1 hypextra55s7 hypextra8s2 hypf hypf3 hypf7 hypg0 hypg9 hyph1 hyph6 hyph9 hyphiU hypj hypk6 hypl7 hypm3 hypm7 hypn4 hypp9 hypr hypt hyptargetBad hypu hypul0 hypw hypx hypy};{rcases hypc9 with hypc9|hypc9;{exact blockFourActive63_5 hypA hypC hypD hypE hypI hypK hypN hypONE hypP hypQ hypS hypa0 hypb0 hypb1 hypb2 hypb4 hypb6 hypb7 hypc1 hypc6 hypc9 hypd9 hype0 hype7 hypextra44s1 hypf hypf3 hypf6 hypf7 hypg0 hypg9 hyph6 hyphiU hypj hypk6 hyploU hypm3 hypp9 hypr hypt hyptargetBad hypu hypul0 hypx hypy};{exact blockFourActive63_6 hypA hypC hypD hypE hypI hypJ hypK hypN hypONE hypP hypQ hypS hypU hypa0 hypa5 hypb0 hypb1 hypb2 hypb4 hypb6 hypb7 hypc0 hypc1 hypc6 hypc9 hypd6 hypd9 hype0 hype7 hypextra44s1 hypextra45s0 hypextra55s7 hypf hypf6 hypf7 hypg0 hypg9 hyph6 hyphiU hypj hypl7 hypm3 hypm7 hypn4 hypp9 hypr hypt hyptargetBad hypu hypul0 hypx hypy}}};{rcases hypd9 with hypd9|hypd9;{rcases hypul1 with hypul1|hypul1;{exact blockFourActive63_7 hypA hypC hypD hypE hypI hypJ hypK hypN hypP hypQ hypS hypU hypX hypa0 hypa5 hypa8 hypb0 hypb1 hypb2 hypb3 hypb4 hypb6 hypb7 hypc1 hypc2 hypc9 hypd6 hypd8 hypd9 hype0 hype7 hypextra44s1 hypextra8s2 hypf hypf3 hypf7 hypg0 hypg9 hyph1 hyph6 hyph9 hyphiU hyphiX hypj hypk6 hypl7 hypm3 hypn4 hypp9 hypr hypt hyptargetBad hypu hypul0 hypul1 hypw hypx hypy};{rcases hypd8 with hypd8|hypd8;{exact blockFourActive63_8 hypA hypC hypD hypE hypI hypJ hypK hypN hypP hypQ hypS hypU hypX hypa0 hypa5 hypa8 hypb0 hypb1 hypb2 hypb4 hypb6 hypb7 hypc0 hypc1 hypc2 hypc9 hypd6 hypd8 hypd9 hype0 hype7 hypextra38s2 hypextra44s1 hypextra8s2 hypf hypf3 hypf7 hypg0 hyph1 hyph6 hyph9 hyphiU hyphiZ hypj hypk6 hyploU hypm3 hypn4 hypp9 hypr hypt hyptargetBad hypu hypul0 hypul1 hypw hypx hypy};{exact blockFourActive63_9 hypA hypC hypD hypI hypJ hypK hypN hypP hypQ hypS hypU hypX hypa0 hypa5 hypa8 hypb0 hypb1 hypb2 hypb3 hypb4 hypb6 hypb7 hypc2 hypc6 hypc9 hypd6 hypd8 hypd9 hype0 hype7 hypextra0s10 hypextra38s2 hypextra44s1 hypextra8s2 hypf hypf3 hypf7 hypg0 hypg9 hyph6 hyph9 hyphiU hyphiZ hypj hypk6 hypl7 hypm3 hypn4 hypp9 hypr hypt hyptargetBad hypu hypul0 hypul1 hypw hypx hypy}}};{rcases hypul1 with hypul1|hypul1;{rcases hypc9 with hypc9|hypc9;{exact blockFourActive63_10 hypA hypC hypD hypE hypI hypK hypN hypONE hypP hypQ hypS hypa0 hypb0 hypb1 hypb2 hypb4 hypb6 hypb7 hypc1 hypc6 hypc9 hypd9 hype0 hype7 hypextra44s1 hypextra8s2 hypf hypf3 hypf6 hypf7 hypg0 hypg9 hyph6 hyphiU hypj hypk6 hypm3 hypp9 hypr hypt hyptargetBad hypu hypul0 hypx hypy};{exact blockFourActive63_11 hypA hypC hypD hypE hypI hypJ hypK hypN hypONE hypP hypQ hypS hypX hypa0 hypa5 hypb0 hypb1 hypb2 hypb4 hypb6 hypb7 hypc1 hypc6 hypc9 hypd6 hypd9 hype0 hype7 hypextra44s1 hypextra8s2 hypf hypf3 hypf6 hypf7 hypg0 hypg9 hyph6 hyphiU hyphiX hypj hypl7 hypm3 hypp9 hypr hypt hyptargetBad hypu hypul0 hypul1 hypx hypy}};{rcases hypextra38s2 with hypextra38s2|hypextra38s2;{rcases hypc9 with hypc9|hypc9;{exact blockFourActive63_12 hypA hypC hypD hypE hypI hypK hypN hypONE hypP hypQ hypS hypa0 hypb0 hypb1 hypb2 hypb4 hypb6 hypb7 hypc1 hypc6 hypc9 hypd9 hype0 hype7 hypextra44s1 hypextra8s2 hypf hypf3 hypf6 hypf7 hypg0 hypg9 hyph6 hyphiU hypj hypk6 hypm3 hypp9 hypr hypt hyptargetBad hypu hypul0 hypx hypy};{exact blockFourActive63_13 hypA hypC hypD hypE hypI hypJ hypK hypN hypONE hypP hypQ hypS hypX hypa0 hypa5 hypb0 hypb1 hypb2 hypb4 hypb6 hypb7 hypc1 hypc6 hypc9 hypd6 hypd9 hype0 hype7 hypextra38s2 hypextra44s1 hypextra8s2 hypf hypf3 hypf6 hypf7 hypg0 hypg9 hyph6 hyphiU hyphiZ hypj hypk6 hypl7 hypm3 hypp9 hypr hypt hyptargetBad hypu hypul0 hypul1 hypx hypy}};{rcases hypc9 with hypc9|hypc9;{exact blockFourActive63_14 hypA hypC hypD hypE hypI hypK hypN hypONE hypP hypQ hypS hypa0 hypb0 hypb1 hypb2 hypb4 hypb6 hypb7 hypc1 hypc6 hypc9 hypd9 hype0 hype7 hypextra44s1 hypextra8s2 hypf hypf3 hypf6 hypf7 hypg0 hypg9 hyph6 hyphiU hypj hypk6 hypm3 hypp9 hypr hypt hyptargetBad hypu hypul0 hypx hypy};{exact blockFourActive63_15 hypA hypC hypD hypE hypI hypJ hypK hypN hypONE hypP hypQ hypS hypa0 hypa5 hypb0 hypb1 hypb2 hypb4 hypb6 hypb7 hypc1 hypc6 hypc9 hypd6 hypd9 hype0 hype7 hypextra38s2 hypextra44s1 hypextra8s2 hypf hypf3 hypf6 hypf7 hypg0 hypg9 hyph6 hyph9 hyphiU hypj hypm3 hypp9 hypr hypt hyptargetBad hypu hypul0 hypul1 hypx hypy}}}}}}

section
open Companion32
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row63ka {w₀:ℤ} (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w₀) (pr:Prior .four k l s a d o i b yy P R H T v)
 (aux:FourAt63 false (k+4*H) o l a g yy R T w):
 0≤13*k-l+5*a-3*(a%2)+43*i-8*b+2*R+T+7*v+4*w:=by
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
 have extra:=aux xr yr uu zz ex ey eu ez
 change xr%4=0 ∧ yr%4=0 ∧ zz%4=0 ∧ uu%4=0 ∧ -(uu%8)≤4*w ∧ (xr-xr%8≤4*w+uu ∨ zz-zz%8≤4*w+uu) at extra
 obtain ⟨dx,dy4,dz,du,ul0,ul1⟩:=extra
 refine fourActiveTree63 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (w:=w) (rU:=(uu%8)) (rX:=(xr%8)) (rZ:=(zz%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - ey;omega
 ·clear * - r11;omega
 ·clear * - r0;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - r45;omega
 ·clear * - r3;omega
 ·clear * - eu;omega
 ·by_cases hb:b=1
  ·by_cases ha:a=1
   ·by_cases hk:k= -2
    ·exact Or.inr (Or.inr (Or.inr (Or.inr (r40 hb ha hk))))
    ·clear * - hk r32 r0 r9 r11;omega
   ·clear * - ha;omega
  ·clear * - hb r3 r0;omega
 ·clear * - ey;omega
 ·clear * - tz;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - pa;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r24;omega
 ·clear * - la;omega
 ·clear * - hh;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r39;omega
 ·clear * - eu;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - ;omega
 ·clear * - r35;omega
 ·clear * - tu;omega
 ·clear * - r15 r18;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r5;omega
 ·clear * - ex ey je op we;omega
 ·clear * - dx;omega
 ·clear * - r0;omega
 ·clear * - dy4;omega
 ·clear * - op red;omega
 ·clear * - ex dx;omega
 ·clear * - op red;omega
 ·clear * - r17;omega
 ·clear * - r10 r8;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r0;omega
 ·clear * - ;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - ex ey je op we;omega
 ·clear * - du;omega
 ·clear * - dx;omega
 ·clear * - dz;omega
 ·clear * - r34;omega
 ·clear * - ez;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r0;omega
 ·clear * - ty;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r9;omega
 ·clear * - r15 r18;omega
 ·clear * - ;omega
 ·clear * - r38;omega
 ·exact ul0
 ·exact ul1
 ·clear * - r0;omega
 ·clear * - r27;omega
 ·clear * - r5;omega
end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
