import ProximityPrize.SubmissionBinaryLower.CpPrior60
import ProximityPrize.SubmissionBinaryLower.CompanionLeaf63_0
import ProximityPrize.SubmissionBinaryLower.CompanionLeaf63_1
import ProximityPrize.SubmissionBinaryLower.CompanionLeaf63_2
import ProximityPrize.SubmissionBinaryLower.CompanionLeaf63_3
import ProximityPrize.SubmissionBinaryLower.CompanionLeaf63_4
import ProximityPrize.SubmissionBinaryLower.CompanionLeaf63_5
import ProximityPrize.SubmissionBinaryLower.CompanionLeaf63_6
import ProximityPrize.SubmissionBinaryLower.CompanionLeaf63_7
import ProximityPrize.SubmissionBinaryLower.CompanionLeaf63_8
import ProximityPrize.SubmissionBinaryLower.CompanionLeaf63_9
import ProximityPrize.SubmissionBinaryLower.CompanionLeaf63_10
import ProximityPrize.SubmissionBinaryLower.CompanionLeaf63_11
import ProximityPrize.SubmissionBinaryLower.CompanionLeaf63_12
import ProximityPrize.SubmissionBinaryLower.CompanionLeaf63_13
import ProximityPrize.SubmissionBinaryLower.CompanionLeaf63_14
import ProximityPrize.SubmissionBinaryLower.CompanionLeaf63_15
import ProximityPrize.SubmissionBinaryLower.CompanionLeaf63_16
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000


private theorem nqTree63 {k l s a d o z i b yy R H T w g e m π₀ yr zz y g₁ zd P rA rB rC:ℤ}
 (A:0≤ -a+2*o+i+y) (BOOST:b≤0∨1≤a∧m≤0∨m+1≤k+2*i) (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (E:0≤ a-o-yy+R-g+zz) (E5:0≤ i-b) (F:0≤ -i+e)
 (G:0≤ yy) (hH63:0≤H) (I:0≤ 1-y)
 (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (ONE:b≤0∨a≤0∨2≤a∨0≤k∨0≤R) (P1:P-d≥2*g∨P-d≤2*g-2)
 (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB) (U:0≤ 1-rC) (W:0≤ 1-rB)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (a1:0≤ zd) (a4:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (a5:0≤ g₁) (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (a9:0≤ 2*o+4*g-m)
 (b63:0≤b) (b0:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (b2:0≤ a)
 (b8:0≤ 1+4*T+π₀) (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (c1:0≤ 2*a+2*i+4*R+m) (c3:0≤ 1-i-H) (c6:0≤ w+rA)
 (d2:0≤ 1-rA) (d3:0≤ 1+4*R-e+π₀) (d9:0≤ a-z)
 (e2:0≤ m) (g8:0≤ -1-R∨0≤ R) (gradezero:0≤ 7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P)
 (h:0≤ k+2*i-m) (h3:0≤ 1-z) (h9:0≤ y)
 (j9:0≤ 2*d-o∨0≤ -1-2*d+o) (l8:0≤ -4-k-2*o-2*R+2*rA∨0≤ k+2*o+2*R-2*rA) (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (old:0≤12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w) (q:0≤ -d+P) (r:0≤ k+3*i+T)
 (rt2:k+R+T≥0∨k+R+T≤ -2) (rt4:k-R-T≥0∨k-R-T≤ -2) (u:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (u5:0≤ -2-d-2*R-P∨0≤ d+2*R+P) (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC):0≤23*k-9*l-20*s+7*a+5*d+2*o-7*z+89*i-13*b-4*R+5*H+6*w+9*P:=by
 by_contra! hneg
 have targetBad:23*k-9*l-20*s+7*a+5*d+2*o-7*z+89*i-13*b-4*R+5*H+6*w+9*P≤ -1:=by clear * - hneg;omega
 rcases v with v|v;{rcases c with c|c|c;{exact nqBlock63_0 A BOOST E5 hH63 I W Xh a4 a9 b63 b2 c c1 c3 c6 d2 d9 e2 g8 gradezero h h3 j9 l8 n q targetBad v};{exact nqBlock63_1 A BOOST E5 F hH63 I K ONE W Xh a1 a8 a9 b63 b2 c c1 c3 c6 d2 d3 d9 e2 g8 gradezero h h3 j9 l8 n q targetBad v};{rcases a4 with a4|a4;{rcases K with K|K;{exact nqBlock63_2 A BOOST D E5 F hH63 I K ONE Q9 W Xh a4 a5 a8 a9 b63 b0 b2 b8 c c0 c1 c3 c6 d2 d3 d9 e2 gradezero h h3 h9 j9 n old q r targetBad u u5 v};{exact nqBlock63_3 A BOOST D E5 F hH63 I K ONE P1 Q9 W Xh a4 a5 a8 a9 b63 b0 b2 b8 c c0 c1 c3 c6 d2 d3 d9 e2 gradezero h h3 h9 j9 n old q r targetBad u u5 v}};{rcases K with K|K;{rcases a8 with a8|a8;{exact nqBlock63_4 A BOOST E5 F hH63 I K ONE Q9 W Xh a4 a5 a8 a9 b63 b0 b2 b8 c c1 c3 c6 d2 d3 d9 e2 gradezero h h3 h9 j9 n old q r targetBad u u5 v};{exact nqBlock63_5 A BOOST D E5 F hH63 I K Q9 W Xh a4 a5 a8 a9 b63 b0 b2 b8 c c0 c1 c3 c6 d2 d3 d9 e2 gradezero h h3 h9 j9 n old q r targetBad u u5 v}};{rcases a8 with a8|a8;{exact nqBlock63_6 A BOOST D E5 F hH63 I K ONE Q9 W Xh a4 a5 a8 a9 b63 b2 b8 c c0 c1 c3 c6 d2 d3 d9 e2 gradezero h h3 j9 n old q r targetBad u u5 v};{exact nqBlock63_7 A BOOST D E5 F hH63 I K P1 Q9 W Xh a4 a5 a8 a9 b63 b0 b2 b8 c c0 c1 c3 c6 d2 d3 d9 e2 gradezero h h3 h9 j9 n old q r targetBad u u5 v}}}}};{rcases c with c|c|c;{exact nqBlock63_8 A BOOST E E5 G hH63 I U Xh a4 a9 b63 b2 c c1 c3 c6 d2 d9 e2 g8 gradezero h h3 j9 l8 n q targetBad v};{exact nqBlock63_9 A BOOST E E5 F G hH63 I K ONE U Xh a1 a4 a8 a9 b63 b2 c c1 c3 c6 d2 d3 d9 e2 g8 gradezero h h3 j9 l8 n q targetBad v};{rcases a4 with a4|a4;{rcases K with K|K;{rcases a8 with a8|a8;{exact nqBlock63_10 A BOOST E E5 F G hH63 I K ONE U Xh a4 a5 a8 a9 b63 b0 b2 b8 c c1 c3 c6 d2 d3 d9 e2 gradezero h h3 j9 n old q r targetBad u5 v};{exact nqBlock63_11 A BOOST D E E5 F G hH63 I K ONE U Xh a4 a5 a8 a9 b63 b0 b2 b8 c c0 c3 c6 d2 d3 d9 e2 gradezero h h3 j9 n old q r targetBad u u5 v}};{exact nqBlock63_12 A BOOST D E E5 F G hH63 I K ONE U Xh a4 a5 a8 a9 b63 b0 b2 b8 c c1 c3 c6 d2 d3 d9 e2 gradezero h h3 h9 l8 n old q r targetBad u u5 v}};{rcases K with K|K;{rcases a8 with a8|a8;{exact nqBlock63_13 A BOOST D E E5 F G hH63 I K ONE U Xh a4 a5 a8 a9 b63 b0 b2 b8 c c1 c3 c6 d2 d3 d9 e2 gradezero h h3 h9 j9 l8 n old q r rt2 rt4 targetBad u v};{exact nqBlock63_14 A BOOST D E E5 F G hH63 I K ONE U Xh a4 a5 a8 a9 b63 b2 b8 c c1 c3 c6 d2 d3 d9 e2 gradezero h h3 j9 l8 n old q r rt4 targetBad u u5 v}};{rcases a8 with a8|a8;{exact nqBlock63_15 A BOOST E E5 F G hH63 I K ONE U Xh a4 a5 a8 a9 b63 b0 b2 b8 c c1 c3 c6 d2 d3 d9 e2 gradezero h h3 h9 j9 l8 n old q r rt2 rt4 targetBad u u5 v};{exact nqBlock63_16 A BOOST D E E5 F G hH63 I K U Xh a4 a5 a8 a9 b63 b0 b2 b8 c c1 c3 c6 d2 d3 d9 e2 gradezero h h3 h9 j9 l8 n old q r rt4 targetBad u u5 v}}}}}

section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row63q_from_prior (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v)
 (given_q:0≤grade .nq k l s a d o (a%2) i b yy P R H T v w)
 (given_62q:0≤ 12*k-4*l-10*s+a+4*d-(a%2)+49*i-8*b+4*P-2*R+T+2*w):
 0≤ 23*k-9*l-20*s+7*a+5*d+2*o-7*(a%2)+89*i-13*b-4*R+5*H+6*w+9*P:=by
 have oldgrade:=given_q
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
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 refine nqTree63 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (yr:=yr) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r6 r7;omega
 ·by_cases hb:b=1
  ·by_cases hp:a=0∨0<m
   ·exact Or.inr (Or.inr (r33 hb hp))
   ·clear * - hp r5;omega
  ·clear * - hb r3 r0;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ez;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - yr0;omega
 ·exact r34
 ·clear * - r13;omega
 ·clear * - r12 r8;omega
 ·by_cases hb:b=1
  ·by_cases ha:a=1
   ·by_cases hk:k= -2
    ·exact Or.inr (Or.inr (Or.inr (Or.inr (r40 hb ha hk))))
    ·clear * - hk r32 r0 r9 r11;omega
   ·clear * - ha;omega
  ·clear * - hb r3 r0;omega
 ·clear * - r45;omega
 ·clear * - ex r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nonzero;omega
 ·clear * - r17;omega
 ·clear * - r8 tr;omega
 ·clear * - r28;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r8;omega
 ·exact r3.1
 ·clear * - r46 r7 r8;omega
 ·clear * - r5;omega
 ·clear * - r24;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r35;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - r39;omega
 ·clear * - r5;omega
 ·clear * - r9;omega
 ·clear * - ;omega
 ·simp only[grade] at oldgrade;linarith only[oldgrade]
 ·clear * - r11;omega
 ·clear * - ;omega
 ·clear * - r13;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - ey;omega
 ·exact given_62q
 ·clear * - r43;omega
 ·clear * - r38;omega
 ·clear * - na r32;omega
 ·clear * - na r32;omega
 ·clear * - r0 r18 r27 r29;omega
 ·clear * - r45;omega
 ·clear * - nd;omega
end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
