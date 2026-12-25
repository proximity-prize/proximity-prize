import ProximityPrize.SubmissionBinaryLower.CompanionNrFlat67Part6
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem tree67NrFlat_part73 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases A with A|A
 ·exact tree67NrFlat_part47 M j4 U a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 c9 e1 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 bad62
 ·exact tree67NrFlat_part72 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug40 plusaug41 plusaug42 plusaug8 plusaug89 pluscross67 pluscut3 pluslocal67 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62

set_option maxHeartbeats 14000000 in
private theorem tree67NrFlat_part74 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases b4 with b4|b4
 ·exact tree67NrFlat_part33 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug40 plusaug41 plusaug42 plusaug8 plusaug89 pluscross67 pluscut3 pluslocal67 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62
 ·exact tree67NrFlat_part73 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug40 plusaug41 plusaug42 plusaug8 plusaug89 pluscross67 pluscut3 pluslocal67 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62

set_option maxHeartbeats 140000000 in
private theorem tree67NrFlat {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16)):
 0≤25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v:=by
 by_contra! bad62
 rcases e9 with e9|e9
 ·exact tree67NrFlat_part74 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug40 plusaug41 plusaug42 plusaug8 plusaug89 pluscross67 pluscut3 pluslocal67 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62
 ·linarith only[b3,d7,e9,n]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67NrFlat (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (rootLoc:(R-T)%4=0)
 (common67:d+2*min g g₁≤P)
 (strong67:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1):
 0≤25*k-5*l-28*s+6*a+12*d-6*(a%2)+87*i-9*b+8*yy+4*P-2*R+21*H+4*v:=by
 have old62:=row_r r pr
 simp only[grade] at old62
 have score61:=row_r61 r pr
 have score62:=row62r r pr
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
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 refine tree67NrFlat (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33 r5;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tw;omega
 ·clear * - ext₀;omega
 ·clear * - nc;omega
 ·clear * - nd;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - ext₀;omega
 ·clear * - ;omega
 ·clear * - nc;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - r32;omega
 ·clear * - eu ex na nb;omega
 ·clear * - eu ex nb;omega
 ·clear * - eu ex nb;omega
 ·clear * - old62;omega
 ·simp only[grade61] at score61;linarith only[score61]
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r11;omega
 ·clear * - r29 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - rootLoc r32 r30 r18 r45 na nb;omega
 ·clear * - common67;omega
 ·clear * - rootLoc r32 r30 r18 r45 na nb;omega
 ·clear * - strong67 r7 r18 r15 r13 r0;by_contra! bad;have b67:=strong67 (by omega) (by omega) (by omega) d (by omega) (by omega);omega
 ·clear * - r40;omega
 ·clear * - ;omega
 ·clear * - r20 r8;omega
 ·clear * - rootLoc na r32;omega
 ·clear * - rootLoc na r32;omega
 ·clear * - rootLoc na r32;omega
 ·clear * - rootLoc na r32;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
