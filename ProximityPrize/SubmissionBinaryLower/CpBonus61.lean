import ProximityPrize.SubmissionBinaryLower.CpTotal60

set_option Elab.async false
set_option autoImplicit false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60

section
set_option maxRecDepth 9200
set_option maxHeartbeats 1800000

def grade61 (c:Tag) (k l s a d o z i b yy P R H T v w:ℤ):ℤ:=match c with
 | .eb => 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v
 | .ha => 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w
 | .nr => 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy)
 | _ => grade c k l s a d o z i b yy P R H T v w

private theorem tree_g61_sub1 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA : ℤ}
  (B : 0≤ k-2*a-4*R+4*H-2*xr) (C : 0≤ 1+4*T+π₀) (G : 0≤ 2*a+2*i+4*R+m)
  (J : 0≤ H) (K : 0≤ l-2*s+o) (L : 0≤ -k+2*a+4*R-4*H+2*xr)
  (M : 0≤ -4-4*yy+4*g-xr∨0≤ 4*yy-4*g+xr) (Q : 0≤ 2-rA) (V : 0≤ 2*o+4*g-m)
  (W : 0≤ 2*o+4*g-3*m) (a1 : 0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (a2 : 0≤ -xr∨0≤ -yr)
  (a5 : 0≤ -g∨0≤ -yy) (a6 : 0≤ -yy-R+T+g+rA∨0≤ -4+yy+R-T-g-rA) (a7 : 0≤ -i+e)
  (a9 : 0≤ g) (b1 : 0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (b2 : 0≤ 6*k-3*s+2*a+d+22*i-4*b+5*v)
  (b5 : 0≤ -4*yy+4*g-xr∨0≤ -4+4*yy-4*g+xr) (c1 : 0≤ -l+2*i) (c2 : 0≤ l+2*a-o+4*R-2*g+2*yr)
  (c4 : 0≤ -1-d∨0≤ d) (c7 : 0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr) (c8 : 0≤ -H)
  (d1 : 0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v) (d3 : 0≤ m) (d5 : 0≤ -2*l+4*i+3*m)
  (d8 : 0≤ a) (d9 : 0≤ s) (e0 : 0≤ -2*d+o)
  (h : 0≤ 2-R-T+2*v) (ha_int : 0 ≤ -a ∨ 0 ≤ -1 + a) (ha_z : 0 ≤ -a + z ∨ 0 ≤ -2 + a - z)
  (hbi : 0 ≤ i - b) (hgoal : 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v ≤ -1) (hi1 : 0 ≤ 1 - i)
  (hi_int : 0 ≤ -i ∨ 0 ≤ -1 + i) (hla_eq2 : 0 ≤ -yy - R + g + T ∨ 0 ≤ l + o + 2*g + 2*T) (hla_le : 0 ≤ -l - o - 2*yy - 2*R ∧ 0 ≤ -yy - R + g + T ∨ 0 ≤ -l - o - 2*g - 2*T ∧ 0 ≤ yy + R - g - T)
  (hr33a : 0 ≤ -b ∨ 0 ≤ -1 + a ∨ 0 ≤ -1 + k + 2*i - m) (hr_int : 0 ≤ -R ∨ 0 ≤ -1 + R) (hr_n1 : 0 ≤ -1 - R ∨ 0 ≤ R)
  (hs_int : 0 ≤ -s ∨ 0 ≤ -1 + s) (hxr_n : 0 ≤ -1 - xr ∨ 0 ≤ xr) (hyy_int : 0 ≤ -yy ∨ 0 ≤ -1 + yy)
  (hz0 : 0 ≤ z) (hz_int : 0 ≤ -z ∨ 0 ≤ -1 + z) (j : 0≤ 1+2*d-o)
  (n : 0≤ a-z) (p : 0≤ yy) (q : 0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
  (r : 0≤ k+3*i+T) (t : 0≤ -R-T+2*v+rA) (w : 0≤ k+2*i-m)
  (x : 0≤ -d+o-z+i)
  (y : 0≤ -a-2*d+3*o+i) : False := by
  rcases hi_int with hi_int|hi_int;{linarith only[K,b2,c1,c8,d5,d8,d9,e0,hbi,hgoal,hi_int,hz0,p,w]};{rcases a2 with a2|a2;{rcases hla_eq2 with hla_eq2|hla_eq2;{rcases hr_n1 with hr_n1|hr_n1;{rcases ha_z with ha_z|ha_z;{linarith only[G,J,L,a2,b1,b2,e0,ha_z,hbi,hgoal,hi1,hr_n1,p,w,y]};{linarith only[K,L,a2,b2,c8,d5,e0,ha_z,hbi,hgoal,hi1,hr_n1,hz0,p,w,y]}};{rcases hla_le with hla_le|hla_le;{rcases hxr_n with hxr_n|hxr_n;{rcases hr33a with hr33a|hr33a|hr33a;{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{linarith only[J,K,L,V,a1,d3,d9,e0,h,hgoal,hi1,hla_le,hr33a,hxr_n,hz0,p,r,w]};{linarith only[J,K,L,a1,d1,d3,d8,hgoal,hi1,hla_le,hr33a,hxr_n,hz0,p,w,y]}};{linarith only[K,c8,d3,e0,h,hbi,hgoal,hi1,hla_le,hr33a,hr_n1,hz0,p,r,w,y]};{linarith only[J,K,L,d3,d9,e0,h,hbi,hgoal,hi1,hla_le,hr33a,hxr_n,hz0,p,r,y]}};{linarith only[B,K,c8,d8,e0,h,hbi,hgoal,hi_int,hla_le,hr_n1,hxr_n,hz0,p,r,y]}};{rcases hxr_n with hxr_n|hxr_n;{rcases hr33a with hr33a|hr33a|hr33a;{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{linarith only[J,K,L,W,a1,d3,d9,e0,h,hgoal,hi1,hla_eq2,hla_le,hr33a,hxr_n,hz0,p,w]};{linarith only[J,K,L,a1,d1,d3,d8,hgoal,hi1,hla_eq2,hla_le,hr33a,hxr_n,hz0,p,w,y]}};{linarith only[K,c8,d3,e0,h,hbi,hgoal,hi1,hla_eq2,hla_le,hr33a,hr_n1,hz0,p,r,w,y]};{linarith only[J,K,L,d3,d9,e0,h,hbi,hgoal,hi1,hla_eq2,hla_le,hr33a,hxr_n,hz0,p,r,y]}};{linarith only[B,K,c8,d8,e0,h,hbi,hgoal,hi_int,hla_eq2,hla_le,hr_n1,hxr_n,hz0,p,r,y]}}}};{rcases hr_n1 with hr_n1|hr_n1;{rcases ha_z with ha_z|ha_z;{linarith only[G,J,K,L,a2,b2,d5,e0,ha_z,hbi,hgoal,hi1,hr_n1,p,w,y]};{linarith only[K,L,a2,b2,c8,d5,e0,h,ha_z,hbi,hgoal,hi1,hz0,p,r,w,y]}};{rcases hs_int with hs_int|hs_int;{rcases hxr_n with hxr_n|hxr_n;{rcases hr_int with hr_int|hr_int;{rcases hr33a with hr33a|hr33a|hr33a;{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{linarith only[V,a1,c8,d3,d8,e0,h,hgoal,hi_int,hr33a,hr_n1,hs_int,hz0,p,r,w]};{linarith only[K,a1,c8,d1,d3,d8,hgoal,hi1,hr33a,hs_int,hz0,p,w,y]}};{linarith only[c8,d3,e0,h,hbi,hgoal,hi1,hr33a,hr_n1,hs_int,hz0,p,r,w,y]};{linarith only[J,L,d3,e0,h,hbi,hgoal,hi1,hr33a,hr_int,hs_int,hxr_n,hz0,p,r,y]}};{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[V,a1,c8,d3,d8,e0,h,hgoal,hi_int,hr33a,hr_int,hs_int,hz0,p,r,w]};{linarith only[V,a1,c8,d3,e0,h,hbi,hgoal,hi1,hr33a,hr_int,hs_int,hz0,p,r,w]};{linarith only[V,a1,c8,d3,d8,e0,h,hbi,hgoal,hi1,hr33a,hr_int,hs_int,hz0,p,r]}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[a1,c8,d3,d8,h,hgoal,hi_int,hr33a,hr_int,hs_int,hz0,p,r,w,y]};{linarith only[a1,c8,d3,h,hbi,hgoal,hi1,hr33a,hr_int,hs_int,hz0,p,r,w,y]};{rcases q with q|q|q;{linarith only[C,a1,c8,d3,d8,h,hbi,hgoal,hi1,hr33a,hr_int,hs_int,hz0,p,q,y]};{linarith only[C,a1,a7,c8,d3,d8,h,hbi,hgoal,hi1,hr33a,hr_int,hs_int,hz0,p,q,y]};{linarith only[C,a1,c8,d3,d8,h,hbi,hgoal,hi1,hr33a,hr_int,hs_int,hz0,p,q,y]}}}}};{linarith only[B,c8,d8,e0,h,hbi,hgoal,hi_int,hr_n1,hs_int,hxr_n,hz0,p,r,y]}};{rcases M with M|M;{rcases hla_le with hla_le|hla_le;{linarith only[K,hla_le,hr_n1,hs_int,p]};{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{rcases a6 with a6|a6;{rcases ha_z with ha_z|ha_z;{linarith only[J,K,L,M,Q,a1,a6,b1,b2,e0,ha_z,hbi,hgoal,hi1,hla_le,hs_int,p,x]};{linarith only[K,V,a1,c8,d5,e0,h,ha_z,hbi,hgoal,hi1,hr_n1,hs_int,hz0,p,r,w]}};{rcases ha_int with ha_int|ha_int;{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,V,a1,a6,b1,c8,d5,d8,e0,hgoal,hi1,hla_eq2,hr33a,hz0,r,t]};{linarith only[ha_int,hr33a]};{rcases q with q|q|q;{linarith only[C,K,a6,a9,c8,d3,d5,d8,e0,hbi,hgoal,hi1,hla_eq2,hr33a,hz0,q,t]};{linarith only[C,K,W,a6,a7,a9,c8,d5,d8,e0,hbi,hgoal,hi1,hla_le,hr33a,hz0,q,t]};{linarith only[C,K,V,a1,a6,c8,d5,d8,e0,hbi,hgoal,hi1,hla_eq2,hr33a,hz0,q,t]}}};{linarith only[K,W,a6,a9,c8,d5,e0,ha_int,hbi,hgoal,hi1,hla_le,hs_int,hz0,r,t]}}};{rcases c4 with c4|c4;{linarith only[K,c1,c4,hi1,hs_int,j]};{rcases c7 with c7|c7;{linarith only[K,L,a1,c1,c4,c7,c8,d8,h,hbi,hgoal,hi1,hla_le,hz0,p,r]};{rcases a5 with a5|a5;{linarith only[a1,a5]};{linarith only[B,K,a1,a5,c1,c7,c8,d8,h,hbi,hgoal,hi_int,hla_eq2,hr_n1,hz0,r]}}}}}};{rcases hxr_n with hxr_n|hxr_n;{rcases hyy_int with hyy_int|hyy_int;{linarith only[M,a9,hxr_n,hyy_int]};{rcases a5 with a5|a5;{rcases b5 with b5|b5;{rcases a6 with a6|a6;{rcases hla_le with hla_le|hla_le;{linarith only[J,K,L,Q,a5,a6,b5,d3,e0,h,hbi,hgoal,hi1,hla_le,hs_int,hyy_int,hz0,w,y]};{linarith only[J,K,L,Q,a5,a6,b5,d3,e0,h,hbi,hgoal,hi1,hla_le,hs_int,hyy_int,hz0,w,y]}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,W,a5,a6,b1,c8,d5,d8,e0,hgoal,hi1,hr33a,hs_int,hz0,r,t]};{linarith only[K,L,V,a5,a6,b1,b5,c8,d5,e0,h,hbi,hgoal,hi1,hr33a,hyy_int,hz0,r,t]};{rcases q with q|q|q;{linarith only[C,K,a6,a9,c8,d3,d5,d8,e0,hbi,hgoal,hi1,hla_eq2,hr33a,hz0,q,t]};{linarith only[C,K,a6,a7,a9,c1,c8,d5,d8,e0,hbi,hgoal,hi1,hla_eq2,hr33a,hz0,q,t]};{linarith only[C,K,a5,a6,c1,c8,d5,d8,e0,hbi,hgoal,hi1,hla_eq2,hr33a,hz0,q,t]}}}};{rcases a6 with a6|a6;{rcases hla_le with hla_le|hla_le;{linarith only[K,a9,b5,hla_le,hr_n1,hs_int,hxr_n]};{linarith only[K,Q,a6,a9,b5,hla_le,hr_n1,hs_int,hxr_n]}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,W,a5,a6,b1,c8,d5,d8,e0,hgoal,hi1,hr33a,hs_int,hz0,r,t]};{linarith only[K,V,W,a5,a6,b1,c8,d5,e0,hbi,hgoal,hi1,hr33a,hz0,r,t]};{rcases q with q|q|q;{linarith only[C,K,a6,a9,c8,d3,d5,d8,e0,hbi,hgoal,hi1,hla_eq2,hr33a,hz0,q,t]};{linarith only[C,K,a6,a7,a9,c1,c8,d5,d8,e0,hbi,hgoal,hi1,hla_eq2,hr33a,hz0,q,t]};{linarith only[C,K,a5,a6,c1,c8,d5,d8,e0,hbi,hgoal,hi1,hla_eq2,hr33a,hz0,q,t]}}}}};{linarith only[a5,hyy_int]}}};{rcases a6 with a6|a6;{linarith only[B,K,M,Q,a6,c1,c8,d8,e0,h,hbi,hgoal,hi_int,hla_eq2,hr_n1,hxr_n,hz0,p]};{linarith only[B,K,a6,c1,c8,d8,e0,h,hbi,hgoal,hi1,hla_eq2,hr_n1,hxr_n,hz0,p,r,t]}}}}}}};{rcases a6 with a6|a6;{rcases hr_n1 with hr_n1|hr_n1;{rcases ha_z with ha_z|ha_z;{linarith only[K,W,a2,b2,c1,c2,c8,d5,e0,ha_z,hbi,hgoal,hi1,hr_n1,p,w,y]};{linarith only[K,W,a2,b2,c2,c8,d5,e0,h,ha_z,hbi,hgoal,hi1,hz0,p,r,w,y]}};{rcases hla_eq2 with hla_eq2|hla_eq2;{rcases hla_le with hla_le|hla_le;{rcases hxr_n with hxr_n|hxr_n;{rcases hr33a with hr33a|hr33a|hr33a;{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{linarith only[K,V,a1,c8,d3,d8,e0,h,hgoal,hi_int,hla_le,hr33a,hr_n1,hz0,p,r,w]};{linarith only[J,K,L,a1,d1,d3,d8,hgoal,hi1,hla_le,hr33a,hxr_n,hz0,p,w,y]}};{linarith only[K,c8,d3,e0,h,hbi,hgoal,hi1,hla_le,hr33a,hr_n1,hz0,p,r,w,y]};{linarith only[J,K,L,d3,d9,e0,h,hbi,hgoal,hi1,hla_le,hr33a,hxr_n,hz0,p,r,y]}};{linarith only[B,K,a2,c2,c8,d8,h,hbi,hgoal,hi_int,hla_eq2,hla_le,hr_n1,hxr_n,hz0,j,p,y]}};{rcases hxr_n with hxr_n|hxr_n;{rcases hr33a with hr33a|hr33a|hr33a;{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{linarith only[J,K,L,W,a1,d3,d9,e0,h,hgoal,hi1,hla_eq2,hla_le,hr33a,hxr_n,hz0,p,w]};{linarith only[K,a1,c8,d1,d3,d8,hgoal,hi1,hla_eq2,hla_le,hr33a,hr_n1,hz0,p,w,y]}};{linarith only[K,a2,c2,c8,d3,h,hbi,hgoal,hi1,hla_eq2,hla_le,hr33a,hr_n1,hz0,j,p,w,y]};{linarith only[J,K,L,a2,c2,d3,d5,d9,h,hbi,hgoal,hi1,hla_eq2,hla_le,hr33a,hxr_n,hz0,p,y]}};{linarith only[B,K,a2,c1,c2,c8,d8,h,hbi,hgoal,hi_int,hla_eq2,hla_le,hr_n1,hxr_n,hz0,p,y]}}};{rcases M with M|M;{rcases c4 with c4|c4;{rcases hxr_n with hxr_n|hxr_n;{rcases hs_int with hs_int|hs_int;{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,c4,c8,d1,d3,d8,hgoal,hi1,hr33a,hs_int,hz0,p,w,y]};{linarith only[c4,hi1,hr33a,j,y]};{rcases hr_int with hr_int|hr_int;{linarith only[J,L,c4,d3,hi1,hr33a,hr_int,hxr_n,j,y]};{rcases q with q|q|q;{linarith only[C,c4,c8,d3,d8,h,hbi,hgoal,hi1,hr33a,hr_int,hs_int,hz0,p,q,y]};{linarith only[C,a7,c4,c8,d3,d8,h,hbi,hgoal,hi1,hr33a,hr_int,hs_int,hz0,p,q,y]};{linarith only[C,c4,c8,d3,d8,h,hbi,hgoal,hi1,hr33a,hr_int,hs_int,hz0,p,q,y]}}}};{linarith only[K,c1,c4,hi1,hs_int,j]}};{linarith only[B,K,a2,c1,c2,c4,c8,d8,h,hbi,hgoal,hi_int,hla_eq2,hr_n1,hxr_n,hz0,p,y]}};{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{rcases ha_z with ha_z|ha_z;{rcases hla_le with hla_le|hla_le;{linarith only[J,K,L,M,a1,a2,c2,d3,d9,ha_z,hi1,hla_le,p,w,x]};{rcases hz_int with hz_int|hz_int;{rcases hr33a with hr33a|hr33a|hr33a;{rcases hs_int with hs_int|hs_int;{linarith only[c4,c8,d3,d8,e0,h,hgoal,hi_int,hr33a,hr_n1,hs_int,hz0,p,r,w]};{linarith only[J,K,L,M,Q,a1,a6,d3,ha_z,hi1,hla_le,hs_int,hz_int,p,w]}};{linarith only[ha_z,hr33a,hz_int]};{linarith only[J,K,L,M,Q,a1,a6,c4,d3,d8,e0,h,hbi,hgoal,hi1,hla_le,hr33a,hz0,p]}};{linarith only[K,V,a1,b2,c4,c8,d5,e0,hbi,hgoal,hi1,hz_int,n,p,w]}}};{linarith only[K,c8,d3,d5,e0,h,ha_z,hbi,hgoal,hi1,hr_n1,hz0,p,r,w,y]}};{rcases hla_le with hla_le|hla_le;{linarith only[K,a1,c4,c8,d1,d3,d8,hbi,hgoal,hi1,hla_le,hr_n1,hz0,p,w]};{rcases q with q|q|q;{linarith only[C,K,a1,a2,c2,c4,c8,d8,h,hbi,hgoal,hi1,hla_le,hz0,p,q,r]};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,a1,b1,c1,c4,c8,d1,d8,hgoal,hi1,hr33a,hz0,p]};{linarith only[K,a1,b1,b2,c1,c4,c8,hbi,hgoal,hi1,hr33a,hz0,p]};{linarith only[C,K,Q,a1,a6,a7,c4,c8,d8,h,hbi,hgoal,hi1,hla_le,hr33a,hr_n1,hz0,p,q]}};{linarith only[C,K,a1,a2,c2,c4,c8,d9,h,hbi,hgoal,hi1,hla_le,hz0,p,q,r,w]}}}}};{rcases hla_le with hla_le|hla_le;{linarith only[B,K,M,V,a9,c8,d3,d8,d9,e0,h,hbi,hgoal,hi_int,hla_eq2,hla_le,hr_n1,hz0]};{rcases hxr_n with hxr_n|hxr_n;{rcases hyy_int with hyy_int|hyy_int;{linarith only[M,a9,hxr_n,hyy_int]};{rcases a5 with a5|a5;{rcases b5 with b5|b5;{linarith only[J,K,L,Q,V,a5,a6,b2,b5,d3,d9,e0,hbi,hgoal,hi1,hla_le,hyy_int,hz0,w]};{rcases hs_int with hs_int|hs_int;{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[L,V,a5,c8,d3,d8,e0,h,hgoal,hi_int,hr33a,hs_int,hxr_n,hyy_int,hz0,r,w]};{linarith only[V,a5,c8,d3,e0,h,hbi,hgoal,hi1,hr33a,hr_n1,hs_int,hyy_int,hz0,r,w]};{linarith only[L,V,a5,c8,d3,d8,e0,h,hbi,hgoal,hi1,hr33a,hs_int,hxr_n,hyy_int,hz0,r]}};{linarith only[K,Q,a6,a9,b5,hla_le,hr_n1,hs_int,hxr_n]}}};{linarith only[a5,hyy_int]}}};{linarith only[B,K,M,a2,a9,c1,c2,c8,d8,e0,h,hbi,hgoal,hi_int,hla_eq2,hr_n1,hxr_n,hz0]}}}}}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,W,a6,b1,c8,d5,d8,e0,hgoal,hi1,hr33a,hz0,r,t,w]};{linarith only[K,W,a6,b1,c8,d5,e0,hbi,hgoal,hi1,hr33a,hz0,r,t,w]};{rcases q with q|q|q;{linarith only[C,K,V,a6,a9,c8,d3,d5,d8,e0,hbi,hgoal,hi1,hr33a,hz0,q,t]};{linarith only[C,K,W,a6,a7,a9,c1,c8,d5,d8,e0,hbi,hgoal,hi1,hr33a,hz0,q,t]};{linarith only[C,K,W,a6,c8,d3,d5,d8,e0,hbi,hgoal,hi1,hr33a,hz0,q,t,y]}}}}}
private theorem tree_g61_sub2 {k l s a d o z i b yy R H T v g e m xr yr rA : ℤ}
  (B : 0≤ k-2*a-4*R+4*H-2*xr) (G : 0≤ 2*a+2*i+4*R+m) (J : 0≤ H)
  (K : 0≤ l-2*s+o) (L : 0≤ -k+2*a+4*R-4*H+2*xr) (M : 0≤ -4-4*yy+4*g-xr∨0≤ 4*yy-4*g+xr)
  (Q : 0≤ 2-rA) (V : 0≤ 2*o+4*g-m) (W : 0≤ 2*o+4*g-3*m)
  (a1 : 0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (a2 : 0≤ -xr∨0≤ -yr) (a5 : 0≤ -g∨0≤ -yy)
  (a6 : 0≤ -yy-R+T+g+rA∨0≤ -4+yy+R-T-g-rA) (a7 : 0≤ -i+e) (a9 : 0≤ g)
  (b1 : 0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (b2 : 0≤ 6*k-3*s+2*a+d+22*i-4*b+5*v) (b5 : 0≤ -4*yy+4*g-xr∨0≤ -4+4*yy-4*g+xr)
  (c1 : 0≤ -l-o+2*i-2*g+2*m) (c2 : 0≤ l+2*a-o+4*R-2*g+2*yr) (c4 : 0≤ -1-d∨0≤ d)
  (c7 : 0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr) (c8 : 0≤ -H) (d1 : 0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
  (d3 : 0≤ m) (d5 : 0≤ -2*l+4*i+3*m) (d8 : 0≤ a)
  (d9 : 0≤ s) (e0 : 0≤ -2*d+o) (h : 0≤ 2-R-T+2*v)
  (ha_z : 0 ≤ -a + z ∨ 0 ≤ -2 + a - z) (hbi : 0 ≤ i - b) (hd_int : 0 ≤ -d ∨ 0 ≤ -1 + d)
  (hg_int : 0 ≤ -g ∨ 0 ≤ -1 + g) (hgoal : 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v ≤ -1) (hi1 : 0 ≤ 1 - i)
  (hi_int : 0 ≤ -i ∨ 0 ≤ -1 + i) (hla_eq2 : 0 ≤ -yy - R + g + T ∨ 0 ≤ l + o + 2*g + 2*T) (hla_le : 0 ≤ -l - o - 2*yy - 2*R ∧ 0 ≤ -yy - R + g + T ∨ 0 ≤ -l - o - 2*g - 2*T ∧ 0 ≤ yy + R - g - T)
  (ho_n1 : 0 ≤ -1 - o ∨ 0 ≤ o) (hr33a : 0 ≤ -b ∨ 0 ≤ -1 + a ∨ 0 ≤ -1 + k + 2*i - m) (hrA0 : 0 ≤ rA)
  (hr_int : 0 ≤ -R ∨ 0 ≤ -1 + R) (hr_n1 : 0 ≤ -1 - R ∨ 0 ≤ R) (hs_int : 0 ≤ -s ∨ 0 ≤ -1 + s)
  (hxr_n : 0 ≤ -1 - xr ∨ 0 ≤ xr) (hyy_int : 0 ≤ -yy ∨ 0 ≤ -1 + yy) (hz0 : 0 ≤ z)
  (j : 0≤ 1+2*d-o) (p : 0≤ yy) (r : 0≤ k+3*i+T)
  (t : 0≤ -R-T+2*v+rA) (w : 0≤ k+2*i-m) (x : 0≤ -d+o-z+i)
  (y : 0≤ -a-2*d+3*o+i) : False := by
  rcases hi_int with hi_int|hi_int;{linarith only[K,W,b2,c1,c8,d3,d8,d9,e0,hbi,hgoal,hi_int,hz0,p,w]};{rcases a2 with a2|a2;{rcases hla_eq2 with hla_eq2|hla_eq2;{rcases hr_n1 with hr_n1|hr_n1;{rcases ha_z with ha_z|ha_z;{linarith only[G,J,L,a2,b1,b2,e0,ha_z,hbi,hgoal,hi1,hr_n1,p,w,y]};{linarith only[K,L,a2,b2,c8,d5,e0,ha_z,hbi,hgoal,hi1,hr_n1,hz0,p,w,y]}};{rcases hla_le with hla_le|hla_le;{rcases hxr_n with hxr_n|hxr_n;{rcases hr33a with hr33a|hr33a|hr33a;{rcases ho_n1 with ho_n1|ho_n1;{linarith only[J,K,L,d1,d3,d8,hgoal,hi1,hla_le,ho_n1,hr33a,hxr_n,hz0,p,w,y]};{linarith only[J,K,L,d1,d3,d8,e0,hgoal,hi1,hla_le,ho_n1,hr33a,hxr_n,hz0,p,w]}};{linarith only[K,c8,d1,d3,e0,hbi,hgoal,hi1,hla_le,hr33a,hr_n1,hz0,p,w,y]};{linarith only[J,K,L,c1,d3,d9,e0,h,hbi,hgoal,hi1,hla_eq2,hla_le,hr33a,hxr_n,hz0,p,y]}};{linarith only[B,K,c1,c8,d8,e0,h,hbi,hgoal,hi_int,hla_eq2,hla_le,hr_n1,hxr_n,hz0,p,w,y]}};{rcases hxr_n with hxr_n|hxr_n;{rcases hr33a with hr33a|hr33a|hr33a;{rcases ho_n1 with ho_n1|ho_n1;{linarith only[J,K,L,d1,d3,d8,hgoal,hi1,hla_eq2,hla_le,ho_n1,hr33a,hxr_n,hz0,p,w,y]};{linarith only[J,K,L,d1,d3,d8,e0,hgoal,hi1,hla_eq2,hla_le,ho_n1,hr33a,hxr_n,hz0,p,w]}};{linarith only[K,c8,d1,d3,e0,hbi,hgoal,hi1,hla_eq2,hla_le,hr33a,hr_n1,hz0,p,w,y]};{linarith only[J,K,L,c1,d3,d9,e0,h,hbi,hgoal,hi1,hla_eq2,hla_le,hr33a,hxr_n,hz0,p,y]}};{linarith only[B,K,c1,c8,d8,e0,h,hbi,hgoal,hi_int,hla_eq2,hla_le,hr_n1,hxr_n,hz0,p,w,y]}}}};{rcases hr_n1 with hr_n1|hr_n1;{rcases ha_z with ha_z|ha_z;{linarith only[G,J,K,L,a2,b2,d5,e0,ha_z,hbi,hgoal,hi1,hr_n1,p,w,y]};{linarith only[K,L,a2,b2,c8,d5,e0,h,ha_z,hbi,hgoal,hi1,hz0,p,r,w,y]}};{rcases hs_int with hs_int|hs_int;{rcases hxr_n with hxr_n|hxr_n;{rcases c4 with c4|c4;{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,c4,c8,d1,d3,d8,hgoal,hi1,hr33a,hs_int,hz0,p,w,y]};{linarith only[c4,hi1,hr33a,j,y]};{rcases hr_int with hr_int|hr_int;{linarith only[J,L,c4,d3,hi1,hr33a,hr_int,hxr_n,j,y]};{linarith only[c1,c4,c8,d3,d8,h,hbi,hgoal,hi1,hla_eq2,hr33a,hr_int,hs_int,hz0,p,y]}}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[L,c4,c8,d3,d8,e0,h,hgoal,hi_int,hr33a,hs_int,hxr_n,hz0,p,r,w]};{linarith only[c4,c8,d3,e0,h,hbi,hgoal,hi1,hr33a,hr_n1,hs_int,hz0,p,r,w]};{linarith only[L,c1,c4,c8,d3,d8,e0,h,hbi,hgoal,hi1,hla_eq2,hr33a,hs_int,hxr_n,hz0,p]}}};{linarith only[B,c8,d8,e0,h,hbi,hgoal,hi_int,hr_n1,hs_int,hxr_n,hz0,p,r,y]}};{rcases M with M|M;{rcases hla_le with hla_le|hla_le;{linarith only[K,hla_le,hr_n1,hs_int,p]};{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{rcases a6 with a6|a6;{rcases ha_z with ha_z|ha_z;{linarith only[J,K,L,M,Q,a1,a6,b1,b2,e0,ha_z,hbi,hgoal,hi1,hla_le,hs_int,p,x]};{linarith only[K,V,a1,c8,d5,e0,h,ha_z,hbi,hgoal,hi1,hr_n1,hs_int,hz0,p,r,w]}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,V,a1,a6,b1,c8,d5,d8,e0,hgoal,hi1,hla_eq2,hr33a,hz0,r,t]};{linarith only[K,L,M,V,a1,a6,b1,c1,c8,e0,h,hbi,hgoal,hi1,hr33a,hz0,p,r,t]};{linarith only[K,W,a6,a9,c1,c8,d5,d8,e0,hbi,hgoal,hi1,hla_eq2,hr33a,hz0,t]}}};{rcases c4 with c4|c4;{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,W,c1,c4,c8,d1,d8,hgoal,hi1,hr33a,hs_int,hz0,j,p,w]};{linarith only[c4,hi1,hr33a,j,y]};{linarith only[K,W,c1,c4,c8,d8,h,hbi,hgoal,hi1,hr33a,hr_n1,hs_int,hz0,j,p,r]}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,L,a1,a2,b1,c4,c8,d1,d8,h,hgoal,hi1,hr33a,hz0,p,r]};{linarith only[K,L,a1,a2,b1,c1,c4,c8,h,hbi,hgoal,hi1,hr33a,hz0,p,r,w]};{linarith only[K,L,W,a1,a2,c1,c4,c8,d8,h,hbi,hgoal,hi1,hr33a,hz0,p,r]}}}}};{rcases a5 with a5|a5;{rcases hyy_int with hyy_int|hyy_int;{rcases hd_int with hd_int|hd_int;{linarith only[B,K,M,W,a9,c1,c8,d5,d8,h,hbi,hd_int,hgoal,hi_int,hla_eq2,hr_n1,hyy_int,hz0]};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,W,a9,c1,c8,d1,d8,e0,hd_int,hgoal,hi1,hr33a,hz0,p,w]};{linarith only[K,W,a9,b2,c1,c8,e0,hbi,hd_int,hgoal,hi1,hr33a,hz0,p,w]};{rcases hr_int with hr_int|hr_int;{linarith only[J,K,L,a2,a9,c1,d8,e0,h,hbi,hd_int,hgoal,hi1,hla_eq2,hr33a,hr_int,hz0,p]};{linarith only[K,W,a9,c1,c8,d8,e0,h,hbi,hd_int,hgoal,hi1,hla_eq2,hr33a,hr_int,hz0,p]}}}};{rcases b5 with b5|b5;{rcases a6 with a6|a6;{rcases hla_le with hla_le|hla_le;{linarith only[J,K,L,Q,a5,a6,b5,d3,e0,h,hbi,hgoal,hi1,hla_le,hs_int,hyy_int,hz0,w,y]};{linarith only[J,K,L,Q,a5,a6,b5,d3,e0,h,hbi,hgoal,hi1,hla_le,hs_int,hyy_int,hz0,w,y]}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,V,W,a5,a6,b1,c8,d5,d8,e0,hgoal,hi1,hr33a,hz0,r,t]};{linarith only[K,V,a5,a6,b1,c8,d5,e0,hbi,hgoal,hi1,hla_eq2,hr33a,hz0,t,w]};{linarith only[K,W,a6,a9,c1,c8,d5,d8,e0,hbi,hgoal,hi1,hla_eq2,hr33a,hz0,t]}}};{rcases a6 with a6|a6;{rcases hla_le with hla_le|hla_le;{linarith only[K,hla_le,hr_n1,hs_int,hyy_int]};{linarith only[B,K,Q,V,a6,a9,b5,c8,d3,d8,e0,h,hbi,hgoal,hi_int,hla_le,hr_n1,hs_int,hz0]}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,V,W,a5,a6,b1,c8,d5,d8,e0,hgoal,hi1,hr33a,hz0,r,t]};{linarith only[K,V,a5,a6,b1,c8,d5,e0,hbi,hgoal,hi1,hla_eq2,hr33a,hz0,t,w]};{linarith only[K,W,a6,a9,c1,c8,d5,d8,e0,hbi,hgoal,hi1,hla_eq2,hr33a,hz0,t]}}}}};{rcases hd_int with hd_int|hd_int;{linarith only[B,K,M,V,W,a5,a9,c1,c8,d8,h,hbi,hd_int,hgoal,hi_int,hla_eq2,hr_n1,hz0]};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,W,a9,c1,c8,d1,d8,e0,hd_int,hgoal,hi1,hr33a,hz0,p,w]};{linarith only[K,W,a9,b2,c1,c8,e0,hbi,hd_int,hgoal,hi1,hr33a,hz0,p,w]};{rcases hr_int with hr_int|hr_int;{linarith only[J,K,L,a2,a9,c1,d8,e0,h,hbi,hd_int,hgoal,hi1,hla_eq2,hr33a,hr_int,hz0,p]};{linarith only[K,W,a9,c1,c8,d8,e0,h,hbi,hd_int,hgoal,hi1,hla_eq2,hr33a,hr_int,hz0,p]}}}}}}}}};{rcases a6 with a6|a6;{rcases hr_n1 with hr_n1|hr_n1;{rcases ha_z with ha_z|ha_z;{linarith only[K,W,a2,b2,c1,c2,c8,d5,e0,ha_z,hbi,hgoal,hi1,hr_n1,p,w,y]};{linarith only[K,W,a2,b2,c2,c8,d5,e0,h,ha_z,hbi,hgoal,hi1,hz0,p,r,w,y]}};{rcases hla_eq2 with hla_eq2|hla_eq2;{rcases c7 with c7|c7;{rcases hla_le with hla_le|hla_le;{linarith only[J,K,L,a2,c1,c2,c7,d9,h,hbi,hgoal,hi1,hla_eq2,hla_le,hz0,j,p,w,y]};{linarith only[J,K,L,a2,c2,c7,d1,d3,d9,hbi,hgoal,hi1,hla_eq2,hla_le,hz0,j,p,w,y]}};{rcases hla_le with hla_le|hla_le;{rcases hxr_n with hxr_n|hxr_n;{rcases hr33a with hr33a|hr33a|hr33a;{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{linarith only[J,K,L,W,a1,d1,d3,d9,e0,hgoal,hi1,hla_le,hr33a,hxr_n,hz0,p,w]};{linarith only[J,K,L,a1,c7,d3,d9,h,hgoal,hi1,hla_eq2,hla_le,hr33a,hxr_n,hz0,w,y]}};{linarith only[B,K,c7,c8,d3,e0,h,hbi,hgoal,hi1,hla_eq2,hla_le,hr33a,hr_n1,hz0,p,w,y]};{linarith only[J,K,L,d3,d9,e0,h,hbi,hgoal,hi1,hla_le,hr33a,hxr_n,hz0,p,r,y]}};{linarith only[B,K,c7,c8,d8,e0,h,hbi,hgoal,hi_int,hla_eq2,hla_le,hr_n1,hxr_n,hz0,p,y]}};{rcases hxr_n with hxr_n|hxr_n;{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[J,K,L,W,a1,d3,d9,e0,h,hgoal,hi1,hla_eq2,hla_le,hr33a,hxr_n,hz0,p,w]};{linarith only[K,V,a1,c8,d3,e0,h,hbi,hgoal,hi1,hla_eq2,hla_le,hr33a,hr_n1,hz0,p,w]};{linarith only[J,K,L,W,a1,d3,d9,e0,h,hbi,hgoal,hi1,hla_eq2,hla_le,hr33a,hxr_n,hz0,p]}};{linarith only[K,a1,c7,d9,hla_eq2,hla_le,hr_n1,hxr_n]}};{linarith only[B,K,c8,d8,e0,h,hbi,hgoal,hi_int,hla_eq2,hla_le,hr_n1,hxr_n,hz0,p,r,y]}}}};{rcases hr33a with hr33a|hr33a|hr33a;{rcases hxr_n with hxr_n|hxr_n;{rcases hr_int with hr_int|hr_int;{rcases hg_int with hg_int|hg_int;{rcases M with M|M;{linarith only[J,K,L,M,d3,d5,e0,h,hg_int,hgoal,hi1,hr33a,hr_int,hz0,p,r,w,y]};{rcases hla_le with hla_le|hla_le;{linarith only[K,M,a9,d9,hla_le,hr_n1,hxr_n]};{rcases hs_int with hs_int|hs_int;{linarith only[V,c8,d3,d8,e0,h,hg_int,hgoal,hi_int,hr33a,hr_n1,hs_int,hz0,p,r,w]};{rcases hyy_int with hyy_int|hyy_int;{linarith only[M,a9,hxr_n,hyy_int]};{rcases b5 with b5|b5;{linarith only[J,K,L,b5,d3,e0,h,hg_int,hgoal,hi1,hla_le,hr33a,hr_int,hyy_int,hz0,r,w,y]};{linarith only[K,Q,a6,a9,b5,hla_le,hr_n1,hs_int,hxr_n]}}}}}};{linarith only[J,K,L,a2,c1,c2,d1,d8,hg_int,hgoal,hi1,hr33a,hr_int,hxr_n,hz0,p,w,y]}};{rcases M with M|M;{rcases hg_int with hg_int|hg_int;{rcases hla_le with hla_le|hla_le;{linarith only[J,K,L,M,Q,V,a6,b1,d3,d9,e0,h,hg_int,hgoal,hi1,hla_le,hr33a,hz0,p]};{rcases hs_int with hs_int|hs_int;{linarith only[V,c8,d3,d8,e0,h,hg_int,hgoal,hi_int,hr33a,hr_int,hs_int,hz0,p,r,w]};{linarith only[J,K,L,M,Q,V,a6,c1,e0,h,hg_int,hgoal,hi1,hla_le,hr33a,hs_int,hz0,p,w]}}};{rcases hs_int with hs_int|hs_int;{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{linarith only[a1,hg_int]};{linarith only[a1,c8,d3,d8,h,hgoal,hi_int,hr33a,hr_int,hs_int,hz0,p,r,w,y]}};{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{linarith only[a1,hg_int]};{linarith only[K,W,a1,c1,c8,d8,h,hg_int,hgoal,hi1,hr33a,hr_int,hs_int,hz0,p,r,w]}}}};{rcases hla_le with hla_le|hla_le;{linarith only[K,d9,hla_le,hr_int,p]};{linarith only[B,K,M,Q,W,a6,c8,d3,d8,e0,h,hgoal,hi_int,hla_le,hr33a,hr_int,hz0,p,w]}}}};{linarith only[B,K,W,c1,c8,d8,e0,h,hgoal,hi_int,hr33a,hr_n1,hxr_n,hz0,p,r,w,y]}};{rcases ha_z with ha_z|ha_z;{linarith only[K,W,b2,c1,c8,d3,e0,ha_z,hbi,hgoal,hi1,hr33a,p,w,y]};{linarith only[K,c8,d3,d5,e0,h,ha_z,hbi,hgoal,hi1,hr_n1,hz0,p,r,w,y]}};{rcases hd_int with hd_int|hd_int;{rcases a5 with a5|a5;{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{rcases hxr_n with hxr_n|hxr_n;{rcases M with M|M;{rcases hla_le with hla_le|hla_le;{linarith only[J,K,L,M,Q,V,a5,a6,d3,d9,e0,h,hbi,hgoal,hi1,hla_le,hr33a,hz0,p]};{linarith only[J,K,L,M,Q,V,a5,a6,d3,d8,h,hbi,hd_int,hgoal,hi1,hla_le,hr33a,hz0,p]}};{rcases hyy_int with hyy_int|hyy_int;{linarith only[M,a9,hxr_n,hyy_int]};{rcases hla_le with hla_le|hla_le;{linarith only[K,d9,hla_le,hr_n1,hyy_int]};{rcases ha_z with ha_z|ha_z;{rcases hs_int with hs_int|hs_int;{linarith only[L,V,a5,c8,d3,d8,h,hbi,hd_int,hgoal,hi1,hr33a,hs_int,hxr_n,hyy_int,hz0,r]};{linarith only[J,K,L,Q,V,a5,a6,d3,e0,h,ha_z,hbi,hgoal,hi1,hla_le,hr33a,hs_int,hxr_n,hyy_int]}};{linarith only[a1,ha_z,hd_int,hi1,hz0,y]}}}}};{linarith only[B,K,V,a1,a5,c8,d5,d8,h,hbi,hd_int,hgoal,hi_int,hla_eq2,hr_n1,hxr_n,hz0,p]}};{linarith only[a1,a5]}};{rcases M with M|M;{rcases c4 with c4|c4;{rcases hxr_n with hxr_n|hxr_n;{rcases hs_int with hs_int|hs_int;{rcases hr_int with hr_int|hr_int;{linarith only[J,L,c4,d3,hi1,hr33a,hr_int,hxr_n,j,y]};{linarith only[c1,c4,c8,d3,d8,h,hbi,hgoal,hi1,hla_eq2,hr33a,hr_int,hs_int,hz0,p,y]}};{linarith only[K,L,W,c1,c4,c8,d8,h,hbi,hgoal,hi1,hr33a,hs_int,hxr_n,hz0,j,p,r]}};{rcases hs_int with hs_int|hs_int;{linarith only[B,c4,c8,d8,h,hbi,hgoal,hi_int,hr_n1,hs_int,hxr_n,hz0,p,r,y]};{linarith only[K,W,c1,c4,c8,d8,h,hbi,hgoal,hi1,hr33a,hr_n1,hs_int,hz0,j,p,r]}}};{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{rcases hla_le with hla_le|hla_le;{linarith only[J,K,L,M,Q,V,a1,a6,d3,d9,h,hbi,hd_int,hgoal,hi1,hla_le,hr33a,hz0,p]};{linarith only[J,K,L,M,Q,V,a1,a6,d3,d8,h,hbi,hd_int,hgoal,hi1,hla_le,hr33a,hz0,p]}};{linarith only[K,W,a1,c1,c4,c8,d8,h,hbi,hgoal,hi1,hr33a,hr_n1,hz0,p,r]}}};{linarith only[B,K,M,W,a5,a9,c1,c8,d3,d8,h,hbi,hd_int,hgoal,hi_int,hla_eq2,hr_n1,hz0]}}};{linarith only[K,Q,W,a6,a9,c1,c8,d8,e0,h,hbi,hd_int,hgoal,hi1,hr33a,hr_n1,hz0,p]}}}}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,W,a6,b1,c8,d5,d8,e0,hgoal,hi1,hr33a,hz0,r,t,w]};{linarith only[K,W,a6,b1,c8,d5,e0,hbi,hgoal,hi1,hr33a,hz0,r,t,w]};{rcases hla_eq2 with hla_eq2|hla_eq2;{linarith only[a6,hla_eq2,hrA0]};{linarith only[K,W,a6,a9,c1,c8,d5,d8,e0,hbi,hgoal,hi1,hla_eq2,hr33a,hz0,t]}}}}}
private theorem tree_g61_sub3 {k l s a d o z i b yy R H T v g e m π₀ xr yr : ℤ}
  (B : 0≤ k-2*a-4*R+4*H-2*xr) (C : 0≤ 1+4*T+π₀) (G : 0≤ 2*a+2*i+4*R+m)
  (J : 0≤ H) (K : 0≤ l-2*s+o) (L : 0≤ -k+2*a+4*R-4*H+2*xr)
  (V : 0≤ 2*o+4*g-m) (W : 0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (a1 : 0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
  (a2 : 0≤ -xr∨0≤ -yr) (a7 : 0≤ -i+e) (a9 : 0≤ g)
  (b1 : 0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (b2 : 0≤ 6*k-3*s+2*a+d+22*i-4*b+5*v) (c1 : 0≤ -l+2*i)
  (c2 : 0≤ l+2*a-o+4*R-2*g+2*yr) (c8 : 0≤ -H) (d0 : 0≤ -l+2*s-o)
  (d1 : 0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v) (d3 : 0≤ m) (d5 : 0≤ -2*l+4*i+3*m)
  (d8 : 0≤ a) (d9 : 0≤ s) (e0 : 0≤ -2*d+o)
  (f : 0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g) (h : 0≤ 2-R-T+2*v) (ha_z : 0 ≤ -a + z ∨ 0 ≤ -2 + a - z)
  (hbi : 0 ≤ i - b) (hd_int : 0 ≤ -d ∨ 0 ≤ -1 + d) (hgoal : 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v ≤ -1)
  (hi1 : 0 ≤ 1 - i) (hi_int : 0 ≤ -i ∨ 0 ≤ -1 + i) (hla_eq2 : 0 ≤ -yy - R + g + T ∨ 0 ≤ l + o + 2*g + 2*T)
  (hla_le : 0 ≤ -l - o - 2*yy - 2*R ∧ 0 ≤ -yy - R + g + T ∨ 0 ≤ -l - o - 2*g - 2*T ∧ 0 ≤ yy + R - g - T) (hr33a : 0 ≤ -b ∨ 0 ≤ -1 + a ∨ 0 ≤ -1 + k + 2*i - m) (hr_int : 0 ≤ -R ∨ 0 ≤ -1 + R)
  (hr_n1 : 0 ≤ -1 - R ∨ 0 ≤ R) (hs_int : 0 ≤ -s ∨ 0 ≤ -1 + s) (hxr_n : 0 ≤ -1 - xr ∨ 0 ≤ xr)
  (hz0 : 0 ≤ z) (hz_int : 0 ≤ -z ∨ 0 ≤ -1 + z) (j : 0≤ 1+2*d-o)
  (n : 0≤ a-z) (p : 0≤ yy) (q : 0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
  (r : 0≤ k+3*i+T) (w : 0≤ k+2*i-m)
  (y : 0≤ -a-2*d+3*o+i) : False := by
  rcases hi_int with hi_int|hi_int;{linarith only[K,b2,c1,c8,d5,d8,d9,e0,hbi,hgoal,hi_int,hz0,p,w]};{rcases a2 with a2|a2;{rcases hla_eq2 with hla_eq2|hla_eq2;{rcases hr_n1 with hr_n1|hr_n1;{rcases ha_z with ha_z|ha_z;{linarith only[G,J,L,a2,b1,b2,e0,ha_z,hbi,hgoal,hi1,hr_n1,p,w,y]};{linarith only[K,L,a2,b2,c8,d5,e0,ha_z,hbi,hgoal,hi1,hr_n1,hz0,p,w,y]}};{rcases hla_le with hla_le|hla_le;{rcases hxr_n with hxr_n|hxr_n;{rcases hr33a with hr33a|hr33a|hr33a;{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{linarith only[J,K,L,W,a1,d3,d8,e0,h,hgoal,hi1,hla_le,hr33a,hxr_n,hz0,p,r,w]};{linarith only[K,W,a1,c8,d1,d3,d8,hgoal,hi1,hla_le,hr33a,hz0,j,p,w,y]}};{linarith only[K,c8,d1,d3,e0,hbi,hgoal,hi1,hla_le,hr33a,hr_n1,hz0,p,w,y]};{linarith only[J,K,L,d3,d9,e0,h,hbi,hgoal,hi1,hla_le,hr33a,hxr_n,hz0,p,r,y]}};{linarith only[B,K,W,c8,d8,e0,h,hbi,hgoal,hi_int,hla_eq2,hla_le,hr_n1,hxr_n,hz0,p,w,y]}};{rcases hxr_n with hxr_n|hxr_n;{rcases hr33a with hr33a|hr33a|hr33a;{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{linarith only[J,K,L,W,a1,d3,d8,e0,h,hgoal,hi1,hla_eq2,hla_le,hr33a,hxr_n,hz0,p,w]};{linarith only[K,W,a1,c8,d1,d3,d8,hgoal,hi1,hla_eq2,hla_le,hr33a,hz0,j,p,w,y]}};{linarith only[K,W,c8,d1,d3,e0,hbi,hgoal,hi1,hla_eq2,hla_le,hr33a,hr_n1,hz0,p,r,y]};{linarith only[J,K,L,W,d3,d9,e0,h,hbi,hgoal,hi1,hla_eq2,hla_le,hr33a,hxr_n,hz0,p,y]}};{linarith only[B,K,W,c8,d8,e0,h,hbi,hgoal,hi_int,hla_eq2,hla_le,hr_n1,hxr_n,hz0,p,w,y]}}}};{rcases hr_n1 with hr_n1|hr_n1;{rcases ha_z with ha_z|ha_z;{linarith only[G,J,K,L,a2,b2,d5,e0,ha_z,hbi,hgoal,hi1,hr_n1,p,w,y]};{linarith only[K,L,a2,b2,c8,d5,e0,h,ha_z,hbi,hgoal,hi1,hz0,p,r,w,y]}};{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{rcases hd_int with hd_int|hd_int;{linarith only[W,a1,d3,d8,hd_int,hi_int,hr_n1]};{rcases hxr_n with hxr_n|hxr_n;{rcases hr_int with hr_int|hr_int;{rcases hla_le with hla_le|hla_le;{linarith only[K,L,W,a9,c8,e0,h,hbi,hd_int,hgoal,hi1,hla_eq2,hla_le,hr_int,hxr_n,hz0,p,w]};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[J,K,L,W,a9,b1,d1,e0,hd_int,hgoal,hi1,hr33a,hr_int,hxr_n,hz0,p,w]};{linarith only[K,a9,c1,c8,e0,h,hbi,hd_int,hgoal,hi1,hla_le,hr33a,hr_n1,hz0,p,r]};{linarith only[K,W,a9,c1,c8,d8,e0,h,hbi,hd_int,hgoal,hi1,hla_eq2,hr33a,hr_int,hz0,p]}}};{rcases hla_le with hla_le|hla_le;{linarith only[K,d9,hla_le,hr_int,p]};{rcases q with q|q|q;{linarith only[C,K,W,a1,b2,c8,d3,d8,e0,hbi,hgoal,hi1,hla_le,hr_int,hz0,p,q,r]};{linarith only[C,K,W,a1,a7,b2,c8,d3,d8,e0,hbi,hgoal,hi1,hla_le,hr_int,hz0,p,q,r]};{linarith only[C,K,W,a1,b2,c8,d3,d8,e0,hbi,hgoal,hi1,hla_le,hr_int,hz0,p,q,r]}}}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[B,K,W,a1,c1,c8,d1,d5,d8,e0,hgoal,hi_int,hr33a,hr_n1,hxr_n,hz0,p]};{linarith only[B,K,W,a1,b1,c8,d5,e0,h,hbi,hgoal,hi1,hr33a,hr_n1,hxr_n,hz0,p,r]};{linarith only[B,K,W,a9,c1,c8,d8,e0,h,hbi,hd_int,hgoal,hi1,hla_eq2,hr33a,hxr_n,hz0,p]}}}};{rcases hxr_n with hxr_n|hxr_n;{rcases hr_int with hr_int|hr_int;{rcases ha_z with ha_z|ha_z;{rcases hz_int with hz_int|hz_int;{rcases hr33a with hr33a|hr33a|hr33a;{rcases hs_int with hs_int|hs_int;{linarith only[K,a1,c8,d1,d3,d8,hgoal,hi1,hr33a,hs_int,hz0,p,w,y]};{linarith only[J,K,L,a1,b1,d1,ha_z,hgoal,hi1,hr33a,hr_int,hs_int,hxr_n,hz_int,p]}};{linarith only[ha_z,hr33a,hz_int]};{linarith only[J,L,d3,ha_z,hi1,hr33a,hr_int,hxr_n,hz_int]}};{linarith only[K,a1,c8,d5,d9,h,hbi,hgoal,hi1,hr_n1,hz_int,n,p,r,w,y]}};{linarith only[K,a1,c8,d5,d9,h,ha_z,hbi,hgoal,hi1,hr_n1,hz0,p,r,w,y]}};{rcases q with q|q|q;{rcases hla_le with hla_le|hla_le;{linarith only[K,d9,hla_le,hr_int,p]};{linarith only[C,K,W,a1,c8,d3,d8,d9,h,hbi,hgoal,hi1,hla_le,hr_int,hz0,p,q,r]}};{rcases hla_le with hla_le|hla_le;{linarith only[K,d9,hla_le,hr_int,p]};{linarith only[C,K,W,a1,a7,c8,d3,d8,d9,h,hbi,hgoal,hi1,hla_le,hr_int,hz0,p,q,r]}};{rcases hla_le with hla_le|hla_le;{linarith only[K,d9,hla_le,hr_int,p]};{linarith only[C,K,W,a1,d9,hla_le,hr_int,q]}}}};{linarith only[B,K,W,a1,c1,c8,d8,h,hbi,hgoal,hi_int,hla_eq2,hr_n1,hxr_n,hz0,p,w,y]}}}}};{rcases hr_n1 with hr_n1|hr_n1;{rcases ha_z with ha_z|ha_z;{linarith only[G,K,V,a2,b2,c1,c2,c8,e0,ha_z,hbi,hgoal,hi1,hr_n1,p,w,y]};{linarith only[K,b2,c1,c8,d5,e0,ha_z,hbi,hgoal,hi1,hz0,p,w,y]}};{rcases hs_int with hs_int|hs_int;{rcases hxr_n with hxr_n|hxr_n;{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{linarith only[W,a1,a2,c2,d0,d3,hi_int,hs_int]};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,a1,c8,d1,d3,d8,hgoal,hi1,hr33a,hs_int,hz0,p,w,y]};{linarith only[a1,c8,d3,h,hbi,hgoal,hi1,hr33a,hr_n1,hs_int,hz0,p,r,w,y]};{rcases hr_int with hr_int|hr_int;{linarith only[J,L,a1,d3,h,hbi,hgoal,hi1,hr33a,hr_int,hs_int,hxr_n,hz0,p,r,y]};{rcases q with q|q|q;{linarith only[C,a1,c8,d3,d8,h,hbi,hgoal,hi1,hr33a,hr_int,hs_int,hz0,p,q,y]};{linarith only[C,a1,a7,c8,d3,d8,h,hbi,hgoal,hi1,hr33a,hr_int,hs_int,hz0,p,q,y]};{linarith only[C,a1,c8,d3,d8,h,hbi,hgoal,hi1,hr33a,hr_int,hs_int,hz0,p,q,y]}}}}};{linarith only[B,c8,d8,e0,h,hbi,hgoal,hi_int,hr_n1,hs_int,hxr_n,hz0,p,r,y]}};{rcases f with f|f|f;{linarith only[f,hs_int]};{linarith only[f,hr_n1,hs_int,p]};{rcases q with q|q|q;{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{rcases hd_int with hd_int|hd_int;{linarith only[W,a1,d3,d8,hd_int,hi_int,hr_n1]};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,a9,c1,c8,d1,d8,e0,f,hd_int,hgoal,hi1,hr33a,hz0,p,r]};{linarith only[K,W,a9,b2,c8,d5,e0,f,hbi,hd_int,hgoal,hi1,hr33a,hr_n1,hz0,p,r]};{linarith only[C,W,a9,c8,d3,d8,e0,f,h,hbi,hd_int,hgoal,hi1,hr33a,hz0,p,q]}}};{linarith only[C,W,a1,c8,d3,f,h,hbi,hgoal,hi1,hr_n1,hs_int,hz0,p,q,w]}};{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{rcases hd_int with hd_int|hd_int;{linarith only[W,a1,d3,d8,hd_int,hi_int,hr_n1]};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,a9,c1,c8,d1,d8,e0,f,hd_int,hgoal,hi1,hr33a,hz0,p,r]};{linarith only[K,W,a9,b2,c8,d5,e0,f,hbi,hd_int,hgoal,hi1,hr33a,hr_n1,hz0,p,r]};{linarith only[C,K,W,a7,a9,c1,c8,d8,e0,f,h,hbi,hd_int,hgoal,hi1,hr33a,hz0,p,q]}}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,a1,c1,c8,d1,d8,f,hgoal,hi1,hr33a,hs_int,hz0,p,r]};{linarith only[K,W,a1,c8,d5,f,h,hbi,hgoal,hi1,hr33a,hr_n1,hs_int,hz0,p,r]};{linarith only[C,K,W,a1,a7,c1,c8,d8,f,h,hbi,hgoal,hi1,hr33a,hs_int,hz0,p,q]}}};{linarith only[C,W,e0,f,hr_n1,hs_int,q]}}}}}}
private theorem tree_g61_sub4 {k l s a d o z i b yy R H T v g e m xr yr rA : ℤ}
  (B : 0≤ k-2*a-4*R+4*H-2*xr) (G : 0≤ 2*a+2*i+4*R+m) (J : 0≤ H)
  (K : 0≤ l-2*s+o) (L : 0≤ -k+2*a+4*R-4*H+2*xr) (Q : 0≤ 2-rA)
  (V : 0≤ 2*o+4*g-m) (W : 0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (a1 : 0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
  (a2 : 0≤ -xr∨0≤ -yr) (a3 : 0≤ -4-3*yy-R+T+3*g+rA∨0≤ 3*yy+R-T-3*g-rA) (a5 : 0≤ -g∨0≤ -yy)
  (a7 : 0≤ -i+e) (a9 : 0≤ g) (b0 : 0≤ -g∨0≤ a+2*d-i+4*g+e-m)
  (b1 : 0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (b2 : 0≤ 6*k-3*s+2*a+d+22*i-4*b+5*v) (c1 : 0≤ -l-o+2*i-2*g+2*m)
  (c2 : 0≤ l+2*a-o+4*R-2*g+2*yr) (c4 : 0≤ -1-d∨0≤ d) (c7 : 0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr)
  (c8 : 0≤ -H) (d0 : 0≤ -l+2*s-o) (d1 : 0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
  (d3 : 0≤ m) (d5 : 0≤ -2*l+4*i+3*m) (d7 : 0≤ 1-e)
  (d8 : 0≤ a) (d9 : 0≤ s) (e0 : 0≤ -2*d+o)
  (h : 0≤ 2-R-T+2*v) (hX_ : 0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (ha_z : 0 ≤ -a + z ∨ 0 ≤ -2 + a - z)
  (hbi : 0 ≤ i - b) (hd_int : 0 ≤ -d ∨ 0 ≤ -1 + d) (hgoal : 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v ≤ -1)
  (hi1 : 0 ≤ 1 - i) (hi_int : 0 ≤ -i ∨ 0 ≤ -1 + i) (hla_eq2 : 0 ≤ -yy - R + g + T ∨ 0 ≤ l + o + 2*g + 2*T)
  (hla_le : 0 ≤ -l - o - 2*yy - 2*R ∧ 0 ≤ -yy - R + g + T ∨ 0 ≤ -l - o - 2*g - 2*T ∧ 0 ≤ yy + R - g - T) (ho_int : 0 ≤ -o ∨ 0 ≤ -1 + o) (hr33a : 0 ≤ -b ∨ 0 ≤ -1 + a ∨ 0 ≤ -1 + k + 2*i - m)
  (hrA0 : 0 ≤ rA) (hr_n1 : 0 ≤ -1 - R ∨ 0 ≤ R) (hxr_int : 0 ≤ -xr ∨ 0 ≤ -1 + xr)
  (hxr_n : 0 ≤ -1 - xr ∨ 0 ≤ xr) (hz0 : 0 ≤ z) (hz_int : 0 ≤ -z ∨ 0 ≤ -1 + z)
  (j : 0≤ 1+2*d-o) (n : 0≤ a-z) (p : 0≤ yy)
  (r : 0≤ k+3*i+T) (t : 0≤ -R-T+2*v+rA) (w : 0≤ k+2*i-m)
  (x : 0≤ -d+o-z+i)
  (y : 0≤ -a-2*d+3*o+i) : False := by
  rcases a3 with a3|a3;{rcases hi_int with hi_int|hi_int;{linarith only[K,Q,V,W,a3,c1,c8,d8,e0,h,hbi,hgoal,hi_int,hz0,p,w,y]};{rcases a2 with a2|a2;{rcases hr_n1 with hr_n1|hr_n1;{rcases ha_z with ha_z|ha_z;{linarith only[G,J,L,a2,b1,b2,e0,ha_z,hbi,hgoal,hi1,hr_n1,p,w,y]};{linarith only[K,L,a2,b2,c8,d5,e0,ha_z,hbi,hgoal,hi1,hr_n1,hz0,p,w,y]}};{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,Q,W,a1,a3,c1,c8,d3,d8,e0,h,hgoal,hi_int,hr33a,hr_n1,hz0,p,w]};{linarith only[K,W,a1,b2,c1,c8,d3,e0,hbi,hgoal,hi1,hr33a,hr_n1,hz0,p,w]};{linarith only[K,Q,W,a1,a3,c1,c8,d3,d8,e0,h,hbi,hgoal,hi1,hr33a,hr_n1,hz0,p]}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,W,a1,c1,c8,d1,d3,d8,d9,hgoal,hi1,hr33a,hr_n1,hz0,p,w]};{linarith only[K,W,a1,c1,c8,d3,d9,h,hbi,hgoal,hi1,hr33a,hr_n1,hz0,p,r,w]};{rcases hxr_n with hxr_n|hxr_n;{linarith only[J,K,L,Q,W,a1,a3,c1,d3,d8,d9,h,hbi,hgoal,hi1,hr33a,hxr_n,hz0,p]};{linarith only[B,K,Q,W,a1,a3,c1,c8,d8,h,hbi,hgoal,hi1,hr33a,hr_n1,hxr_n,hz0,p,y]}}}}};{rcases hla_le with hla_le|hla_le;{rcases hxr_int with hxr_int|hxr_int;{rcases hr_n1 with hr_n1|hr_n1;{rcases ha_z with ha_z|ha_z;{linarith only[J,L,V,a2,a9,b1,b2,c2,d0,d3,ha_z,hbi,hgoal,hi1,hr_n1,hxr_int,p,x]};{linarith only[K,L,b2,c8,d5,e0,h,ha_z,hbi,hgoal,hi1,hxr_int,hz0,p,r,w,y]}};{rcases c7 with c7|c7;{linarith only[J,K,L,Q,W,a2,a3,c2,c7,d9,h,hbi,hgoal,hi1,hla_le,hz0,j,p,w,y]};{linarith only[B,K,Q,W,a2,a3,c2,c7,c8,d3,d8,h,hbi,hgoal,hi_int,hla_le,hr_n1,hz0,p,y]}}};{linarith only[B,K,Q,V,W,a2,a3,c2,c8,d8,h,hbi,hgoal,hi1,hla_le,hxr_int,hz0,j,p,y]}};{rcases c7 with c7|c7;{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,L,W,c7,c8,d5,d8,e0,h,hgoal,hi1,hla_le,hr33a,hz0,p,r,y]};{linarith only[K,L,Q,W,a3,c7,c8,h,hbi,hgoal,hi1,hla_le,hr33a,hz0,p,r,w,y]};{linarith only[J,K,L,W,c1,c7,d8,e0,h,hbi,hgoal,hi1,hr33a,hz0,p,r,y]}};{linarith only[B,K,Q,a2,a3,c2,c7,c8,d8,h,hbi,hgoal,hi1,hla_le,hz0,j,p,y]}}}}};{rcases a5 with a5|a5;{rcases hr_n1 with hr_n1|hr_n1;{rcases hX_ with hX_|hX_;{rcases ha_z with ha_z|ha_z;{linarith only[G,K,V,a5,b2,c8,d5,e0,hX_,ha_z,hbi,hgoal,hi1,hr_n1,p,w]};{linarith only[K,V,a5,b2,c8,d5,e0,ha_z,hbi,hgoal,hi1,hz0,p,w,y]}};{rcases ha_z with ha_z|ha_z;{linarith only[G,K,V,a5,a7,b1,b2,c8,d5,e0,hX_,ha_z,hbi,hgoal,hi1,hr_n1,p]};{linarith only[K,V,a5,b2,c8,d5,e0,ha_z,hbi,hgoal,hi1,hz0,p,w,y]}}};{rcases hd_int with hd_int|hd_int;{rcases a1 with a1|a1|a1;{linarith only[K,V,a1,a5,a7,b1,b2,c8,d5,d8,d9,hbi,hd_int,hgoal,hz0,p]};{linarith only[K,W,a1,a5,b1,b2,c8,d3,d5,d8,hbi,hd_int,hgoal,hr_n1,hz0,p]};{linarith only[a1,a5]}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,W,a9,c1,c8,d1,d8,e0,hd_int,hgoal,hi1,hr33a,hr_n1,hz0,p,w]};{linarith only[K,W,a9,b2,c1,c8,e0,hbi,hd_int,hgoal,hi1,hr33a,hr_n1,hz0,p,w]};{rcases hla_eq2 with hla_eq2|hla_eq2;{linarith only[K,W,a9,c1,c8,d8,e0,h,hbi,hd_int,hgoal,hi1,hla_eq2,hr33a,hr_n1,hz0,p]};{linarith only[K,W,a9,c1,c8,d8,e0,h,hbi,hd_int,hgoal,hi1,hla_eq2,hr33a,hr_n1,hz0,p]}}}}};{rcases b0 with b0|b0;{rcases hi_int with hi_int|hi_int;{linarith only[K,V,b0,b2,c8,d5,d8,d9,e0,hbi,hgoal,hi_int,hz0,p,w]};{rcases hla_eq2 with hla_eq2|hla_eq2;{rcases hr_n1 with hr_n1|hr_n1;{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{rcases hd_int with hd_int|hd_int;{rcases ha_z with ha_z|ha_z;{linarith only[G,K,V,a1,b0,b2,c8,d5,ha_z,hbi,hd_int,hgoal,hi1,hr_n1,p,w]};{linarith only[a1,ha_z,hd_int,hi1,hz0,y]}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[W,a9,b1,c8,d8,e0,h,hd_int,hgoal,hi1,hla_eq2,hr33a,hr_n1,hz0,p,w]};{linarith only[W,a3,a9,b1,c8,d9,e0,hbi,hd_int,hgoal,hi1,hla_eq2,hr33a,hz0,t,w]};{linarith only[K,W,a3,a9,c8,d5,d8,e0,hbi,hd_int,hgoal,hi1,hla_eq2,hr33a,hr_n1,hz0,t]}}};{linarith only[a1,b0]}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,W,a3,a9,c1,c8,d3,d8,e0,hgoal,hi_int,hla_eq2,hr33a,hr_n1,hz0,t,w]};{linarith only[K,W,b0,b2,c1,c8,d3,e0,hbi,hgoal,hi1,hr33a,hr_n1,hz0,p,w]};{linarith only[K,W,a3,a9,c1,c8,d3,d8,e0,hbi,hgoal,hi1,hla_eq2,hr33a,hr_n1,hz0,t]}}};{rcases hr_n1 with hr_n1|hr_n1;{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{rcases hX_ with hX_|hX_;{rcases ha_z with ha_z|ha_z;{linarith only[G,K,V,b0,b2,c8,d5,e0,hX_,ha_z,hbi,hgoal,hi1,hr_n1,p,w]};{linarith only[K,V,b0,b2,c8,d5,e0,ha_z,hbi,hgoal,hi1,hz0,p,w,y]}};{rcases ha_z with ha_z|ha_z;{linarith only[G,K,V,a7,b0,b2,c8,d5,e0,hX_,ha_z,hbi,hgoal,hi1,hr_n1,p,w]};{linarith only[K,V,b0,b2,c8,d5,e0,ha_z,hbi,hgoal,hi1,hz0,p,w,y]}}};{linarith only[a1,b0]}};{rcases hd_int with hd_int|hd_int;{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{linarith only[W,a1,b0,d3,d8,hd_int,hi_int,hr_n1]};{linarith only[a1,b0]}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,W,a9,c1,c8,d1,d8,e0,hd_int,hgoal,hi1,hr33a,hr_n1,hz0,p,w]};{linarith only[K,W,a9,b2,c1,c8,e0,hbi,hd_int,hgoal,hi1,hr33a,hr_n1,hz0,p,w]};{linarith only[K,W,a9,c1,c8,d8,e0,h,hbi,hd_int,hgoal,hi1,hla_eq2,hr33a,hr_n1,hz0,p]}}}}}};{rcases hla_eq2 with hla_eq2|hla_eq2;{rcases hi_int with hi_int|hi_int;{linarith only[K,V,W,a3,a5,b1,b2,c8,d5,d8,e0,hbi,hgoal,hi_int,hla_eq2,hz0,r,t]};{rcases hr_n1 with hr_n1|hr_n1;{rcases ha_z with ha_z|ha_z;{rcases hz_int with hz_int|hz_int;{linarith only[W,a3,a5,b0,d7,e0,ha_z,hla_eq2,hrA0,hr_n1,hz_int]};{linarith only[G,K,V,a3,a5,b1,c8,d3,d5,e0,hbi,hgoal,hi1,hla_eq2,hz_int,n,r,t]}};{linarith only[G,K,V,a3,a5,b1,c8,d5,e0,h,ha_z,hbi,hgoal,hi1,hz0,r,t]}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,W,a3,a9,c1,c8,d3,d8,e0,hgoal,hi_int,hla_eq2,hr33a,hr_n1,hz0,t,w]};{linarith only[K,W,c1,c8,d3,d9,e0,h,hbi,hgoal,hi1,hr33a,hr_n1,hz0,p,r,w]};{linarith only[K,W,a3,a9,c1,c8,d3,d8,e0,hbi,hgoal,hi1,hla_eq2,hr33a,hr_n1,hz0,t]}}}};{rcases c4 with c4|c4;{linarith only[V,W,a3,a5,c4,d5,d8,hi1,hla_eq2,hrA0,j]};{rcases hi_int with hi_int|hi_int;{linarith only[K,V,a3,a5,b1,c8,d5,d8,e0,hbi,hgoal,hi_int,hla_eq2,hz0,r,t]};{rcases hr_n1 with hr_n1|hr_n1;{rcases a1 with a1|a1|a1;{linarith only[a1,a7,hi_int]};{rcases ha_z with ha_z|ha_z;{rcases hz_int with hz_int|hz_int;{linarith only[W,a1,b0,d7,e0,ha_z,hr_n1,hz_int]};{linarith only[K,V,a1,b2,c4,c8,d5,e0,hbi,hgoal,hi1,hz_int,n,p,w]}};{linarith only[K,V,a1,b2,c8,d5,e0,ha_z,hbi,hgoal,hi1,hz0,p,w,y]}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,a1,a3,a5,b0,c1,c4,c8,d7,d8,hgoal,hi1,hr33a,hz0,r,t,w]};{rcases ha_z with ha_z|ha_z;{linarith only[G,K,a1,c4,c8,d5,h,ha_z,hbi,hgoal,hi1,hr33a,p,r,w]};{linarith only[G,K,a1,c4,c8,d5,h,ha_z,hbi,hgoal,hi1,hz0,p,r,w]}};{linarith only[K,a1,a3,a5,b0,c1,c4,c8,d7,d8,hbi,hgoal,hi1,hla_eq2,hr33a,hz0,t]}}};{rcases ho_int with ho_int|ho_int;{linarith only[W,a3,a5,c1,d3,d8,hi_int,hla_eq2,ho_int,hrA0,hr_n1]};{rcases hr33a with hr33a|hr33a|hr33a;{rcases hd_int with hd_int|hd_int;{linarith only[K,W,b1,c1,c8,d1,d8,hd_int,hgoal,hi1,ho_int,hr33a,hr_n1,hz0,p,w]};{linarith only[K,W,a9,c1,c8,d1,d8,e0,hd_int,hgoal,hi1,hr33a,hr_n1,hz0,p,w]}};{linarith only[K,W,b2,c1,c8,d3,e0,hbi,hgoal,hi1,ho_int,hr33a,hr_n1,hz0,p,w]};{rcases hd_int with hd_int|hd_int;{linarith only[K,W,a3,a5,a9,c1,c8,d8,hbi,hd_int,hgoal,hi1,hla_eq2,ho_int,hr33a,hr_n1,hz0,t]};{linarith only[K,W,a9,c1,c8,d8,e0,h,hbi,hd_int,hgoal,hi1,hla_eq2,hr33a,hr_n1,hz0,p]}}}}}}}}}}
private theorem tree_g61_sub5 {k l s a d o z i b yy R H T v g e m xr yr rA : ℤ}
  (B : 0≤ k-2*a-4*R+4*H-2*xr) (D : 0≤ -4-3*yy+3*g-xr∨0≤ 3*yy-3*g+xr) (E : 0≤ 1-i-H)
  (G : 0≤ 2*a+2*i+4*R+m) (I : 0≤ -2*yy-R+T+2*g+rA∨0≤ -4+2*yy+R-T-2*g-rA) (K : 0≤ -s∨0≤ l-2*s+o)
  (L : 0≤ -k+2*a+4*R-4*H+2*xr) (Q : 0≤ 2-rA) (S : 0≤ -4-2*yy-R+T+2*g+rA∨0≤ 2*yy+R-T-2*g-rA)
  (V : 0≤ 2*o+4*g-m) (a1 : 0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (a2 : 0≤ -xr∨0≤ -yr)
  (a4 : 0≤ 1+2*d+i) (a5 : 0≤ -g∨0≤ -yy) (a8 : 0≤ -H+e)
  (a9 : 0≤ g) (b1 : 0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (b2 : 0≤ 6*k-3*s+2*a+d+22*i-4*b+5*v)
  (b3 : 0≤ -4-yy-R+T+g+rA∨0≤ yy+R-T-g-rA) (b5 : 0≤ -4*yy+4*g-xr∨0≤ -4+4*yy-4*g+xr) (b8 : 0≤ -rA∨0≤ -2+rA)
  (c2 : 0≤ l+2*a-o+4*R-2*g+2*yr) (c4 : 0≤ -1-d∨0≤ d) (c8 : 0≤ -1+H)
  (d0 : 0≤ -l+2*s-o) (d3 : 0≤ m) (d5 : 0≤ -2*l+4*i+3*m)
  (d7 : 0≤ 1-e) (d8 : 0≤ a) (d9 : 0≤ s)
  (e0 : 0≤ -2*d+o) (h : 0≤ 2-R-T+2*v) (hbi : 0 ≤ i - b)
  (hd_int : 0 ≤ -d ∨ 0 ≤ -1 + d) (hgoal : 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v ≤ -1) (hla_eq2 : 0 ≤ -yy - R + g + T ∨ 0 ≤ l + o + 2*g + 2*T)
  (hyy_int : 0 ≤ -yy ∨ 0 ≤ -1 + yy) (hz0 : 0 ≤ z) (j : 0≤ 1+2*d-o)
  (p : 0≤ yy) (r : 0≤ k+3*i+T) (t : 0≤ -R-T+2*v+rA)
  (u : 0≤ 3*k-4*s+2*a+2*d-4*z+12*i) (w : 0≤ k+2*i-m)
  (y : 0≤ -a-2*d+3*o+i) : False := by
  rcases b5 with b5|b5;{rcases a2 with a2|a2;{rcases b8 with b8|b8;{rcases I with I|I;{rcases a1 with a1|a1|a1;{linarith only[a1,a8,c8]};{linarith only[E,I,L,V,a1,a2,b1,b8,c8,d3,d8,d9,e0,hbi,hgoal,hz0,p,t]};{linarith only[E,L,a1,a2,a4,b2,c8,d8,h,hbi,hgoal,hz0,p,r,u]}};{linarith only[E,I,L,V,a2,b1,b8,c8,d3,d8,e0,hbi,hgoal,hz0,p,r,t,y]}};{rcases S with S|S;{rcases a1 with a1|a1|a1;{linarith only[a1,a8,c8]};{linarith only[E,L,Q,S,V,a1,a2,b1,c8,d3,d8,d9,e0,h,hbi,hgoal,hz0,p]};{linarith only[E,L,a1,a2,a4,b2,c8,d8,h,hbi,hgoal,hz0,p,r,u]}};{rcases D with D|D;{rcases a1 with a1|a1|a1;{linarith only[a1,a8,c8]};{rcases I with I|I;{linarith only[D,E,I,L,Q,V,a1,b1,c8,d3,d8,d9,e0,h,hbi,hgoal,hz0,p]};{linarith only[D,E,I,L,V,a1,b1,b8,c8,d3,d8,e0,h,hbi,hgoal,hz0,p,r]}};{linarith only[E,L,a1,a2,a4,b2,c8,d8,h,hbi,hgoal,hz0,p,r,u]}};{rcases hla_eq2 with hla_eq2|hla_eq2;{linarith only[D,S,b5,b8,hla_eq2]};{rcases a1 with a1|a1|a1;{linarith only[a1,a8,c8]};{rcases hd_int with hd_int|hd_int;{linarith only[B,D,E,S,V,a1,b1,b5,b8,c8,d5,d8,h,hbi,hd_int,hgoal,hla_eq2,hz0]};{linarith only[E,L,a2,b1,b2,c8,d8,e0,h,hbi,hd_int,hgoal,hz0,p,r]}};{linarith only[E,L,a1,a2,a4,c8,d8,d9,h,hbi,hgoal,hz0,p,r,u]}}}}}};{rcases c4 with c4|c4;{linarith only[E,c4,c8,d8,j,y]};{rcases a1 with a1|a1|a1;{linarith only[a1,a8,c8]};{rcases b8 with b8|b8;{rcases I with I|I;{linarith only[E,I,L,a1,b1,b5,b8,c4,c8,d8,d9,e0,hbi,hgoal,hz0,p,t]};{linarith only[E,I,L,a1,b1,b5,b8,c4,c8,d8,e0,hbi,hgoal,hz0,p,r,t]}};{rcases S with S|S;{linarith only[E,L,Q,S,a1,b1,b5,c4,c8,d8,d9,e0,h,hbi,hgoal,hz0,p]};{rcases D with D|D;{rcases I with I|I;{linarith only[D,E,I,L,Q,a1,b1,c4,c8,d8,d9,e0,h,hbi,hgoal,hz0,p]};{linarith only[D,E,I,L,a1,b1,b8,c4,c8,d8,e0,h,hbi,hgoal,hz0,p,r]}};{rcases hla_eq2 with hla_eq2|hla_eq2;{linarith only[D,S,b5,b8,hla_eq2]};{rcases hd_int with hd_int|hd_int;{linarith only[B,D,E,S,V,a1,b1,b5,b8,c8,d5,d8,h,hbi,hd_int,hgoal,hla_eq2,hz0]};{linarith only[E,L,a1,b1,b2,b5,c8,d8,e0,h,hbi,hd_int,hgoal,hz0,p,r]}}}}}};{linarith only[E,V,a1,a2,b1,c2,c4,c8,d0,d5,d8,h,hbi,hgoal,hz0,p,r]}}}};{rcases I with I|I;{rcases b3 with b3|b3;{rcases hyy_int with hyy_int|hyy_int;{linarith only[B,E,G,Q,V,a9,b1,b3,b5,c8,d8,e0,h,hbi,hgoal,hyy_int,hz0,w]};{rcases a5 with a5|a5;{linarith only[E,G,Q,V,a5,b1,b3,c8,d3,d8,d9,e0,h,hbi,hgoal,hyy_int,hz0]};{linarith only[a5,hyy_int]}}};{rcases K with K|K;{linarith only[B,E,G,I,K,V,a8,b3,b5,d7,d8,e0,h,hbi,hgoal,hz0,r,w,y]};{rcases a5 with a5|a5;{rcases a2 with a2|a2;{linarith only[I,a2,b3,b5]};{rcases hd_int with hd_int|hd_int;{linarith only[B,E,G,I,K,V,a5,b3,b5,c8,d5,d8,h,hbi,hd_int,hgoal,hz0,r,u]};{linarith only[E,K,V,a5,b1,b2,c8,d5,d8,e0,hbi,hd_int,hgoal,hz0,p]}}};{rcases hd_int with hd_int|hd_int;{linarith only[B,E,G,K,V,a5,b5,c8,d5,d8,h,hbi,hd_int,hgoal,hz0,r,u]};{rcases a2 with a2|a2;{linarith only[E,L,a2,b1,b2,c8,d8,e0,h,hbi,hd_int,hgoal,hz0,p,r]};{linarith only[E,I,Q,a2,b1,b2,c2,c8,d0,d8,e0,h,hbi,hd_int,hgoal,hz0,p,r]}}}}}};{rcases K with K|K;{linarith only[E,I,K,V,b1,b2,c8,d3,d8,e0,hbi,hgoal,hz0,r,t,y]};{rcases a5 with a5|a5;{linarith only[E,I,K,V,a5,b1,b2,c8,d3,d5,d8,e0,hbi,hgoal,hz0,r,t]};{rcases a1 with a1|a1|a1;{linarith only[a1,a8,c8]};{linarith only[E,G,I,K,V,a1,a5,b1,c8,d5,d8,e0,h,hbi,hgoal,hz0,r,t]};{linarith only[B,E,G,V,a1,a4,a5,b5,c8,d8,h,hbi,hgoal,hz0,r,u]}}}}}
private theorem tree_g61 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA : ℤ}
  (a7 : 0≤ -i+e) (d7 : 0≤ 1-e) (J : 0≤ H)
  (E : 0≤ 1-i-H) (a8 : 0≤ -H+e) (d8 : 0≤ a)
  (n : 0≤ a-z) (d3 : 0≤ m) (V : 0≤ 2*o+4*g-m)
  (w : 0≤ k+2*i-m) (e0 : 0≤ -2*d+o) (j : 0≤ 1+2*d-o)
  (y : 0≤ -a-2*d+3*o+i) (a9 : 0≤ g) (d9 : 0≤ s)
  (p : 0≤ yy) (a5 : 0≤ -g∨0≤ -yy) (d0 : 0≤ -l+2*s-o)
  (K : 0≤ -s∨0≤ l-2*s+o) (a4 : 0≤ 1+2*d+i) (x : 0≤ -d+o-z+i)
  (r : 0≤ k+3*i+T) (C : 0≤ 1+4*T+π₀) (q : 0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
  (c1 : 0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (d5 : 0≤ -2*l+4*i+3*m) (G : 0≤ 2*a+2*i+4*R+m)
  (W : 0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (a1 : 0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (f : 0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
  (hX_ : 0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (b0 : 0≤ -g∨0≤ a+2*d-i+4*g+e-m) (L : 0≤ -k+2*a+4*R-4*H+2*xr)
  (B : 0≤ k-2*a-4*R+4*H-2*xr) (c2 : 0≤ l+2*a-o+4*R-2*g+2*yr) (e1 : 0≤ a-o+2*R-T-2*g+uu)
  (d6 : 0≤ -a+o+yy-R+g-zz) (a2 : 0≤ -xr∨0≤ -yr) (c3 : 0≤ -uu+zz∨0≤ -yr+zz)
  (h : 0≤ 2-R-T+2*v) (b1 : 0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (u : 0≤ 3*k-4*s+2*a+2*d-4*z+12*i)
  (b2 : 0≤ 6*k-3*s+2*a+d+22*i-4*b+5*v) (d1 : 0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v) (Q : 0≤ 2-rA)
  (t : 0≤ -R-T+2*v+rA) (c4 : 0≤ -1-d∨0≤ d) (S : 0≤ -4-2*yy-R+T+2*g+rA∨0≤ 2*yy+R-T-2*g-rA)
  (b3 : 0≤ -4-yy-R+T+g+rA∨0≤ yy+R-T-g-rA) (b7 : 0≤ 2*yy-R+T-2*g+rA∨0≤ -4-2*yy+R-T+2*g-rA) (M : 0≤ -4-4*yy+4*g-xr∨0≤ 4*yy-4*g+xr)
  (D : 0≤ -4-3*yy+3*g-xr∨0≤ 3*yy-3*g+xr) (c7 : 0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr) (c8 : 0≤ -H∨0≤ -1+H)
  (b8 : 0≤ -rA∨0≤ -2+rA) (a3 : 0≤ -4-3*yy-R+T+3*g+rA∨0≤ 3*yy+R-T-3*g-rA) (b5 : 0≤ -4*yy+4*g-xr∨0≤ -4+4*yy-4*g+xr)
  (a6 : 0≤ -yy-R+T+g+rA∨0≤ -4+yy+R-T-g-rA) (I : 0≤ -2*yy-R+T+2*g+rA∨0≤ -4+2*yy+R-T-2*g-rA) (hz0 : 0 ≤ z)
  (hbi : 0 ≤ i - b) (hi1 : 0 ≤ 1 - i) (hrA0 : 0 ≤ rA)
  (hr33a : 0 ≤ -b ∨ 0 ≤ -1 + a ∨ 0 ≤ -1 + k + 2*i - m) (hla_le : 0 ≤ -l - o - 2*yy - 2*R ∧ 0 ≤ -yy - R + g + T ∨ 0 ≤ -l - o - 2*g - 2*T ∧ 0 ≤ yy + R - g - T) (hla_eq2 : 0 ≤ -yy - R + g + T ∨ 0 ≤ l + o + 2*g + 2*T)
  (ha_z : 0 ≤ -a + z ∨ 0 ≤ -2 + a - z) (hs_int : 0 ≤ -s ∨ 0 ≤ -1 + s) (hg_int : 0 ≤ -g ∨ 0 ≤ -1 + g)
  (hi_int : 0 ≤ -i ∨ 0 ≤ -1 + i) (ha_int : 0 ≤ -a ∨ 0 ≤ -1 + a) (hr_int : 0 ≤ -R ∨ 0 ≤ -1 + R)
  (hr_n1 : 0 ≤ -1 - R ∨ 0 ≤ R) (ho_int : 0 ≤ -o ∨ 0 ≤ -1 + o) (ho_n1 : 0 ≤ -1 - o ∨ 0 ≤ o)
  (hd_int : 0 ≤ -d ∨ 0 ≤ -1 + d) (hxr_int : 0 ≤ -xr ∨ 0 ≤ -1 + xr) (hxr_n : 0 ≤ -1 - xr ∨ 0 ≤ xr)
  (hyy_int : 0 ≤ -yy ∨ 0 ≤ -1 + yy) (hz_int : 0 ≤ -z ∨ 0 ≤ -1 + z)
  : 0 ≤ 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v := by
  by_contra! he
  have hgoal : 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v ≤ -1 := by clear * - he; omega
  rcases c8 with c8|c8;{rcases K with K|K;{rcases hi_int with hi_int|hi_int;{linarith only[K,b2,c8,d3,d8,e0,hbi,hgoal,hi_int,hz0,p,w,y]};{rcases hr_n1 with hr_n1|hr_n1;{linarith only[G,K,b2,c8,e0,h,hbi,hgoal,hi1,hr_n1,hz0,p,r,w,y]};{rcases hxr_n with hxr_n|hxr_n;{rcases b7 with b7|b7;{rcases hg_int with hg_int|hg_int;{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,L,V,c8,d3,d8,e0,h,hg_int,hgoal,hi_int,hr33a,hxr_n,hz0,p,r,w]};{linarith only[K,V,c8,d3,e0,h,hbi,hg_int,hgoal,hi1,hr33a,hr_n1,hz0,p,r,w]};{rcases hr_int with hr_int|hr_int;{linarith only[J,K,L,V,d3,e0,h,hbi,hg_int,hgoal,hi1,hr33a,hr_int,hxr_n,hz0,p,r]};{linarith only[K,V,c8,d3,d8,e0,h,hbi,hg_int,hgoal,hi1,hr33a,hr_int,hz0,p,r]}}};{rcases ho_n1 with ho_n1|ho_n1;{rcases hr33a with hr33a|hr33a|hr33a;{rcases a5 with a5|a5;{linarith only[a5,hg_int]};{linarith only[K,L,Q,a5,b7,d3,d8,h,hg_int,hgoal,hi_int,ho_n1,hr33a,hxr_n,hz0,w,y]}};{linarith only[hi1,ho_n1,hr33a,j,y]};{rcases a5 with a5|a5;{linarith only[a5,hg_int]};{linarith only[K,L,Q,a5,b7,d3,d8,h,hbi,hg_int,hgoal,hi1,ho_n1,hr33a,hxr_n,hz0,y]}}};{rcases hr33a with hr33a|hr33a|hr33a;{linarith only[K,L,c8,d3,d8,e0,h,hgoal,hi_int,ho_n1,hr33a,hxr_n,hz0,p,r,w]};{linarith only[K,c8,d3,e0,h,hbi,hgoal,hi1,ho_n1,hr33a,hr_n1,hz0,p,r,w]};{linarith only[K,L,Q,b7,c8,d3,d8,e0,h,hbi,hg_int,hgoal,hi1,ho_n1,hr33a,hxr_n,hz0,r]}}}};{rcases hr_int with hr_int|hr_int;{rcases hr33a with hr33a|hr33a|hr33a;{rcases c3 with c3|c3;{linarith only[K,b7,c3,c8,d3,d6,d8,e0,e1,hgoal,hi1,hr33a,hr_int,hz0,p,r,t,w,y]};{rcases ho_n1 with ho_n1|ho_n1;{linarith only[K,c2,c3,c8,d1,d3,d6,d8,hgoal,hi1,ho_n1,hr33a,hr_int,hz0,p,w,y]};{linarith only[K,c8,d3,d8,e0,h,hgoal,hi_int,ho_n1,hr33a,hr_n1,hz0,p,r,w]}}};{linarith only[K,c8,d3,e0,h,hbi,hgoal,hi1,hr33a,hr_n1,hz0,p,r,w,y]};{linarith only[J,K,L,d3,e0,h,hbi,hgoal,hi1,hr33a,hr_int,hxr_n,hz0,p,r,y]}};{rcases hr33a with hr33a|hr33a|hr33a;{rcases ho_n1 with ho_n1|ho_n1;{linarith only[K,c8,d3,d8,h,hgoal,hi_int,ho_n1,hr33a,hr_int,hz0,p,r,w,y]};{linarith only[K,c8,d3,d8,e0,h,hgoal,hi_int,ho_n1,hr33a,hr_int,hz0,p,r,w]}};{linarith only[K,c8,d3,e0,h,hbi,hgoal,hi1,hr33a,hr_int,hz0,p,r,w,y]};{rcases ho_n1 with ho_n1|ho_n1;{rcases q with q|q|q;{linarith only[C,K,c8,d3,d8,h,hbi,hgoal,hi1,ho_n1,hr33a,hr_int,hz0,p,q,y]};{linarith only[C,K,a7,c8,d3,d8,h,hbi,hgoal,hi1,ho_n1,hr33a,hr_int,hz0,p,q,y]};{linarith only[C,K,c8,d3,d8,h,hbi,hgoal,hi1,ho_n1,hr33a,hr_int,hz0,p,q,y]}};{linarith only[K,c8,d3,d8,e0,h,hbi,hgoal,hi1,ho_n1,hr33a,hr_int,hz0,p,r]}}}}};{linarith only[B,K,c8,d8,e0,h,hbi,hgoal,hi_int,hr_n1,hxr_n,hz0,p,r,y]}}}};{rcases W with W|W;{rcases c1 with c1|c1;{exact tree_g61_sub1 B C G J K L M Q V W a1 a2 a5 a6 a7 a9 b1 b2 b5 c1 c2 c4 c7 c8 d1 d3 d5 d8 d9 e0 h ha_int ha_z hbi hgoal hi1 hi_int hla_eq2 hla_le hr33a hr_int hr_n1 hs_int hxr_n hyy_int hz0 hz_int j n p q r t w x y};{exact tree_g61_sub2 B G J K L M Q V W a1 a2 a5 a6 a7 a9 b1 b2 b5 c1 c2 c4 c7 c8 d1 d3 d5 d8 d9 e0 h ha_z hbi hd_int hg_int hgoal hi1 hi_int hla_eq2 hla_le ho_n1 hr33a hrA0 hr_int hr_n1 hs_int hxr_n hyy_int hz0 j p r t w x y}};{rcases c1 with c1|c1;{exact tree_g61_sub3 B C G J K L V W a1 a2 a7 a9 b1 b2 c1 c2 c8 d0 d1 d3 d5 d8 d9 e0 f h ha_z hbi hd_int hgoal hi1 hi_int hla_eq2 hla_le hr33a hr_int hr_n1 hs_int hxr_n hz0 hz_int j n p q r w y};{exact tree_g61_sub4 B G J K L Q V W a1 a2 a3 a5 a7 a9 b0 b1 b2 c1 c2 c4 c7 c8 d0 d1 d3 d5 d7 d8 d9 e0 h hX_ ha_z hbi hd_int hgoal hi1 hi_int hla_eq2 hla_le ho_int hr33a hrA0 hr_n1 hxr_int hxr_n hz0 hz_int j n p r t w x y}}}};{exact tree_g61_sub5 B D E G I K L Q S V a1 a2 a4 a5 a8 a9 b1 b2 b3 b5 b8 c2 c4 c8 d0 d3 d5 d7 d8 d9 e0 h hbi hd_int hgoal hla_eq2 hyy_int hz0 j p r t u w y}

private theorem tree_r61_b1 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB rC : ℤ}
  (d0 : 0≤ 1-e) (a4 : 0≤ H) (a0 : 0≤ a)
  (j : 0≤ a-z) (d1 : 0≤ z) (N : 0≤ 1-z)
  (d4 : 0≤ m) (a9 : 0≤ 2*o+4*g-m) (Q : 0≤ k+2*i-m)
  (a7 : 0≤ k+2*i) (w : 0≤ -2*d+o) (e2 : 0≤ 1+2*d-o)
  (f3 : 0≤ y) (b9 : 0≤ 1-y) (b0 : 0≤ g₁)
  (b1 : 0≤ -a+2*o+i+y) (b3 : 0≤ g) (a1 : 0≤ zd)
  (n : 0≤ yy) (x : 0≤ -d+P) (hX_ : 0≤ d+P)
  (c5 : 0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (p : 0≤ k+3*i+T) (s3 : 0≤ 1+4*R-e+π₀)
  (L : 0≤ 1+4*T+π₀) (d6 : 0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (a3 : 0≤ -2*l+4*i+3*m)
  (b8 : 0≤ 2*a+2*i+4*R+m) (S : 0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (E : 0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
  (c1 : 0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (I : 0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (a5 : 0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
  (c : 0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁) (b4 : 0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁) (A : 0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
  (c7 : 0≤ -k+2*a+4*R-4*H+2*xr) (b7 : 0≤ k-2*a-4*R+4*H-2*xr) (b2 : 0≤ l+2*a-o+4*R-2*g+2*yr)
  (B : 0≤ -l-2*a+o-4*R+2*g-2*yr) (r : 0≤ -a+o+yy-R+g-zz) (c4 : 0≤ -xr+yr∨0≤ yr)
  (q : 0≤ 1+yy+v-g) (K : 0≤ 1+yy+v-g+zz) (c0 : 0≤ 1+yy+v-g+xr-yr+zz)
  (F : 0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (d7 : 0≤ 1-rA) (d2 : 0≤ yy+v-g+rA)
  (e0 : 0≤ 1-rB) (c9 : 0≤ yy+v-g+zz+rB) (h9 : 0≤ 1-rC)
  (h0 : 0≤ yy+v-g+xr-yr+zz+rC) (e1 : 0≤ -1-d∨0≤ d) (h5 : 0≤ -a+z∨0≤ -2+a-z)
  (h3 : 0≤ -4-k+2*o+2*R∨0≤ k-2*o-2*R) (c2 : 0≤ -d∨0≤ -1+d) (p5 : 0≤ -k+yr+rC∨0≤ -2+k-yr-rC)
  (f6 : 0≤ -k-2*i∨0≤ -2+k+2*i) (j0 : 0≤ 3*yy+g-rA∨0≤ -2-3*yy-g+rA) (e9 : 0≤ yy+g-rA∨0≤ -2-yy-g+rA)
  (m2 : 0≤ -2+4*b-R+T∨0≤ -4*b+R-T) (k4 : 0≤ 2*m-xr-rB∨0≤ -2-2*m+xr+rB) (n6 : 0≤ -k+2*d+xr+rB∨0≤ -2+k-2*d-xr-rB)
  (hb1 : b = 1) (hi1 : i = 1) (he1 : e = 1)
  (hH0 : H = 0)
  : 0 ≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy) := by
  by_contra! he
  have hgoal : 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy) ≤ -1 := by clear * - he; omega
  rcases c with c|c|c;{linarith only[K,Q,a0,a3,b8,c,d4,hX_,hb1,hgoal,hi1,j,r]};{rcases h3 with h3|h3;{linarith only[N,Q,a1,a3,b3,b8,c,d4,e2,h3,hb1,hgoal,hi1,j,n,q,x]};{rcases e1 with e1|e1;{rcases c1 with c1|c1|c1;{linarith only[c1,hb1]};{linarith only[b1,b9,c1,e1,e2,hi1]};{linarith only[N,a1,a3,a9,b1,b8,b9,c,c1,d4,e1,e2,hX_,hb1,hgoal,hi1,n,q]}};{rcases k4 with k4|k4;{rcases a5 with a5|a5|a5|a5|a5;{linarith only[a5,hb1]};{linarith only[Q,a1,a3,a5,a9,b8,c,e1,h3,hb1,hgoal,hi1,j,n,q,w,x]};{rcases I with I|I|I;{linarith only[I,hb1]};{rcases h5 with h5|h5;{linarith only[N,a5,h5]};{rcases d6 with d6|d6;{linarith only[I,Q,a1,a3,a4,b1,b2,b3,b9,c,c0,c7,c9,d6,e1,h5,hb1,he1,hgoal,hi1,k4,r,s3,x]};{linarith only[I,Q,a1,a3,a4,c,c7,c9,d6,e1,h5,hb1,he1,hgoal,hi1,k4,r,s3,x]}}};{linarith only[I,K,N,a1,a3,b8,c,d4,e1,hb1,hgoal,hi1,r,x]}};{rcases I with I|I|I;{linarith only[I,hb1]};{linarith only[I,K,N,a1,a3,a5,b8,c,e1,hb1,hgoal,hi1,r,x]};{linarith only[I,K,N,a1,a3,a5,b8,c,e1,hb1,hgoal,hi1,r,x]}};{linarith only[Q,a1,a3,a5,a9,c,d4,e1,hb1,hgoal,hi1,j,n,q,w,x]}};{linarith only[N,a1,a3,b1,b3,b7,b8,b9,c,d4,e0,e1,hH0,hb1,hgoal,hi1,k4,n,q,x]}}}};{rcases d6 with d6|d6;{rcases j0 with j0|j0;{rcases e9 with e9|e9;{rcases E with E|E|E;{linarith only[E,he1]};{rcases f6 with f6|f6;{rcases c1 with c1|c1|c1;{linarith only[c1,hb1]};{rcases h3 with h3|h3;{rcases p5 with p5|p5;{rcases c2 with c2|c2;{linarith only[E,N,Q,a3,a7,b0,b7,c,c0,c1,c2,h3,h9,hH0,hb1,hgoal,hi1,p,p5,r,x]};{linarith only[K,N,Q,a3,b0,b3,c,c1,c2,f6,hb1,hgoal,hi1,n,p,q,r,w,x]}};{rcases m2 with m2|m2;{linarith only[N,Q,a3,a9,b0,b2,b7,c,c1,f6,h0,hH0,hX_,hb1,hgoal,hi1,m2,p,p5,r]};{linarith only[F,N,Q,a3,a9,b0,b2,b7,c,c0,c1,f6,hH0,hb1,hgoal,hi1,m2,p,r,w]}}};{rcases a5 with a5|a5|a5|a5|a5;{linarith only[a5,hb1]};{linarith only[a5,c1]};{rcases S with S|S|S;{linarith only[S,he1]};{linarith only[E,N,Q,S,a3,a5,b0,b1,b2,b3,b7,b8,c,c0,f6,hH0,hb1,hgoal,hi1,p,r,x]};{linarith only[E,N,Q,S,a3,a5,b0,b1,b2,b7,b8,b9,c,c0,f6,hH0,hb1,hgoal,hi1,p,r,x]}};{linarith only[a5,f6,hi1]};{linarith only[a5,b1,b9,c1,f6,h3,hi1]}}};{linarith only[c1,d4,f6]}};{rcases e1 with e1|e1;{linarith only[E,a0,b1,b9,e1,hi1]};{rcases I with I|I|I;{linarith only[I,hb1]};{linarith only[I,K,L,a3,b0,c,d1,d6,e1,f6,hb1,he1,hgoal,hi1,j,r,s3,x]};{linarith only[I,K,L,N,a3,a9,b0,c,d2,d6,e1,f6,hb1,hgoal,hi1,j,j0,q,r,w,x]}}}};{linarith only[E,K,L,Q,a0,a3,a9,b1,b8,b9,c,d6,hX_,hb1,hgoal,hi1,j,n,q,r]}};{linarith only[b3,d7,e9,j0]}};{linarith only[b3,d7,j0,n]}};{rcases A with A|A;{rcases e1 with e1|e1;{linarith only[A,a9,d4,e1,e2]};{rcases c4 with c4|c4;{rcases c1 with c1|c1|c1;{linarith only[c1,hb1]};{rcases h3 with h3|h3;{rcases n6 with n6|n6;{rcases c2 with c2|c2;{rcases E with E|E|E;{linarith only[E,he1]};{linarith only[E,Q,b7,c1,c2,d4,e0,h3,hH0,hi1,n6]};{linarith only[A,B,E,K,N,a4,a9,b8,c,c1,c2,c4,c7,e2,hb1,hgoal,hi1,p,r,x]}};{rcases I with I|I|I;{linarith only[I,hb1]};{linarith only[I,K,L,N,Q,a3,b0,b3,c,c1,c2,d6,hb1,he1,hgoal,hi1,n,q,r,w,x]};{linarith only[A,B,I,K,L,N,a4,b0,c,c1,c2,c4,c7,d6,hb1,he1,hgoal,hi1,n,q,r,x]}}};{rcases m2 with m2|m2;{linarith only[A,F,L,N,Q,a3,a4,a9,b0,c,c1,c7,c9,d6,e1,hb1,he1,hgoal,hi1,m2,n6,r,x]};{rcases I with I|I|I;{linarith only[I,hb1]};{linarith only[I,K,L,N,Q,a3,b0,c,c1,d6,e1,he1,hgoal,m2,r,x]};{linarith only[A,B,I,K,L,N,a4,b0,c,c1,c4,c7,d6,e1,hb1,he1,hgoal,hi1,n,q,r,x]}}}};{rcases f6 with f6|f6;{linarith only[A,Q,a9,d6,f6,h3,he1,s3]};{rcases e9 with e9|e9;{rcases E with E|E|E;{linarith only[E,he1]};{linarith only[A,B,E,L,N,Q,a4,a9,b0,c,c1,c4,c7,d2,d6,e9,f6,h3,hb1,he1,hgoal,hi1,x]};{linarith only[A,B,E,K,N,a4,a9,b8,c,c1,c4,c7,e2,hb1,hgoal,hi1,n,p,q,r,x]}};{linarith only[b3,d7,e9,n]}}}};{linarith only[A,B,K,L,a0,a4,b0,c,c1,c4,c7,d6,e1,hb1,he1,hgoal,hi1,j,n,q,r,x]}};{rcases h3 with h3|h3;{rcases e9 with e9|e9;{rcases b4 with b4|b4;{linarith only[A,B,F,L,Q,a0,b0,b4,c,c4,d2,d6,e2,e9,h3,hb1,he1,hgoal,hi1,j,x]};{linarith only[A,B,F,L,Q,a0,b0,b4,c,c4,d2,d6,e2,e9,h3,hb1,he1,hgoal,hi1,j,x]}};{linarith only[b3,d7,e9,n]}};{rcases e9 with e9|e9;{rcases I with I|I|I;{linarith only[I,hb1]};{linarith only[A,I,L,a3,a9,b0,c,d2,d6,e1,e9,h3,hb1,he1,hgoal,hi1,j,s3,x]};{rcases b4 with b4|b4;{linarith only[A,B,F,I,L,N,a3,a9,b0,b4,c,c4,d2,d6,e9,hb1,he1,hgoal,hi1,j,x]};{linarith only[A,B,F,I,L,a0,a3,a9,b0,b4,c,c4,d2,d6,e9,hb1,he1,hgoal,hi1,j,x]}}};{linarith only[b3,d7,e9,n]}}}}};{rcases m2 with m2|m2;{rcases c4 with c4|c4;{rcases c1 with c1|c1|c1;{linarith only[c1,hb1]};{rcases I with I|I|I;{linarith only[I,hb1]};{rcases e1 with e1|e1;{linarith only[b1,b9,c1,e1,e2,hi1]};{rcases f6 with f6|f6;{rcases h3 with h3|h3;{rcases n6 with n6|n6;{rcases c2 with c2|c2;{rcases E with E|E|E;{linarith only[E,he1]};{linarith only[E,a7,b7,c1,c2,e0,h3,hH0,hi1,n6]};{linarith only[E,I,N,a3,b2,b3,b7,b8,c,c0,c1,e1,f6,hH0,hb1,hgoal,hi1,p,r,x]}};{linarith only[I,K,N,a3,b0,b3,c,c1,c2,f6,hb1,hgoal,hi1,n,p,q,r,w,x]}};{linarith only[I,N,a3,a4,a7,b0,c,c1,c7,c9,e1,hb1,hgoal,hi1,m2,n6,p,r,x]}};{linarith only[I,d6,e1,f6,h3,he1,s3,w]}};{linarith only[I,K,L,N,a3,a9,b0,c,c1,d6,e1,f6,hb1,he1,hgoal,hi1,n,q,r,w,x]}}};{linarith only[A,B,I,K,L,N,a3,a4,c,c1,c4,c7,d6,hX_,hb1,hgoal,hi1,n,q,r,w,x]}};{linarith only[A,B,K,L,N,a3,a4,c,c1,c4,c7,d6,hX_,hb1,hgoal,hi1,j,n,q,r,w,x]}};{rcases e1 with e1|e1;{rcases c1 with c1|c1|c1;{linarith only[c1,hb1]};{linarith only[b1,b9,c1,e1,e2,hi1]};{linarith only[A,B,F,L,a0,a9,b1,b9,c,c1,c4,d0,d6,e1,hX_,hb1,hgoal,hi1,j,m2,n,q]}};{rcases e9 with e9|e9;{rcases E with E|E|E;{linarith only[E,he1]};{rcases h3 with h3|h3;{rcases c1 with c1|c1|c1;{linarith only[c1,hb1]};{linarith only[A,B,E,L,N,a3,b0,c,c1,c4,d0,d2,d6,e9,h3,hb1,hgoal,hi1,n,p,q,x]};{linarith only[A,B,E,L,N,a3,c,c1,c4,d0,d2,d6,e1,e9,h3,hb1,hgoal,hi1,n,q,w,x]}};{rcases I with I|I|I;{linarith only[I,hb1]};{linarith only[I,L,a3,b0,c,d2,d6,e1,e9,h3,hb1,he1,hgoal,hi1,j,s3,w,x]};{rcases c5 with c5|c5;{linarith only[A,B,E,I,L,N,a0,a3,c,c4,c5,d0,d2,d6,e1,e9,hb1,hgoal,hi1,w]};{linarith only[A,B,E,I,L,N,a3,b1,c,c4,c5,d0,d2,d6,e1,e9,hb1,hgoal,hi1,n,q,w,x]}}}};{linarith only[E,F,L,N,a9,b8,c,d6,e1,hb1,he1,hgoal,hi1,j,m2,n,p,q,x]}};{linarith only[b3,d7,e9,n]}}}};{rcases c4 with c4|c4;{rcases c1 with c1|c1|c1;{linarith only[c1,hb1]};{rcases I with I|I|I;{linarith only[I,hb1]};{linarith only[I,K,L,N,Q,a3,b0,c,c1,d6,hX_,he1,hgoal,m2,r]};{linarith only[A,B,I,K,L,N,a3,a4,c,c1,c4,c7,d6,hX_,hb1,hgoal,hi1,n,q,r,w,x]}};{linarith only[A,B,K,L,N,a3,a4,c,c1,c4,c7,d6,hX_,hb1,hgoal,hi1,j,n,q,r,w,x]}};{rcases I with I|I|I;{linarith only[I,hb1]};{linarith only[I,L,Q,a0,a3,b0,b7,c,c0,c4,d6,hH0,hX_,hb1,he1,hgoal,hi1,j,m2,r]};{rcases b4 with b4|b4;{rcases c5 with c5|c5;{linarith only[A,B,I,L,a0,a9,b1,b4,b9,c,c4,c5,d6,hb1,he1,hgoal,hi1,j,n,q,w]};{rcases E with E|E|E;{linarith only[E,he1]};{linarith only[A,B,E,I,L,N,a9,b1,b4,b9,c,c4,d6,hb1,he1,hgoal,hi1,m2,n,q,w,x]};{linarith only[A,B,E,F,I,L,N,a9,b1,c,c4,c5,d6,f3,hb1,hgoal,hi1,j,n,q]}}};{rcases E with E|E|E;{linarith only[E,he1]};{linarith only[A,B,E,I,L,N,a0,b4,c,c4,d6,hb1,he1,hgoal,hi1,m2,n,q,w,x]};{rcases c5 with c5|c5;{linarith only[A,B,E,F,I,L,N,a9,b4,c,c4,c5,d6,hb1,he1,hgoal,hi1,j,n,q]};{linarith only[A,B,E,F,I,L,N,a9,b1,c,c4,c5,d6,f3,hb1,hgoal,hi1,j,n,q]}}}}}}}}}

private theorem tree_i61_sub1 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rB rE : ℤ}
  (B : 0≤ H) (C : 0≤ k+2*i-m) (E : 0≤ g)
  (F : 0≤ a-o-yy+R-g+zz) (G : 0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (I : 0≤ a-z)
  (J : 0≤ 2+yy+v-g) (L : 0≤ k+3*i+T) (M : 0≤ k-2*a-4*R+4*H-2*xr)
  (N : 0≤ 1-i-H) (P : 0≤ -i∨0≤ -1+i) (Q : 0≤ a-o+2*R-T-2*g+uu)
  (S : 0≤ 2-rA) (V : 0≤ yy+v-g+rA) (W : 0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (a1 : 0≤ -l-o+2*i-2*g+2*m) (a2 : 0≤ -a-2*d+3*o+i) (a3 : 0≤ 2-rE)
  (a5 : 0≤ -a+o-2*R+T+2*g-uu) (a6 : 0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (a7 : 0≤ xr-rE)
  (a8 : 0≤ -k+2*a∨0≤ -4+k-2*a) (b0 : 0≤ 1-z) (b1 : 0≤ 1-e)
  (b2 : 0≤ -g∨0≤ -yy) (b5 : 0≤ a) (b6 : 0≤ -1-d∨0≤ d)
  (b9 : 0≤ 2+2*w) (c0 : 0≤ -k+2*a+4*R-4*H+2*xr) (c2 : 0≤ l+2*a-o+4*R-2*g+2*yr)
  (c3 : 0≤ -rA∨0≤ -2+rA) (c4 : 0≤ -a+o+yy-R+g-zz) (c5 : 0≤ -s∨0≤ l-2*s+o)
  (c6 : 0≤ 2*w+rB) (c7 : 0≤ uu-zz∨0≤ -yr+uu) (d0 : 0≤ z)
  (d2 : 0≤ -yr) (d3 : 0≤ i) (d4 : 0≤ -xr+yr∨0≤ yr)
  (d5 : 0≤ 2*o+4*g-m) (d7 : 0≤ -d∨0≤ -1+d) (d8 : 0≤ -H+e)
  (e2 : 0≤ s) (e4 : 0≤ m) (e5 : 0≤ -2*l+4*i+3*m)
  (f : 0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (f0 : 0≤ -2-yr∨0≤ yr) (f6 : 0≤ 2*a+2*i+4*R+m)
  (g0 : 0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (g1 : 0≤ -a+z∨0≤ -2+a-z) (g4 : 0≤ -4-4*R)
  (g5 : 0≤ -2*d+o) (g7 : 0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (g9 : 0≤ -z∨0≤ -1+z)
  (h : 0≤ -l-2*a+o-4*R+2*g-2*yr) (h1 : 0≤ -d+o-z+i) (h9 : 0≤ 2-rB)
  (hgoal : 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w ≤ -1) (j : 0≤ b) (j1 : 0≤ -rB∨0≤ -2+rB)
  (j2 : 0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v) (j3 : 0≤ rE) (j5 : 0≤ yy-g+rA)
  (k7 : 0≤ 1-d∨0≤ -2+d) (l9 : 0≤ rB) (m1 : 0≤ 3-d∨0≤ -4+d)
  (m8 : 0≤ 4-4*yy+4*g-xr-uu-4*rA+rB∨0≤ -8+4*yy-4*g+xr+uu+4*rA-rB) (n : 0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (n0 : 0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA)
  (p : 0≤ 1+2*d-o) (p0 : 0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA) (q : 0≤ -l+2*s-o)
  (r : 0≤ 2*w+yr+rE) (t : 0≤ yy) (u0 : 0≤ 8-k+2*z∨0≤ -12+k-2*z)
  (u9 : 0≤ 4+R-T-xr-uu+rB∨0≤ -8-R+T+xr+uu-rB) (w4 : 0≤ -4*yy+4*g-xr-uu-4*rA+rB∨0≤ -4+4*yy-4*g+xr+uu+4*rA-rB) (x : 0≤ -i+e)
  (y : 0≤ yr-uu) : False := by
  rcases c3 with c3|c3;{rcases b2 with b2|b2;{rcases W with W|W;{rcases c5 with c5|c5;{linarith only[B,C,E,V,a2,b0,b9,c2,c3,c5,d2,d3,e4,g4,hgoal,p,q,t]};{rcases d4 with d4|d4;{linarith only[B,L,M,Q,V,W,a7,b0,b2,c3,c5,d4,d5,e5,g4,h,hgoal,j3,r,t,y]};{linarith only[C,L,M,Q,V,W,a7,b2,c3,c5,d4,f6,h,h1,hgoal,r,t,y]}}};{rcases c5 with c5|c5;{linarith only[B,C,V,b0,b2,b9,c2,c3,c5,d2,d3,d5,e4,g4,hgoal,p,q,t]};{linarith only[B,L,M,Q,V,W,a2,a7,b0,b1,b2,b9,c3,c5,e5,g4,g5,h,hgoal,r,t,x,y]}}};{rcases W with W|W;{rcases c5 with c5|c5;{linarith only[B,C,E,V,a2,b0,b9,c2,c3,c5,d2,d3,e4,g4,hgoal,p,q,t]};{rcases d4 with d4|d4;{linarith only[B,L,M,Q,V,W,a7,b0,c3,c5,d4,d5,e5,g4,h,hgoal,j3,j5,r,t,y]};{linarith only[C,L,M,Q,V,W,a7,c3,c5,d4,f6,h,h1,hgoal,j5,r,t,y]}}};{rcases c5 with c5|c5;{linarith only[B,C,E,V,a2,b0,b9,c2,c3,c5,d2,d3,e4,g4,hgoal,p,q,t]};{linarith only[B,L,M,Q,V,W,a2,a7,b0,b1,b2,b9,c3,c5,e5,g4,g5,h,hgoal,j5,r,x,y]}}}};{rcases n with n|n;{rcases b2 with b2|b2;{rcases W with W|W;{rcases c5 with c5|c5;{linarith only[C,E,J,M,a2,a7,b0,c2,c5,d2,d3,e4,g4,hgoal,p,q,r,t]};{rcases d4 with d4|d4;{linarith only[B,E,J,L,M,Q,S,W,a7,b0,c5,d4,d5,e5,g4,h,hgoal,j3,n,r,y]};{linarith only[C,E,J,L,M,Q,S,W,a7,c5,d4,f6,h,h1,hgoal,n,r,y]}}};{rcases c5 with c5|c5;{linarith only[C,E,J,M,a2,a7,b0,c2,c5,d2,d3,e4,g4,hgoal,p,q,r,t]};{linarith only[B,J,L,M,Q,S,W,a2,a7,b0,b1,b2,b9,c5,e5,g4,g5,h,hgoal,n,r,x,y]}}};{linarith only[E,S,b2,n]}};{rcases n0 with n0|n0;{rcases b2 with b2|b2;{linarith only[b2,c3,n,t]};{rcases W with W|W;{rcases u9 with u9|u9;{rcases f with f|f|f;{rcases a8 with a8|a8;{linarith only[B,J,L,Q,W,a3,a6,a8,b9,c0,c3,c4,f,h,h9,hgoal,j,n,n0,q,r,t,u9,x,y]};{rcases c5 with c5|c5;{linarith only[C,E,J,M,a2,a7,b0,c2,c5,d2,d3,e4,g4,hgoal,p,q,r,t]};{rcases g9 with g9|g9;{linarith only[B,J,L,Q,S,W,a8,b2,b9,c4,c5,d2,d3,g5,g9,h,hgoal,j5,n0,y]};{linarith only[B,C,G,J,Q,S,W,a1,a3,a8,b2,b9,c4,f,g9,h,hgoal,j,j5,n0,q,r,x,y]}}}};{linarith only[c3,f,n,t]};{linarith only[B,C,J,Q,S,W,a1,b0,b2,b9,c4,d2,d3,f,g0,h,hgoal,j,n,n0,y]}};{linarith only[C,J,M,N,Q,S,W,b0,c4,c6,d5,e5,f6,h,hgoal,j,j2,j5,l9,n0,q,t,u9,y]}};{rcases g1 with g1|g1;{rcases m8 with m8|m8;{rcases c5 with c5|c5;{linarith only[a2,b0,b1,c2,c5,d2,d5,f6,g1,g4,p,q,x]};{rcases w4 with w4|w4;{linarith only[B,L,Q,b0,b1,c0,c3,c4,g1,g4,h9,j5,n0,w4,x]};{rcases g9 with g9|g9;{rcases P with P|P;{linarith only[B,L,P,Q,c0,c3,c4,g1,g4,g9,h9,j5,m8,n0]};{rcases d7 with d7|d7;{linarith only[Q,S,W,b1,b2,b5,c4,d2,d7,f6,n0,p,x,y]};{rcases f with f|f|f;{linarith only[P,f,x]};{linarith only[c3,f,n,t]};{rcases j1 with j1|j1;{linarith only[B,L,Q,b1,c0,c3,c4,g1,g4,g9,j1,j5,m8,n0,x]};{rcases p0 with p0|p0;{linarith only[B,L,Q,b1,c0,c3,c4,g1,g4,g9,h9,j5,m8,p0,x]};{rcases c7 with c7|c7;{linarith only[F,a5,c3,c7,d7,f,g1,g4,g9,p0,t]};{rcases d4 with d4|d4;{linarith only[F,J,M,N,P,S,a3,a5,c5,c7,d4,d7,f,g1,g9,h,hgoal,j1,n,p0,r,t,w4]};{linarith only[F,J,M,N,P,S,a5,b9,c5,c7,d4,d7,f,g1,g9,h,hgoal,j1,n,p0,t,w4]}}}}}}}};{rcases p0 with p0|p0;{rcases m1 with m1|m1;{linarith only[I,Q,S,W,a1,b1,b2,c2,c4,d2,g9,m1,p,p0,x,y]};{rcases d4 with d4|d4;{linarith only[B,b0,b1,b9,c0,c2,c3,d2,d4,g0,g1,g4,g5,hgoal,j,m1,n,q,t,x]};{linarith only[B,C,J,L,Q,a1,b0,b1,b9,c0,c3,c5,d4,g1,g4,h,h9,hgoal,j5,m1,m8,t,x]}}};{rcases k7 with k7|k7;{linarith only[B,C,I,Q,a1,b1,b2,c0,c2,c3,c4,d2,g9,h9,k7,m8,n0,p,x,y]};{rcases d4 with d4|d4;{linarith only[B,F,L,b0,b1,c0,c3,d2,d4,g1,g4,g5,k7,n,p0,t,x]};{linarith only[B,F,G,I,J,L,Q,b0,b9,c0,c3,c5,d4,g5,h,h9,hgoal,j,k7,m8,n,p0,t]}}}}}}};{rcases j1 with j1|j1;{rcases f with f|f|f;{rcases d4 with d4|d4;{linarith only[B,G,I,J,L,Q,c0,c3,c6,d0,d4,f,h,hgoal,j,j1,m8,n,p,q,t,x,y]};{rcases u0 with u0|u0;{linarith only[B,C,G,Q,a1,a6,b2,c2,c3,c4,c6,d2,f,g1,g4,hgoal,j,j1,n,n0,q,u0,x,y]};{rcases p0 with p0|p0;{rcases m1 with m1|m1;{linarith only[Q,S,W,a1,b2,c2,c4,d2,f,g4,j5,m1,p0,x,y]};{linarith only[B,J,W,a1,a6,b5,c3,c6,d0,d4,f,g5,h,hgoal,j,j1,m1,n,q,t,x]}};{linarith only[B,F,G,L,S,W,a1,c6,d0,d4,f,g1,h,hgoal,j,j1,j5,p,p0,q,t,u0,x]}}}};{linarith only[c3,f,n,t]};{rcases d4 with d4|d4;{linarith only[B,C,I,J,a1,a6,b1,c0,c3,c6,d0,d4,e2,h,hgoal,j,j1,m8,n,p,t,x,y]};{rcases u0 with u0|u0;{rcases P with P|P;{linarith only[B,I,J,P,Q,a6,c2,c3,c4,c6,d2,f,g4,hgoal,j,j1,n,n0,q,t,u0,y]};{linarith only[I,J,M,N,P,Q,S,W,a1,a6,b2,c4,c6,d2,f,h,hgoal,j,l9,m8,n,n0,u0,x,y]}};{rcases p0 with p0|p0;{rcases P with P|P;{linarith only[B,G,P,Q,S,W,a1,a6,b2,c2,c4,c6,d2,d8,f,g1,g4,hgoal,j,j1,j5,p0,q,y]};{linarith only[J,M,N,P,Q,S,W,a1,b0,b2,b5,c4,c6,d2,f,g0,h,hgoal,j,l9,m8,n,p0,x,y]}};{linarith only[B,F,G,I,J,L,S,W,a1,b2,c6,d0,d4,h,hgoal,j,j1,j5,p,p0,q,u0,x]}}}}};{rcases f with f|f|f;{linarith only[G,J,M,Q,S,W,a1,b2,b5,b9,c4,d2,d8,f,g1,g5,h,hgoal,j,j1,m8,n,n0,x,y]};{linarith only[c3,f,n,t]};{linarith only[G,I,J,M,N,S,W,a1,b2,b9,d0,d2,d8,f,f6,h,hgoal,j,j1,m8,n,x,y]}}}};{rcases k7 with k7|k7;{linarith only[Q,S,W,a1,b1,b2,c2,c4,d0,d2,g1,k7,n0,p,x,y]};{rcases u0 with u0|u0;{rcases f with f|f|f;{linarith only[B,J,L,Q,a6,b0,b9,c3,f,g1,g4,g5,h,hgoal,j,k7,n,t,u0,x,y]};{linarith only[c3,f,n,t]};{rcases p0 with p0|p0;{linarith only[B,C,J,Q,a1,a6,b0,b1,b9,c2,c3,c4,d2,g1,hgoal,j,n,p,p0,t,u0,x,y]};{rcases f0 with f0|f0;{linarith only[B,J,L,Q,a3,b0,b1,c3,c4,f0,g0,g1,h,hgoal,j,n,n0,p,r,t,u0,x,y]};{linarith only[B,F,J,L,W,a6,b0,b1,b9,c3,e5,f,f0,g1,h,hgoal,j,k7,n,p0,t,x]}}}};{rcases m8 with m8|m8;{rcases d4 with d4|d4;{linarith only[B,C,J,a1,a6,b1,b5,b9,c0,c3,d0,d4,g4,h,hgoal,j,n,p,t,u0,x]};{linarith only[B,J,L,Q,a6,b1,b9,c0,c3,d0,d4,g1,g4,h,h9,hgoal,j,j5,m8,p,t,u0,x]}};{rcases d4 with d4|d4;{linarith only[B,C,J,S,W,a1,a6,b9,c0,d0,d4,d8,g4,h,hgoal,j,j5,t,u0,x]};{rcases p0 with p0|p0;{linarith only[C,J,M,Q,S,W,a1,a6,b1,b2,c4,c6,d0,d4,g1,g5,h,hgoal,j,m8,n,p0,x,y]};{linarith only[B,F,J,L,M,S,W,a1,a5,a6,c6,d0,d4,d8,g4,g5,h,hgoal,j,j5,k7,m8,p0,t,u0]}}}}}}}}};{rcases c7 with c7|c7;{linarith only[B,C,F,J,a1,a2,a5,a6,b0,b1,b9,c3,c7,g4,h,hgoal,j,n,n0,p,t,x,y]};{rcases a8 with a8|a8;{rcases c5 with c5|c5;{linarith only[C,E,J,M,a2,a7,b0,c2,c5,d2,d3,e4,g4,hgoal,p,q,r,t]};{rcases d4 with d4|d4;{linarith only[B,J,L,Q,a2,b0,b1,b5,b9,c0,c3,c5,d4,g4,h,hgoal,n,p,t,x,y]};{rcases b6 with b6|b6;{linarith only[L,Q,a2,a8,b1,b6,c3,d2,g4,n,p,t,x,y]};{linarith only[B,F,J,L,a2,a5,b0,b5,b6,b9,c3,c5,c7,d4,h,hgoal,n,n0,t]}}}};{rcases d4 with d4|d4;{linarith only[B,J,L,Q,a2,b0,b1,b9,c0,c3,d2,d4,g4,g7,h,hgoal,j,n,p,t,x,y]};{linarith only[B,F,I,J,S,a2,a5,a8,b0,b9,c7,d4,g4,g7,h,hgoal,j,j5,n0,p,t]}}}}}}
private theorem tree_i61_sub2 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rB rE : ℤ}
  (B : 0≤ H) (C : 0≤ k+2*i-m) (C8 : 0≤ 28-k-2*z∨0≤ -32+k+2*z)
  (D5 : 0≤ -12-R+T+xr-rE∨0≤ 8+R-T-xr+rE) (E : 0≤ g) (F : 0≤ a-o-yy+R-g+zz)
  (G : 0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (I : 0≤ a-z) (J : 0≤ 2+yy+v-g)
  (L : 0≤ k+3*i+T) (M : 0≤ k-2*a-4*R+4*H-2*xr) (N : 0≤ 1-i-H)
  (P : 0≤ -i∨0≤ -1+i) (Q : 0≤ a-o+2*R-T-2*g+uu) (S : 0≤ 2-rA)
  (V : 0≤ yy+v-g+rA) (W : 0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (a1 : 0≤ -l-o+2*i-2*g+2*m)
  (a2 : 0≤ -a-2*d+3*o+i) (a3 : 0≤ 2-rE) (a5 : 0≤ -a+o-2*R+T+2*g-uu)
  (a6 : 0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (a7 : 0≤ xr-rE) (b0 : 0≤ 1-z)
  (b1 : 0≤ 1-e) (b2 : 0≤ -g∨0≤ -yy) (b5 : 0≤ a)
  (b6 : 0≤ -1-d∨0≤ d) (b9 : 0≤ 2+2*w) (c0 : 0≤ -k+2*a+4*R-4*H+2*xr)
  (c2 : 0≤ l+2*a-o+4*R-2*g+2*yr) (c3 : 0≤ -rA∨0≤ -2+rA) (c4 : 0≤ -a+o+yy-R+g-zz)
  (c5 : 0≤ -s∨0≤ l-2*s+o) (c6 : 0≤ 2*w+rB) (c7 : 0≤ uu-zz∨0≤ -yr+uu)
  (d0 : 0≤ z) (d2 : 0≤ -yr) (d3 : 0≤ i)
  (d4 : 0≤ -xr+yr∨0≤ yr) (d5 : 0≤ 2*o+4*g-m) (d7 : 0≤ -d∨0≤ -1+d)
  (d8 : 0≤ -H+e) (e2 : 0≤ s) (e4 : 0≤ m)
  (e5 : 0≤ -2*l+4*i+3*m) (f : 0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (f0 : 0≤ -2-yr∨0≤ yr)
  (f6 : 0≤ 2*a+2*i+4*R+m) (g0 : 0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (g1 : 0≤ -a+z∨0≤ -2+a-z)
  (g4 : 0≤ -4-4*R) (g5 : 0≤ -2*d+o) (g7 : 0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
  (g9 : 0≤ -z∨0≤ -1+z) (h : 0≤ -l-2*a+o-4*R+2*g-2*yr) (h1 : 0≤ -d+o-z+i)
  (h9 : 0≤ 2-rB) (hgoal : 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w ≤ -1) (j : 0≤ b)
  (j1 : 0≤ -rB∨0≤ -2+rB) (j2 : 0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v) (j5 : 0≤ -4-yy+g-rA)
  (j7 : 0≤ -g∨0≤ a+2*d-i+4*g+e-m) (k7 : 0≤ 1-d∨0≤ -2+d) (l9 : 0≤ rB)
  (m1 : 0≤ 3-d∨0≤ -4+d) (m8 : 0≤ 4-4*yy+4*g-xr-uu-4*rA+rB∨0≤ -8+4*yy-4*g+xr+uu+4*rA-rB) (n0 : 0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA)
  (n6 : 0≤ -4-R+T+xr+uu-rB) (n9 : 0≤ 4+yy-g+rA∨0≤ -8-yy+g-rA) (p : 0≤ 1+2*d-o)
  (p0 : 0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA) (q : 0≤ -l+2*s-o) (r : 0≤ 2*w+yr+rE)
  (s2 : 0≤ rA) (s9 : 0≤ -12+yy-R+T-g+2*zz+rA∨0≤ 8-yy+R-T+g-2*zz-rA) (t : 0≤ yy)
  (w4 : 0≤ -4*yy+4*g-xr-uu-4*rA+rB∨0≤ -4+4*yy-4*g+xr+uu+4*rA-rB) (x : 0≤ -i+e) (x1 : 0≤ yy-R+T-g+2*zz+rA∨0≤ -4-yy+R-T+g-2*zz-rA)
  (y : 0≤ yr-uu)
  (z1 : 0≤ -4-4*yy+4*g-xr-uu-4*rA+rB∨0≤ 4*yy-4*g+xr+uu+4*rA-rB) : False := by
  rcases j7 with j7|j7;{linarith only[j5,j7,s2,t]};{rcases W with W|W;{rcases b6 with b6|b6;{rcases x1 with x1|x1;{rcases b2 with b2|b2;{linarith only[b2,b6,d5,e4,p]};{rcases c3 with c3|c3;{linarith only[I,Q,b1,b2,b6,c3,c4,d0,d2,d5,f6,p,x,x1,y]};{rcases n0 with n0|n0;{linarith only[Q,S,b1,b2,b5,b6,c4,d2,d5,f6,n0,p,x,y]};{rcases c7 with c7|c7;{linarith only[B,F,N,a2,a5,b6,c3,c7,g4,n0,p,t]};{rcases f0 with f0|f0;{linarith only[B,N,Q,S,b2,b5,b6,c2,c4,d5,e5,f0,p,x1,y]};{rcases w4 with w4|w4;{linarith only[B,L,Q,b1,b2,b5,b6,c0,c3,c4,d2,h9,p,w4,x,x1,y]};{linarith only[F,I,J,M,N,S,a2,a5,b5,b6,c6,c7,f0,g4,h,hgoal,j,j2,l9,n0,p,t,w4]}}}}}}};{rcases d4 with d4|d4;{linarith only[B,C,F,L,V,a2,b0,b1,b6,b9,c0,d4,d5,e5,g4,g7,h,hgoal,j,p,t,x,x1]};{linarith only[B,F,I,J,L,V,a2,b1,b9,d0,d4,d5,f6,g4,g7,h,hgoal,j,p,t,x,x1]}}};{rcases b2 with b2|b2;{linarith only[b2,j5,s2,t]};{rcases n0 with n0|n0;{rcases f with f|f|f;{rcases D5 with D5|D5;{rcases g9 with g9|g9;{rcases n9 with n9|n9;{linarith only[D5,J,M,Q,S,W,a2,c4,d2,f,g5,g9,h,hgoal,j,j2,n0,n9,q,r,t,x,y]};{linarith only[B,J,L,Q,S,W,a6,b2,b9,c4,d2,f,g5,h,hgoal,j,n0,n9,q,x,y]}};{linarith only[B,G,J,L,Q,V,a3,a6,b9,f,g9,h,hgoal,j,j5,p,q,r,t,x,y]}};{rcases g9 with g9|g9;{rcases C8 with C8|C8;{linarith only[B,C8,J,L,Q,S,W,a6,b2,b9,c4,d2,f,g5,g9,h,hgoal,j,j5,n0,x,y]};{rcases n9 with n9|n9;{linarith only[B,C,C8,D5,J,Q,S,W,a1,a3,b2,b9,c0,c4,d3,g0,g5,g9,h,hgoal,j,n0,n9,y]};{linarith only[B,J,L,Q,S,W,b2,b9,c4,d2,d3,g0,g5,g9,h,hgoal,j,n0,n9,y]}}};{linarith only[B,G,J,L,Q,V,a3,a6,b9,f,g9,h,hgoal,j,j5,p,q,r,t,x,y]}}};{linarith only[f,j5,s2,t]};{linarith only[B,J,L,Q,S,W,b0,b2,b9,c4,d2,d3,f,g0,h,hgoal,j,n0,y]}};{rcases n9 with n9|n9;{rcases d4 with d4|d4;{linarith only[B,F,I,L,M,Q,V,b0,b6,c6,d3,d4,d5,e5,g7,h,hgoal,j,j5,l9,n0,n6,t,y]};{linarith only[F,I,J,L,M,V,a2,a5,b0,b6,c6,d4,d5,f6,g7,h,h1,hgoal,j,n0,n6,n9,t]}};{rcases z1 with z1|z1;{rcases d4 with d4|d4;{linarith only[B,C,I,Q,V,a1,a3,b1,b6,c0,d0,d4,g5,g7,h,h9,hgoal,j,n6,r,s2,t,x,y,z1]};{linarith only[B,C,I,L,Q,V,W,a1,b1,b5,b6,b9,c0,d4,g7,h,h9,hgoal,j,n6,s2,t,x,z1]}};{rcases c7 with c7|c7;{linarith only[B,C,F,J,b0,b1,b6,b9,c7,e2,e5,f6,g0,g4,h,hgoal,j,n9,s2,t,x,y]};{rcases d4 with d4|d4;{linarith only[B,E,F,L,Q,V,b0,b1,b6,c0,c6,d4,d5,e5,g4,g7,h,hgoal,j,n0,n9,t,x,y,z1]};{linarith only[B,F,I,L,M,V,a2,a5,b0,b6,b9,c6,c7,d3,d4,g7,h,hgoal,j,n0,n9,t,z1]}}}}}}}};{rcases c5 with c5|c5;{linarith only[C,E,J,M,a2,a7,b0,c2,c5,d2,d3,e4,g4,hgoal,p,q,r,t]};{rcases b6 with b6|b6;{rcases b2 with b2|b2;{linarith only[b2,b6,d5,e4,p]};{rcases x1 with x1|x1;{rcases c3 with c3|c3;{linarith only[B,N,Q,a1,b2,b5,b6,c2,c3,c4,d2,d5,p,x1,y]};{rcases n0 with n0|n0;{linarith only[B,N,Q,S,a1,b2,b5,b6,c2,c4,d2,d5,n0,p,y]};{rcases c7 with c7|c7;{linarith only[B,F,N,a2,a5,b6,c3,c7,g4,n0,p,t]};{rcases f0 with f0|f0;{linarith only[B,N,Q,S,b2,b5,b6,c2,c4,d5,e5,f0,p,x1,y]};{rcases w4 with w4|w4;{linarith only[B,L,Q,b1,b2,b5,b6,c0,c3,c4,d2,h9,p,w4,x,x1,y]};{linarith only[F,I,J,M,N,S,a2,a5,b5,b6,c5,c6,c7,f0,h,hgoal,l9,n0,n6,p,t,w4]}}}}}};{rcases d4 with d4|d4;{linarith only[B,F,L,M,N,V,a2,a5,b0,b6,b9,c5,d4,g4,h,hgoal,l9,n6,p,s2,t,x1]};{linarith only[B,F,I,L,M,V,a1,a2,a5,b1,b5,b9,c5,d4,d5,h,hgoal,l9,n6,p,s2,t,x,x1]}}}};{rcases b2 with b2|b2;{linarith only[b2,j5,s2,t]};{rcases c3 with c3|c3;{rcases z1 with z1|z1;{rcases d4 with d4|d4;{linarith only[B,Q,V,b0,b1,b6,b9,c0,d4,e2,g4,g7,h,h9,hgoal,j,n6,p,q,s2,t,x,z1]};{rcases n0 with n0|n0;{linarith only[B,I,L,Q,V,W,a1,b9,c3,c4,c5,d0,d4,h,hgoal,j5,n0,t,x,y]};{linarith only[B,F,I,L,Q,V,b1,b5,b6,b9,c0,c5,d4,h,h9,hgoal,n0,n6,s2,t,x,y,z1]}}};{rcases n0 with n0|n0;{linarith only[B,C,I,M,Q,V,W,a1,a3,b1,b5,c3,c4,c5,c6,g0,g5,h,hgoal,j,n0,n6,r,t,x,y]};{rcases d4 with d4|d4;{linarith only[B,F,I,L,M,Q,V,W,b6,c3,c5,c6,d0,d4,d5,e5,g4,h,hgoal,n0,n6,t,x,y]};{linarith only[C,F,L,M,V,W,a5,b0,b6,c3,c5,c6,d4,d5,e5,g4,h,h1,hgoal,n0,t,x,z1]}}}};{rcases n0 with n0|n0;{rcases j1 with j1|j1;{rcases d4 with d4|d4;{linarith only[Q,c3,c4,d2,d4,j5,l9,n0,n6,y]};{rcases P with P|P;{linarith only[B,G,J,M,P,Q,a6,c3,c4,c6,d0,d4,h,hgoal,j,j1,j5,n0,n6,p,q,t,y]};{rcases f with f|f|f;{linarith only[P,f,x]};{linarith only[c3,f,j5,t]};{rcases m8 with m8|m8;{rcases k7 with k7|k7;{linarith only[B,L,Q,b1,b2,b5,c0,c3,c4,d2,j1,k7,m8,n0,p,x,y]};{linarith only[B,C,I,J,L,Q,a1,b1,c0,c3,c5,c6,d0,d4,h,hgoal,j1,k7,m8,n6,p,t,x]}};{linarith only[I,J,M,N,P,Q,S,W,a1,b2,b5,c4,c5,c6,d2,f,h,hgoal,l9,m8,n0,n6,x,y]}}}}};{rcases m8 with m8|m8;{rcases d4 with d4|d4;{linarith only[Q,c3,c4,d2,d4,j1,m8,n0,n6,y]};{rcases d7 with d7|d7;{linarith only[Q,S,b1,b2,b5,c4,d2,d7,f6,j7,n0,p,x,y]};{rcases g1 with g1|g1;{rcases c7 with c7|c7;{linarith only[E,F,b0,c7,d2,d7,g1,g4,g5,t,y]};{rcases k7 with k7|k7;{rcases f with f|f|f;{linarith only[B,I,L,Q,b2,c0,c3,c4,d0,d2,f,h9,k7,m8,n0,p,x,y]};{linarith only[c3,f,j5,t]};{rcases P with P|P;{linarith only[B,I,L,P,Q,b2,c0,c3,c4,d0,d2,h9,k7,m8,n0,p,y]};{rcases g9 with g9|g9;{rcases p0 with p0|p0;{linarith only[Q,S,W,a1,b1,b2,b5,c2,c4,d2,k7,p,p0,x,y]};{rcases w4 with w4|w4;{linarith only[B,I,L,Q,b1,b2,c0,c3,c4,d0,d2,h9,k7,n0,p,w4,x,y]};{linarith only[F,J,M,N,P,S,a5,b9,c5,c7,d4,d7,f,g1,g9,h,hgoal,j1,n6,p0,t,w4]}}};{linarith only[B,C,I,Q,a1,b1,b2,c0,c2,c3,c4,d2,g9,h9,k7,m8,n0,p,x,y]}}}};{rcases p0 with p0|p0;{rcases m1 with m1|m1;{linarith only[B,I,Q,b1,b2,b9,c0,c2,c3,c4,d0,d2,g0,h9,hgoal,j,m1,m8,n6,p,p0,q,x,y]};{rcases s9 with s9|s9;{linarith only[B,I,J,L,Q,b1,b9,c0,c3,c4,c5,d0,d4,h,h9,hgoal,m8,n6,p,s9,t,x,y]};{linarith only[B,C,F,J,M,a1,a5,b0,b9,c3,c5,c7,d3,d4,g1,g5,h,hgoal,j1,m1,n6,s9,t]}}};{linarith only[B,F,J,L,M,a5,b0,b9,c3,c5,c7,d3,d4,g1,g5,h,hgoal,j1,k7,n6,p0,t]}}}};{rcases k7 with k7|k7;{linarith only[Q,S,W,a1,b1,b2,c2,c4,d0,d2,g1,k7,n0,p,x,y]};{linarith only[B,C,J,L,Q,a1,b1,b9,c0,c3,c5,d0,d4,g1,h,h9,hgoal,k7,m8,n6,p,t,x]}}}}};{rcases P with P|P;{linarith only[G,J,M,P,Q,S,W,a1,a6,b2,b9,d0,d2,d8,g4,g5,h,hgoal,j,j1,m8,n6,q,y]};{linarith only[I,J,M,N,P,Q,S,W,a1,b2,b5,b9,c5,d2,e5,g5,h,hgoal,j1,m8,n6,x,y]}}}};{rcases d4 with d4|d4;{linarith only[B,C,E,F,J,M,a2,a5,b0,b1,c3,c5,c6,d4,e5,g4,h,hgoal,l9,n0,n6,p,t,x]};{linarith only[B,F,I,J,L,b0,b6,b9,c3,c5,d3,d4,d5,f6,g5,h,hgoal,j5,n0,t]}}}}}}}}
private theorem tree_i61_sub3 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rB rE : ℤ}
  (B : 0≤ H) (C : 0≤ k+2*i-m) (E : 0≤ g)
  (F : 0≤ a-o-yy+R-g+zz) (G : 0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (I : 0≤ a-z)
  (J : 0≤ 2+yy+v-g) (L : 0≤ k+3*i+T) (M : 0≤ k-2*a-4*R+4*H-2*xr)
  (N : 0≤ 1-i-H) (P : 0≤ -i∨0≤ -1+i) (Q : 0≤ a-o+2*R-T-2*g+uu)
  (S : 0≤ 2-rA) (V : 0≤ yy+v-g+rA) (W : 0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (a1 : 0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (a2 : 0≤ -a-2*d+3*o+i) (a5 : 0≤ -a+o-2*R+T+2*g-uu)
  (a6 : 0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (a7 : 0≤ xr-rE) (a9 : 0≤ -k∨0≤ -2+k)
  (b0 : 0≤ 1-z) (b1 : 0≤ 1-e) (b2 : 0≤ -g∨0≤ -yy)
  (b5 : 0≤ a) (b6 : 0≤ -1-d∨0≤ d) (b9 : 0≤ 2+2*w)
  (c0 : 0≤ -k+2*a+4*R-4*H+2*xr) (c2 : 0≤ l+2*a-o+4*R-2*g+2*yr) (c3 : 0≤ -rA∨0≤ -2+rA)
  (c4 : 0≤ -a+o+yy-R+g-zz) (c5 : 0≤ -s∨0≤ l-2*s+o) (c6 : 0≤ 2*w+rB)
  (d0 : 0≤ z) (d2 : 0≤ -yr) (d3 : 0≤ i)
  (d4 : 0≤ -xr+yr∨0≤ yr) (d5 : 0≤ 2*o+4*g-m) (d8 : 0≤ -H+e)
  (e2 : 0≤ s) (e4 : 0≤ m) (e5 : 0≤ -2*l+4*i+3*m)
  (e6 : 0≤ -g∨0≤ -1+g) (e8 : 0≤ -H∨0≤ -1+H) (f : 0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
  (f9 : 0≤ 1+2*d+i) (g0 : 0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (g4 : 0≤ 4*R)
  (g5 : 0≤ -2*d+o) (g7 : 0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (h : 0≤ -l-2*a+o-4*R+2*g-2*yr)
  (h9 : 0≤ 2-rB) (hgoal : 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w ≤ -1) (j : 0≤ b)
  (j2 : 0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v) (j3 : 0≤ rE) (j9 : 0≤ -1-w∨0≤ w)
  (m1 : 0≤ 3-d∨0≤ -4+d) (n : 0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (p : 0≤ 1+2*d-o)
  (p6 : 0≤ 4-xr-uu+rB∨0≤ -8+xr+uu-rB) (q : 0≤ -l+2*s-o) (r : 0≤ 2*w+yr+rE)
  (t : 0≤ yy) (u : 0≤ -R+T∨0≤ -4+R-T) (u8 : 0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz)
  (v0 : 0≤ -12-R+T+2*zz∨0≤ 8+R-T-2*zz) (w4 : 0≤ -4*yy+4*g-xr-uu-4*rA+rB∨0≤ -4+4*yy-4*g+xr+uu+4*rA-rB) (w8 : 0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g)
  (x : 0≤ -i+e)
  (y : 0≤ yr-uu∨0≤ yr-zz) : False := by
  rcases a1 with a1|a1;{rcases a9 with a9|a9;{rcases n with n|n;{rcases f with f|f|f;{linarith only[G,M,a6,a7,a9,d0,d2,e2,f,g4,hgoal,j,j2,q,r,x]};{rcases e8 with e8|e8;{linarith only[E,I,J,M,S,a1,a7,b5,d2,e8,f,g4,g7,h,hgoal,j,j3,n,q,r]};{linarith only[M,N,a6,a7,a9,b9,d0,d2,e2,e8,f,g4,g5,h,hgoal,j,q,r]}};{linarith only[C,I,J,M,N,S,a7,a9,b1,b5,c2,d2,e5,f,g7,hgoal,j,j3,n,p,r,x]}};{rcases f with f|f|f;{linarith only[G,M,a6,a7,a9,d0,d2,e2,f,g4,hgoal,j,j2,q,r,x]};{rcases e8 with e8|e8;{linarith only[I,M,V,a1,a7,b5,d2,e8,f,g4,g7,h,hgoal,j,j3,n,q,r,t]};{linarith only[M,N,a6,a7,a9,b9,d0,d2,e2,e8,f,g4,g5,h,hgoal,j,q,r]}};{rcases e8 with e8|e8;{linarith only[I,M,V,a1,a6,a7,c2,d0,d2,e8,f,f9,g4,hgoal,j,j3,n,p,r,t]};{linarith only[J,M,N,a6,a7,a9,b9,d0,d2,e2,e8,f,g4,h,hgoal,j,q,r,t]}}}};{rcases n with n|n;{linarith only[E,J,M,S,a1,a7,a9,b0,b5,c2,d2,d3,g7,hgoal,j,n,p,q,r]};{linarith only[B,E,M,V,a1,a6,a7,a9,b5,b9,c2,d0,d2,hgoal,j,j3,n,p,q,t]}}};{rcases d4 with d4|d4;{rcases y with y|y;{rcases u with u|u;{rcases n with n|n;{rcases f with f|f|f;{linarith only[B,E,G,J,S,a6,a7,b5,c0,d0,d2,d4,e2,f,h,hgoal,j,n,q,r,x]};{linarith only[B,E,I,J,M,S,a7,b1,b5,d4,f,g0,g4,h,hgoal,j,j3,n,q,r,x]};{linarith only[B,C,J,Q,a2,b0,b5,b9,d2,d3,e4,f,g7,h,hgoal,j,p,t,u,y]}};{rcases f with f|f|f;{linarith only[B,C,Q,V,a1,a6,a7,b5,c0,d0,d2,d4,e2,f,h,hgoal,j,n,q,r,t,u,x,y]};{linarith only[B,I,M,V,a7,b1,b5,d4,f,g0,g4,h,hgoal,j,j3,n,q,r,t,x]};{linarith only[B,C,J,Q,a2,b0,b5,b9,d2,d3,e4,f,g7,h,hgoal,j,p,t,u,y]}}};{rcases w8 with w8|w8;{linarith only[B,I,L,a7,b1,c0,d0,d4,h,j3,u,w8,x]};{rcases n with n|n;{linarith only[B,E,J,M,S,a7,b0,b1,d2,d4,g0,g4,h,hgoal,j,n,p,q,r,w8,x]};{linarith only[B,C,M,V,a1,a7,b0,d2,d3,d4,g0,g4,h,hgoal,j,n,p,q,r,t,w8]}}}};{rcases w8 with w8|w8;{rcases P with P|P;{linarith only[B,G,P,a2,a6,a7,b5,c0,d0,d2,d4,e2,h,hgoal,j,q,r,w8]};{linarith only[F,I,J,M,N,P,a2,a6,a7,b5,b9,d5,e4,g4,h,hgoal,j,j3,p,t,y]}};{rcases P with P|P;{linarith only[C,F,G,M,P,a1,a6,a7,d0,d2,g4,h,hgoal,j,p,q,r,t,w8,y]};{linarith only[F,I,J,M,N,P,a2,a6,a7,b5,b9,d5,e4,g4,h,hgoal,j,j3,p,t,y]}}}};{rcases y with y|y;{rcases e6 with e6|e6;{rcases b6 with b6|b6;{linarith only[b6,d5,e4,e6,p]};{rcases n with n|n;{rcases e8 with e8|e8;{rcases f with f|f|f;{rcases j9 with j9|j9;{rcases W with W|W;{linarith only[G,I,J,M,S,W,a7,d0,d2,d3,e6,e8,g4,g5,h,hgoal,j,j9,n,r]};{linarith only[I,J,M,S,W,a1,a6,a7,b5,d2,d3,e6,e8,g4,g5,h,hgoal,j,j9,n,r,x]}};{linarith only[B,E,G,J,M,S,a6,a7,b5,b6,d0,d4,f,h,hgoal,j,j3,j9,n,q,x]}};{rcases W with W|W;{linarith only[C,I,J,M,S,W,a7,b5,d3,d4,e4,e6,e8,g0,g4,g5,h,hgoal,j,n,r]};{rcases j9 with j9|j9;{linarith only[I,J,M,S,W,a1,a7,b5,d2,d3,e6,e8,g4,g5,h,hgoal,j,j2,j9,n,r,x]};{linarith only[B,E,I,J,M,S,a7,b1,b5,d4,f,g0,g4,h,hgoal,j,j3,j9,n,q,x]}}};{linarith only[e6,f]}};{linarith only[E,G,J,M,N,S,a6,a7,b5,b6,b9,d0,d4,e8,h,hgoal,j,n,q,r]}};{rcases e8 with e8|e8;{rcases P with P|P;{rcases j9 with j9|j9;{rcases W with W|W;{linarith only[G,I,M,V,W,a7,d0,d2,d3,e6,e8,g4,g5,h,hgoal,j,j9,n,r,t]};{linarith only[I,M,V,W,a1,a6,a7,b5,d2,d3,e6,e8,g4,g5,h,hgoal,j,j9,n,r,t,x]}};{linarith only[B,G,M,P,V,a6,a7,b5,b6,d0,d4,e6,h,hgoal,j,j3,j9,n,q,t]}};{rcases W with W|W;{linarith only[I,M,P,V,W,a7,b5,d4,e6,e8,g0,g4,h,hgoal,j,j3,n,q,r,t]};{linarith only[C,I,M,P,V,W,a1,a7,b5,d4,e6,e8,g0,g4,h,hgoal,j,j3,n,r,t,x]}}};{linarith only[G,M,N,V,a6,a7,b5,b6,b9,d0,d4,e6,e8,h,hgoal,j,n,q,r,t]}}}};{rcases b6 with b6|b6;{linarith only[C,I,J,M,N,a1,a2,a6,a7,b5,b6,d4,g4,h,hgoal,j,j3,p,r,t]};{rcases b2 with b2|b2;{linarith only[b2,e6]};{rcases n with n|n;{linarith only[S,b2,e6,n]};{rcases c5 with c5|c5;{linarith only[C,I,J,M,a1,a7,b5,b6,c2,c5,d2,d3,e6,g5,hgoal,q,r,t]};{rcases c3 with c3|c3;{linarith only[B,I,M,V,a7,b1,b5,b9,c3,d4,e6,g0,g4,h,hgoal,j,p,q,r,t,x]};{rcases w8 with w8|w8;{rcases w4 with w4|w4;{rcases P with P|P;{linarith only[B,C,I,J,L,P,Q,a1,b5,b6,b9,c0,c3,c5,d4,h,h9,hgoal,n,p,t,w4]};{linarith only[B,C,I,J,L,P,Q,a1,b5,b9,c0,c3,c5,d4,g4,h,h9,hgoal,n,p,t,w4]}};{rcases u8 with u8|u8;{rcases m1 with m1|m1;{linarith only[Q,b2,b5,c4,d2,g4,m1,p,u8,y]};{rcases v0 with v0|v0;{rcases p6 with p6|p6;{linarith only[B,I,L,Q,b1,c0,c3,c4,d0,d4,h,h9,n,p6,v0,w8,x]};{rcases W with W|W;{linarith only[C,J,M,W,a1,a6,b0,b5,c6,d4,e2,g4,h,hgoal,j,m1,p6,q,t,y]};{linarith only[I,J,M,W,a1,b1,b5,c6,d4,d8,g0,g4,h,hgoal,j,m1,p,p6,q,t,x,y]}}};{linarith only[F,I,J,L,M,Q,b5,c3,c5,c6,d3,d4,g4,h,hgoal,m1,n,t,v0,w4,y]}}};{linarith only[C,F,I,J,M,a1,a5,b5,c3,c5,c6,d3,d4,g4,h,hgoal,n,p,t,u8,w4,y]}}};{linarith only[B,C,J,a1,a6,b0,b9,c3,d4,g0,h,hgoal,j,n,p,q,t,w8]}}}}}}}};{rcases b6 with b6|b6;{linarith only[C,I,J,M,N,a1,a2,a6,a7,b5,b6,d4,g4,h,hgoal,j,j3,p,r,t]};{rcases P with P|P;{linarith only[E,F,G,M,P,a6,a7,b5,b6,d0,d2,g4,h,hgoal,j,q,r,t,y]};{linarith only[E,F,I,J,M,N,P,a7,b5,b6,g4,h,hgoal,j,j2,j3,r,t,y]}}}}}
private theorem tree_i61_sub4 {k l s a d o z i b yy R H T v w g e m xr yr uu rA rB rE : ℤ}
  (B : 0≤ H) (C : 0≤ k+2*i-m) (C3 : 0≤ -4*yy-R+T+4*g-uu-4*rA+rB-rE∨0≤ -4+4*yy+R-T-4*g+uu+4*rA-rB+rE)
  (E : 0≤ g) (G : 0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (I : 0≤ a-z)
  (J : 0≤ 2+yy+v-g) (M : 0≤ k-2*a-4*R+4*H-2*xr) (N : 0≤ 1-i-H)
  (P : 0≤ -i∨0≤ -1+i) (Q : 0≤ a-o+2*R-T-2*g+uu) (S : 0≤ 2-rA)
  (V : 0≤ yy+v-g+rA) (a1 : 0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (a2 : 0≤ -a-2*d+3*o+i)
  (a5 : 0≤ -a+o-2*R+T+2*g-uu) (a6 : 0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (a7 : 0≤ xr-rE)
  (b0 : 0≤ 1-z) (b1 : 0≤ 1-e) (b2 : 0≤ -g∨0≤ -yy)
  (b4 : 0≤ -k-2*z∨0≤ -4+k+2*z) (b5 : 0≤ a) (b6 : 0≤ -1-d∨0≤ d)
  (b9 : 0≤ 2+2*w) (c0 : 0≤ -k+2*a+4*R-4*H+2*xr) (c1 : 0≤ -xr∨0≤ -yr)
  (c5 : 0≤ -s∨0≤ l-2*s+o) (c6 : 0≤ 2*w+rB) (d0 : 0≤ z)
  (d2 : 0≤ -2+yr) (d3 : 0≤ i) (d7 : 0≤ -d∨0≤ -1+d)
  (e2 : 0≤ s) (e3 : 0≤ -4-k-2*z∨0≤ k+2*z) (e4 : 0≤ m)
  (e5 : 0≤ -2*l+4*i+3*m) (f : 0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (f6 : 0≤ 2*a+2*i+4*R+m)
  (g0 : 0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (g7 : 0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (g9 : 0≤ -z∨0≤ -1+z)
  (h : 0≤ -l-2*a+o-4*R+2*g-2*yr) (h8 : 0≤ -2-k∨0≤ k) (h9 : 0≤ 2-rB)
  (hgoal : 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w ≤ -1) (j : 0≤ b) (j2 : 0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
  (j3 : 0≤ rE) (j5 : 0≤ yy-g+rA∨0≤ -4-yy+g-rA) (j9 : 0≤ -1-w∨0≤ w)
  (k7 : 0≤ 1-d∨0≤ -2+d) (l5 : 0≤ -4+2*a-2*o-2*R∨0≤ -2*a+2*o+2*R) (n : 0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
  (p : 0≤ 1+2*d-o) (q : 0≤ -l+2*s-o) (t : 0≤ yy)
  (x : 0≤ -i+e) : False := by
  rcases j9 with j9|j9;{rcases e3 with e3|e3;{linarith only[C,b1,d0,e3,e4,x]};{rcases g9 with g9|g9;{rcases b2 with b2|b2;{rcases c1 with c1|c1;{rcases n with n|n;{linarith only[B,E,J,S,b1,b5,b9,c0,c1,d2,e3,g0,g9,h,hgoal,j,n,p,q,x]};{linarith only[B,V,b1,b2,b5,b9,c0,c1,d2,e3,g0,g9,h,hgoal,j,n,p,q,t,x]}};{linarith only[c1,d2]}};{rcases C3 with C3|C3;{rcases c1 with c1|c1;{rcases j5 with j5|j5;{linarith only[B,C3,E,Q,V,b5,b9,c0,c1,d2,d3,e3,g7,g9,h,h9,hgoal,j,j3,j5,p,t]};{linarith only[B,C3,J,Q,V,b5,b9,c0,c1,d2,e3,g7,g9,h,h9,hgoal,j,j3,j5,p,q,t]}};{linarith only[c1,d2]}};{rcases c1 with c1|c1;{rcases c5 with c5|c5;{rcases n with n|n;{linarith only[E,S,b2,n]};{linarith only[B,C,C3,J,S,a5,a7,b5,c0,c1,c5,c6,d3,e4,g9,hgoal,j9,n,p,q,t]}};{rcases n with n|n;{linarith only[E,S,b2,n]};{rcases P with P|P;{rcases b4 with b4|b4;{linarith only[B,C3,J,P,V,a5,a7,b4,b5,c1,c6,d0,e2,g0,hgoal,j,n,q,t]};{linarith only[B,J,P,V,b4,b5,b9,c0,c1,d2,g0,g9,h,hgoal,j,n,p,q,t]}};{rcases a1 with a1|a1;{rcases k7 with k7|k7;{linarith only[B,M,P,V,a1,a7,b5,b9,c5,e3,g9,hgoal,j3,k7,n,p,t]};{rcases f with f|f|f;{linarith only[P,f,x]};{linarith only[B,V,b1,b5,b9,c0,c1,d2,e3,f,g0,g9,h,hgoal,j,n,q,t,x]};{linarith only[B,M,V,a1,a7,b1,b5,b9,f,g0,g9,hgoal,j,j3,k7,n,q,t,x]}}};{linarith only[B,C,E,V,a1,b1,b5,b9,c0,c1,c5,d2,e4,g9,h,hgoal,n,p,t,x]}}}}};{linarith only[c1,d2]}}}};{rcases b4 with b4|b4;{rcases j5 with j5|j5;{rcases C3 with C3|C3;{linarith only[B,C,C3,E,I,Q,V,b0,b4,b9,d2,e4,f6,g7,h,h9,hgoal,j,j3,j5,p,t]};{rcases b2 with b2|b2;{rcases n with n|n;{rcases f with f|f|f;{linarith only[B,G,J,a6,b2,b9,d2,e2,f,g9,h,hgoal,j,p,q,t,x]};{linarith only[B,C,E,I,J,S,b1,b4,b9,d2,f,f6,g0,g9,h,hgoal,j,n,q,x]};{linarith only[b2,f]}};{linarith only[B,C,C3,I,M,N,V,a5,a7,b2,b4,c6,e2,f6,g0,g9,hgoal,j,n,q,t]}};{rcases n with n|n;{linarith only[E,S,b2,n]};{rcases f with f|f|f;{linarith only[B,G,J,a6,b9,d2,e2,f,g9,h,hgoal,j,j2,p,q,t,x]};{linarith only[B,C,I,V,b1,b4,b9,d2,f,f6,g0,g9,h,hgoal,j,n,q,t,x]};{rcases d7 with d7|d7;{linarith only[B,C,C3,I,M,N,S,a5,a7,b2,b4,c6,d7,f6,g9,j9,n,p]};{linarith only[B,I,M,V,a7,b1,b4,b9,d7,f,g0,g9,hgoal,j,j3,n,q,t,x]}}}}}};{linarith only[B,I,M,V,a2,a7,b1,b4,b9,g7,g9,hgoal,j,j3,j5,p,q,t,x]}};{rcases c1 with c1|c1;{rcases n with n|n;{linarith only[B,E,I,J,S,b0,b1,b4,b9,c0,c1,d2,h,hgoal,j,j2,n,p,q,x]};{linarith only[B,I,J,V,b0,b1,b4,b9,c0,c1,d2,g0,h,hgoal,j,n,p,q,t,x]}};{linarith only[c1,d2]}}}}};{rcases c1 with c1|c1;{rcases e3 with e3|e3;{linarith only[C,b1,d0,e3,e4,x]};{rcases b6 with b6|b6;{linarith only[B,C,I,J,a2,b0,b6,c0,c1,d2,e3,e5,g7,h,hgoal,j,j9,p,t]};{rcases n with n|n;{linarith only[B,E,I,J,S,b1,b5,b6,c0,c1,d2,g0,h,hgoal,j,j9,n,p,q,x]};{rcases l5 with l5|l5;{rcases f with f|f|f;{linarith only[B,E,G,J,a6,b5,b6,d0,d2,e2,f,h,hgoal,j,j9,q,t,x]};{linarith only[B,V,b0,b1,b5,c0,c1,d2,e2,f,g0,h,hgoal,j,j9,n,q,t,x]};{rcases h8 with h8|h8;{linarith only[B,J,V,b0,b1,b6,d2,f,g0,h,h8,hgoal,j,j9,l5,n,q,t,x]};{linarith only[B,J,b0,c0,c1,d2,d3,f,g0,h,h8,hgoal,j,j9,l5,p,q,t]}}};{rcases h8 with h8|h8;{linarith only[B,I,M,N,V,a7,e3,g7,h8,hgoal,j,j3,j9,l5,n,p,q,t]};{rcases a1 with a1|a1;{rcases P with P|P;{linarith only[B,E,G,J,P,a6,b5,b6,d0,d2,e2,h,hgoal,j,j9,q,t]};{linarith only[B,I,J,P,V,a1,b5,d2,g0,h,h8,hgoal,j,j9,n,p,q,t]}};{linarith only[B,C,E,I,V,a1,c0,c1,d0,d2,d3,g0,h,h8,hgoal,j,j9,n,p,t]}}}}}}};{linarith only[c1,d2]}}
private theorem tree_i61_sub5 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rB rE : ℤ}
  (B : 0≤ H) (C : 0≤ k+2*i-m) (C3 : 0≤ -4*yy-R+T+4*g-uu-4*rA+rB-rE∨0≤ -4+4*yy+R-T-4*g+uu+4*rA-rB+rE)
  (E : 0≤ g) (F : 0≤ a-o-yy+R-g+zz) (G : 0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
  (I : 0≤ a-z) (J : 0≤ 2+yy+v-g) (L : 0≤ k+3*i+T)
  (M : 0≤ k-2*a-4*R+4*H-2*xr) (N : 0≤ 1-i-H) (P : 0≤ -i∨0≤ -1+i)
  (Q : 0≤ a-o+2*R-T-2*g+uu) (S : 0≤ 2-rA) (V : 0≤ yy+v-g+rA)
  (W : 0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (a2 : 0≤ -a-2*d+3*o+i) (a3 : 0≤ 2-rE)
  (a5 : 0≤ -a+o-2*R+T+2*g-uu) (a6 : 0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (a7 : 0≤ -4-xr+rE∨0≤ xr-rE)
  (b0 : 0≤ 1-z) (b1 : 0≤ 1-e) (b2 : 0≤ -g∨0≤ -yy)
  (b4 : 0≤ -k-2*z∨0≤ -4+k+2*z) (b5 : 0≤ a) (b6 : 0≤ -1-d∨0≤ d)
  (c0 : 0≤ -k+2*a+4*R-4*H+2*xr) (c1 : 0≤ -xr∨0≤ -yr) (c2 : 0≤ l+2*a-o+4*R-2*g+2*yr)
  (c3 : 0≤ -rA∨0≤ -2+rA) (c5 : 0≤ -s∨0≤ l-2*s+o) (c6 : 0≤ 2*w+rB)
  (c7 : 0≤ uu-zz∨0≤ -yr+uu) (d0 : 0≤ z) (d3 : 0≤ i)
  (d4 : 0≤ -xr+yr∨0≤ yr) (d5 : 0≤ 2*o+4*g-m) (d7 : 0≤ -d∨0≤ -1+d)
  (d8 : 0≤ -H+e) (e1 : 0≤ -s∨0≤ -1+s) (e2 : 0≤ s)
  (e3 : 0≤ -4-k-2*z∨0≤ k+2*z) (e4 : 0≤ m) (e5 : 0≤ -2*l+4*i+3*m)
  (f : 0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (f4 : 0≤ xr-yr∨0≤ xr) (f6 : 0≤ 2*a+2*i+4*R+m)
  (f9 : 0≤ 1+2*d+i) (g0 : 0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (g1 : 0≤ -a+z∨0≤ -2+a-z)
  (g5 : 0≤ -2*d+o) (g7 : 0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (g9 : 0≤ -z∨0≤ -1+z)
  (h : 0≤ -l-2*a+o-4*R+2*g-2*yr) (h6 : 0≤ -4-k+2*z∨0≤ k-2*z) (h9 : 0≤ 2-rB)
  (hgoal : 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w ≤ -1) (j : 0≤ b) (j2 : 0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
  (j3 : 0≤ rE) (j5 : 0≤ yy-g+rA∨0≤ -4-yy+g-rA) (j9 : 0≤ -1-w∨0≤ w)
  (k7 : 0≤ 1-d∨0≤ -2+d) (n : 0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (p : 0≤ 1+2*d-o)
  (q : 0≤ -l+2*s-o) (r : 0≤ 2*w+yr-zz+rA) (t : 0≤ yy)
  (v1 : 0≤ -8-4*R∨0≤ 4+4*R) (v5 : 0≤ 4-k+2*a∨0≤ -8+k-2*a) (x : 0≤ -i+e)
  (y : 0≤ yr-uu∨0≤ yr-zz)
  (y4 : 0≤ 4-R+T∨0≤ -8+R-T) : False := by
  rcases c3 with c3|c3;{rcases b6 with b6|b6;{rcases c5 with c5|c5;{linarith only[B,C,F,I,V,a2,b5,b6,c3,c5,d5,e4,h,hgoal,p,q,r,t]};{rcases f with f|f|f;{linarith only[a2,b5,b6,f,p,x]};{linarith only[b6,d5,e4,f]};{linarith only[B,C,F,I,V,b1,b5,b6,c3,c5,d5,e5,f,h,hgoal,p,r,t,x]}}};{rcases c5 with c5|c5;{linarith only[B,C,E,F,V,a6,b5,b6,c3,c5,d0,d5,e4,h,hgoal,j,q,r,t]};{rcases h6 with h6|h6;{rcases f with f|f|f;{linarith only[B,E,F,V,a2,a6,b5,b6,c3,d0,e2,f,h,hgoal,j,q,r,t,x]};{rcases d7 with d7|d7;{linarith only[B,C,E,F,I,V,b1,c3,c5,d7,e4,e5,f,h,h6,hgoal,r,t,x]};{linarith only[B,E,F,I,V,b1,b5,c3,d5,d7,e5,g0,g5,h,hgoal,j,q,r,t,x]}};{linarith only[B,F,V,b0,b1,b5,b6,c3,d5,e5,f,g0,h,hgoal,j,q,r,t,x]}};{rcases f with f|f|f;{linarith only[B,E,F,V,a2,a6,b5,b6,c3,d0,e2,f,h,hgoal,j,q,r,t,x]};{rcases d7 with d7|d7;{linarith only[B,C,F,V,b5,c3,c5,d0,d5,d7,e5,f,h,h6,hgoal,r,t]};{linarith only[B,E,F,I,V,b1,b5,c3,d5,d7,e5,g0,g5,h,hgoal,j,q,r,t,x]}};{linarith only[B,F,V,b0,b1,b5,b6,c3,d5,e5,f,g0,h,hgoal,j,q,r,t,x]}}}}};{rcases n with n|n;{rcases e3 with e3|e3;{linarith only[C,b1,d0,e3,e4,x]};{rcases b6 with b6|b6;{linarith only[B,C,F,I,J,S,b1,b5,b6,d5,e2,e5,g7,h,hgoal,j,n,p,r,x]};{rcases P with P|P;{linarith only[B,E,F,I,J,P,S,b6,d0,d5,e5,g0,g7,h,hgoal,j,n,q,r]};{rcases c5 with c5|c5;{linarith only[B,C,E,F,I,J,P,S,b5,b6,c5,d5,e4,h,hgoal,n,q,r]};{rcases d7 with d7|d7;{rcases f with f|f|f;{linarith only[P,f,x]};{linarith only[B,C,E,F,I,J,S,c5,d5,d7,e3,e5,f,h,hgoal,n,r]};{linarith only[B,C,F,J,S,b0,b1,b5,c5,d5,d7,e5,f,h,hgoal,n,p,r,x]}};{linarith only[B,E,F,I,J,S,b1,b5,d5,d7,e5,g0,g5,h,hgoal,j,n,q,r,x]}}}}}};{rcases j9 with j9|j9;{rcases C3 with C3|C3;{rcases j5 with j5|j5;{linarith only[B,C,C3,F,J,Q,a2,b0,b5,c3,d3,e4,g7,h,h9,hgoal,j,j3,j5,j9,p,r,t]};{linarith only[B,C,F,I,J,b1,c3,d0,d5,e5,f6,g7,h,hgoal,j,j5,j9,p,r,t,x]}};{rcases a7 with a7|a7;{linarith only[B,C,F,I,J,S,a2,a3,a7,b0,c0,e2,e4,g7,h,hgoal,j,j9,n,p,r,t]};{rcases c1 with c1|c1;{linarith only[B,C,C3,F,I,J,S,a5,a7,b0,b1,c0,c1,c6,e4,g0,h,hgoal,j,j9,n,p,r,t,x]};{linarith only[B,C,F,J,S,a2,b0,b5,c1,d3,e4,g7,h,hgoal,j,j9,n,p,r,t]}}}};{rcases f4 with f4|f4;{rcases d4 with d4|d4;{rcases y with y|y;{rcases c5 with c5|c5;{linarith only[B,F,I,J,L,Q,a2,b1,b5,c0,c3,c5,d4,h,hgoal,n,p,r,t,x,y]};{linarith only[B,F,I,J,L,Q,a2,b1,c0,c3,c5,d0,d4,h,hgoal,n,p,r,t,x,y]}};{rcases P with P|P;{linarith only[B,F,J,M,P,a2,a6,b5,c3,d0,f4,h,hgoal,j,j9,n,p,q,t,y]};{linarith only[C,F,I,J,M,N,P,a2,b0,c3,f4,f6,g7,h,hgoal,j,j9,n,p,t,y]}}};{rcases y with y|y;{rcases y4 with y4|y4;{rcases c1 with c1|c1;{linarith only[B,I,J,L,Q,a2,b1,b5,c0,c1,c3,d4,g7,h,hgoal,j,j9,n,p,t,x,y]};{rcases b4 with b4|b4;{linarith only[B,J,L,Q,a2,b1,b4,b5,c3,d0,d4,g7,h,hgoal,j,j9,n,p,t,x,y]};{rcases b6 with b6|b6;{linarith only[B,F,I,J,Q,a2,a6,b0,b4,b6,c1,c3,h,hgoal,j,n,p,r,t,y,y4]};{linarith only[B,F,J,L,N,Q,a2,a6,b0,b5,b6,c1,c3,h,hgoal,j,n,r,t,y,y4]}}}};{rcases j5 with j5|j5;{rcases k7 with k7|k7;{rcases f with f|f|f;{linarith only[B,F,G,L,Q,S,a2,d0,d4,f,h,hgoal,j,k7,n,p,q,r,t,x,y,y4]};{linarith only[c3,f,n,t]};{rcases b2 with b2|b2;{linarith only[b2,f]};{rcases W with W|W;{linarith only[B,F,J,L,N,S,W,a2,a6,b0,b2,d4,f,h,hgoal,j,j5,j9,r,y4]};{rcases c7 with c7|c7;{linarith only[F,S,a5,c7,j5,y4]};{rcases v5 with v5|v5;{linarith only[B,L,N,S,W,a5,b2,c2,c7,d4,e5,j5,k7,p,v5,x,y4]};{rcases v1 with v1|v1;{rcases d7 with d7|d7;{linarith only[S,W,a5,b1,b2,b5,c2,c7,d4,d7,e5,j5,p,x,y4]};{rcases c1 with c1|c1;{linarith only[B,J,b0,b1,c0,c1,c3,d4,d7,f,g0,h,hgoal,j,j9,n,q,t,v1,x]};{rcases g1 with g1|g1;{rcases g9 with g9|g9;{linarith only[S,W,b1,b2,c1,c2,d7,e5,f,g1,g9,j5,v1,x]};{linarith only[B,F,G,S,b1,c1,d7,f,g0,g1,g9,h,hgoal,j,q,r,t,v1,x]}};{linarith only[S,W,a5,b1,b2,c2,c7,d0,d4,e5,g1,j5,k7,p,x,y4]}}}};{linarith only[B,F,J,S,a6,b5,d0,d4,h,hgoal,j,k7,n,p,q,r,t,v1,v5]}}}}}}};{linarith only[B,F,G,J,b1,b5,c3,d0,g0,g5,h,hgoal,j,k7,n,q,r,t,x]}};{linarith only[B,C,F,J,a6,b1,b5,c3,d0,e2,e5,f9,h,hgoal,j,j5,q,r,t,x]}}};{rcases b6 with b6|b6;{linarith only[C,F,I,J,M,N,a2,b5,b6,c3,f4,f6,h,hgoal,j,j2,j9,n,p,t,y]};{linarith only[C,F,J,M,a2,b0,b1,b5,b6,c3,d8,f4,f6,g7,h,hgoal,j,j9,n,q,t,y]}}}};{rcases y with y|y;{rcases c1 with c1|c1;{rcases d4 with d4|d4;{linarith only[B,I,J,L,Q,b1,b5,c0,c3,d4,f4,f9,g7,h,hgoal,j,j9,n,p,t,x,y]};{linarith only[B,I,J,L,Q,a2,b1,b5,c0,c1,c3,d4,g7,h,hgoal,j,j9,n,p,t,x,y]}};{rcases b6 with b6|b6;{rcases b4 with b4|b4;{linarith only[B,I,J,L,M,Q,a2,a6,b1,b4,c3,d0,f4,h,hgoal,j,j9,n,p,t,x,y]};{rcases d4 with d4|d4;{linarith only[B,C,F,I,J,S,a2,a6,b0,b4,b6,c0,d4,e5,h,hgoal,j,p,r,t]};{rcases y4 with y4|y4;{linarith only[B,F,I,J,Q,a2,b0,b4,b6,c1,c3,g0,h,hgoal,j,n,p,r,t,y,y4]};{rcases b2 with b2|b2;{linarith only[b2,b6,d5,e4,p]};{rcases j5 with j5|j5;{linarith only[B,I,J,L,S,a6,b1,b2,b6,d0,d4,d5,e5,h,hgoal,j,j5,j9,p,x,y4]};{linarith only[B,C,F,I,J,b1,b6,c3,d0,d5,e5,g0,h,hgoal,j,j5,p,r,t,x]}}}}}};{rcases y4 with y4|y4;{linarith only[B,F,G,J,L,Q,a2,b1,b6,c1,c3,d0,g5,h,hgoal,j,n,r,t,x,y,y4]};{rcases d4 with d4|d4;{linarith only[B,I,J,L,Q,b1,b5,b6,c0,c3,d4,f4,g0,h,hgoal,j,j9,n,p,t,x,y]};{rcases c7 with c7|c7;{linarith only[F,J,M,N,a2,a5,b0,b6,c1,c7,d3,f4,g7,h,hgoal,j,j9,p,t,y,y4]};{rcases j5 with j5|j5;{rcases b2 with b2|b2;{linarith only[b2,c3,n,t]};{rcases W with W|W;{linarith only[B,F,J,S,W,a5,b0,b1,b2,b5,c7,d4,g0,g5,h,hgoal,j,j5,q,r,x,y4]};{rcases d7 with d7|d7;{linarith only[S,W,a5,b1,b2,b5,c2,c7,d4,d7,e5,j5,p,x,y4]};{rcases k7 with k7|k7;{rcases v5 with v5|v5;{linarith only[L,S,W,a5,b1,b2,c2,c7,d4,e5,j5,k7,p,v5,x,y4]};{rcases f with f|f|f;{linarith only[B,F,G,I,J,c3,d0,d7,f,g0,g5,h,hgoal,j,n,q,r,t,x]};{linarith only[c3,f,n,t]};{rcases v1 with v1|v1;{rcases g1 with g1|g1;{rcases g9 with g9|g9;{linarith only[S,W,b1,b2,c1,c2,d7,e5,f,g1,g9,j5,v1,x]};{linarith only[B,F,G,S,b1,c1,d7,f,g0,g1,g9,h,hgoal,j,q,r,t,v1,x]}};{linarith only[S,W,a5,b1,b2,c2,c7,d0,d4,e5,g1,j5,k7,p,x,y4]}};{linarith only[B,F,G,J,S,b5,d0,d4,h,hgoal,j,j5,k7,p,q,r,t,v1,v5]}}}};{linarith only[B,F,G,I,J,b1,c3,d0,g0,g5,h,hgoal,j,k7,n,q,r,t,x]}}}}};{linarith only[B,F,J,a2,a6,b1,b5,b6,c3,d0,g7,h,hgoal,j,j5,q,r,t,x]}}}}}}};{rcases b4 with b4|b4;{rcases P with P|P;{linarith only[B,F,J,P,a2,a6,b4,c3,d0,e2,h,hgoal,j,j9,n,q,t,y]};{rcases c5 with c5|c5;{linarith only[B,C,I,J,M,P,a2,b5,c3,c5,e4,f4,hgoal,j9,n,p,q,t]};{rcases e1 with e1|e1;{linarith only[B,C,I,J,M,P,a2,b5,c3,e1,e4,f4,hgoal,j9,n,p,q,t]};{rcases b6 with b6|b6;{linarith only[B,C,F,J,a2,b0,b1,b6,c3,c5,e1,f6,h,hgoal,j9,n,p,t,x,y]};{rcases v1 with v1|v1;{linarith only[B,C,F,J,b0,b1,b6,c3,c5,e5,f6,h,hgoal,j9,n,p,t,v1,x,y]};{linarith only[B,C,F,J,P,b0,b6,c3,c5,e4,f6,g5,h,hgoal,j9,n,t,v1,y]}}}}}};{linarith only[B,C,F,I,J,a2,a6,b0,b4,c3,f6,h,hgoal,j,j9,n,p,q,t,y]}}}}}}
private theorem tree_i61 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rB rE : ℤ}
  (d3 : 0≤ i) (j : 0≤ b) (x : 0≤ -i+e)
  (b1 : 0≤ 1-e) (B : 0≤ H) (N : 0≤ 1-i-H)
  (d8 : 0≤ -H+e) (b5 : 0≤ a) (I : 0≤ a-z)
  (d0 : 0≤ z) (b0 : 0≤ 1-z) (e4 : 0≤ m)
  (d5 : 0≤ 2*o+4*g-m) (C : 0≤ k+2*i-m) (g5 : 0≤ -2*d+o)
  (p : 0≤ 1+2*d-o) (a2 : 0≤ -a-2*d+3*o+i) (E : 0≤ g)
  (e2 : 0≤ s) (t : 0≤ yy) (b2 : 0≤ -g∨0≤ -yy)
  (q : 0≤ -l+2*s-o) (c5 : 0≤ -s∨0≤ l-2*s+o) (f9 : 0≤ 1+2*d+i)
  (h1 : 0≤ -d+o-z+i) (L : 0≤ k+3*i+T) (a1 : 0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
  (e5 : 0≤ -2*l+4*i+3*m) (f6 : 0≤ 2*a+2*i+4*R+m) (f : 0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
  (W : 0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (j7 : 0≤ -g∨0≤ a+2*d-i+4*g+e-m) (c0 : 0≤ -k+2*a+4*R-4*H+2*xr)
  (M : 0≤ k-2*a-4*R+4*H-2*xr) (c2 : 0≤ l+2*a-o+4*R-2*g+2*yr) (h : 0≤ -l-2*a+o-4*R+2*g-2*yr)
  (Q : 0≤ a-o+2*R-T-2*g+uu) (a5 : 0≤ -a+o-2*R+T+2*g-uu) (F : 0≤ a-o-yy+R-g+zz)
  (c4 : 0≤ -a+o+yy-R+g-zz) (f4 : 0≤ xr-yr∨0≤ xr) (d4 : 0≤ -xr+yr∨0≤ yr)
  (c1 : 0≤ -xr∨0≤ -yr) (c7 : 0≤ uu-zz∨0≤ -yr+uu) (y : 0≤ yr-uu∨0≤ yr-zz)
  (J : 0≤ 2+yy+v-g) (b9 : 0≤ 2+2*w) (g7 : 0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
  (g0 : 0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (G : 0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (j2 : 0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
  (a6 : 0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (s2 : 0≤ rA) (S : 0≤ 2-rA)
  (V : 0≤ yy+v-g+rA) (l9 : 0≤ rB) (h9 : 0≤ 2-rB)
  (c6 : 0≤ 2*w+rB) (j3 : 0≤ rE) (a3 : 0≤ 2-rE)
  (r : 0≤ 2*w+yr+rE∨0≤ 2*w+yr-zz+rA) (d2 : 0≤ -yr∨0≤ -2+yr) (g4 : 0≤ -4-4*R∨0≤ 4*R)
  (a9 : 0≤ -k∨0≤ -2+k) (a8 : 0≤ -k+2*a∨0≤ -4+k-2*a) (b6 : 0≤ -1-d∨0≤ d)
  (e6 : 0≤ -g∨0≤ -1+g) (h6 : 0≤ -4-k+2*z∨0≤ k-2*z) (g9 : 0≤ -z∨0≤ -1+z)
  (b7 : 0≤ -k+2*z∨0≤ -4+k-2*z) (e1 : 0≤ -s∨0≤ -1+s) (u : 0≤ -R+T∨0≤ -4+R-T)
  (m1 : 0≤ 3-d∨0≤ -4+d) (g1 : 0≤ -a+z∨0≤ -2+a-z) (b4 : 0≤ -k-2*z∨0≤ -4+k+2*z)
  (a7 : 0≤ -4-xr+rE∨0≤ xr-rE) (y4 : 0≤ 4-R+T∨0≤ -8+R-T) (d7 : 0≤ -d∨0≤ -1+d)
  (c3 : 0≤ -rA∨0≤ -2+rA) (h8 : 0≤ -2-k∨0≤ k) (e3 : 0≤ -4-k-2*z∨0≤ k+2*z)
  (n : 0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (P : 0≤ -i∨0≤ -1+i) (e8 : 0≤ -H∨0≤ -1+H)
  (j1 : 0≤ -rB∨0≤ -2+rB) (j9 : 0≤ -1-w∨0≤ w) (w8 : 0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g)
  (l5 : 0≤ -4+2*a-2*o-2*R∨0≤ -2*a+2*o+2*R) (j5 : 0≤ yy-g+rA∨0≤ -4-yy+g-rA) (C8 : 0≤ 28-k-2*z∨0≤ -32+k+2*z)
  (f0 : 0≤ -2-yr∨0≤ yr) (k7 : 0≤ 1-d∨0≤ -2+d) (v1 : 0≤ -8-4*R∨0≤ 4+4*R)
  (n6 : 0≤ R-T-xr-uu+rB∨0≤ -4-R+T+xr+uu-rB) (p6 : 0≤ 4-xr-uu+rB∨0≤ -8+xr+uu-rB) (u8 : 0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz)
  (p1 : 0≤ 5-d∨0≤ -6+d) (u0 : 0≤ 8-k+2*z∨0≤ -12+k-2*z) (u9 : 0≤ 4+R-T-xr-uu+rB∨0≤ -8-R+T+xr+uu-rB)
  (v5 : 0≤ 4-k+2*a∨0≤ -8+k-2*a) (n9 : 0≤ 4+yy-g+rA∨0≤ -8-yy+g-rA) (x1 : 0≤ yy-R+T-g+2*zz+rA∨0≤ -4-yy+R-T+g-2*zz-rA)
  (z1 : 0≤ -4-4*yy+4*g-xr-uu-4*rA+rB∨0≤ 4*yy-4*g+xr+uu+4*rA-rB) (w4 : 0≤ -4*yy+4*g-xr-uu-4*rA+rB∨0≤ -4+4*yy-4*g+xr+uu+4*rA-rB) (n0 : 0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA)
  (D5 : 0≤ -12-R+T+xr-rE∨0≤ 8+R-T-xr+rE) (v0 : 0≤ -12-R+T+2*zz∨0≤ 8+R-T-2*zz) (m8 : 0≤ 4-4*yy+4*g-xr-uu-4*rA+rB∨0≤ -8+4*yy-4*g+xr+uu+4*rA-rB)
  (p0 : 0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA) (C3 : 0≤ -4*yy-R+T+4*g-uu-4*rA+rB-rE∨0≤ -4+4*yy+R-T-4*g+uu+4*rA-rB+rE) (s9 : 0≤ -12+yy-R+T-g+2*zz+rA∨0≤ 8-yy+R-T+g-2*zz-rA)
  : 0 ≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w := by
  by_contra! he
  have hgoal : 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w ≤ -1 := by clear * - he; omega
  rcases r with r|r;{rcases a7 with a7|a7;{rcases u with u|u;{rcases y with y|y;{rcases f4 with f4|f4;{rcases e8 with e8|e8;{linarith only[E,J,M,Q,a2,a3,a7,b0,b5,e8,f4,f9,g7,h,hgoal,j,p,r,t,u,y]};{linarith only[C,E,J,Q,a2,a3,a6,a7,b0,b1,b5,b9,c0,e4,e8,h,hgoal,j,p,t,u,x,y]}};{linarith only[a3,a7,f4]}};{rcases f4 with f4|f4;{rcases e8 with e8|e8;{linarith only[E,F,J,M,a2,a3,a7,b0,b5,e8,f4,f9,g7,h,hgoal,j,p,r,t,y]};{linarith only[C,E,F,J,a2,a3,a6,a7,b0,b1,b5,c0,e4,e8,h,hgoal,j,p,r,t,x,y]}};{linarith only[a3,a7,f4]}}};{rcases f4 with f4|f4;{rcases y with y|y;{rcases b7 with b7|b7;{rcases P with P|P;{linarith only[E,G,I,J,L,M,P,a3,b7,d0,f4,g7,hgoal,j,p,q,r,t,u]};{rcases c5 with c5|c5;{linarith only[I,J,L,M,N,P,a2,a3,b5,c2,c5,d5,e4,f4,hgoal,p,q,r,t,u]};{rcases d4 with d4|d4;{rcases n with n|n;{rcases k7 with k7|k7;{rcases e3 with e3|e3;{linarith only[C,b1,d0,e3,e4,x]};{rcases b2 with b2|b2;{rcases f with f|f|f;{linarith only[P,f,x]};{linarith only[B,E,I,J,L,Q,S,a3,c0,c5,d4,e3,f,h,hgoal,k7,n,r,u,y]};{linarith only[b2,f]}};{linarith only[E,S,b2,n]}}};{linarith only[B,E,I,J,L,Q,S,a3,a7,b1,b7,c0,c5,d4,h,hgoal,k7,n,p,r,x,y]}};{rcases c3 with c3|c3;{rcases f with f|f|f;{linarith only[P,f,x]};{rcases e3 with e3|e3;{linarith only[C,b1,d0,e3,e4,x]};{rcases k7 with k7|k7;{linarith only[B,E,I,L,Q,V,a3,c0,c3,c5,d4,e3,f,h,hgoal,k7,r,t,u,y]};{linarith only[B,E,I,L,Q,V,a3,a7,b1,b5,c0,c3,c5,d4,f,h,hgoal,k7,r,t,x,y]}}};{linarith only[B,I,L,Q,V,a3,a7,b1,b5,c0,c3,c5,d4,e2,f,h,hgoal,p,r,t,x,y]}};{linarith only[B,I,J,L,Q,a3,a7,b1,b5,c0,c3,c5,d4,e2,h,hgoal,n,p,r,t,x,y]}}};{linarith only[a3,a7,d4,f4]}}}};{rcases n with n|n;{rcases d4 with d4|d4;{linarith only[B,E,J,L,Q,S,a3,a6,a7,b1,b5,b7,c0,d0,d4,h,hgoal,j,n,p,r,x,y]};{linarith only[a3,a7,d4,f4]}};{rcases d4 with d4|d4;{linarith only[B,E,L,Q,V,a3,a6,a7,b1,b5,b7,c0,d0,d4,h,hgoal,j,n,p,r,t,x,y]};{linarith only[a3,a7,d4,f4]}}}};{linarith only[B,F,I,J,L,b1,b5,b9,d5,e4,e5,f6,g7,h,hgoal,j,p,t,u,x,y]}};{linarith only[a3,a7,f4]}}};{rcases d2 with d2|d2;{rcases g4 with g4|g4;{rcases a1 with a1|a1;{rcases b6 with b6|b6;{linarith only[a1,a2,b1,b6,c2,d2,d5,f6,g4,p,x]};{rcases n with n|n;{rcases c5 with c5|c5;{linarith only[C,E,J,M,a2,a7,b0,b6,c2,c5,d2,d3,e4,g4,hgoal,q,r,t]};{rcases e8 with e8|e8;{linarith only[C,E,J,M,S,a1,a7,b0,b1,b6,c2,c5,d2,e4,e8,g4,hgoal,j3,n,r,x]};{linarith only[E,J,M,N,S,a1,a6,a7,b6,c2,d0,d2,e2,e8,g4,hgoal,j,n,q,r]}}};{rcases c5 with c5|c5;{linarith only[C,E,J,M,a2,a7,b0,b6,c2,c5,d2,d3,e4,g4,hgoal,q,r,t]};{rcases e8 with e8|e8;{linarith only[C,E,M,V,a1,a7,b0,b1,b6,c2,c5,d2,e4,e8,g4,hgoal,j3,n,r,t,x]};{linarith only[E,M,N,V,a1,a6,a7,b6,c2,d0,d2,e2,e8,g4,hgoal,j,n,q,r,t]}}}}};{rcases y with y|y;{rcases j5 with j5|j5;{exact tree_i61_sub1 B C E F G I J L M N P Q S V W a1 a2 a3 a5 a6 a7 a8 b0 b1 b2 b5 b6 b9 c0 c2 c3 c4 c5 c6 c7 d0 d2 d3 d4 d5 d7 d8 e2 e4 e5 f f0 f6 g0 g1 g4 g5 g7 g9 h h1 h9 hgoal j j1 j2 j3 j5 k7 l9 m1 m8 n n0 p p0 q r t u0 u9 w4 x y};{rcases n6 with n6|n6;{rcases j7 with j7|j7;{linarith only[j5,j7,s2,t]};{rcases d4 with d4|d4;{linarith only[B,C,J,b0,b1,b9,c0,d2,d4,e5,g4,g7,h,hgoal,j,j5,p,q,s2,t,x]};{rcases c5 with c5|c5;{linarith only[C,E,J,M,a2,a7,b0,c2,c5,d2,d3,e4,g4,hgoal,p,q,r,t]};{rcases b6 with b6|b6;{rcases x1 with x1|x1;{rcases b2 with b2|b2;{linarith only[b2,b6,d5,e4,p]};{linarith only[B,I,J,L,Q,b1,b2,b5,b6,b9,c0,c4,c5,d4,h,h9,hgoal,j5,n6,p,x,x1,y]}};{linarith only[B,F,I,L,Q,V,a2,b1,b5,b9,c0,c5,d4,h,h9,hgoal,j5,n6,p,t,x,x1,y]}};{rcases n0 with n0|n0;{rcases k7 with k7|k7;{rcases b2 with b2|b2;{linarith only[B,C,I,L,Q,V,b1,b2,b9,c5,d0,d4,f6,h,hgoal,j5,k7,p,t,x,y]};{rcases P with P|P;{linarith only[B,C,P,Q,S,a1,b2,b5,c0,c2,c4,d2,h9,j5,k7,n0,n6,p]};{rcases f with f|f|f;{linarith only[P,f,x]};{linarith only[f,j5,s2,t]};{rcases d7 with d7|d7;{linarith only[B,Q,S,b1,b2,b5,c0,c2,c4,d0,d2,d7,g4,g7,h9,j,j5,n0,n6,p,q,x]};{rcases g9 with g9|g9;{rcases w4 with w4|w4;{linarith only[B,Q,b1,b2,b5,b9,c0,c2,c4,d0,d2,g0,h9,hgoal,j,j5,k7,n0,n6,p,q,w4,x,y]};{rcases j1 with j1|j1;{linarith only[B,C,J,L,Q,a1,b1,b2,b5,c0,c4,c5,c6,d4,g9,h,hgoal,j1,j5,k7,n0,n6,p,x]};{rcases g1 with g1|g1;{rcases p0 with p0|p0;{linarith only[B,N,Q,S,a1,b2,b5,c2,c4,d2,d5,k7,p,p0,y]};{rcases c7 with c7|c7;{linarith only[F,J,M,N,P,a5,b9,c5,c7,d4,d7,f,g1,g9,h,hgoal,j1,j5,p0,t,w4]};{linarith only[C,F,J,M,N,P,a1,a5,b9,c5,c7,d4,d7,f,g1,g9,h,hgoal,j1,j5,p0,t,w4]}}};{linarith only[B,C,J,L,Q,V,a1,b1,b9,c0,c5,d0,d4,g1,h,h9,hgoal,j5,k7,n6,p,t,x]}}}};{linarith only[B,C,I,Q,S,a1,b1,b2,c0,c2,c4,d2,g9,h9,j5,k7,n0,n6,p,x]}}}}}};{rcases W with W|W;{linarith only[B,C,G,J,L,Q,V,W,a1,b0,b9,c0,c5,d4,g5,h,h9,hgoal,j,j5,k7,n6,t]};{rcases p1 with p1|p1;{rcases m8 with m8|m8;{rcases p0 with p0|p0;{rcases m1 with m1|m1;{rcases b2 with b2|b2;{linarith only[b2,j5,s2,t]};{linarith only[B,Q,W,b1,b2,b5,b9,c0,c2,c4,d0,d2,e5,g0,h9,hgoal,j,j5,m1,m8,p,p0,q,x,y]}};{rcases c3 with c3|c3;{linarith only[B,C,I,V,W,a1,b9,c3,c5,d0,d3,d4,g5,h,hgoal,j5,m1,t,x]};{rcases s9 with s9|s9;{linarith only[B,J,L,Q,b0,b1,b5,b9,c0,c3,c4,c5,d2,h,h9,hgoal,j5,m8,p,p1,s9,x,y]};{linarith only[B,C,F,I,J,L,Q,a1,b0,b9,c0,c3,c5,d4,g4,g5,h,h9,hgoal,m1,m8,s9,t]}}}};{rcases c3 with c3|c3;{linarith only[B,C,I,Q,V,W,a1,b9,c3,c4,c5,d0,d4,h,hgoal,j5,n0,t,x,y]};{linarith only[B,F,G,J,L,Q,W,b0,b9,c0,c3,c5,d4,e5,g5,h,h9,hgoal,j,j5,k7,n6,p0,t,x]}}};{rcases b2 with b2|b2;{linarith only[b2,j5,s2,t]};{rcases s9 with s9|s9;{linarith only[Q,S,W,a1,b1,b2,b5,c2,c4,d2,p,p1,s9,x,y]};{rcases m1 with m1|m1;{rcases p0 with p0|p0;{linarith only[J,M,N,Q,S,W,a1,b0,b2,b5,c2,c4,c5,c6,d2,hgoal,j5,l9,m1,m8,p,p0,x,y]};{linarith only[B,F,G,L,V,W,a1,b0,b5,b9,c5,d4,g5,h,hgoal,j,j5,k7,m8,n6,p0,t,x]}};{linarith only[B,C,F,J,L,M,V,W,a1,a5,a6,b0,c5,c6,d4,d8,g5,h,hgoal,j,j5,m1,m8,s9,t]}}}}};{rcases m8 with m8|m8;{rcases c3 with c3|c3;{linarith only[B,V,a1,b0,b1,b5,b9,c3,d4,g0,g5,h,hgoal,j,j5,j7,p1,q,t,x]};{linarith only[B,C,I,J,L,Q,a1,b1,b9,c0,c3,c5,d0,d4,h,h9,hgoal,j5,m8,p,p1,t,x]}};{rcases b2 with b2|b2;{linarith only[b2,j5,s2,t]};{rcases f with f|f|f;{linarith only[J,M,S,W,a1,a6,b2,b5,c6,d0,d2,f,g5,h,hgoal,j,j5,m8,p1,q,x,y]};{linarith only[f,j5,s2,t]};{linarith only[C,I,J,M,S,W,a1,c6,d0,d4,d8,f,g0,h,hgoal,j,j5,m8,p1,q,t,x,y]}}}}}}};{linarith only[B,F,I,L,Q,V,b1,b5,b6,b9,c0,c5,d4,h,h9,hgoal,j5,n0,n6,s2,t,x]}}}}}};{exact tree_i61_sub2 B C C8 D5 E F G I J L M N P Q S V W a1 a2 a3 a5 a6 a7 b0 b1 b2 b5 b6 b9 c0 c2 c3 c4 c5 c6 c7 d0 d2 d3 d4 d5 d7 d8 e2 e4 e5 f f0 f6 g0 g1 g4 g5 g7 g9 h h1 h9 hgoal j j1 j2 j5 j7 k7 l9 m1 m8 n0 n6 n9 p p0 q r s2 s9 t w4 x x1 y z1}}};{rcases b6 with b6|b6;{linarith only[F,a2,b1,b6,d2,d5,f6,g4,p,t,x,y]};{rcases n with n|n;{linarith only[C,E,F,J,M,S,a2,a7,b0,b6,d2,e4,g4,g7,h,hgoal,j,n,p,r,y]};{rcases c5 with c5|c5;{linarith only[C,E,J,M,a2,a7,b0,b6,c2,c5,d2,d3,e4,g4,hgoal,q,r,t]};{linarith only[C,E,F,M,V,a7,b6,c5,d2,e5,h,h1,hgoal,n,r,t,y]}}}}}};{exact tree_i61_sub3 B C E F G I J L M N P Q S V W a1 a2 a5 a6 a7 a9 b0 b1 b2 b5 b6 b9 c0 c2 c3 c4 c5 c6 d0 d2 d3 d4 d5 d8 e2 e4 e5 e6 e8 f f9 g0 g4 g5 g7 h h9 hgoal j j2 j3 j9 m1 n p p6 q r t u u8 v0 w4 w8 x y}};{exact tree_i61_sub4 B C C3 E G I J M N P Q S V a1 a2 a5 a6 a7 b0 b1 b2 b4 b5 b6 b9 c0 c1 c5 c6 d0 d2 d3 d7 e2 e3 e4 e5 f f6 g0 g7 g9 h h8 h9 hgoal j j2 j3 j5 j9 k7 l5 n p q t x}}};{exact tree_i61_sub5 B C C3 E F G I J L M N P Q S V W a2 a3 a5 a6 a7 b0 b1 b2 b4 b5 b6 c0 c1 c2 c3 c5 c6 c7 d0 d3 d4 d5 d7 d8 e1 e2 e3 e4 e5 f f4 f6 f9 g0 g1 g5 g7 g9 h h6 h9 hgoal j j2 j3 j5 j9 k7 n p q r t v1 v5 x y y4}

end

section
set_option maxRecDepth 9200
set_option maxHeartbeats 1800000
open Companion32
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}

theorem row_g61 (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (pr:Prior .eb k l s a d o i b yy P R H T v):
    0 ≤ grade61 .eb k l s a d o (a%2) i b yy P R H T v w := by
  have r0:=r.data.site; have r3:=r.bs; have r5:=r.data.leading; have r6:=r.data.middle
  have r7:=r.data.factor; have r8:=r.data.wronskian; have r9:=r.data.plane; have r10:=r.data.plane_upper
  have r11:=r.data.determinant; have r12:=r.data.companion; have r13:=r.data.source; have r15:=r.data.second_source
  have r17:=r.data.denominator; have r18:=r.data.second_factor; have r19:=r.data.second_wronskian; have r20:=r.data.polar
  have r21:=r.data.polar_lower; have r23:=r.data.quartic; have r24:=r.data.fourth; have r25:=r.data.second_companion
  have r27:=r.g0; have r29:=r.node; have r31:=r.s0; have r32:=r.ke
  have r33:=r.boost; have r34:=r.h0; have r35:=r.hc; have r38:=r.tp
  have r39:=r.ro; have r40:=r.one; have r41:=r.sharp; have r42:=r.sharper
  have red:=r.red; have yr0:=r.yr; have hh:=r.hh; have la:=r.large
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
  obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he
  subst zd
  change 0 ≤ 253*k-254*s+260*a-180*d+234*o+180*(a%2)+660*i-240*b+50*yy-100*H+100*v
  refine tree_g61 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - r0;omega
  ·clear * - r0;omega
  ·clear * - r34;omega
  ·clear * - r35;omega
  ·clear * - hh;omega
  ·clear * - r5;omega
  ·clear * - r5;omega
  ·clear * - r9;omega
  ·clear * - r10 r8;omega
  ·clear * - r11;omega
  ·clear * - r15 r18;omega
  ·clear * - r15 r18;omega
  ·clear * - r18 r44 r6 r7;omega
  ·clear * - r27;omega
  ·clear * - r31;omega
  ·clear * - r17;omega
  ·clear * - red;omega
  ·clear * - r45;omega
  ·clear * - r47;omega
  ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
  ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
  ·clear * - r38;omega
  ·clear * - r24;omega
  ·clear * - r18 r23 r44 r7;omega
  ·clear * - r12 r8;omega
  ·clear * - r10 r12 r8 r9;omega
  ·clear * - r10 r21 r8 r9;omega
  ·clear * - r20 r8;omega
  ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
  ·clear * - r18 r25 r43;omega
  ·clear * - r18 r19 r41 r43 r8;omega
  ·clear * - r18 r19 r42 r43;omega
  ·clear * - ex;omega
  ·clear * - ex;omega
  ·clear * - ey;omega
  ·clear * - eu;omega
  ·clear * - ez;omega
  ·clear * - tz;omega
  ·clear * - tv;omega
  ·clear * - ex ey je op we;omega
  ·clear * - previous;omega
  ·clear * - pc;omega
  ·clear * - pd;omega
  ·clear * - pe;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ex ey je op we;omega
  ·clear * - ;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
  ·clear * - ;omega
  ·clear * - r3;omega
  ·clear * - r0;omega
  ·clear * - ;omega
  ·clear * - r0 r3 r33 r5;omega
  ·clear * - la;rcases le_total (yy+R) (g+T) with h|h;{ left;rw[min_eq_left h] at la;omega };{ right;rw[min_eq_right h] at la;omega }
  ·clear * - la;rcases le_total (yy+R) (g+T) with h|h;{ left;omega };{ rw[min_eq_right h] at la;rcases la.2 with h'|h';{ left;omega };{ right;omega } }
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - ;omega

theorem row_r61 (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (pr:Prior .nr k l s a d o i b yy P R H T v):
    0 ≤ grade61 .nr k l s a d o (a%2) i b yy P R H T v w := by
  by_cases hb0 : b = 0
  · have h := row_r r pr
    simp only [grade, grade61] at h ⊢
    omega
  have r0:=r.data.site; have r3:=r.bs; have r34:=r.h0; have r35:=r.hc
  have hb1 : b = 1 := by clear * - r0 r3 hb0; omega
  have hi1 : i = 1 := by clear * - r0 r3 hb1; omega
  have he1 : e = 1 := by clear * - r0 hi1; omega
  have hH0 : H = 0 := by clear * - r34 r35 hi1; omega
  have r5:=r.data.leading; have r6:=r.data.middle; have r7:=r.data.factor; have r8:=r.data.wronskian
  have r9:=r.data.plane; have r10:=r.data.plane_upper; have r11:=r.data.determinant; have r12:=r.data.companion
  have r13:=r.data.source; have r15:=r.data.second_source; have r17:=r.data.denominator; have r18:=r.data.second_factor
  have r19:=r.data.second_wronskian; have r20:=r.data.polar; have r21:=r.data.polar_lower; have r23:=r.data.quartic
  have r24:=r.data.fourth; have r25:=r.data.second_companion; have r26:=r.data.parity37; have r27:=r.g0
  have r28:=r.g1; have r29:=r.node; have r30:=r.par; have r31:=r.s0
  have r32:=r.ke; have r33:=r.boost; have r38:=r.tp; have r39:=r.ro
  have r40:=r.one; have r41:=r.sharp; have r42:=r.sharper; have tr:=r.tr
  have red:=r.red; have yr0:=r.yr; have hh:=r.hh
  obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
  have nonzero:=pr.1 rfl
  obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
  have ext₀:=spec.quo rfl; have he:=spec.new
  simp only[Tag.extra] at he
  obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
  change 0 ≤ 4*k-l-5*s+a+d+2*o-(a%2)+16*i-4*b+P-R+2*(v+2*yy)
  refine tree_r61_b1 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - r0;omega
  ·clear * - r34;omega
  ·clear * - r5;omega
  ·clear * - r5;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - r9;omega
  ·clear * - r10 r8;omega
  ·clear * - r11;omega
  ·clear * - r11 r9;omega
  ·clear * - r15 r18;omega
  ·clear * - r15 r18;omega
  ·clear * - r13;omega
  ·clear * - r13;omega
  ·clear * - r28;omega
  ·clear * - r6 r7;omega
  ·clear * - r27;omega
  ·clear * - r17;omega
  ·clear * - yr0;omega
  ·clear * - r43;omega
  ·clear * - r44;omega
  ·clear * - r46 r7 r8;omega
  ·clear * - r38;omega
  ·clear * - r39;omega
  ·clear * - r24;omega
  ·clear * - r23 r6 r7 r9;omega
  ·clear * - r10 r12 r8 r9;omega
  ·clear * - r10 r21 r8 r9;omega
  ·clear * - r0 r18 r27 r29;omega
  ·clear * - r0 r18 r28 r29;omega
  ·clear * - r0 r3 r33 r5;omega
  ·clear * - r0 r3 r33;omega
  ·clear * - r0 r11 r3 r40 r9;omega
  ·clear * - r18 r25;omega
  ·clear * - r18 r19 r41 r8;omega
  ·clear * - r18 r19 r42;omega
  ·clear * - ex;omega
  ·clear * - ex;omega
  ·clear * - ey;omega
  ·clear * - ey;omega
  ·clear * - ez;omega
  ·clear * - ty;omega
  ·clear * - ext₀;omega
  ·clear * - nc;omega
  ·clear * - nd;omega
  ·clear * - nonzero;omega
  ·clear * - ;omega
  ·clear * - ext₀;omega
  ·clear * - ;omega
  ·clear * - nc;omega
  ·clear * - ;omega
  ·clear * - nd;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - eu ex na nb;omega
  ·clear * - ;omega
  ·clear * - r32;omega
  ·clear * - r32;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - na;omega
  ·clear * - ;omega
  ·clear * - r32;omega
  ·exact hb1
  ·exact hi1
  ·exact he1
  ·exact hH0

theorem row_i61 (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (pr:Prior .ha k l s a d o i b yy P R H T v):
    0 ≤ grade61 .ha k l s a d o (a%2) i b yy P R H T v w := by
  have r0:=r.data.site; have r3:=r.bs; have r5:=r.data.leading; have r6:=r.data.middle
  have r7:=r.data.factor; have r8:=r.data.wronskian; have r9:=r.data.plane; have r10:=r.data.plane_upper
  have r11:=r.data.determinant; have r12:=r.data.companion; have r13:=r.data.source; have r15:=r.data.second_source
  have r17:=r.data.denominator; have r18:=r.data.second_factor; have r19:=r.data.second_wronskian; have r20:=r.data.polar
  have r21:=r.data.polar_lower; have r23:=r.data.quartic; have r24:=r.data.fourth; have r25:=r.data.second_companion
  have r26:=r.data.parity37; have r27:=r.g0; have r29:=r.node; have r30:=r.par
  have r31:=r.s0; have r32:=r.ke; have r34:=r.h0; have r35:=r.hc
  have r38:=r.tp; have r39:=r.ro; have r41:=r.sharp; have r42:=r.sharper
  have tr:=r.tr; have red:=r.red; have yr0:=r.yr; have hh:=r.hh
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
  change 0 ≤ 46*k-28*l-20*s+20*a+40*d-20*o-8*(a%2)+148*i+74*yy-8*R+16*H+37*v+16*w
  refine tree_i61 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rE:=((xr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  ·clear * - r31;omega
  ·clear * - r17;omega
  ·clear * - red;omega
  ·clear * - r45;omega
  ·clear * - r47;omega
  ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
  ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
  ·clear * - r38;omega
  ·clear * - r12 r8;omega
  ·clear * - r10 r12 r8 r9;omega
  ·clear * - r10 r21 r8 r9;omega
  ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
  ·clear * - r18 r19 r41 r43 r8;omega
  ·clear * - r18 r19 r42 r43;omega
  ·clear * - ex;omega
  ·clear * - ex;omega
  ·clear * - ey;omega
  ·clear * - ey;omega
  ·clear * - eu;omega
  ·clear * - eu;omega
  ·clear * - ez;omega
  ·clear * - ez;omega
  ·clear * - tx;omega
  ·clear * - ty;omega
  ·clear * - tz;omega
  ·clear * - tu;omega
  ·clear * - tw;omega
  ·clear * - ex ey je op we;omega
  ·clear * - na nb nc nd ne nf nl;omega
  ·clear * - previous;omega
  ·clear * - pa;omega
  ·clear * - pc;omega
  ·clear * - pd;omega
  ·clear * - pe;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ex ey je op we;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - na nb nc nd ne nf nl;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - na nb nc nd ne nf nh;omega
  ·clear * - nd;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - r32;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - ;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - ;omega
  ·clear * - ex ey je op we;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ex ey je op we;omega
  ·clear * - ;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - r32;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - nd;omega
  ·clear * - ;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
  ·clear * - na nb nc nd ne nf;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega
  ·clear * - ex ey je na nb nc nd ne nf op we;omega

theorem charge61 {c:Tag} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v):
    0 ≤ grade61 c k l s a d o (a%2) i b yy P R H T v w := by
  cases c with
  | eb => exact row_g61 r p
  | ha => exact row_i61 r p
  | nr => exact row_r61 r p
  | _ => exact charge r p

end

section
open scoped Classical BigOperators
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative Companion32
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400

theorem grade61_total {F:Type} (c:Tag) (set:Finset F) (k l s a d o z i b yy P R H T v w:F→ℤ):
    (∑ x∈set,grade61 c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
    grade61 c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x):=by
  cases c<;>simp only[grade61,grade,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem grade61_raise (c:Tag) (k l s a d o z i b yy P R H T v w j V₀ W₀:ℤ)
    (r:0≤grade61 c k l s a d o z i b yy P R H T v w) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀):
    0≤grade61 c k l s a d o z j b yy P R H T V₀ W₀:=by
  cases c<;>simp only[grade61,grade] at *<;>omega

def supplement61 (t:Route) (k l s a d j z p b y R v B u e o:ℤ):Prop:=match t with
 | .root41 => 0≤46*k-28*l-20*s+20*a+40*d-20*j-8*z+148*p+74*y-8*R+16*v+37*(u-y+3) ∨
              0≤2*k-l-s+a+2*d-j-z+7*p-3*b+2*y+(u-y+3)
 | .even => 0≤16*k-8*l+8*a-8*z+48*p-8*R+16*v+(B+4*R-4194304)+2*(4*u-4*y+B-2*e+4*o) ∨
            0≤2*(253*k-254*s+260*a-180*d+234*j+180*z+660*p-240*b+50*y-100*v)+25*(B+4*R-4194304)
 | _ => supplement t k l s a d j z p b y R v B u e o

def persist61 (k l s a d j z p b y R v B h P:ℤ):Prop:=
 0≤4*k+4*d+16*p+4*P+(B+4*R-4194304) ∨
 0≤7*k-3*l-6*s-d+2*j+24*p+3*P-2*R+2*v ∨
 0≤8*k-2*l-10*s+2*a+2*d+4*j-2*z+32*p-8*b+2*P-2*R+(a+h-2*j+4*y) ∨
 0≤k-2*l+2*j-2*z+8*p+4*P

theorem pay61 (c:Tag) (k l s a d j z p b y R v B u e o h P T m D:ℤ)
    (payoff:0≤grade61 c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (zero:c.zero=true→m=u-y) (cap:4*(m+y)≤a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o):
    (c.zero=true→supplement61 c.route k l s a d j z p b y R v B u e o) ∧
    (c.zero=false→persist61 k l s a d j z p b y R v B h P):=by
  cases c<;>simp only[Tag.zero,Tag.route,Tag.limit,grade61,grade,Route.cap,
    Bool.true_eq_false,Bool.false_eq_true,supplement61,supplement,persist61,
    false_implies,true_implies,and_true,true_and] at *<;>omega

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

private theorem nz61 (p:K[X]) (pn:p≠0):planeMap p≠0:=
  fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def support61 (u:G):Finset L:=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem sum_extension61 (u:E) (un:u≠0) (s:Finset L) (h:support61 (ext u)⊆s):
    (∑ x∈s,ord x (ext u))=spatialDegree u:=by
  rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un

theorem collect61 {D:KerD45Data} {s:KerD45Syzygy D}
    {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
    (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
     (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<506021)
    (cap: ∀ i,D.k i≤3)
    (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    {c:Tag} {v w:G} (j:Pass A r c v w):
    let k:=spatialDegree (nativeDeterminantValue p q r)-4*(D.n3:ℤ)
    let l:= -spatialDegree (nativeShiftedQuotient s q r)
    let pole:ℤ:=A.secondPhiPoleDegree B
    let i:ℤ:=(D.n0+D.n1:ℕ)
    let a:ℤ:=(D.gj 2).natDegree
    let d:=spatialDegree B.next
    let o:=spatialDegree A.layer.next
    let b:ℤ:=D.n1
    let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
    let y:ℤ:=A.layer.den.natDegree
    0≤grade61 c k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) (height A) (spatialDegree R))
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A)):=by
  let k:=nativeDeterminantValue p q r
  let u:=nativeShiftedQuotient s q r
  let a:=planeMap (D.gj 2)
  let Φ:=ext (A.secondPhi B)
  let pΦ:=(ratModel Φ).denom.roots.toFinset
  let S₁:=support61 (ext k)∪support61 (ext u)
  let S₂:=support61 (ext B.next)∪(support61 (ext A.P)∪support61 (ext a))
  let lead:=((D.gj 2).map jK).roots.toFinset
  let S₃:=(pΦ∪alphaThreeSites D)∪((orderOneSites D∪lead)∪support61 (ext A.layer.next))
  let den:=planeMap A.layer.den
  let S₄:=support61 (ext den)∪(support61 v∪((support61 (ext R)∪support61 (ext T))∪support61 w))
  let set:=(S₁∪S₂)∪(S₃∪S₄)
  have ck:support61 (ext k)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cu:support61 (ext u)⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cf:support61 (ext B.next)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cp:support61 (ext A.P)⊆set:=Finset.subset_union_left.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have ca:support61 (ext a)⊆set:=Finset.subset_union_right.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have c₃:S₃⊆set:=Finset.subset_union_left.trans Finset.subset_union_right; have c₄:S₄⊆set:=Finset.subset_union_right.trans Finset.subset_union_right; have cd:support61 (ext den)⊆set:=Finset.subset_union_left.trans c₄; have cv:support61 v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₄)
  have crt:support61 (ext R)∪support61 (ext T)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cw:support61 w⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cr:support61 (ext R)⊆set:=Finset.subset_union_left.trans crt; have tsT:=sum_extension61 T Tn set (Finset.subset_union_right.trans crt); have rs:=sum_extension61 R Rn set cr; have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans c₃)
  have cc:alphaThreeSites D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃); have co:orderOneSites D∪lead⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃); have cl:support61 (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃); have ks:=sum_extension61 k (native_determinant_nonzero s p q r p2 q2 r2) set ck
  have us:=sum_extension61 u (native_shifted_quotient_nonzero s p0 q r q2 r2) set cu; have fs:=sum_extension61 B.next B.next_ne set cf; have ts:=sum_neg_ord_eq_denom_degree Φ set ct; have three:=sum_three_credit D cap set cc
  have slots:=sum_allowance_le D set; have asum:=sum_extension61 a (nz61 _ D.g2_ne_zero) set ca
  have asum':(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
   dsimp only[a] at asum
   rw[spatialDegree_algebraMap] at asum
   exact asum
  let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
  let odd (x:L):=ord x (ext a)%2
  have osum:(∑ x∈set,odd x)=z:=by
   have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set
    (Finset.subset_union_right.trans co)
   unfold z
   rw[h,Nat.cast_sum]
   apply Finset.sum_congr rfl
   intro x _
   dsimp only[odd,a]
   rw[extended_polynomial_order];omega
  let b:=orderOneCredit D
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=sum_one_credit D set (Finset.subset_union_left.trans co); have ls:=sum_extension61 A.layer.next A.layer.next_ne _ cl
  let pole (x:L):=((-ord x Φ).toNat:ℤ)
  have zs:(∑ x∈set,pole x)=((A.secondPhiPoleDegree B):ℤ):=by
   dsimp only[pole]
   rw[← Nat.cast_sum,ts]
   rfl
  have pn (x:L):pole x=max 0 (-ord x Φ):=by dsimp only[pole];omega
  let val (x:L):=ord x (ext k)-4*alphaThreeCredit D x
  have vs:(∑ x∈set,val x)=spatialDegree k-4*(D.n3:ℤ):=by
   dsimp only[val]
   rw[Finset.sum_sub_distrib,← Finset.mul_sum,ks,three]
  have ds:(∑ x∈set,ord x (ext den))=(A.layer.den.natDegree:ℤ):=by
   have h:=sum_extension61 den (nz61 _ A.layer.den_ne) set cd
   dsimp only[den] at h
   rwa [spatialDegree_algebraMap] at h
  have dv:(∑ x∈set,ord x v)=spatialDegree v:=
   sum_ord_eq_intDegree v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
  have dw:(∑ x∈set,ord x w)=spatialDegree w:=
   sum_ord_eq_intDegree w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
  have ps:(∑ x∈set,ord x (ext A.P))=spatialDegree A.P:=by
   by_cases h:A.P=0
   ·rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans cp) (Finset.subset_union_right.trans cp),
      h,map_zero]
    simp[spatialDegree]
   exact sum_extension61 A.P h set cp
  have row (x:L) (_:x∈set):
    0≤grade61 c (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
     (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
     (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w):=by
   obtain ⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
   rw[pn]
   exact charge61 rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j)
  have cost:=Finset.sum_nonneg row; have form:=grade61_total c set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
     (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
     (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
     (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w)
  rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw] at cost
  exact grade61_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots j.vc j.lc

end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
