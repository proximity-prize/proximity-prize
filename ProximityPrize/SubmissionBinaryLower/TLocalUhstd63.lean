import ProximityPrize.SubmissionBinaryLower.TThird60
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem fruhstd63 (ft:Frame j 0 i b v k r e w g a z u n D) (hj:4≤j) (hl : -2≤y) (t : -((e+u)%4)≤y)
  (near:u=0 → 4*((e+n)/4)≤e+y) :
  0≤16*k+16*r-7*e-4*w-15*g+37*i-38*v+9*D+6*y:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gv:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zv:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) zd
 clear gd zd hj
 norm_num at ord cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h65_0 : 0 ≤ i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_2 : 0 ≤ b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_4 : 0 ≤ 1-i-v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_5 : 0 ≤ e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_6 : 0 ≤ 1-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_8 : 0 ≤ k+i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_10 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ 2*((r-e)/2)-r+e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_11 : 0 ≤ r-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_18 : 0 ≤ g ∧ 0 ≤ -g := by clear * - gv g0;omega
  have h65_19 : 0 ≤ k-r+w-1*((k-r+w)/1) ∧ 0 ≤ 1*((k-r+w)/1)-k+r-w := by clear * - ord zv lo;omega
  have h65_20 : 0 ≤ D+1 := by clear * - ord zv lo;omega
  have h65_21 : 0 ≤ D ∨ 0 ≤ ((k-r+w)/1)-2*((k-r+w)/2)-1 ∧ 0 ≤ 2*((k-r+w)/2)+1-((k-r+w)/1) := by clear * - ord zv lo;omega
  have h65_22 : 0 ≤ y+2 := by clear * - hl;omega
  have h65_23 : 0 ≤ k-r+w+e-4*((k-r+w+e)/4) ∧ 0 ≤ 4*((k-r+w+e)/4)+3-k+r-w-e := by clear * - ord zv lo t;omega
  have h65_24 : 0 ≤ y+k-r+w+e-4*((k-r+w+e)/4) := by clear * - ord zv lo t;omega
  have h65_25 : 0 ≤ r+i-w := by clear * - wi zero z3 iv ii rn;omega
  have h65_26 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - wi zero z3 iv ii rn;omega
  have h65_27 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - wi zero z3 iv ii rn;omega
  have h65_29 : 0 ≤ r-2*v := by clear * - wi zero z3 iv ii rn;omega
  have h65_30 : 0 ≤ 1*D+k-r+w ∨ 0 ≤ 1*D-k+r-w := by clear * - zl;omega
  have h65_31 : 0 ≤ w+2*k+3*i-3*v := by clear * - z3 so iv ii vn zero ki bn;omega
  by_contra! bad65
  have bad : 0 ≤ -1-(16*k+16*r-7*e-4*w-15*g+37*i-38*v+9*D+6*y) := by clear * - bad65;omega
  rcases h65_21 with h65_21|h65_21
  ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hu65_2|hu65_2
   ·linarith only[bad,h65_18,h65_2,h65_21,h65_22,h65_23,h65_29,h65_31,h65_5,h65_8,h65_9,hu65_2]
   ·rcases h65_27 with h65_27|h65_27
    ·linarith only[bad,h65_0,h65_11,h65_18,h65_2,h65_21,h65_24,h65_25,h65_27,h65_29,h65_9,hu65_2]
    ·linarith only[bad,h65_0,h65_18,h65_2,h65_21,h65_24,h65_27,h65_29,h65_6,h65_9,hu65_2]
  ·rcases h65_30 with h65_30|h65_30
   ·rcases lt_or_ge ((k-r+w)/2) (0) with hu65_3|hu65_3
    ·linarith only[bad,h65_0,h65_11,h65_18,h65_19,h65_2,h65_21,h65_22,h65_30,h65_31,h65_8,h65_9,hu65_3]
    ·rcases h65_27 with h65_27|h65_27
     ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hu65_5|hu65_5
      ·linarith only[h65_19,h65_21,h65_23,h65_5,hu65_3,hu65_5]
      ·linarith only[bad,h65_0,h65_11,h65_18,h65_19,h65_21,h65_22,h65_24,h65_25,h65_27,h65_30,hu65_3,hu65_5]
     ·linarith only[bad,h65_0,h65_18,h65_19,h65_21,h65_22,h65_27,h65_29,h65_30,h65_6,hu65_3]
   ·rcases lt_or_ge ((k-r+w)/2) (0) with hu65_3|hu65_3
    ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hu65_4|hu65_4
     ·rcases lt_or_ge k (0) with hu65_5|hu65_5
      ·linarith only[bad,h65_11,h65_18,h65_20,h65_22,h65_23,h65_29,h65_4,h65_8,hu65_4,hu65_5]
      ·rcases lt_or_ge ((r-e)/2) (1) with hu65_6|hu65_6
       ·rcases h65_26 with h65_26|h65_26
        ·linarith only[h65_10,h65_23,h65_26,hu65_4,hu65_5,hu65_6]
        ·linarith only[h65_10,h65_23,h65_26,hu65_4,hu65_6]
       ·linarith only[bad,h65_0,h65_10,h65_18,h65_2,h65_20,h65_22,h65_30,h65_31,h65_5,h65_9,hu65_6]
     ·linarith only[bad,h65_0,h65_11,h65_18,h65_19,h65_2,h65_21,h65_24,h65_30,h65_31,h65_6,h65_9,hu65_3,hu65_4]
    ·linarith only[bad,h65_0,h65_11,h65_18,h65_19,h65_2,h65_21,h65_22,h65_25,h65_29,h65_30,h65_9,hu65_3]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h65_0 : 0 ≤ i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_2 : 0 ≤ b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_6 : 0 ≤ 1-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_8 : 0 ≤ k+i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_15 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 16*(g/16)-g := by clear * - gv ge;omega
  have h65_18 : 0 ≤ (g/16)-1 := by clear * - gv ge;omega
  have h65_20 : 0 ≤ D+1 := by clear * - ord zv lo;omega
  have h65_22 : 0 ≤ y+2 := by clear * - hl;omega
  have h65_25 : 0 ≤ e-v := by clear * - ve vn iv ii en;omega
  have h65_26 : 0 ≤ r-g := by clear * - gr far fd wf wc;omega
  have h65_27 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by clear * - gr far fd wf wc;omega
  by_contra! bad65
  have bad : 0 ≤ -1-(16*k+16*r-7*e-4*w-15*g+37*i-38*v+9*D+6*y) := by clear * - bad65;omega
  rcases h65_27 with h65_27|h65_27
  ·linarith only[bad,h65_0,h65_15,h65_18,h65_2,h65_20,h65_22,h65_25,h65_26,h65_27,h65_6,h65_9]
  ·linarith only[bad,h65_0,h65_15,h65_18,h65_2,h65_20,h65_22,h65_25,h65_27,h65_6,h65_8,h65_9]
 ·have h65_0 : 0 ≤ i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_2 : 0 ≤ b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_3 : 0 ≤ v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_4 : 0 ≤ 1-i-v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_5 : 0 ≤ e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_6 : 0 ≤ 1-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_10 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ 2*((r-e)/2)-r+e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_11 : 0 ≤ r-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_12 : 0 ≤ a := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_15 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 16*(g/16)-g := by clear * - gv ge;omega
  have h65_18 : 0 ≤ (g/16)-1 := by clear * - gv ge;omega
  have h65_20 : 0 ≤ D+1 := by clear * - ord zv lo;omega
  have h65_25 : 0 ≤ e+n-4*((e+n)/4) ∧ 0 ≤ 4*((e+n)/4)+3-e-n := by clear * - near un;omega
  have h65_26 : 0 ≤ e+y-4*((e+n)/4) := by clear * - near un;omega
  have h65_27 : 0 ≤ e-v := by clear * - ve vn iv ii en;omega
  have h65_29 : 0 ≤ ((e+n)/4-g/4)-((e+n)/4)+4*(g/16) ∧ 0 ≤ ((e+n)/4)-4*(g/16)-((e+n)/4-g/4) := by clear * - gv;omega
  have h65_31 : 0 ≤ (D-g)-D+g ∧ 0 ≤ D-g-(D-g) := by clear * - gv;omega
  have h65_32 : 0 ≤ k-r+w ∧ 0 ≤ r-w-k := by clear * - kn np vr ve er ii vn iv rn;omega
  have h65_34 : 0 ≤ r-3*v := by clear * - kn np vr ve er ii vn iv rn;omega
  have h65_35 : 0 ≤ 1*n-a-2*g+w+r ∨ 0 ≤ 2*n-2*g+r+i := by clear * - nv0;omega
  have h65_36 : 0 ≤ 1*D-g+r+i := by clear * - lg;omega
  by_contra! bad65
  have bad : 0 ≤ -1-(16*k+16*r-7*e-4*w-15*g+37*i-38*v+9*D+6*y) := by clear * - bad65;omega
  rcases h65_35 with h65_35|h65_35
  ·linarith only[bad,h65_0,h65_12,h65_15,h65_18,h65_2,h65_20,h65_25,h65_26,h65_32,h65_35,h65_36,h65_4,h65_6,h65_9]
  ·rcases lt_or_ge i (1) with hu65_4|hu65_4
   ·rcases lt_or_ge ((e+n)/4-g/4) (0) with hu65_5|hu65_5
    ·rcases lt_or_ge (D-g) (-1) with hu65_6|hu65_6
     ·rcases lt_or_ge w (3) with hu65_7|hu65_7
      ·rcases lt_or_ge ((e+n)/4-g/4) (-1) with hu65_8|hu65_8
       ·linarith only[bad,h65_0,h65_15,h65_25,h65_26,h65_27,h65_29,h65_32,h65_35,h65_36,h65_4,hu65_7,hu65_8]
       ·rcases lt_or_ge k (1) with hu65_10|hu65_10
        ·linarith only[h65_2,h65_3,h65_31,h65_32,h65_36,h65_9,hu65_10,hu65_4,hu65_6]
        ·rcases lt_or_ge ((r-e)/2) (2) with hu65_11|hu65_11
         ·linarith only[bad,h65_10,h65_15,h65_25,h65_26,h65_27,h65_29,h65_32,h65_35,h65_36,hu65_10,hu65_11,hu65_4,hu65_5]
         ·linarith only[bad,h65_0,h65_10,h65_15,h65_2,h65_26,h65_29,h65_32,h65_36,h65_4,h65_6,h65_9,hu65_11,hu65_8]
      ·linarith only[bad,h65_2,h65_25,h65_26,h65_3,h65_32,h65_35,h65_36,h65_6,h65_9,hu65_4,hu65_7]
     ·linarith only[bad,h65_15,h65_2,h65_25,h65_26,h65_27,h65_29,h65_31,h65_32,h65_35,h65_5,h65_9,hu65_4,hu65_5,hu65_6]
    ·rcases lt_or_ge (D-g) (0) with hu65_6|hu65_6
     ·rcases lt_or_ge e (1) with hu65_7|hu65_7
      ·linarith only[bad,h65_15,h65_2,h65_26,h65_27,h65_29,h65_31,h65_32,h65_36,h65_9,hu65_4,hu65_5,hu65_6,hu65_7]
      ·rcases lt_or_ge k (1) with hu65_8|hu65_8
       ·linarith only[h65_11,h65_2,h65_3,h65_32,h65_9,hu65_4,hu65_7,hu65_8]
       ·rcases lt_or_ge v (1) with hu65_9|hu65_9
        ·linarith only[bad,h65_0,h65_11,h65_15,h65_26,h65_29,h65_32,h65_36,h65_6,hu65_5,hu65_8,hu65_9]
        ·linarith only[bad,h65_0,h65_15,h65_2,h65_26,h65_29,h65_32,h65_34,h65_36,h65_6,h65_9,hu65_5,hu65_9]
     ·linarith only[bad,h65_0,h65_11,h65_15,h65_2,h65_26,h65_29,h65_31,h65_32,h65_34,h65_36,h65_9,hu65_5,hu65_6]
   ·rcases lt_or_ge k (0) with hu65_5|hu65_5
    ·rcases lt_or_ge ((e+n)/4-g/4) (0) with hu65_6|hu65_6
     ·linarith only[h65_15,h65_2,h65_25,h65_29,h65_3,h65_32,h65_35,h65_4,h65_5,h65_9,hu65_5,hu65_6]
     ·linarith only[bad,h65_11,h65_15,h65_2,h65_26,h65_29,h65_32,h65_36,h65_4,h65_6,h65_9,hu65_5,hu65_6]
    ·linarith only[bad,h65_25,h65_26,h65_32,h65_35,h65_36,h65_4,h65_6,hu65_4,hu65_5]
 ·have h65_0 : 0 ≤ i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_2 : 0 ≤ b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_3 : 0 ≤ v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_4 : 0 ≤ 1-i-v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_6 : 0 ≤ 1-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_10 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ 2*((r-e)/2)-r+e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_12 : 0 ≤ a := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_15 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 16*(g/16)-g := by clear * - gv ge;omega
  have h65_16 : 0 ≤ (g/16)-2*(g/32) ∧ 0 ≤ 1+2*(g/32)-(g/16) := by clear * - gv ge;omega
  have h65_18 : 0 ≤ (g/16)-1 := by clear * - gv ge;omega
  have h65_19 : 0 ≤ k-r+w-1*((k-r+w)/1) ∧ 0 ≤ 1*((k-r+w)/1)-k+r-w := by clear * - ord zv lo;omega
  have h65_20 : 0 ≤ D+1 := by clear * - ord zv lo;omega
  have h65_22 : 0 ≤ y+2 := by clear * - hl;omega
  have h65_23 : 0 ≤ k-r+w+e-4*((k-r+w+e)/4) ∧ 0 ≤ 4*((k-r+w+e)/4)+3-k+r-w-e := by clear * - ord zv lo t;omega
  have h65_24 : 0 ≤ y+k-r+w+e-4*((k-r+w+e)/4) := by clear * - ord zv lo t;omega
  have h65_25 : 0 ≤ e-v := by clear * - ve vn iv ii en;omega
  have h65_26 : 0 ≤ w-2*g-a+r ∧ 0 ≤ 2*g+a-r-w := by clear * - wm wv wp va iv ii;omega
  have h65_27 : 0 ≤ 2*r+i-4*v-w := by clear * - wm wv wp va iv ii;omega
  have h65_28 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wm wv wp va iv ii;omega
  have h65_29 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - wm wv wp va iv ii;omega
  by_contra! bad65
  have bad : 0 ≤ -1-(16*k+16*r-7*e-4*w-15*g+37*i-38*v+9*D+6*y) := by clear * - bad65;omega
  rcases lt_or_ge (g/32) (1) with hu65_0|hu65_0
  ·rcases lt_or_ge ((r-e)/2) (6) with hu65_1|hu65_1
   ·rcases lt_or_ge ((k-r+w+e)/4) (5) with hu65_2|hu65_2
    ·linarith only[bad,h65_10,h65_12,h65_15,h65_18,h65_2,h65_20,h65_22,h65_23,h65_26,h65_3,h65_6,h65_9,hu65_1,hu65_2]
    ·rcases lt_or_ge ((r-e)/2) (5) with hu65_4|hu65_4
     ·linarith only[bad,h65_10,h65_12,h65_15,h65_18,h65_2,h65_20,h65_24,h65_26,h65_27,h65_3,h65_6,h65_9,hu65_2,hu65_4]
     ·rcases lt_or_ge ((k-r+w)/1) (22) with hu65_6|hu65_6
      ·rcases h65_29 with h65_29|h65_29
       ·rcases lt_or_ge k (11) with hu65_8|hu65_8
        ·rcases lt_or_ge r (11) with hu65_9|hu65_9
         ·linarith only[bad,h65_10,h65_12,h65_15,h65_18,h65_2,h65_20,h65_24,h65_26,h65_27,h65_3,h65_9,hu65_2,hu65_4,hu65_9]
         ·linarith only[bad,h65_12,h65_15,h65_16,h65_2,h65_20,h65_24,h65_26,h65_3,h65_6,h65_9,hu65_0,hu65_2,hu65_8,hu65_9]
        ·linarith only[bad,h65_0,h65_10,h65_12,h65_19,h65_20,h65_22,h65_26,h65_29,h65_6,hu65_1,hu65_6,hu65_8]
       ·linarith only[bad,h65_10,h65_15,h65_18,h65_19,h65_2,h65_20,h65_22,h65_26,h65_29,h65_3,h65_6,h65_9,hu65_1,hu65_6]
      ·linarith only[bad,h65_0,h65_10,h65_15,h65_16,h65_19,h65_20,h65_22,h65_27,h65_28,h65_3,hu65_0,hu65_4,hu65_6]
   ·linarith only[bad,h65_0,h65_10,h65_12,h65_15,h65_16,h65_2,h65_20,h65_22,h65_25,h65_26,h65_4,h65_9,hu65_0,hu65_1]
  ·linarith only[bad,h65_0,h65_12,h65_15,h65_16,h65_2,h65_20,h65_22,h65_26,h65_27,h65_28,h65_6,h65_9,hu65_0]
end ProximityPrize.SubmissionBinaryLower.T60
