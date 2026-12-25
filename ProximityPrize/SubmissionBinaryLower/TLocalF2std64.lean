import ProximityPrize.SubmissionBinaryLower.TThird60
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frf2std64 (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0≤25*k+7*r-1*e-13*w-6*g+50*i-9*b-39*v+6*D+3*(a-a%2)+3*(g-g%8):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h65_0 : 0 ≤ i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_1 : 0 ≤ i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_8 : 0 ≤ k+i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_11 : 0 ≤ r-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_14 : 0 ≤ (a/2) := by clear * - an;omega
  have h65_17 : 0 ≤ (g/8) := by clear * - gd g0;omega
  have h65_18 : 0 ≤ g ∧ 0 ≤ -g := by clear * - gd g0;omega
  have h65_22 : 0 ≤ r+i-w := by clear * - wi zero z3 iv ii rn;omega
  have h65_26 : 0 ≤ r-2*v := by clear * - wi zero z3 iv ii rn;omega
  have h65_27 : 0 ≤ 1*D+k-r+w ∨ 0 ≤ 1*D-k+r-w := by clear * - zl;omega
  have h65_28 : 0 ≤ w+2*k+3*i-3*v := by clear * - z3 so iv ii vn zero ki bn;omega
  by_contra! bad65
  have bad : 0 ≤ -1-(25*k+7*r-e-13*w-6*g+50*i-9*b-39*v+6*D+6*(a/2)+24*(g/8)) := by clear * - bad65;omega
  rcases h65_27 with h65_27|h65_27
  ·linarith only[bad,h65_0,h65_1,h65_11,h65_14,h65_17,h65_18,h65_22,h65_26,h65_27,h65_28,h65_9]
  ·linarith only[bad,h65_0,h65_1,h65_11,h65_14,h65_17,h65_18,h65_27,h65_28,h65_8,h65_9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h65_0 : 0 ≤ i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_1 : 0 ≤ i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_2 : 0 ≤ b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_3 : 0 ≤ v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_5 : 0 ≤ e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_6 : 0 ≤ 1-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_10 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ 2*((r-e)/2)-r+e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_12 : 0 ≤ a := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_13 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
  have h65_14 : 0 ≤ (a/2) := by clear * - an;omega
  have h65_15 : 0 ≤ g-4*(g/4) ∧ 0 ≤ 4*(g/4)-g := by clear * - gd ge;omega
  have h65_16 : 0 ≤ (g/4)-2*(g/8) ∧ 0 ≤ 1+2*(g/8)-(g/4) := by clear * - gd ge;omega
  have h65_17 : 0 ≤ (g/8) := by clear * - gd ge;omega
  have h65_18 : 0 ≤ (g/4)-1 := by clear * - gd ge;omega
  have h65_19 : 0 ≤ k-r+w-1*((k-r+w)/1) ∧ 0 ≤ 1*((k-r+w)/1)-k+r-w := by clear * - ord zd lo;omega
  have h65_20 : 0 ≤ D+1 := by clear * - ord zd lo;omega
  have h65_21 : 0 ≤ D ∨ 0 ≤ ((k-r+w)/1)-2*((k-r+w)/2)-1 ∧ 0 ≤ 2*((k-r+w)/2)+1-((k-r+w)/1) := by clear * - ord zd lo;omega
  have h65_22 : 0 ≤ e-v := by clear * - ve vn iv ii en;omega
  have h65_23 : 0 ≤ r-g := by clear * - gr far fd wf wc;omega
  have h65_24 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by clear * - gr far fd wf wc;omega
  have h65_26 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ 2*g+a-r-w := by clear * - gr far fd wf wc;omega
  have h65_27 : 0 ≤ 2*r+i-w := by clear * - gr far fd wf wc;omega
  by_contra! bad65
  have bad : 0 ≤ -1-(25*k+7*r-e-13*w-6*g+50*i-9*b-39*v+6*D+6*(a/2)+24*(g/8)) := by clear * - bad65;omega
  rcases lt_or_ge i (1) with hu65_0|hu65_0
  ·rcases lt_or_ge (g/4) (2) with hu65_1|hu65_1
   ·rcases lt_or_ge ((r-e)/2) (3) with hu65_2|hu65_2
    ·rcases h65_21 with h65_21|h65_21
     ·rcases h65_26 with h65_26|h65_26
      ·linarith only[bad,h65_0,h65_14,h65_15,h65_16,h65_18,h65_2,h65_21,h65_23,h65_26,h65_3,h65_6,h65_9]
      ·linarith only[bad,h65_0,h65_13,h65_14,h65_15,h65_16,h65_18,h65_2,h65_21,h65_23,h65_26,h65_3,h65_6,h65_9]
     ·rcases h65_26 with h65_26|h65_26
      ·rcases h65_24 with h65_24|h65_24
       ·rcases lt_or_ge ((k-r+w)/2) (1) with hu65_6|hu65_6
        ·rcases lt_or_ge k (2) with hu65_7|hu65_7
         ·linarith only[bad,h65_14,h65_15,h65_17,h65_18,h65_2,h65_20,h65_24,h65_3,h65_6,h65_9,hu65_0,hu65_7]
         ·linarith only[bad,h65_0,h65_14,h65_15,h65_16,h65_17,h65_19,h65_2,h65_20,h65_21,h65_24,h65_6,h65_9,hu65_6,hu65_7]
        ·linarith only[bad,h65_0,h65_14,h65_15,h65_16,h65_18,h65_19,h65_2,h65_20,h65_21,h65_24,h65_26,h65_6,h65_9,hu65_6]
       ·linarith only[bad,h65_10,h65_14,h65_15,h65_17,h65_18,h65_2,h65_20,h65_24,h65_26,h65_3,h65_6,h65_9,hu65_2]
      ·rcases lt_or_ge ((k-r+w)/2) (1) with hu65_5|hu65_5
       ·rcases lt_or_ge k (2) with hu65_6|hu65_6
        ·linarith only[bad,h65_12,h65_14,h65_15,h65_17,h65_18,h65_2,h65_20,h65_26,h65_3,h65_6,h65_9,hu65_0,hu65_6]
        ·linarith only[bad,h65_0,h65_12,h65_14,h65_15,h65_16,h65_17,h65_19,h65_2,h65_20,h65_21,h65_26,h65_6,h65_9,hu65_5,hu65_6]
       ·rcases lt_or_ge ((r-e)/2) (2) with hu65_6|hu65_6
        ·linarith only[h65_10,h65_15,h65_18,h65_23,h65_6,hu65_6]
        ·rcases lt_or_ge ((k-r+w)/1) (6) with hu65_7|hu65_7
         ·rcases lt_or_ge k (3) with hu65_8|hu65_8
          ·linarith only[h65_10,h65_19,h65_2,h65_21,h65_3,h65_5,h65_9,hu65_0,hu65_5,hu65_6,hu65_8]
          ·rcases lt_or_ge (a/2) (1) with hu65_9|hu65_9
           ·linarith only[bad,h65_0,h65_1,h65_10,h65_13,h65_15,h65_16,h65_20,h65_22,h65_26,h65_9,hu65_1,hu65_6,hu65_8,hu65_9]
           ·linarith only[bad,h65_0,h65_10,h65_15,h65_16,h65_19,h65_2,h65_20,h65_23,h65_3,h65_9,hu65_6,hu65_7,hu65_8,hu65_9]
         ·linarith only[bad,h65_0,h65_10,h65_13,h65_15,h65_16,h65_19,h65_2,h65_20,h65_23,h65_26,h65_3,h65_5,h65_9,hu65_6,hu65_7]
    ·linarith only[bad,h65_0,h65_10,h65_14,h65_15,h65_16,h65_2,h65_20,h65_27,h65_3,h65_5,h65_9,hu65_1,hu65_2]
   ·linarith only[bad,h65_0,h65_14,h65_16,h65_2,h65_20,h65_23,h65_27,h65_3,h65_6,h65_9,hu65_1]
  ·linarith only[bad,h65_14,h65_17,h65_2,h65_20,h65_23,h65_27,h65_3,h65_6,h65_9,hu65_0]
 ·have h65_0 : 0 ≤ i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_2 : 0 ≤ b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_3 : 0 ≤ v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_6 : 0 ≤ 1-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_11 : 0 ≤ r-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_14 : 0 ≤ (a/2) := by clear * - an;omega
  have h65_17 : 0 ≤ (g/8) := by clear * - gd ge;omega
  have h65_23 : 0 ≤ k-r+w ∧ 0 ≤ r-w-k := by clear * - kn np vr ve er ii vn iv rn;omega
  have h65_27 : 0 ≤ 1*D-g+r+i := by clear * - lg;omega
  by_contra! bad65
  have bad : 0 ≤ -1-(25*k+7*r-e-13*w-6*g+50*i-9*b-39*v+6*D+6*(a/2)+24*(g/8)) := by clear * - bad65;omega
  linarith only[bad,h65_0,h65_11,h65_14,h65_17,h65_2,h65_23,h65_27,h65_3,h65_6,h65_9]
 ·have h65_0 : 0 ≤ i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_1 : 0 ≤ i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_2 : 0 ≤ b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_3 : 0 ≤ v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_4 : 0 ≤ 1-i-v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_5 : 0 ≤ e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_6 : 0 ≤ 1-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_10 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ 2*((r-e)/2)-r+e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_12 : 0 ≤ a := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_13 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
  have h65_14 : 0 ≤ (a/2) := by clear * - an;omega
  have h65_15 : 0 ≤ g-4*(g/4) ∧ 0 ≤ 4*(g/4)-g := by clear * - gd ge;omega
  have h65_16 : 0 ≤ (g/4)-2*(g/8) ∧ 0 ≤ 1+2*(g/8)-(g/4) := by clear * - gd ge;omega
  have h65_17 : 0 ≤ (g/8) := by clear * - gd ge;omega
  have h65_18 : 0 ≤ (g/4)-1 := by clear * - gd ge;omega
  have h65_19 : 0 ≤ k-r+w-1*((k-r+w)/1) ∧ 0 ≤ 1*((k-r+w)/1)-k+r-w := by clear * - ord zd lo;omega
  have h65_20 : 0 ≤ D+1 := by clear * - ord zd lo;omega
  have h65_21 : 0 ≤ D ∨ 0 ≤ ((k-r+w)/1)-2*((k-r+w)/2)-1 ∧ 0 ≤ 2*((k-r+w)/2)+1-((k-r+w)/1) := by clear * - ord zd lo;omega
  have h65_22 : 0 ≤ e-v := by clear * - ve vn iv ii en;omega
  have h65_23 : 0 ≤ w-2*g-a+r ∧ 0 ≤ 2*g+a-r-w := by clear * - wm wv wp va iv ii;omega
  have h65_24 : 0 ≤ 2*r+i-4*v-w := by clear * - wm wv wp va iv ii;omega
  have h65_25 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wm wv wp va iv ii;omega
  have h65_26 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - wm wv wp va iv ii;omega
  by_contra! bad65
  have bad : 0 ≤ -1-(25*k+7*r-e-13*w-6*g+50*i-9*b-39*v+6*D+6*(a/2)+24*(g/8)) := by clear * - bad65;omega
  rcases lt_or_ge r (3) with hu65_0|hu65_0
  ·linarith only[h65_12,h65_15,h65_18,h65_23,h65_24,h65_3,h65_4,hu65_0]
  ·rcases lt_or_ge w (4) with hu65_1|hu65_1
   ·linarith only[bad,h65_0,h65_12,h65_14,h65_15,h65_17,h65_18,h65_2,h65_20,h65_23,h65_3,h65_6,h65_9,hu65_1]
   ·rcases h65_21 with h65_21|h65_21
    ·rcases lt_or_ge ((r-e)/2) (2) with hu65_3|hu65_3
     ·rcases lt_or_ge ((k-r+w)/1) (5) with hu65_4|hu65_4
      ·rcases lt_or_ge i (1) with hu65_5|hu65_5
       ·linarith only[h65_10,h65_12,h65_15,h65_18,h65_19,h65_2,h65_23,h65_3,h65_6,h65_9,hu65_3,hu65_4,hu65_5]
       ·linarith only[bad,h65_12,h65_14,h65_15,h65_16,h65_19,h65_2,h65_21,h65_23,h65_3,h65_6,h65_9,hu65_0,hu65_4,hu65_5]
      ·rcases lt_or_ge k (4) with hu65_5|hu65_5
       ·rcases lt_or_ge (g/8) (1) with hu65_6|hu65_6
        ·rcases lt_or_ge k (3) with hu65_7|hu65_7
         ·linarith only[bad,h65_14,h65_15,h65_16,h65_19,h65_2,h65_21,h65_3,h65_6,h65_9,hu65_0,hu65_4,hu65_6,hu65_7]
         ·rcases h65_26 with h65_26|h65_26
          ·rcases lt_or_ge w (6) with hu65_9|hu65_9
           ·linarith only[bad,h65_0,h65_1,h65_12,h65_14,h65_15,h65_16,h65_21,h65_23,h65_26,h65_6,hu65_0,hu65_7,hu65_9]
           ·linarith only[bad,h65_1,h65_10,h65_14,h65_15,h65_16,h65_21,h65_25,h65_26,h65_6,hu65_3,hu65_6,hu65_7,hu65_9]
          ·linarith only[bad,h65_1,h65_10,h65_14,h65_15,h65_17,h65_18,h65_21,h65_23,h65_24,h65_25,h65_26,h65_6,hu65_3,hu65_7]
        ·linarith only[bad,h65_12,h65_14,h65_15,h65_16,h65_2,h65_21,h65_23,h65_25,h65_3,h65_6,h65_9,hu65_5,hu65_6]
       ·linarith only[bad,h65_0,h65_1,h65_10,h65_12,h65_14,h65_15,h65_16,h65_21,h65_23,h65_24,h65_25,h65_6,hu65_3,hu65_5]
     ·rcases lt_or_ge w (6) with hu65_4|hu65_4
      ·linarith only[bad,h65_0,h65_10,h65_12,h65_14,h65_15,h65_16,h65_2,h65_21,h65_23,h65_3,h65_5,h65_9,hu65_3,hu65_4]
      ·rcases lt_or_ge (g/4) (2) with hu65_5|hu65_5
       ·linarith only[bad,h65_0,h65_10,h65_13,h65_15,h65_16,h65_2,h65_21,h65_23,h65_3,h65_5,h65_9,hu65_3,hu65_4,hu65_5]
       ·rcases lt_or_ge (g/8) (1) with hu65_6|hu65_6
        ·linarith only[h65_16,hu65_5,hu65_6]
        ·rcases lt_or_ge ((r-e)/2) (4) with hu65_7|hu65_7
         ·linarith only[bad,h65_0,h65_10,h65_12,h65_14,h65_2,h65_21,h65_23,h65_25,h65_3,h65_6,h65_9,hu65_6,hu65_7]
         ·linarith only[bad,h65_0,h65_10,h65_12,h65_14,h65_15,h65_16,h65_2,h65_21,h65_23,h65_24,h65_3,h65_9,hu65_6,hu65_7]
    ·rcases lt_or_ge ((r-e)/2) (2) with hu65_3|hu65_3
     ·rcases lt_or_ge ((k-r+w)/2) (2) with hu65_4|hu65_4
      ·linarith only[bad,h65_10,h65_12,h65_14,h65_15,h65_16,h65_18,h65_19,h65_2,h65_20,h65_21,h65_23,h65_3,h65_6,h65_9,hu65_3,hu65_4]
      ·rcases lt_or_ge (g/4) (2) with hu65_5|hu65_5
       ·rcases lt_or_ge v (1) with hu65_6|hu65_6
        ·rcases lt_or_ge w (6) with hu65_7|hu65_7
         ·linarith only[bad,h65_0,h65_1,h65_12,h65_14,h65_15,h65_16,h65_19,h65_20,h65_21,h65_23,h65_6,hu65_0,hu65_4,hu65_6,hu65_7]
         ·rcases lt_or_ge i (1) with hu65_8|hu65_8
          ·linarith only[h65_10,h65_15,h65_25,h65_6,hu65_3,hu65_5,hu65_7,hu65_8]
          ·linarith only[bad,h65_13,h65_15,h65_16,h65_19,h65_2,h65_20,h65_21,h65_23,h65_3,h65_6,h65_9,hu65_0,hu65_4,hu65_5,hu65_8]
        ·linarith only[bad,h65_0,h65_1,h65_10,h65_12,h65_14,h65_15,h65_16,h65_19,h65_20,h65_21,h65_23,h65_24,h65_6,hu65_3,hu65_4,hu65_6]
       ·linarith only[h65_10,h65_12,h65_15,h65_23,h65_24,h65_3,h65_4,h65_6,hu65_3,hu65_5]
     ·rcases lt_or_ge ((k-r+w)/2) (1) with hu65_4|hu65_4
      ·linarith only[bad,h65_0,h65_10,h65_12,h65_14,h65_15,h65_16,h65_19,h65_2,h65_20,h65_21,h65_23,h65_3,h65_9,hu65_1,hu65_3,hu65_4]
      ·rcases lt_or_ge w (5) with hu65_5|hu65_5
       ·linarith only[bad,h65_0,h65_1,h65_10,h65_12,h65_14,h65_15,h65_16,h65_19,h65_20,h65_21,h65_22,h65_23,h65_9,hu65_3,hu65_4,hu65_5]
       ·rcases lt_or_ge ((k-r+w)/2) (2) with hu65_6|hu65_6
        ·rcases lt_or_ge (g/8) (1) with hu65_7|hu65_7
         ·linarith only[bad,h65_10,h65_13,h65_14,h65_15,h65_16,h65_19,h65_2,h65_20,h65_21,h65_23,h65_3,h65_9,hu65_3,hu65_5,hu65_6,hu65_7]
         ·linarith only[bad,h65_0,h65_12,h65_14,h65_15,h65_16,h65_19,h65_2,h65_20,h65_21,h65_23,h65_3,h65_6,h65_9,hu65_6,hu65_7]
        ·rcases lt_or_ge ((k-r+w)/2) (4) with hu65_7|hu65_7
         ·rcases lt_or_ge (g/4) (2) with hu65_8|hu65_8
          ·rcases lt_or_ge (a/2) (1) with hu65_9|hu65_9
           ·linarith only[bad,h65_0,h65_1,h65_10,h65_13,h65_15,h65_16,h65_19,h65_20,h65_21,h65_22,h65_23,h65_5,hu65_3,hu65_6,hu65_8,hu65_9]
           ·linarith only[bad,h65_0,h65_10,h65_15,h65_16,h65_2,h65_20,h65_25,h65_3,h65_5,h65_9,hu65_3,hu65_8,hu65_9]
          ·linarith only[bad,h65_0,h65_12,h65_14,h65_15,h65_16,h65_19,h65_2,h65_20,h65_21,h65_23,h65_3,h65_6,h65_9,hu65_7,hu65_8]
         ·rcases lt_or_ge (g/4) (2) with hu65_8|hu65_8
          ·linarith only[bad,h65_0,h65_1,h65_13,h65_15,h65_16,h65_19,h65_20,h65_21,h65_22,h65_23,h65_24,h65_25,h65_9,hu65_7,hu65_8]
          ·rcases lt_or_ge (g/8) (1) with hu65_9|hu65_9
           ·linarith only[h65_16,hu65_8,hu65_9]
           ·rcases lt_or_ge ((r-e)/2) (3) with hu65_10|hu65_10
            ·linarith only[bad,h65_10,h65_12,h65_14,h65_15,h65_2,h65_20,h65_23,h65_25,h65_3,h65_6,h65_9,hu65_10,hu65_8,hu65_9]
            ·rcases lt_or_ge (g/4) (3) with hu65_11|hu65_11
             ·linarith only[bad,h65_0,h65_10,h65_14,h65_15,h65_2,h65_20,h65_25,h65_3,h65_5,h65_9,hu65_10,hu65_11,hu65_9]
             ·rcases lt_or_ge ((r-e)/2) (4) with hu65_12|hu65_12
              ·linarith only[bad,h65_10,h65_12,h65_14,h65_15,h65_16,h65_2,h65_20,h65_23,h65_24,h65_3,h65_6,h65_9,hu65_11,hu65_12]
              ·rcases lt_or_ge (g/8) (2) with hu65_13|hu65_13
               ·rcases lt_or_ge ((k-r+w)/1) (17) with hu65_14|hu65_14
                ·rcases lt_or_ge ((k-r+w)/2) (8) with hu65_16|hu65_16
                 ·rcases lt_or_ge r (9) with hu65_17|hu65_17
                  ·linarith only[bad,h65_10,h65_12,h65_14,h65_15,h65_16,h65_19,h65_2,h65_20,h65_21,h65_23,h65_3,h65_9,hu65_11,hu65_12,hu65_16,hu65_17]
                  ·linarith only[bad,h65_0,h65_14,h65_15,h65_16,h65_19,h65_2,h65_20,h65_21,h65_3,h65_6,h65_9,hu65_13,hu65_16,hu65_17]
                 ·linarith only[h65_21,hu65_14,hu65_16]
                ·linarith only[bad,h65_0,h65_1,h65_13,h65_15,h65_16,h65_19,h65_20,h65_22,h65_23,h65_24,h65_25,h65_9,hu65_13,hu65_14]
               ·linarith only[bad,h65_0,h65_12,h65_14,h65_15,h65_16,h65_2,h65_20,h65_23,h65_24,h65_25,h65_3,h65_9,hu65_13]
end ProximityPrize.SubmissionBinaryLower.T60
