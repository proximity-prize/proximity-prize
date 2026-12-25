import ProximityPrize.SubmissionBinaryLower.TThird60
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem fru3lo63 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y) (hb:g=0→u%4=3→-1≤y) :
  0≤50*k+34*r-14*e-20*w-30*g+140*i-42*b-98*v+18*(2*D)+5*(g-g%16)+32*y:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨yl,zy,yh,ys,yn⟩:=hp
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h65_0 : 0 ≤ i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_1 : 0 ≤ i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_4 : 0 ≤ 1-i-v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_6 : 0 ≤ 1-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_8 : 0 ≤ k+i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_11 : 0 ≤ r-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_17 : 0 ≤ (g/16) := by clear * - gd g0;omega
  have h65_18 : 0 ≤ g ∧ 0 ≤ -g := by clear * - gd g0;omega
  have h65_19 : 0 ≤ k-r+w-2*((k-r+w)/2) ∧ 0 ≤ 2*((k-r+w)/2)-k+r-w := by clear * - ord zd lo;omega
  have h65_20 : 0 ≤ D+1 := by clear * - ord zd lo;omega
  have h65_21 : 0 ≤ D ∨ 0 ≤ ((k-r+w)/2)-2*((k-r+w)/4)-1 ∧ 0 ≤ 2*((k-r+w)/4)+1-((k-r+w)/2) := by clear * - ord zd lo;omega
  have h65_22 : 0 ≤ y+2 := by clear * - yl;omega
  have h65_23 : 0 ≤ ((k-r+w)/2)-4*((k-r+w)/8) ∧ 0 ≤ 4*((k-r+w)/8)+3-((k-r+w)/2) := by clear * - ord zd lo yh;omega
  have h65_25 : 0 ≤ ((k-r+w)/2)-4*((k-r+w)/8)-1 ∨ 0 ≤ y := by clear * - ord zd lo zy hb g0;omega
  have h65_26 : 0 ≤ 4*((k-r+w)/8)+2-((k-r+w)/2) ∨ 0 ≤ y+1 := by clear * - ord zd lo zy hb g0;omega
  have h65_27 : 0 ≤ r+i-w := by clear * - wi zero z3 iv ii rn;omega
  have h65_29 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - wi zero z3 iv ii rn;omega
  have h65_30 : 0 ≤ -v ∨ 0 ≤ w ∨ 0 ≤ k+w-1 := by clear * - wi zero z3 iv ii rn;omega
  have h65_31 : 0 ≤ r-2*v := by clear * - wi zero z3 iv ii rn;omega
  have h65_32 : 0 ≤ 2*D+k-r+w ∨ 0 ≤ 2*D-k+r-w := by clear * - zl;omega
  have h65_33 : 0 ≤ w+2*k+3*i-e := by clear * - ord zd lo er zero ii ki en eu;omega
  have h65_34 : 0 ≤ w+2*k+3*i-3*v := by clear * - z3 so iv ii vn zero ki bn;omega
  by_contra! bad65
  have bad : 0 ≤ -1-(50*k+34*r-14*e-20*w-30*g+140*i-42*b-98*v+36*D+80*(g/16)+32*y) := by clear * - bad65;omega
  rcases h65_21 with h65_21|h65_21
  ·rcases h65_26 with h65_26|h65_26
   ·rcases h65_25 with h65_25|h65_25
    ·rcases lt_or_ge ((k-r+w)/8) (0) with hu65_3|hu65_3
     ·linarith only[bad,h65_1,h65_17,h65_18,h65_19,h65_21,h65_22,h65_26,h65_33,h65_34,h65_4,h65_8,h65_9,hu65_3]
     ·rcases h65_29 with h65_29|h65_29
      ·linarith only[bad,h65_0,h65_1,h65_11,h65_17,h65_18,h65_19,h65_21,h65_22,h65_25,h65_27,h65_29,hu65_3]
      ·linarith only[bad,h65_0,h65_1,h65_17,h65_18,h65_19,h65_21,h65_22,h65_25,h65_29,h65_31,h65_6,hu65_3]
    ·linarith only[bad,h65_0,h65_1,h65_11,h65_17,h65_18,h65_21,h65_25,h65_27,h65_31,h65_34,h65_9]
   ·rcases lt_or_ge ((k-r+w)/8) (0) with hu65_2|hu65_2
    ·linarith only[bad,h65_1,h65_11,h65_17,h65_18,h65_19,h65_21,h65_23,h65_26,h65_33,h65_34,h65_8,h65_9,hu65_2]
    ·rcases h65_25 with h65_25|h65_25
     ·linarith only[bad,h65_0,h65_1,h65_17,h65_18,h65_19,h65_21,h65_25,h65_26,h65_27,h65_31,h65_6,h65_9,hu65_2]
     ·linarith only[bad,h65_0,h65_1,h65_11,h65_17,h65_18,h65_21,h65_25,h65_27,h65_31,h65_34,h65_9]
  ·rcases h65_26 with h65_26|h65_26
   ·rcases lt_or_ge ((k-r+w)/8) (0) with hu65_3|hu65_3
    ·linarith only[bad,h65_1,h65_17,h65_18,h65_19,h65_20,h65_22,h65_26,h65_33,h65_34,h65_4,h65_8,h65_9,hu65_3]
    ·rcases lt_or_ge ((k-r+w)/4) (0) with hu65_4|hu65_4
     ·linarith only[h65_21,h65_23,hu65_3,hu65_4]
     ·rcases h65_29 with h65_29|h65_29
      ·linarith only[bad,h65_0,h65_1,h65_11,h65_17,h65_18,h65_19,h65_20,h65_21,h65_22,h65_27,h65_29,hu65_4]
      ·linarith only[bad,h65_0,h65_1,h65_17,h65_18,h65_19,h65_20,h65_21,h65_22,h65_29,h65_31,h65_6,hu65_4]
   ·rcases h65_32 with h65_32|h65_32
    ·rcases lt_or_ge ((k-r+w)/4) (0) with hu65_3|hu65_3
     ·linarith only[bad,h65_1,h65_11,h65_17,h65_18,h65_19,h65_21,h65_26,h65_32,h65_33,h65_34,h65_8,h65_9,hu65_3]
     ·rcases h65_29 with h65_29|h65_29
      ·linarith only[bad,h65_0,h65_1,h65_11,h65_17,h65_18,h65_19,h65_21,h65_26,h65_27,h65_29,h65_32,hu65_3]
      ·linarith only[bad,h65_0,h65_1,h65_17,h65_18,h65_19,h65_21,h65_26,h65_29,h65_31,h65_32,h65_6,hu65_3]
    ·rcases lt_or_ge ((k-r+w)/4) (0) with hu65_3|hu65_3
     ·rcases h65_30 with h65_30|h65_30|h65_30
      ·linarith only[bad,h65_1,h65_17,h65_18,h65_19,h65_21,h65_26,h65_30,h65_32,h65_33,h65_8,hu65_3]
      ·linarith only[bad,h65_1,h65_17,h65_18,h65_19,h65_21,h65_26,h65_30,h65_32,h65_33,h65_8,h65_9,hu65_3]
      ·linarith only[bad,h65_0,h65_1,h65_17,h65_18,h65_19,h65_21,h65_26,h65_30,h65_32,h65_34,h65_6,h65_9,hu65_3]
     ·linarith only[bad,h65_0,h65_1,h65_11,h65_17,h65_18,h65_19,h65_21,h65_26,h65_27,h65_31,h65_32,h65_9,hu65_3]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h65_0 : 0 ≤ i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_1 : 0 ≤ i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_2 : 0 ≤ b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_3 : 0 ≤ v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_4 : 0 ≤ 1-i-v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_5 : 0 ≤ e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_6 : 0 ≤ 1-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_8 : 0 ≤ k+i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_10 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ 2*((r-e)/2)-r+e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_13 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
  have h65_15 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 8*(g/8)-g := by clear * - gd ge;omega
  have h65_16 : 0 ≤ (g/8)-2*(g/16) ∧ 0 ≤ 1+2*(g/16)-(g/8) := by clear * - gd ge;omega
  have h65_17 : 0 ≤ (g/16) := by clear * - gd ge;omega
  have h65_18 : 0 ≤ (g/8)-1 := by clear * - gd ge;omega
  have h65_19 : 0 ≤ k-r+w-2*((k-r+w)/2) ∧ 0 ≤ 2*((k-r+w)/2)-k+r-w := by clear * - ord zd lo;omega
  have h65_20 : 0 ≤ D+1 := by clear * - ord zd lo;omega
  have h65_21 : 0 ≤ D ∨ 0 ≤ ((k-r+w)/2)-2*((k-r+w)/4)-1 ∧ 0 ≤ 2*((k-r+w)/4)+1-((k-r+w)/2) := by clear * - ord zd lo;omega
  have h65_22 : 0 ≤ y+2 := by clear * - yl;omega
  have h65_23 : 0 ≤ ((k-r+w)/2)-4*((k-r+w)/8) ∧ 0 ≤ 4*((k-r+w)/8)+3-((k-r+w)/2) := by clear * - ord zd lo yh;omega
  have h65_24 : 0 ≤ ((k-r+w)/2)-4*((k-r+w)/8)-1 ∨ 0 ≤ y+1 := by clear * - ord zd lo yh;omega
  have h65_25 : 0 ≤ (g/8)-2 ∨ 0 ≤ -((k-r+w)/2) ∨ 0 ≤ y ∨ 0 ≤ ((k-r+w)/2)-4*((k-r+w)/8)-2 ∨ 0 ≤ 4*((k-r+w)/8)-((k-r+w)/2) := by clear * - ord zd lo ys gd zz ge;omega
  have h65_26 : 0 ≤ e-v := by clear * - ve vn iv ii en;omega
  have h65_27 : 0 ≤ r-g := by clear * - gr far fd wf wc;omega
  have h65_28 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by clear * - gr far fd wf wc;omega
  have h65_30 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ 2*g+a-r-w := by clear * - gr far fd wf wc;omega
  by_contra! bad65
  have bad : 0 ≤ -1-(50*k+34*r-14*e-20*w-30*g+140*i-42*b-98*v+36*D+80*(g/16)+32*y) := by clear * - bad65;omega
  rcases h65_28 with h65_28|h65_28
  ·rcases lt_or_ge ((k-r+w)/8) (0) with hu65_1|hu65_1
   ·linarith only[bad,h65_0,h65_1,h65_15,h65_17,h65_18,h65_19,h65_20,h65_22,h65_23,h65_28,h65_3,h65_6,h65_9,hu65_1]
   ·rcases h65_21 with h65_21|h65_21
    ·rcases lt_or_ge ((r-e)/2) (4) with hu65_3|hu65_3
     ·linarith only[h65_10,h65_15,h65_18,h65_27,h65_6,hu65_3]
     ·linarith only[bad,h65_0,h65_1,h65_10,h65_15,h65_16,h65_21,h65_22,h65_27,h65_28,h65_3,h65_9,hu65_3]
    ·rcases h65_24 with h65_24|h65_24
     ·rcases h65_25 with h65_25|h65_25|h65_25|h65_25|h65_25
      ·linarith only[bad,h65_0,h65_1,h65_15,h65_16,h65_20,h65_22,h65_25,h65_27,h65_28,h65_3,h65_6,h65_9]
      ·linarith only[h65_24,h65_25,hu65_1]
      ·linarith only[bad,h65_0,h65_1,h65_15,h65_17,h65_18,h65_20,h65_25,h65_27,h65_28,h65_3,h65_6,h65_9]
      ·rcases lt_or_ge ((k-r+w)/4) (1) with hu65_5|hu65_5
       ·linarith only[h65_21,h65_25,hu65_1,hu65_5]
       ·rcases lt_or_ge (g/8) (2) with hu65_7|hu65_7
        ·rcases lt_or_ge k (5) with hu65_8|hu65_8
         ·linarith only[bad,h65_15,h65_17,h65_18,h65_19,h65_2,h65_20,h65_21,h65_22,h65_27,h65_3,h65_6,h65_9,hu65_5,hu65_8]
         ·rcases h65_30 with h65_30|h65_30
          ·rcases lt_or_ge e (1) with hu65_10|hu65_10
           ·linarith only[bad,h65_0,h65_1,h65_15,h65_16,h65_19,h65_20,h65_21,h65_22,h65_26,h65_28,h65_30,hu65_10,hu65_5,hu65_7]
           ·rcases lt_or_ge v (1) with hu65_11|hu65_11
            ·linarith only[bad,h65_0,h65_1,h65_15,h65_16,h65_19,h65_20,h65_21,h65_22,h65_28,h65_30,h65_6,hu65_11,hu65_5,hu65_7]
            ·rcases lt_or_ge ((r-e)/2) (4) with hu65_12|hu65_12
             ·linarith only[h65_10,h65_15,h65_18,h65_27,h65_6,hu65_12]
             ·rcases lt_or_ge k (7) with hu65_13|hu65_13
              ·linarith only[h65_10,h65_19,h65_2,h65_21,h65_4,h65_9,hu65_10,hu65_11,hu65_12,hu65_13,hu65_5]
              ·linarith only[bad,h65_0,h65_1,h65_10,h65_15,h65_16,h65_20,h65_22,h65_30,h65_4,hu65_12,hu65_13,hu65_7]
          ·rcases lt_or_ge (a/2) (1) with hu65_10|hu65_10
           ·rcases lt_or_ge ((r-e)/2) (4) with hu65_11|hu65_11
            ·linarith only[h65_10,h65_15,h65_18,h65_27,h65_6,hu65_11]
            ·linarith only[bad,h65_0,h65_1,h65_10,h65_13,h65_15,h65_16,h65_19,h65_20,h65_21,h65_22,h65_26,h65_30,hu65_10,hu65_11,hu65_5,hu65_7,hu65_8]
           ·rcases lt_or_ge ((r-e)/2) (5) with hu65_13|hu65_13
            ·rcases lt_or_ge e (1) with hu65_14|hu65_14
             ·rcases lt_or_ge ((k-r+w)/8) (1) with hu65_15|hu65_15
              ·linarith only[h65_10,h65_13,h65_15,h65_18,h65_19,h65_23,h65_30,hu65_10,hu65_13,hu65_14,hu65_15,hu65_8]
              ·rcases lt_or_ge ((k-r+w)/4) (3) with hu65_16|hu65_16
               ·linarith only[h65_21,h65_25,hu65_15,hu65_16]
               ·linarith only[bad,h65_0,h65_1,h65_15,h65_17,h65_18,h65_19,h65_20,h65_21,h65_22,h65_26,h65_27,h65_9,hu65_14,hu65_16]
             ·rcases lt_or_ge ((r-e)/2) (4) with hu65_15|hu65_15
              ·linarith only[h65_10,h65_15,h65_18,h65_27,h65_6,hu65_15]
              ·rcases lt_or_ge v (1) with hu65_16|hu65_16
               ·linarith only[bad,h65_0,h65_1,h65_10,h65_15,h65_16,h65_20,h65_22,h65_9,hu65_14,hu65_15,hu65_16,hu65_7,hu65_8]
               ·rcases lt_or_ge ((k-r+w)/8) (1) with hu65_17|hu65_17
                ·linarith only[bad,h65_0,h65_1,h65_13,h65_15,h65_16,h65_18,h65_19,h65_20,h65_22,h65_23,h65_30,h65_6,h65_9,hu65_10,hu65_16,hu65_17]
                ·linarith only[bad,h65_0,h65_1,h65_10,h65_15,h65_16,h65_19,h65_20,h65_22,h65_25,h65_26,h65_9,hu65_14,hu65_15,hu65_17,hu65_7]
            ·linarith only[bad,h65_0,h65_1,h65_10,h65_15,h65_16,h65_19,h65_20,h65_21,h65_22,h65_26,h65_5,h65_9,hu65_13,hu65_5,hu65_7]
        ·linarith only[bad,h65_0,h65_1,h65_15,h65_16,h65_20,h65_22,h65_27,h65_28,h65_3,h65_6,h65_9,hu65_7]
      ·linarith only[h65_24,h65_25]
     ·rcases lt_or_ge ((r-e)/2) (4) with hu65_4|hu65_4
      ·linarith only[h65_10,h65_15,h65_18,h65_27,h65_6,hu65_4]
      ·linarith only[bad,h65_0,h65_1,h65_10,h65_15,h65_16,h65_20,h65_24,h65_27,h65_28,h65_3,h65_9,hu65_4]
  ·linarith only[bad,h65_0,h65_1,h65_15,h65_17,h65_18,h65_20,h65_22,h65_26,h65_28,h65_6,h65_8,h65_9]
 ·have h65_0 : 0 ≤ i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_1 : 0 ≤ i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_3 : 0 ≤ v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_4 : 0 ≤ 1-i-v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_6 : 0 ≤ 1-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_8 : 0 ≤ k+i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_10 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ 2*((r-e)/2)-r+e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_11 : 0 ≤ r-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_12 : 0 ≤ a := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_15 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 8*(g/8)-g := by clear * - gd ge;omega
  have h65_16 : 0 ≤ (g/8)-2*(g/16) ∧ 0 ≤ 1+2*(g/16)-(g/8) := by clear * - gd ge;omega
  have h65_17 : 0 ≤ (g/16) := by clear * - gd ge;omega
  have h65_18 : 0 ≤ (g/8)-1 := by clear * - gd ge;omega
  have h65_25 : 0 ≤ y+2-n := by clear * - yn un np;omega
  have h65_26 : 0 ≤ 3-n ∨ 0 ≤ y-3 := by clear * - yn un np;omega
  have h65_27 : 0 ≤ e-v := by clear * - ve vn iv ii en;omega
  have h65_28 : 0 ≤ k-r+w ∧ 0 ≤ r-w-k := by clear * - kn np vr ve er ii vn iv rn;omega
  have h65_29 : 0 ≤ n-1 := by clear * - kn np vr ve er ii vn iv rn;omega
  have h65_30 : 0 ≤ r-3*v := by clear * - kn np vr ve er ii vn iv rn;omega
  have h65_31 : 0 ≤ 2*n-a-2*g+w+r ∨ 0 ≤ 4*n-2*g+r+i := by clear * - nv0;omega
  have h65_32 : 0 ≤ 2*D-g+r+i := by clear * - lg;omega
  by_contra! bad65
  have bad : 0 ≤ -1-(50*k+34*r-14*e-20*w-30*g+140*i-42*b-98*v+36*D+80*(g/16)+32*y) := by clear * - bad65;omega
  rcases h65_31 with h65_31|h65_31
  ·linarith only[bad,h65_0,h65_1,h65_12,h65_15,h65_17,h65_18,h65_25,h65_28,h65_29,h65_3,h65_31,h65_32,h65_6,h65_9]
  ·rcases lt_or_ge ((r-e)/2) (2) with hu65_2|hu65_2
   ·rcases h65_26 with h65_26|h65_26
    ·linarith only[bad,h65_1,h65_10,h65_15,h65_17,h65_18,h65_25,h65_26,h65_28,h65_31,h65_32,h65_4,h65_6,h65_9,hu65_2]
    ·rcases lt_or_ge (g/16) (1) with hu65_4|hu65_4
     ·linarith only[bad,h65_0,h65_1,h65_11,h65_15,h65_16,h65_26,h65_28,h65_30,h65_32,h65_8,h65_9,hu65_4]
     ·linarith only[bad,h65_0,h65_1,h65_11,h65_25,h65_26,h65_28,h65_30,h65_31,h65_32,h65_6,h65_9,hu65_4]
   ·linarith only[bad,h65_0,h65_1,h65_10,h65_15,h65_16,h65_18,h65_25,h65_27,h65_28,h65_31,h65_32,h65_6,h65_9,hu65_2]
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
  have h65_15 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 8*(g/8)-g := by clear * - gd ge;omega
  have h65_16 : 0 ≤ (g/8)-2*(g/16) ∧ 0 ≤ 1+2*(g/16)-(g/8) := by clear * - gd ge;omega
  have h65_17 : 0 ≤ (g/16) := by clear * - gd ge;omega
  have h65_18 : 0 ≤ (g/8)-1 := by clear * - gd ge;omega
  have h65_19 : 0 ≤ k-r+w-2*((k-r+w)/2) ∧ 0 ≤ 2*((k-r+w)/2)-k+r-w := by clear * - ord zd lo;omega
  have h65_20 : 0 ≤ D+1 := by clear * - ord zd lo;omega
  have h65_21 : 0 ≤ D ∨ 0 ≤ ((k-r+w)/2)-2*((k-r+w)/4)-1 ∧ 0 ≤ 2*((k-r+w)/4)+1-((k-r+w)/2) := by clear * - ord zd lo;omega
  have h65_22 : 0 ≤ y+2 := by clear * - yl;omega
  have h65_23 : 0 ≤ ((k-r+w)/2)-4*((k-r+w)/8) ∧ 0 ≤ 4*((k-r+w)/8)+3-((k-r+w)/2) := by clear * - ord zd lo yh;omega
  have h65_24 : 0 ≤ ((k-r+w)/2)-4*((k-r+w)/8)-1 ∨ 0 ≤ y+1 := by clear * - ord zd lo yh;omega
  have h65_25 : 0 ≤ (g/8)-2 ∨ 0 ≤ -((k-r+w)/2) ∨ 0 ≤ y ∨ 0 ≤ ((k-r+w)/2)-4*((k-r+w)/8)-2 ∨ 0 ≤ 4*((k-r+w)/8)-((k-r+w)/2) := by clear * - ord zd lo ys gd zz ge;omega
  have h65_26 : 0 ≤ e-v := by clear * - ve vn iv ii en;omega
  have h65_27 : 0 ≤ w-2*g-a+r ∧ 0 ≤ 2*g+a-r-w := by clear * - wm wv wp va iv ii;omega
  have h65_28 : 0 ≤ 2*r+i-4*v-w := by clear * - wm wv wp va iv ii;omega
  have h65_29 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wm wv wp va iv ii;omega
  have h65_30 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - wm wv wp va iv ii;omega
  by_contra! bad65
  have bad : 0 ≤ -1-(50*k+34*r-14*e-20*w-30*g+140*i-42*b-98*v+36*D+80*(g/16)+32*y) := by clear * - bad65;omega
  rcases h65_21 with h65_21|h65_21
  ·rcases lt_or_ge ((k-r+w)/8) (1) with hu65_1|hu65_1
   ·rcases lt_or_ge i (1) with hu65_2|hu65_2
    ·rcases lt_or_ge ((r-e)/2) (4) with hu65_3|hu65_3
     ·linarith only[h65_10,h65_12,h65_15,h65_18,h65_19,h65_2,h65_23,h65_27,h65_3,h65_6,h65_9,hu65_1,hu65_2,hu65_3]
     ·rcases lt_or_ge k (5) with hu65_4|hu65_4
      ·linarith only[bad,h65_0,h65_1,h65_10,h65_12,h65_15,h65_16,h65_21,h65_22,h65_27,h65_3,h65_5,h65_9,hu65_3,hu65_4]
      ·linarith only[bad,h65_0,h65_1,h65_10,h65_12,h65_15,h65_16,h65_19,h65_21,h65_22,h65_23,h65_27,h65_3,h65_9,hu65_1,hu65_3,hu65_4]
    ·linarith only[bad,h65_1,h65_12,h65_15,h65_17,h65_18,h65_19,h65_21,h65_22,h65_23,h65_27,h65_3,h65_6,h65_9,hu65_1,hu65_2]
   ·rcases h65_24 with h65_24|h65_24
    ·rcases lt_or_ge (a/2) (1) with hu65_3|hu65_3
     ·rcases lt_or_ge ((k-r+w)/8) (2) with hu65_4|hu65_4
      ·rcases lt_or_ge ((k-r+w)/2) (6) with hu65_5|hu65_5
       ·rcases lt_or_ge (g/16) (1) with hu65_6|hu65_6
        ·rcases lt_or_ge w (12) with hu65_7|hu65_7
         ·rcases h65_25 with h65_25|h65_25|h65_25|h65_25|h65_25
          ·linarith only[bad,h65_0,h65_1,h65_12,h65_15,h65_16,h65_19,h65_21,h65_22,h65_24,h65_25,h65_27,h65_6,h65_9,hu65_1,hu65_7]
          ·linarith only[h65_24,h65_25,hu65_1]
          ·rcases lt_or_ge r (6) with hu65_9|hu65_9
           ·linarith only[bad,h65_12,h65_15,h65_16,h65_18,h65_19,h65_2,h65_21,h65_25,h65_27,h65_3,h65_6,h65_9,hu65_5,hu65_9]
           ·linarith only[bad,h65_0,h65_1,h65_12,h65_15,h65_16,h65_19,h65_21,h65_24,h65_25,h65_27,h65_6,h65_9,hu65_1,hu65_6,hu65_9]
          ·linarith only[h65_25,hu65_1,hu65_5]
          ·linarith only[h65_24,h65_25]
         ·linarith only[bad,h65_13,h65_15,h65_16,h65_19,h65_2,h65_21,h65_22,h65_27,h65_3,h65_6,h65_9,hu65_3,hu65_5,hu65_6,hu65_7]
        ·linarith only[bad,h65_0,h65_1,h65_12,h65_15,h65_16,h65_19,h65_21,h65_22,h65_27,h65_3,h65_6,h65_9,hu65_5,hu65_6]
       ·rcases lt_or_ge ((r-e)/2) (3) with hu65_6|hu65_6
        ·linarith only[bad,h65_1,h65_10,h65_12,h65_15,h65_16,h65_18,h65_19,h65_21,h65_22,h65_27,h65_28,h65_3,h65_6,hu65_5,hu65_6]
        ·rcases lt_or_ge (g/16) (1) with hu65_7|hu65_7
         ·linarith only[bad,h65_0,h65_1,h65_10,h65_13,h65_15,h65_16,h65_19,h65_21,h65_22,h65_26,h65_27,h65_5,hu65_3,hu65_5,hu65_6,hu65_7]
         ·linarith only[bad,h65_0,h65_1,h65_12,h65_15,h65_16,h65_19,h65_21,h65_22,h65_23,h65_27,h65_3,h65_6,h65_9,hu65_4,hu65_7]
      ·rcases lt_or_ge (g/8) (2) with hu65_5|hu65_5
       ·linarith only[bad,h65_0,h65_1,h65_15,h65_16,h65_19,h65_21,h65_22,h65_24,h65_26,h65_28,h65_29,hu65_4,hu65_5]
       ·rcases lt_or_ge (g/16) (1) with hu65_6|hu65_6
        ·linarith only[h65_16,hu65_5,hu65_6]
        ·rcases lt_or_ge ((k-r+w)/2) (11) with hu65_7|hu65_7
         ·linarith only[bad,h65_0,h65_1,h65_12,h65_15,h65_19,h65_21,h65_22,h65_27,h65_3,h65_6,h65_9,hu65_5,hu65_6,hu65_7]
         ·rcases lt_or_ge g (17) with hu65_8|hu65_8
          ·linarith only[bad,h65_0,h65_1,h65_19,h65_21,h65_22,h65_28,h65_29,h65_3,h65_9,hu65_6,hu65_7,hu65_8]
          ·rcases lt_or_ge k (12) with hu65_9|hu65_9
           ·linarith only[bad,h65_12,h65_2,h65_21,h65_22,h65_27,h65_28,h65_3,h65_6,h65_9,hu65_6,hu65_8,hu65_9]
           ·rcases lt_or_ge ((r-e)/2) (6) with hu65_10|hu65_10
            ·linarith only[bad,h65_0,h65_1,h65_10,h65_12,h65_21,h65_22,h65_27,h65_28,h65_29,h65_6,hu65_10,hu65_6,hu65_9]
            ·rcases lt_or_ge (g/8) (3) with hu65_11|hu65_11
             ·linarith only[bad,h65_0,h65_1,h65_10,h65_15,h65_21,h65_22,h65_26,h65_28,h65_9,hu65_10,hu65_11,hu65_6,hu65_9]
             ·rcases lt_or_ge ((r-e)/2) (8) with hu65_12|hu65_12
              ·linarith only[bad,h65_1,h65_10,h65_12,h65_15,h65_21,h65_22,h65_27,h65_28,h65_3,h65_6,h65_9,hu65_11,hu65_12,hu65_6]
              ·rcases lt_or_ge (g/16) (2) with hu65_13|hu65_13
               ·linarith only[bad,h65_0,h65_1,h65_10,h65_12,h65_15,h65_16,h65_21,h65_22,h65_27,h65_28,h65_3,h65_9,hu65_12,hu65_13]
               ·linarith only[bad,h65_0,h65_1,h65_12,h65_15,h65_16,h65_21,h65_22,h65_27,h65_29,h65_3,h65_6,h65_9,hu65_13]
     ·rcases h65_30 with h65_30|h65_30
      ·rcases lt_or_ge w (12) with hu65_5|hu65_5
       ·linarith only[bad,h65_0,h65_1,h65_13,h65_15,h65_17,h65_18,h65_19,h65_21,h65_22,h65_24,h65_27,h65_30,h65_6,hu65_1,hu65_3,hu65_5]
       ·rcases lt_or_ge ((r-e)/2) (3) with hu65_6|hu65_6
        ·linarith only[h65_10,h65_13,h65_27,h65_29,h65_3,h65_4,h65_6,hu65_3,hu65_5,hu65_6]
        ·rcases lt_or_ge k (6) with hu65_7|hu65_7
         ·linarith only[bad,h65_10,h65_13,h65_15,h65_16,h65_2,h65_21,h65_22,h65_27,h65_3,h65_5,h65_9,hu65_3,hu65_5,hu65_6,hu65_7]
         ·rcases lt_or_ge (g/16) (1) with hu65_8|hu65_8
          ·rcases lt_or_ge ((k-r+w)/2) (6) with hu65_9|hu65_9
           ·linarith only[bad,h65_0,h65_1,h65_15,h65_16,h65_19,h65_21,h65_22,h65_6,h65_9,hu65_5,hu65_7,hu65_8,hu65_9]
           ·linarith only[bad,h65_1,h65_13,h65_15,h65_16,h65_19,h65_21,h65_22,h65_26,h65_27,h65_29,h65_30,hu65_3,hu65_5,hu65_8,hu65_9]
          ·linarith only[bad,h65_0,h65_1,h65_13,h65_15,h65_16,h65_21,h65_22,h65_27,h65_29,h65_3,h65_6,h65_9,hu65_3,hu65_8]
      ·linarith only[h65_13,h65_30,hu65_3]
    ·rcases lt_or_ge (a/2) (1) with hu65_3|hu65_3
     ·rcases lt_or_ge ((k-r+w)/8) (2) with hu65_4|hu65_4
      ·rcases lt_or_ge k (5) with hu65_5|hu65_5
       ·linarith only[bad,h65_12,h65_15,h65_17,h65_18,h65_2,h65_21,h65_24,h65_27,h65_28,h65_3,h65_6,h65_9,hu65_5]
       ·rcases lt_or_ge (g/16) (1) with hu65_6|hu65_6
        ·rcases lt_or_ge ((r-e)/2) (3) with hu65_7|hu65_7
         ·linarith only[bad,h65_1,h65_10,h65_12,h65_15,h65_17,h65_18,h65_21,h65_24,h65_27,h65_28,h65_3,h65_6,hu65_5,hu65_7]
         ·rcases lt_or_ge ((r-e)/2) (4) with hu65_8|hu65_8
          ·rcases h65_25 with h65_25|h65_25|h65_25|h65_25|h65_25
           ·linarith only[bad,h65_10,h65_12,h65_15,h65_16,h65_19,h65_2,h65_21,h65_23,h65_24,h65_25,h65_27,h65_3,h65_6,h65_9,hu65_4,hu65_8]
           ·linarith only[h65_23,h65_25,hu65_1]
           ·linarith only[bad,h65_0,h65_1,h65_10,h65_12,h65_15,h65_16,h65_21,h65_25,h65_27,h65_3,h65_5,h65_9,hu65_6,hu65_7]
           ·linarith only[bad,h65_0,h65_1,h65_10,h65_13,h65_15,h65_16,h65_19,h65_21,h65_24,h65_25,h65_26,h65_27,h65_5,hu65_1,hu65_3,hu65_6,hu65_7]
           ·rcases h65_30 with h65_30|h65_30
            ·linarith only[bad,h65_0,h65_1,h65_10,h65_15,h65_16,h65_19,h65_21,h65_24,h65_25,h65_30,hu65_4,hu65_5,hu65_6,hu65_7]
            ·linarith only[bad,h65_0,h65_1,h65_10,h65_15,h65_16,h65_19,h65_21,h65_24,h65_25,h65_27,h65_3,h65_30,h65_9,hu65_4,hu65_5,hu65_7]
          ·linarith only[bad,h65_0,h65_1,h65_10,h65_12,h65_15,h65_16,h65_21,h65_24,h65_27,h65_3,h65_5,h65_9,hu65_6,hu65_8]
        ·linarith only[bad,h65_0,h65_1,h65_12,h65_15,h65_16,h65_19,h65_21,h65_23,h65_24,h65_27,h65_3,h65_6,h65_9,hu65_4,hu65_6]
      ·rcases lt_or_ge (g/16) (1) with hu65_5|hu65_5
       ·linarith only[bad,h65_0,h65_1,h65_15,h65_16,h65_19,h65_21,h65_23,h65_24,h65_26,h65_28,h65_29,hu65_4,hu65_5]
       ·linarith only[bad,h65_0,h65_1,h65_12,h65_15,h65_16,h65_21,h65_24,h65_27,h65_29,h65_3,h65_6,h65_9,hu65_5]
     ·rcases h65_30 with h65_30|h65_30
      ·rcases lt_or_ge ((k-r+w)/8) (2) with hu65_5|hu65_5
       ·rcases lt_or_ge ((k-r+w)/2) (6) with hu65_6|hu65_6
        ·linarith only[bad,h65_0,h65_1,h65_13,h65_15,h65_17,h65_18,h65_19,h65_21,h65_24,h65_27,h65_3,h65_6,h65_9,hu65_3,hu65_6]
        ·rcases lt_or_ge (g/16) (1) with hu65_7|hu65_7
         ·linarith only[bad,h65_0,h65_1,h65_13,h65_15,h65_16,h65_19,h65_21,h65_24,h65_26,h65_27,h65_29,h65_30,hu65_3,hu65_6,hu65_7]
         ·linarith only[bad,h65_0,h65_1,h65_13,h65_19,h65_21,h65_23,h65_24,h65_27,h65_29,h65_3,h65_6,h65_9,hu65_3,hu65_5,hu65_7]
       ·linarith only[bad,h65_0,h65_1,h65_13,h65_15,h65_16,h65_19,h65_21,h65_23,h65_24,h65_27,h65_29,h65_30,h65_6,h65_9,hu65_3,hu65_5]
      ·linarith only[h65_13,h65_30,hu65_3]
  ·rcases lt_or_ge ((k-r+w)/2) (7) with hu65_1|hu65_1
   ·rcases lt_or_ge (g/16) (1) with hu65_2|hu65_2
    ·rcases lt_or_ge ((r-e)/2) (5) with hu65_3|hu65_3
     ·rcases lt_or_ge ((k-r+w)/8) (0) with hu65_4|hu65_4
      ·linarith only[bad,h65_10,h65_12,h65_15,h65_17,h65_18,h65_19,h65_2,h65_20,h65_22,h65_23,h65_27,h65_3,h65_6,h65_9,hu65_3,hu65_4]
      ·rcases lt_or_ge ((k-r+w)/8) (2) with hu65_5|hu65_5
       ·rcases h65_24 with h65_24|h65_24
        ·rcases lt_or_ge ((k-r+w)/4) (1) with hu65_7|hu65_7
         ·rcases h65_25 with h65_25|h65_25|h65_25|h65_25|h65_25
          ·linarith only[bad,h65_10,h65_12,h65_15,h65_16,h65_19,h65_2,h65_20,h65_21,h65_22,h65_25,h65_27,h65_3,h65_6,h65_9,hu65_3,hu65_7]
          ·linarith only[h65_24,h65_25,hu65_4]
          ·linarith only[bad,h65_0,h65_1,h65_12,h65_15,h65_17,h65_18,h65_19,h65_20,h65_21,h65_25,h65_27,h65_3,h65_6,h65_9,hu65_7]
          ·linarith only[h65_21,h65_25,hu65_4,hu65_7]
          ·linarith only[h65_24,h65_25]
         ·rcases lt_or_ge ((k-r+w)/4) (3) with hu65_8|hu65_8
          ·rcases lt_or_ge ((r-e)/2) (4) with hu65_9|hu65_9
           ·rcases lt_or_ge ((k-r+w)/2) (5) with hu65_10|hu65_10
            ·rcases lt_or_ge ((k-r+w)/4) (2) with hu65_11|hu65_11
             ·rcases lt_or_ge i (1) with hu65_12|hu65_12
              ·linarith only[h65_10,h65_12,h65_15,h65_18,h65_19,h65_2,h65_21,h65_27,h65_3,h65_6,h65_9,hu65_11,hu65_12,hu65_9]
              ·rcases lt_or_ge k (4) with hu65_13|hu65_13
               ·linarith only[h65_12,h65_15,h65_18,h65_19,h65_2,h65_21,h65_27,h65_3,h65_4,h65_9,hu65_13,hu65_7]
               ·linarith only[bad,h65_1,h65_10,h65_12,h65_15,h65_16,h65_19,h65_20,h65_21,h65_22,h65_27,h65_4,h65_6,hu65_11,hu65_12,hu65_13,hu65_9]
             ·linarith only[h65_21,hu65_10,hu65_11]
            ·rcases lt_or_ge ((k-r+w)/8) (1) with hu65_11|hu65_11
             ·linarith only[h65_23,hu65_10,hu65_11]
             ·rcases h65_25 with h65_25|h65_25|h65_25|h65_25|h65_25
              ·linarith only[h65_10,h65_12,h65_15,h65_19,h65_2,h65_21,h65_25,h65_27,h65_3,h65_4,h65_6,h65_9,hu65_8,hu65_9]
              ·linarith only[h65_25,hu65_10]
              ·rcases lt_or_ge ((r-e)/2) (3) with hu65_13|hu65_13
               ·linarith only[bad,h65_10,h65_12,h65_15,h65_17,h65_18,h65_19,h65_2,h65_20,h65_21,h65_25,h65_27,h65_3,h65_6,h65_9,hu65_13,hu65_8]
               ·rcases lt_or_ge (a/2) (1) with hu65_14|hu65_14
                ·rcases lt_or_ge w (11) with hu65_15|hu65_15
                 ·linarith only[bad,h65_0,h65_1,h65_10,h65_15,h65_16,h65_19,h65_20,h65_25,h65_26,h65_9,hu65_10,hu65_13,hu65_15,hu65_2]
                 ·linarith only[bad,h65_10,h65_13,h65_15,h65_16,h65_19,h65_2,h65_20,h65_21,h65_25,h65_27,h65_3,h65_9,hu65_13,hu65_14,hu65_15,hu65_2,hu65_8]
                ·linarith only[bad,h65_0,h65_1,h65_10,h65_13,h65_15,h65_16,h65_18,h65_19,h65_20,h65_21,h65_25,h65_27,h65_3,h65_9,hu65_13,hu65_14,hu65_8]
              ·linarith only[h65_21,h65_25,hu65_11,hu65_8]
              ·linarith only[h65_24,h65_25]
           ·rcases lt_or_ge (a/2) (1) with hu65_10|hu65_10
            ·linarith only[bad,h65_0,h65_1,h65_10,h65_13,h65_15,h65_16,h65_19,h65_20,h65_21,h65_22,h65_26,h65_27,h65_5,hu65_10,hu65_2,hu65_7,hu65_9]
            ·rcases h65_25 with h65_25|h65_25|h65_25|h65_25|h65_25
             ·linarith only[bad,h65_10,h65_13,h65_15,h65_16,h65_19,h65_2,h65_20,h65_21,h65_22,h65_25,h65_27,h65_3,h65_6,h65_9,hu65_10,hu65_3,hu65_8]
             ·linarith only[h65_21,h65_25,hu65_7]
             ·linarith only[bad,h65_0,h65_1,h65_10,h65_13,h65_15,h65_16,h65_19,h65_20,h65_21,h65_25,h65_27,h65_3,h65_5,h65_9,hu65_10,hu65_8,hu65_9]
             ·rcases lt_or_ge ((k-r+w)/8) (1) with hu65_12|hu65_12
              ·rcases lt_or_ge r (9) with hu65_13|hu65_13
               ·linarith only[bad,h65_10,h65_13,h65_15,h65_17,h65_18,h65_19,h65_2,h65_20,h65_22,h65_23,h65_27,h65_3,h65_9,hu65_10,hu65_12,hu65_13,hu65_9]
               ·rcases h65_30 with h65_30|h65_30
                ·linarith only[bad,h65_0,h65_1,h65_15,h65_16,h65_19,h65_20,h65_21,h65_22,h65_30,h65_6,h65_9,hu65_13,hu65_2,hu65_7]
                ·linarith only[h65_13,h65_30,hu65_10]
              ·linarith only[h65_21,h65_25,hu65_12,hu65_8]
             ·linarith only[h65_24,h65_25]
          ·linarith only[h65_21,hu65_1,hu65_8]
        ·rcases lt_or_ge ((k-r+w)/4) (1) with hu65_7|hu65_7
         ·linarith only[bad,h65_0,h65_1,h65_12,h65_15,h65_17,h65_18,h65_19,h65_20,h65_21,h65_24,h65_27,h65_3,h65_6,h65_9,hu65_7]
         ·rcases lt_or_ge ((k-r+w)/4) (3) with hu65_8|hu65_8
          ·rcases lt_or_ge ((r-e)/2) (4) with hu65_10|hu65_10
           ·rcases lt_or_ge ((k-r+w)/2) (5) with hu65_11|hu65_11
            ·rcases lt_or_ge ((k-r+w)/4) (2) with hu65_12|hu65_12
             ·rcases lt_or_ge i (1) with hu65_13|hu65_13
              ·linarith only[h65_10,h65_12,h65_15,h65_18,h65_19,h65_2,h65_21,h65_27,h65_3,h65_6,h65_9,hu65_10,hu65_12,hu65_13]
              ·linarith only[bad,h65_1,h65_12,h65_15,h65_17,h65_18,h65_19,h65_20,h65_21,h65_24,h65_27,h65_3,h65_6,h65_9,hu65_12,hu65_13]
             ·linarith only[h65_21,hu65_11,hu65_12]
            ·rcases lt_or_ge ((k-r+w)/8) (1) with hu65_12|hu65_12
             ·linarith only[h65_23,hu65_11,hu65_12]
             ·rcases h65_25 with h65_25|h65_25|h65_25|h65_25|h65_25
              ·linarith only[h65_10,h65_12,h65_15,h65_19,h65_2,h65_21,h65_25,h65_27,h65_3,h65_4,h65_6,h65_9,hu65_10,hu65_8]
              ·linarith only[h65_25,hu65_11]
              ·rcases lt_or_ge ((r-e)/2) (3) with hu65_14|hu65_14
               ·linarith only[bad,h65_10,h65_12,h65_15,h65_17,h65_18,h65_19,h65_2,h65_20,h65_21,h65_25,h65_27,h65_3,h65_6,h65_9,hu65_14,hu65_8]
               ·rcases lt_or_ge (a/2) (1) with hu65_15|hu65_15
                ·rcases lt_or_ge w (11) with hu65_16|hu65_16
                 ·linarith only[bad,h65_0,h65_1,h65_10,h65_15,h65_16,h65_19,h65_20,h65_25,h65_26,h65_9,hu65_11,hu65_14,hu65_16,hu65_2]
                 ·linarith only[bad,h65_10,h65_13,h65_15,h65_16,h65_19,h65_2,h65_20,h65_21,h65_25,h65_27,h65_3,h65_9,hu65_14,hu65_15,hu65_16,hu65_2,hu65_8]
                ·linarith only[bad,h65_0,h65_1,h65_10,h65_13,h65_15,h65_16,h65_18,h65_19,h65_20,h65_21,h65_25,h65_27,h65_3,h65_9,hu65_14,hu65_15,hu65_8]
              ·linarith only[h65_21,h65_25,hu65_12,hu65_8]
              ·linarith only[h65_25,hu65_11,hu65_5]
           ·linarith only[bad,h65_0,h65_1,h65_10,h65_15,h65_16,h65_19,h65_20,h65_21,h65_24,h65_26,h65_5,h65_9,hu65_10,hu65_2,hu65_7]
          ·linarith only[h65_21,hu65_1,hu65_8]
       ·linarith only[h65_23,hu65_1,hu65_5]
     ·linarith only[bad,h65_0,h65_1,h65_10,h65_12,h65_15,h65_16,h65_20,h65_22,h65_27,h65_3,h65_5,h65_9,hu65_2,hu65_3]
    ·linarith only[bad,h65_0,h65_1,h65_12,h65_15,h65_16,h65_19,h65_20,h65_22,h65_27,h65_3,h65_6,h65_9,hu65_1,hu65_2]
   ·rcases lt_or_ge g (9) with hu65_3|hu65_3
    ·linarith only[bad,h65_0,h65_1,h65_15,h65_16,h65_19,h65_20,h65_22,h65_26,h65_28,h65_29,hu65_1,hu65_3]
    ·rcases lt_or_ge (g/8) (2) with hu65_4|hu65_4
     ·linarith only[h65_15,hu65_3,hu65_4]
     ·rcases lt_or_ge (g/16) (1) with hu65_5|hu65_5
      ·linarith only[h65_16,hu65_4,hu65_5]
      ·rcases lt_or_ge ((r-e)/2) (5) with hu65_6|hu65_6
       ·linarith only[h65_10,h65_12,h65_15,h65_27,h65_28,h65_3,h65_4,h65_6,hu65_4,hu65_6]
       ·rcases lt_or_ge r (11) with hu65_7|hu65_7
        ·linarith only[bad,h65_1,h65_10,h65_12,h65_15,h65_20,h65_22,h65_27,h65_28,h65_3,h65_9,hu65_4,hu65_5,hu65_6,hu65_7]
        ·rcases lt_or_ge w (20) with hu65_9|hu65_9
         ·linarith only[bad,h65_0,h65_1,h65_12,h65_15,h65_20,h65_22,h65_27,h65_3,h65_6,h65_9,hu65_4,hu65_5,hu65_9]
         ·rcases h65_24 with h65_24|h65_24
          ·rcases lt_or_ge ((k-r+w)/8) (3) with hu65_11|hu65_11
           ·rcases lt_or_ge ((r-e)/2) (6) with hu65_12|hu65_12
            ·rcases lt_or_ge g (17) with hu65_14|hu65_14
             ·rcases lt_or_ge ((k-r+w)/4) (5) with hu65_15|hu65_15
              ·linarith only[bad,h65_10,h65_12,h65_15,h65_19,h65_2,h65_20,h65_21,h65_22,h65_27,h65_3,h65_6,h65_9,hu65_12,hu65_15,hu65_4,hu65_5]
              ·rcases lt_or_ge k (12) with hu65_16|hu65_16
               ·linarith only[bad,h65_1,h65_10,h65_19,h65_20,h65_21,h65_22,h65_28,h65_29,hu65_12,hu65_14,hu65_15,hu65_16,hu65_5,hu65_7]
               ·linarith only[bad,h65_0,h65_1,h65_10,h65_19,h65_20,h65_21,h65_22,h65_28,h65_6,hu65_12,hu65_14,hu65_15,hu65_16,hu65_5]
             ·linarith only[bad,h65_10,h65_12,h65_19,h65_2,h65_20,h65_22,h65_23,h65_27,h65_3,h65_6,h65_9,hu65_11,hu65_12,hu65_14,hu65_5]
            ·rcases lt_or_ge (g/8) (3) with hu65_13|hu65_13
             ·linarith only[bad,h65_0,h65_1,h65_10,h65_12,h65_15,h65_20,h65_22,h65_27,h65_3,h65_5,h65_9,hu65_12,hu65_13,hu65_5]
             ·linarith only[bad,h65_0,h65_1,h65_12,h65_15,h65_16,h65_19,h65_20,h65_22,h65_23,h65_27,h65_3,h65_6,h65_9,hu65_11,hu65_13]
           ·rcases lt_or_ge (g/8) (3) with hu65_12|hu65_12
            ·linarith only[bad,h65_0,h65_1,h65_15,h65_19,h65_20,h65_22,h65_24,h65_26,h65_28,h65_29,hu65_11,hu65_12,hu65_5]
            ·rcases lt_or_ge ((r-e)/2) (8) with hu65_13|hu65_13
             ·linarith only[h65_10,h65_12,h65_15,h65_27,h65_28,h65_3,h65_4,h65_6,hu65_12,hu65_13]
             ·rcases lt_or_ge ((k-r+w)/2) (17) with hu65_14|hu65_14
              ·rcases lt_or_ge ((k-r+w)/4) (8) with hu65_15|hu65_15
               ·rcases lt_or_ge ((r-e)/2) (9) with hu65_17|hu65_17
                ·rcases lt_or_ge r (17) with hu65_18|hu65_18
                 ·linarith only[bad,h65_10,h65_12,h65_15,h65_16,h65_19,h65_2,h65_20,h65_21,h65_22,h65_27,h65_3,h65_9,hu65_12,hu65_13,hu65_15,hu65_18]
                 ·rcases lt_or_ge k (16) with hu65_20|hu65_20
                  ·linarith only[bad,h65_12,h65_15,h65_16,h65_2,h65_20,h65_22,h65_27,h65_3,h65_6,h65_9,hu65_12,hu65_18,hu65_20]
                  ·rcases h65_30 with h65_30|h65_30
                   ·linarith only[bad,h65_0,h65_1,h65_10,h65_12,h65_15,h65_16,h65_19,h65_20,h65_21,h65_22,h65_27,h65_30,h65_6,hu65_15,hu65_17,hu65_20]
                   ·linarith only[h65_10,h65_15,h65_19,h65_21,h65_27,h65_30,h65_6,hu65_12,hu65_15,hu65_17,hu65_20]
                ·linarith only[bad,h65_0,h65_1,h65_10,h65_12,h65_15,h65_16,h65_19,h65_20,h65_21,h65_22,h65_27,h65_3,h65_5,h65_9,hu65_15,hu65_17]
               ·linarith only[h65_21,hu65_14,hu65_15]
              ·rcases lt_or_ge (g/16) (2) with hu65_15|hu65_15
               ·linarith only[bad,h65_0,h65_1,h65_15,h65_16,h65_19,h65_20,h65_22,h65_26,h65_28,h65_29,hu65_14,hu65_15]
               ·linarith only[bad,h65_0,h65_1,h65_12,h65_15,h65_16,h65_20,h65_22,h65_27,h65_29,h65_3,h65_6,h65_9,hu65_15]
          ·rcases lt_or_ge a (1) with hu65_12|hu65_12
           ·rcases lt_or_ge (g/16) (2) with hu65_13|hu65_13
            ·rcases lt_or_ge ((r-e)/2) (6) with hu65_14|hu65_14
             ·rcases lt_or_ge ((k-r+w)/8) (3) with hu65_15|hu65_15
              ·rcases lt_or_ge ((k-r+w)/4) (5) with hu65_16|hu65_16
               ·linarith only[bad,h65_10,h65_12,h65_19,h65_2,h65_20,h65_21,h65_24,h65_27,h65_3,h65_6,h65_9,hu65_14,hu65_16,hu65_5,hu65_9]
               ·rcases lt_or_ge g (17) with hu65_17|hu65_17
                ·linarith only[bad,h65_0,h65_1,h65_19,h65_20,h65_21,h65_24,h65_27,h65_28,h65_6,hu65_12,hu65_16,hu65_17,hu65_5,hu65_7]
                ·linarith only[bad,h65_10,h65_12,h65_19,h65_2,h65_20,h65_23,h65_24,h65_27,h65_3,h65_6,h65_9,hu65_14,hu65_15,hu65_17,hu65_5]
              ·linarith only[bad,h65_1,h65_10,h65_12,h65_19,h65_20,h65_23,h65_24,h65_27,h65_28,h65_29,h65_3,h65_6,hu65_14,hu65_15,hu65_5]
             ·rcases lt_or_ge ((k-r+w)/4) (6) with hu65_15|hu65_15
              ·linarith only[bad,h65_0,h65_1,h65_10,h65_12,h65_19,h65_20,h65_21,h65_24,h65_27,h65_3,h65_6,h65_9,hu65_14,hu65_15,hu65_5]
              ·rcases lt_or_ge (g/8) (3) with hu65_16|hu65_16
               ·linarith only[bad,h65_0,h65_1,h65_15,h65_19,h65_20,h65_21,h65_24,h65_27,h65_28,h65_29,h65_5,hu65_12,hu65_15,hu65_16,hu65_5]
               ·rcases lt_or_ge ((k-r+w)/4) (8) with hu65_17|hu65_17
                ·linarith only[bad,h65_0,h65_1,h65_12,h65_15,h65_16,h65_19,h65_20,h65_21,h65_24,h65_27,h65_3,h65_6,h65_9,hu65_16,hu65_17]
                ·linarith only[bad,h65_0,h65_1,h65_15,h65_16,h65_19,h65_20,h65_21,h65_24,h65_27,h65_28,h65_29,h65_3,hu65_12,hu65_13,hu65_17]
            ·linarith only[bad,h65_0,h65_1,h65_12,h65_15,h65_16,h65_20,h65_24,h65_27,h65_29,h65_3,h65_6,h65_9,hu65_13]
           ·linarith only[bad,h65_0,h65_1,h65_15,h65_16,h65_20,h65_24,h65_27,h65_29,h65_3,h65_6,h65_9,hu65_12,hu65_5]
end ProximityPrize.SubmissionBinaryLower.T60
