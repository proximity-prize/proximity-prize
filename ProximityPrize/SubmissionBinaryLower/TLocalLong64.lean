import ProximityPrize.SubmissionBinaryLower.TThird60
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
theorem frll64 (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) :
  0≤16*k+16*r-8*e-3*w-16*g+40*i-38*v+16*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:(-2≤((2:ℤ)^l*D)∧(((2:ℤ)^l*D)<0 → (k-r+w)%4=2))∨(32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*((2:ℤ)^l*D))):=by
  by_cases h:l=1
  ·exact .inl (de.1 h)
  ·exact .inr (de.2 (by omega))
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have te2:((2:ℤ)^l*D)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*D:=dvd_mul_of_dvd_left he _
  omega
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·clear de gd zd hj hl lj; generalize (2:ℤ)^l*D=d at *
  have h65_0 : 0 ≤ i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_2 : 0 ≤ b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_4 : 0 ≤ 1-i-v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_6 : 0 ≤ 1-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_8 : 0 ≤ k+i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_11 : 0 ≤ r-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_18 : 0 ≤ g ∧ 0 ≤ -g := by clear * - dv16 g0;omega
  have h65_21 : 0 ≤ r+i-w := by clear * - wi zero z3 iv ii rn;omega
  have h65_22 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - wi zero z3 iv ii rn;omega
  have h65_23 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - wi zero z3 iv ii rn;omega
  have h65_25 : 0 ≤ r-2*v := by clear * - wi zero z3 iv ii rn;omega
  have h65_26 : 0 ≤ d+k-r+w ∨ 0 ≤ d-k+r-w := by clear * - zl;omega
  have h65_27 : 0 ≤ w+2*k+3*i-e := by clear * - te er zero ii ki en eu;omega
  have h65_28 : 0 ≤ w+2*k+3*i-3*v := by clear * - z3 so iv ii vn zero ki bn;omega
  by_contra! bad65
  have bad : 0 ≤ -1-(16*k+16*r-8*e-3*w-16*g+40*i-38*v+16*d) := by clear * - bad65;omega
  rcases h65_26 with h65_26|h65_26
  ·rcases h65_23 with h65_23|h65_23
   ·linarith only[bad,h65_0,h65_11,h65_18,h65_21,h65_23,h65_25,h65_26]
   ·linarith only[bad,h65_0,h65_18,h65_23,h65_25,h65_26,h65_6]
  ·rcases lt_or_ge v (1) with hu65_2|hu65_2
   ·rcases h65_22 with h65_22|h65_22
    ·linarith only[bad,h65_18,h65_22,h65_26,h65_27,h65_8,hu65_2]
    ·linarith only[bad,h65_18,h65_2,h65_22,h65_26,h65_27,h65_28,h65_9,hu65_2]
   ·linarith only[bad,h65_18,h65_2,h65_26,h65_28,h65_4,h65_6,h65_9,hu65_2]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·clear de gd zd hj hl lj; generalize (2:ℤ)^l*D=d at *
  have h65_0 : 0 ≤ i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_2 : 0 ≤ b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_4 : 0 ≤ 1-i-v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_6 : 0 ≤ 1-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_8 : 0 ≤ k+i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_10 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ 2*((r-e)/2)-r+e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_15 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 16*(g/16)-g := by clear * - dv16 ge;omega
  have h65_18 : 0 ≤ (g/16)-1 := by clear * - dv16 ge;omega
  have h65_20 : 0 ≤ d+2 ∨ 0 ≤ (g/16)-2*(g/32) ∧ 0 ≤ 2*(g/32)-(g/16) ∧ 0 ≤ ((k-r+w)/2)-2*((k-r+w)/4) ∧ 0 ≤ 2*((k-r+w)/4)-((k-r+w)/2) ∧ 0 ≤ 8*d+g := by clear * - dp te dv16 ge;omega
  have h65_22 : 0 ≤ e-v := by clear * - ve vn iv ii en;omega
  have h65_23 : 0 ≤ r-g := by clear * - gr far fd wf wc;omega
  have h65_24 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by clear * - gr far fd wf wc;omega
  by_contra! bad65
  have bad : 0 ≤ -1-(16*k+16*r-8*e-3*w-16*g+40*i-38*v+16*d) := by clear * - bad65;omega
  rcases lt_or_ge ((r-e)/2) (8) with hu65_0|hu65_0
  ·linarith only[h65_10,h65_15,h65_18,h65_23,h65_6,hu65_0]
  ·rcases h65_24 with h65_24|h65_24
   ·rcases h65_20 with h65_20|h65_20
    ·linarith only[bad,h65_0,h65_10,h65_2,h65_20,h65_22,h65_23,h65_24,h65_6,h65_9,hu65_0]
    ·linarith only[bad,h65_0,h65_10,h65_2,h65_20,h65_22,h65_23,h65_24,h65_6,h65_9,hu65_0]
   ·rcases h65_20 with h65_20|h65_20
    ·linarith only[bad,h65_0,h65_10,h65_2,h65_20,h65_22,h65_24,h65_6,h65_8,h65_9,hu65_0]
    ·linarith only[bad,h65_0,h65_10,h65_2,h65_20,h65_24,h65_4,h65_6,h65_8,h65_9,hu65_0]
 ·clear de gd zd hj hl lj; generalize (2:ℤ)^l*D=d at *
  change g-d≤r+i at lg
  have h65_2 : 0 ≤ b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_4 : 0 ≤ 1-i-v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_6 : 0 ≤ 1-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_11 : 0 ≤ r-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
  have h65_23 : 0 ≤ e-v := by clear * - ve vn iv ii en;omega
  have h65_24 : 0 ≤ d+r-g+i-e+2*i := by clear * - er te2 dv16 lg ii en eu;omega
  have h65_25 : 0 ≤ k-r+w ∧ 0 ≤ r-w-k := by clear * - kn np vr ve er ii vn iv rn;omega
  have h65_27 : 0 ≤ r-3*v := by clear * - kn np vr ve er ii vn iv rn;omega
  have h65_29 : 0 ≤ d-g+r+i := by clear * - lg;omega
  by_contra! bad65
  have bad : 0 ≤ -1-(16*k+16*r-8*e-3*w-16*g+40*i-38*v+16*d) := by clear * - bad65;omega
  rcases lt_or_ge i (1) with hu65_0|hu65_0
  ·linarith only[bad,h65_2,h65_23,h65_24,h65_25,h65_27,h65_29,h65_9,hu65_0]
  ·linarith only[bad,h65_11,h65_2,h65_25,h65_29,h65_4,h65_6,h65_9,hu65_0]
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 clear de gd zd hj hl lj; generalize (2:ℤ)^l*D=d at *
 have h65_0 : 0 ≤ i := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
 have h65_2 : 0 ≤ b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
 have h65_3 : 0 ≤ v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
 have h65_4 : 0 ≤ 1-i-v := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
 have h65_5 : 0 ≤ e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
 have h65_6 : 0 ≤ 1-e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
 have h65_9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
 have h65_10 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ 2*((r-e)/2)-r+e := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
 have h65_12 : 0 ≤ a := by clear * - ii bi bn vn iv en eu er rn ki so an;omega
 have h65_15 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 16*(g/16)-g := by clear * - dv16 ge;omega
 have h65_16 : 0 ≤ (g/16)-2*(g/32) ∧ 0 ≤ 1+2*(g/32)-(g/16) := by clear * - dv16 ge;omega
 have h65_18 : 0 ≤ (g/16)-1 := by clear * - dv16 ge;omega
 have h65_20 : 0 ≤ k-r+w-2*((k-r+w)/2) ∧ 0 ≤ 2*((k-r+w)/2)-k+r-w := by clear * - te;omega
 have h65_21 : 0 ≤ d+2 ∨ 0 ≤ (g/16)-2*(g/32) ∧ 0 ≤ 2*(g/32)-(g/16) ∧ 0 ≤ ((k-r+w)/2)-2*((k-r+w)/4) ∧ 0 ≤ 2*((k-r+w)/4)-((k-r+w)/2) ∧ 0 ≤ 8*d+g := by clear * - dp te dv16 ge;omega
 have h65_24 : 0 ≤ 24*d+g ∨ 0 ≤ -8*d-g ∧ 0 ≤ 8*d+g ∧ 0 ≤ 9*g-16*((k-r+w)/2) ∧ 0 ≤  (g/16)-3*((g/16)/3)-1 ∧ 0 ≤ 3*((g/16)/3)+2-(g/16) ∨ 0 ≤ -8*d-g ∧ 0 ≤ 8*d+g ∧ 0 ≤ 16*((k-r+w)/2)-11*g ∧ 0 ≤ (g/16)-3*((g/16)/3)-1 ∧ 0 ≤ 3*((g/16)/3)+2-(g/16) ∨ 0 ≤ -16*d-g ∧ 0 ≤ 16*d+g ∧ 0 ≤ 21*g-32*((k-r+w)/2) ∧ 0 ≤ (g/16)-3*((g/16)/3)-1 ∧ 0 ≤ 3*((g/16)/3)+2-(g/16) ∨ 0 ≤ -16*d-g ∧ 0 ≤ 16*d+g ∧ 0 ≤ 32*((k-r+w)/2)-23*g ∧ 0 ≤ (g/16)-3*((g/16)/3)-1 ∧ 0 ≤ 3*((g/16)/3)+2-(g/16) ∨ 0 ≤ d+2 ∧ 0 ≤ -2-d ∧ 0 ≤ 40-g ∧ 0 ≤ ((k-r+w)/2)-2*((k-r+w)/4)-1 ∧ 0 ≤ 2*((k-r+w)/4)+1-((k-r+w)/2) := by clear * - bl te dv16;omega
 have h65_25 : 0 ≤ e-v := by clear * - ve vn iv ii en;omega
 have h65_26 : 0 ≤ (r-2*(g/3))-r+2*(g/3) ∧ 0 ≤ r-2*(g/3)-(r-2*(g/3)) := by clear * - dv16;omega
 have h65_28 : 0 ≤ (k-2*(g/3))-k+2*(g/3) ∧ 0 ≤ k-2*(g/3)-(k-2*(g/3)) := by clear * - dv16;omega
 have h65_30 : 0 ≤ g-3*(g/3) ∧ 0 ≤ 3*(g/3)+2-g := by clear * - dv16;omega
 have h65_31 : 0 ≤ (g/3)-5*(g/16)-((g/16)/3) ∧ 0 ≤ 5*(g/16)+((g/16)/3)-(g/3) := by clear * - dv16;omega
 have h65_32 : 0 ≤ g-3*(g/3) ∧ 0 ≤ 3*(g/3)-g ∨ 0 ≤ 2*r-w+2*i-1 := by
  clear * - wm an ii vn wv er wp eu en
  by_cases hb:0 ≤ 2*r-w+2*i-1
  ·exact .inr hb
  have he:3*r=2*g:=by by_cases h:e=0 <;> omega
  have ht:g=3*(r/2):=by omega
  left;omega
 have h65_33 : 0 ≤ w-2*g-a+r ∧ 0 ≤ 2*g+a-r-w := by clear * - wm wv wp va iv ii;omega
 have h65_34 : 0 ≤ 2*r+i-4*v-w := by clear * - wm wv wp va iv ii;omega
 have h65_35 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wm wv wp va iv ii;omega
 by_contra! bad65
 have bad : 0 ≤ -1-(16*k+16*r-8*e-3*w-16*g+40*i-38*v+16*d) := by clear * - bad65;omega
 rcases lt_or_ge ((g/16)/3) (0) with hu65_0|hu65_0
 ·linarith only[h65_15,h65_18,h65_30,h65_31,hu65_0]
 ·rcases lt_or_ge r (11) with hu65_7|hu65_7
  ·linarith only[h65_12,h65_15,h65_18,h65_3,h65_33,h65_34,h65_4,hu65_7]
  ·rcases lt_or_ge (r-2*(g/3)) (1) with hu65_8|hu65_8
   ·rcases lt_or_ge (k-2*(g/3)) (-1) with hu65_9|hu65_9
    ·linarith only[h65_12,h65_2,h65_26,h65_28,h65_3,h65_30,h65_33,h65_4,h65_9,hu65_8,hu65_9]
    ·rcases lt_or_ge (g/3) (6) with hu65_11|hu65_11
     ·linarith only[h65_26,hu65_11,hu65_7,hu65_8]
     ·rcases lt_or_ge ((k-r+w)/2) (12) with hu65_12|hu65_12
      ·linarith only[h65_12,h65_20,h65_26,h65_28,h65_30,h65_33,hu65_11,hu65_12,hu65_8,hu65_9]
      ·rcases lt_or_ge (g/32) (1) with hu65_13|hu65_13
       ·linarith only[h65_15,h65_16,h65_30,hu65_11,hu65_13]
       ·rcases h65_24 with h65_24|h65_24|h65_24|h65_24|h65_24|h65_24
        ·linarith only[bad,h65_0,h65_12,h65_15,h65_16,h65_2,h65_24,h65_33,h65_34,h65_35,h65_6,h65_9,hu65_13]
        ·linarith only[h65_12,h65_20,h65_24,h65_26,h65_28,h65_30,h65_33,hu65_12,hu65_8,hu65_9]
        ·linarith only[bad,h65_12,h65_15,h65_20,h65_24,h65_26,h65_3,h65_31,h65_33,h65_34,h65_6,hu65_8]
        ·linarith only[bad,h65_12,h65_15,h65_16,h65_2,h65_20,h65_24,h65_26,h65_3,h65_31,h65_33,h65_6,h65_9,hu65_13,hu65_8]
        ·linarith only[bad,h65_0,h65_12,h65_20,h65_24,h65_30,h65_33,h65_34,h65_35,h65_6,hu65_11]
        ·linarith only[bad,h65_0,h65_12,h65_15,h65_16,h65_2,h65_24,h65_33,h65_34,h65_35,h65_6,h65_9,hu65_13]
   ·rcases h65_21 with h65_21|h65_21
    ·rcases lt_or_ge i (1) with hu65_10|hu65_10
     ·rcases lt_or_ge (g/32) (1) with hu65_11|hu65_11
      ·rcases lt_or_ge ((r-e)/2) (6) with hu65_13|hu65_13
       ·rcases lt_or_ge (k-2*(g/3)) (2) with hu65_14|hu65_14
        ·rcases lt_or_ge ((k-r+w)/2) (11) with hu65_15|hu65_15
         ·linarith only[h65_10,h65_12,h65_15,h65_18,h65_2,h65_20,h65_3,h65_33,h65_6,h65_9,hu65_10,hu65_13,hu65_15]
         ·linarith only[h65_10,h65_15,h65_20,h65_26,h65_28,h65_31,h65_35,h65_6,hu65_0,hu65_10,hu65_13,hu65_14,hu65_15,hu65_8]
        ·linarith only[bad,h65_0,h65_10,h65_12,h65_15,h65_18,h65_21,h65_28,h65_31,h65_33,h65_34,h65_6,hu65_0,hu65_13,hu65_14]
       ·linarith only[bad,h65_0,h65_10,h65_12,h65_15,h65_16,h65_2,h65_21,h65_25,h65_33,h65_4,h65_9,hu65_11,hu65_13]
      ·linarith only[bad,h65_0,h65_12,h65_15,h65_16,h65_2,h65_21,h65_33,h65_34,h65_35,h65_6,h65_9,hu65_11]
     ·linarith only[bad,h65_12,h65_15,h65_2,h65_21,h65_26,h65_31,h65_33,h65_4,h65_6,h65_9,hu65_0,hu65_10,hu65_7,hu65_8]
    ·rcases lt_or_ge (g/32) (1) with hu65_10|hu65_10
     ·linarith only[h65_18,h65_21,hu65_10]
     ·rcases lt_or_ge ((k-r+w)/4) (10) with hu65_11|hu65_11
      ·linarith only[bad,h65_0,h65_12,h65_15,h65_16,h65_2,h65_20,h65_21,h65_3,h65_33,h65_6,h65_9,hu65_10,hu65_11]
      ·rcases lt_or_ge (r-2*(g/3)) (2) with hu65_12|hu65_12
       ·rcases lt_or_ge (k-2*(g/3)) (3) with hu65_13|hu65_13
        ·rcases h65_24 with h65_24|h65_24|h65_24|h65_24|h65_24|h65_24
         ·linarith only[bad,h65_0,h65_12,h65_2,h65_20,h65_21,h65_24,h65_33,h65_34,h65_35,h65_6,h65_9,hu65_11]
         ·linarith only[bad,h65_12,h65_15,h65_2,h65_20,h65_21,h65_24,h65_26,h65_3,h65_31,h65_33,h65_6,h65_9,hu65_11,hu65_12]
         ·rcases h65_32 with h65_32|h65_32
          ·linarith only[h65_15,h65_24,h65_31,h65_32]
          ·linarith only[bad,h65_15,h65_16,h65_20,h65_21,h65_24,h65_26,h65_28,h65_31,h65_32,h65_34,h65_6,hu65_10,hu65_12,hu65_13]
         ·linarith only[bad,h65_0,h65_12,h65_2,h65_20,h65_21,h65_24,h65_3,h65_33,h65_6,h65_9,hu65_11]
         ·linarith only[bad,h65_0,h65_12,h65_20,h65_21,h65_24,h65_33,h65_34,h65_35,h65_6,hu65_11]
         ·linarith only[h65_21,h65_24]
        ·rcases lt_or_ge (g/16) (3) with hu65_14|hu65_14
         ·linarith only[bad,h65_0,h65_12,h65_15,h65_21,h65_26,h65_28,h65_33,h65_34,h65_35,h65_6,hu65_12,hu65_13,hu65_14]
         ·rcases lt_or_ge ((r-e)/2) (16) with hu65_15|hu65_15
          ·linarith only[bad,h65_10,h65_12,h65_15,h65_21,h65_26,h65_28,h65_3,h65_33,h65_34,h65_6,hu65_12,hu65_13,hu65_14,hu65_15]
          ·rcases lt_or_ge ((g/16)/3) (1) with hu65_16|hu65_16
           ·linarith only[h65_10,h65_15,h65_26,h65_30,h65_31,h65_5,hu65_12,hu65_15,hu65_16]
           ·rcases lt_or_ge v (1) with hu65_17|hu65_17
            ·rcases lt_or_ge ((k-r+w)/2) (42) with hu65_18|hu65_18
             ·linarith only[bad,h65_0,h65_15,h65_20,h65_21,h65_26,h65_28,h65_31,h65_35,h65_6,hu65_13,hu65_16,hu65_17,hu65_18,hu65_8]
             ·rcases lt_or_ge (g/16) (4) with hu65_19|hu65_19
              ·linarith only[bad,h65_0,h65_12,h65_15,h65_20,h65_21,h65_33,h65_34,h65_35,h65_6,hu65_18,hu65_19]
              ·rcases lt_or_ge (k-2*(g/3)) (4) with hu65_20|hu65_20
               ·rcases h65_24 with h65_24|h65_24|h65_24|h65_24|h65_24|h65_24
                ·linarith only[bad,h65_0,h65_12,h65_2,h65_20,h65_24,h65_28,h65_30,h65_33,h65_34,h65_6,h65_9,hu65_13,hu65_18]
                ·linarith only[h65_12,h65_20,h65_24,h65_26,h65_28,h65_30,h65_33,hu65_12,hu65_13,hu65_18]
                ·rcases h65_32 with h65_32|h65_32
                 ·linarith only[h65_15,h65_24,h65_31,h65_32]
                 ·linarith only[bad,h65_15,h65_20,h65_21,h65_24,h65_26,h65_28,h65_31,h65_32,h65_6,hu65_12,hu65_17,hu65_19,hu65_20]
                ·linarith only[bad,h65_0,h65_12,h65_20,h65_24,h65_26,h65_28,h65_33,h65_6,hu65_12,hu65_13,hu65_17,hu65_18]
                ·linarith only[bad,h65_0,h65_12,h65_20,h65_24,h65_33,h65_34,h65_35,h65_6,hu65_18]
                ·linarith only[bad,h65_0,h65_12,h65_20,h65_21,h65_24,h65_28,h65_30,h65_33,h65_34,h65_35,hu65_18,hu65_20]
               ·rcases lt_or_ge ((k-r+w)/4) (24) with hu65_21|hu65_21
                ·linarith only[bad,h65_0,h65_15,h65_20,h65_21,h65_26,h65_28,h65_31,h65_35,h65_6,hu65_16,hu65_17,hu65_20,hu65_21,hu65_8]
                ·rcases lt_or_ge (g/16) (5) with hu65_22|hu65_22
                 ·linarith only[bad,h65_0,h65_12,h65_15,h65_20,h65_21,h65_33,h65_34,h65_35,h65_6,hu65_21,hu65_22]
                 ·rcases lt_or_ge (g/32) (3) with hu65_23|hu65_23
                  ·linarith only[h65_21,hu65_22,hu65_23]
                  ·rcases lt_or_ge ((r-e)/2) (32) with hu65_24|hu65_24
                   ·linarith only[bad,h65_10,h65_12,h65_15,h65_16,h65_21,h65_28,h65_3,h65_30,h65_33,h65_34,h65_6,hu65_20,hu65_23,hu65_24]
                   ·rcases lt_or_ge ((g/16)/3) (2) with hu65_25|hu65_25
                    ·linarith only[h65_10,h65_15,h65_26,h65_30,h65_31,h65_5,hu65_12,hu65_24,hu65_25]
                    ·rcases lt_or_ge g (100) with hu65_26|hu65_26
                     ·linarith only[bad,h65_0,h65_15,h65_21,h65_26,h65_28,h65_31,h65_35,h65_6,hu65_17,hu65_20,hu65_25,hu65_26,hu65_8]
                     ·rcases lt_or_ge ((k-r+w)/2) (69) with hu65_27|hu65_27
                      ·linarith only[bad,h65_0,h65_15,h65_20,h65_21,h65_26,h65_28,h65_31,h65_6,hu65_17,hu65_20,hu65_25,hu65_26,hu65_27,hu65_8]
                      ·rcases lt_or_ge ((k-r+w)/4) (35) with hu65_28|hu65_28
                       ·linarith only[h65_21,hu65_27,hu65_28]
                       ·rcases lt_or_ge (g/16) (7) with hu65_29|hu65_29
                        ·linarith only[bad,h65_0,h65_12,h65_15,h65_20,h65_21,h65_33,h65_34,h65_35,h65_6,hu65_28,hu65_29]
                        ·rcases lt_or_ge (g/32) (4) with hu65_30|hu65_30
                         ·linarith only[h65_21,hu65_29,hu65_30]
                         ·rcases lt_or_ge ((k-r+w)/2) (87) with hu65_31|hu65_31
                          ·linarith only[h65_12,h65_15,h65_16,h65_20,h65_26,h65_28,h65_30,h65_33,hu65_12,hu65_20,hu65_30,hu65_31]
                          ·rcases lt_or_ge ((k-r+w)/4) (44) with hu65_32|hu65_32
                           ·linarith only[h65_21,hu65_31,hu65_32]
                           ·rcases lt_or_ge ((r-e)/2) (43) with hu65_33|hu65_33
                            ·linarith only[bad,h65_10,h65_12,h65_20,h65_21,h65_3,h65_33,h65_34,h65_35,h65_6,hu65_32,hu65_33]
                            ·rcases lt_or_ge (g/3) (43) with hu65_34|hu65_34
                             ·linarith only[h65_10,h65_26,h65_5,hu65_12,hu65_33,hu65_34]
                             ·rcases lt_or_ge ((g/16)/3) (3) with hu65_35|hu65_35
                              ·linarith only[h65_15,h65_30,h65_31,hu65_34,hu65_35]
                              ·rcases lt_or_ge (g/32) (5) with hu65_36|hu65_36
                               ·linarith only[h65_15,h65_21,h65_30,h65_31,hu65_35,hu65_36]
                               ·rcases lt_or_ge ((k-r+w)/2) (108) with hu65_37|hu65_37
                                ·linarith only[h65_12,h65_15,h65_16,h65_20,h65_26,h65_28,h65_30,h65_33,hu65_12,hu65_20,hu65_36,hu65_37]
                                ·rcases h65_24 with h65_24|h65_24|h65_24|h65_24|h65_24|h65_24
                                 ·linarith only[bad,h65_0,h65_12,h65_2,h65_20,h65_24,h65_33,h65_34,h65_35,h65_6,h65_9,hu65_37]
                                 ·linarith only[h65_12,h65_20,h65_24,h65_26,h65_28,h65_30,h65_33,hu65_12,hu65_20,hu65_37]
                                 ·rcases h65_32 with h65_32|h65_32
                                  ·linarith only[h65_15,h65_24,h65_31,h65_32]
                                  ·linarith only[bad,h65_0,h65_15,h65_20,h65_21,h65_24,h65_26,h65_31,h65_32,h65_6,hu65_12,hu65_17]
                                 ·linarith only[bad,h65_0,h65_12,h65_2,h65_20,h65_24,h65_28,h65_30,h65_33,h65_6,h65_9,hu65_20,hu65_37]
                                 ·linarith only[bad,h65_0,h65_12,h65_20,h65_24,h65_33,h65_34,h65_35,h65_6,hu65_37]
                                 ·linarith only[h65_24,hu65_26]
            ·linarith only[h65_12,h65_26,h65_30,h65_33,h65_34,h65_4,hu65_12,hu65_17]
       ·rcases lt_or_ge ((r-e)/2) (11) with hu65_13|hu65_13
        ·linarith only[h65_10,h65_15,h65_16,h65_26,h65_30,h65_6,hu65_10,hu65_12,hu65_13]
        ·rcases h65_24 with h65_24|h65_24|h65_24|h65_24|h65_24|h65_24
         ·linarith only[bad,h65_0,h65_10,h65_12,h65_2,h65_24,h65_26,h65_30,h65_33,h65_34,h65_6,h65_9,hu65_12,hu65_13]
         ·linarith only[bad,h65_0,h65_12,h65_2,h65_20,h65_21,h65_24,h65_3,h65_33,h65_6,h65_9,hu65_11]
         ·rcases lt_or_ge v (1) with hu65_16|hu65_16
          ·linarith only[bad,h65_0,h65_20,h65_21,h65_24,h65_26,h65_30,h65_35,h65_6,hu65_12,hu65_16]
          ·linarith only[bad,h65_0,h65_20,h65_21,h65_24,h65_34,h65_35,h65_6,hu65_16]
         ·linarith only[bad,h65_0,h65_10,h65_12,h65_2,h65_20,h65_24,h65_26,h65_30,h65_33,h65_6,h65_9,hu65_12,hu65_13]
         ·linarith only[bad,h65_0,h65_10,h65_12,h65_20,h65_24,h65_33,h65_34,h65_35,h65_6,hu65_13]
         ·linarith only[h65_21,h65_24]
end ProximityPrize.SubmissionBinaryLower.T60
