import ProximityPrize.SubmissionBinaryLower.TThird60
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 13000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long67small0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (db:-32≤d) :
  0≤37*k+37*r-17*e-7*w-37*g+75*i+20*b-90*v+37*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1 ∧ v≠1 ∨ e=0:=by by_cases h:i=1 ∨ v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h17 : 0 ≤ -i ∨ 0 ≤ -e := by omega
 have h18 : 0 ≤ -v ∨ 0 ≤ -e := by omega
 have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
 have h20 : 0 ≤ r+i-w := by omega
 have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
 have h24 : 0 ≤ d+k-r+w ∨ 0 ≤ d-k+r-w := by omega
 have h25 : 0 ≤ w+2*k+3*i-e := by omega
 have h26 : 0 ≤ w+2*k+3*i-3*v := by omega
 have h27 : 0 ≤ r-e := by omega
 have h28 : 0 ≤ r-2*v := by omega
 have h31 : 0 ≤ k+w+i-v := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((37)*k+(37)*r+(-17)*e+(-7)*w+(-37)*g+(75)*i+(20)*b+(-90)*v+(37)*d) := by clear * - bad65;omega
 rcases h24 with h24|h24
 ·rcases h22 with h22|h22
  ·linarith only[bad,h0,h19,h2,h20,h22,h24,h27,h28]
  ·linarith only[bad,h0,h19,h2,h22,h24,h28,h6]
 ·rcases h17 with h17|h17
  ·rcases h18 with h18|h18
   ·linarith only[bad,h17,h18,h19,h2,h24,h25,h26,h9]
   ·linarith only[bad,h17,h18,h19,h2,h24,h25,h26,h9]
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·linarith only[bad,h17,h19,h2,h24,h25,h26,h9,hh2]
   ·linarith only[bad,h17,h19,h2,h24,h31,h4,h8,hh2]
private theorem long67small1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-32≤d) :
  0≤37*k+37*r-17*e-7*w-37*g+75*i+20*b-90*v+37*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by omega
 have h18 : 0 ≤ g-32 := by omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((37)*k+(37)*r+(-17)*e+(-7)*w+(-37)*g+(75)*i+(20)*b+(-90)*v+(37)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private theorem long67small2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-32≤d) :
  0≤37*k+37*r-17*e-7*w-37*g+75*i+20*b-90*v+37*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h20 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
 have h22 : 0 ≤ r+i-g+d := by omega
 have h23 : 0 ≤ d+r+2*i-g-e := by omega
 have h25 : 0 ≤ k+i-3*v := by omega
 have h30 : 0 ≤ r-1 ∨ 0 ≤ -e := by omega
 have h33 : 0 ≤ d-g+r ∨ 0 ≤ -i ∨ 0 ≤ r-3 := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((37)*k+(37)*r+(-17)*e+(-7)*w+(-37)*g+(75)*i+(20)*b+(-90)*v+(37)*d) := by clear * - bad65;omega
 rcases lt_or_ge r (4) with hh0|hh0
 ·rcases lt_or_ge w (3) with hh1|hh1
  ·rcases lt_or_ge ((r-e)/2) (2) with hh2|hh2
   ·rcases h33 with h33|h33|h33
    ·rcases h30 with h30|h30
     ·linarith only[bad,h2,h20,h23,h25,h30,h33,h6,h9]
     ·linarith only[bad,h2,h23,h25,h30,h33,h8,h9]
    ·linarith only[bad,h2,h22,h23,h25,h33,h8,h9]
    ·linarith only[bad,h11,h2,h20,h23,h33,h4,h9,hh1,hh2]
   ·linarith only[h11,h5,hh0,hh2]
  ·linarith only[bad,h2,h22,h3,h4,h6,h9,hh1]
 ·linarith only[bad,h2,h20,h22,h23,h25,h4,h9,hh0]
private theorem long67small3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-32≤d) :
  0≤37*k+37*r-17*e-7*w-37*g+75*i+20*b-90*v+37*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h12 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
 have h13 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by omega
 have h14 : 0 ≤ d-4*(d/4) ∧ 0 ≤ -(d-4*(d/4)) := by omega
 have h15 : 0 ≤ k-r+w-4*((k-r+w)/4) ∧ 0 ≤ -(k-r+w-4*((k-r+w)/4)) := by omega
 have h16 : 0 ≤ g+8*d := by omega
 have h17 : 0 ≤ d+32 := by omega
 have h18 : 0 ≤ g-32 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h24 : 0 ≤ g-3*(g/3) ∧ 0 ≤ 2-g+3*(g/3) := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 ≤ -1-((37)*k+(37)*r+(-17)*e+(-7)*w+(-37)*g+(75)*i+(20)*b+(-90)*v+(37)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·linarith only[bad,h0,h10,h18,h2,h20,h21,h22,h25,h6,h9]
 ·rcases h31 with h31|h31
  ·rcases h26 with h26|h26|h26|h26|h26
   ·linarith only[h18,h25,h26]
   ·linarith only[h25,h26]
   ·linarith only[h16,h26]
   ·rcases lt_or_ge ((r-e)/2) (12) with hh3|hh3
    ·linarith only[h10,h11,h18,h2,h20,h26,h3,h4,h6,h9,hh3]
    ·linarith only[bad,h0,h10,h11,h16,h2,h20,h26,h3,h6,h9,hh3]
   ·rcases lt_or_ge k (127) with hh3|hh3
    ·linarith only[bad,h16,h2,h20,h21,h22,h26,h3,h31,h6,hh3]
    ·rcases lt_or_ge d (-22) with hh4|hh4
     ·rcases lt_or_ge (g/3) (61) with hh5|hh5
      ·linarith only[h16,h24,hh4,hh5]
      ·rcases lt_or_ge (g/32) (6) with hh6|hh6
       ·linarith only[h13,h25,hh5,hh6]
       ·rcases lt_or_ge (g/3) (64) with hh7|hh7
        ·linarith only[h13,h24,hh6,hh7]
        ·rcases lt_or_ge ((k-r+w)/4) (67) with hh8|hh8
         ·linarith only[h15,h25,h26,hh7,hh8]
         ·rcases lt_or_ge w (261) with hh9|hh9
          ·linarith only[bad,h0,h15,h16,h2,h20,h26,h3,h31,h6,hh8,hh9]
          ·rcases lt_or_ge d (-24) with hh10|hh10
           ·rcases lt_or_ge ((k-r+w)/4) (69) with hh11|hh11
            ·linarith only[h15,h16,h26,hh10,hh11]
            ·rcases lt_or_ge (g/3) (67) with hh12|hh12
             ·linarith only[bad,h15,h16,h2,h20,h21,h22,h24,h3,h31,h6,hh11,hh12]
             ·rcases lt_or_ge (g/32) (7) with hh13|hh13
              ·linarith only[h13,h25,hh12,hh13]
              ·rcases lt_or_ge ((r-e)/2) (75) with hh14|hh14
               ·linarith only[bad,h11,h13,h16,h2,h20,h21,h26,h3,h31,h6,hh13,hh14]
               ·rcases lt_or_ge v (1) with hh15|hh15
                ·rcases lt_or_ge (a/2) (1) with hh16|hh16
                 ·rcases lt_or_ge g (226) with hh17|hh17
                  ·linarith only[bad,h0,h11,h12,h16,h2,h20,h26,h3,h31,hh14,hh16,hh17]
                  ·rcases lt_or_ge d (-28) with hh19|hh19
                   ·rcases lt_or_ge (d/4) (-7) with hh20|hh20
                    ·rcases lt_or_ge (g/3) (85) with hh21|hh21
                     ·linarith only[h14,h16,h24,hh20,hh21]
                     ·rcases lt_or_ge k (182) with hh22|hh22
                      ·rcases lt_or_ge i (1) with hh23|hh23
                       ·linarith only[h12,h20,h25,h26,h3,h31,hh16,hh21,hh22,hh23]
                       ·rcases lt_or_ge r (171) with hh24|hh24
                        ·linarith only[h10,h25,h3,h31,h4,hh21,hh24]
                        ·linarith only[bad,h12,h17,h2,h20,h25,h26,h6,hh15,hh16,hh23,hh24]
                      ·linarith only[bad,h0,h17,h2,h20,h25,h26,h31,h6,hh22]
                    ·linarith only[h14,hh19,hh20]
                   ·linarith only[h25,hh17,hh19]
                 ·linarith only[bad,h0,h12,h16,h17,h2,h20,h22,h26,h31,hh15,hh16]
                ·linarith only[bad,h16,h17,h2,h20,h21,h22,h26,h31,h6,hh15]
           ·linarith only[bad,h0,h15,h2,h21,h22,h25,h6,hh10,hh8,hh9]
     ·linarith only[bad,h0,h2,h20,h25,h26,h31,h6,hh3,hh4]
  ·linarith only[h25,h31]
 ·linarith only[bad,h0,h10,h18,h2,h20,h21,h22,h25,h6,h9]
theorem frllsmall67 (node:g=0 → (i=1 ∨ v=1) → e=0) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (small:l≤5) :
  0≤37*k+37*r-17*e-7*w-37*g+75*i+20*b-90*v+37*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have db:-32≤(2:ℤ)^l*D:=by
  have up:(2:ℤ)^l≤2^5:=pow_le_pow_right₀ (by decide) small
  have w:=mul_le_mul_of_nonneg_left (show -1≤D by omega) (show 0≤(2:ℤ)^l by positivity)
  rw[mul_neg_one] at w
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact long67small0 st an dv16 te par dp g0 wi zero z3 zl (node g0) db
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact long67small1 st an dv16 te par dp ge ve gr far fd wf wc db
 ·exact long67small2 st an dv16 te par dp ge ve kn vr lg db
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
 exact long67small3 st an dv16 te par dp ge ve wm wv va wp bl db
end ProximityPrize.SubmissionBinaryLower.T60
