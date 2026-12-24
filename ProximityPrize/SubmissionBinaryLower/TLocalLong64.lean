import ProximityPrize.SubmissionBinaryLower.TThird60
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem lowLog0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0) (dp:(-2≤d∧(d<0 → (k-r+w)%4=2))∨(32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d)))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) :
  0≤316*k+316*r-143*e-63*w-311*g+775*i+44*b-759*v+316*d+54*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0≤ i := by clear * - ii;omega
 have h2 : 0≤b := by clear * - bn;omega
 have h4 : 0≤1-i-v := by clear * - iv;omega
 have h6 : 0≤1-e := by clear * - eu;omega
 have h8 : 0≤k+i := by clear * - k0;omega
 have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0≤a := by clear * - an;omega
 have h13 : 0≤a-2*(a/2) ∧ 0≤1+2*(a/2)-a := by omega
 have h18 : 0≤g ∧ 0≤-(g) := by omega
 have h19 : 0≤r+i-w := by omega
 have h20 : 0≤w ∨ 0≤w+k := by omega
 have h21 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w := by omega
 have h23 : 0≤1*d+k-r+w ∨ 0≤1*d-k+r-w := by omega
 have h25 : 0≤w+2*k+3*i-e := by clear * - te er zero ii k0 en eu;omega
 have h26 : 0≤w+2*k+3*i-3*v := by clear * - z3 so iv ii vn zero k0 bn;omega
 have h27 : 0≤r-e := by omega
 have h28 : 0≤r-2*v := by omega
 by_contra! bad64
 have bad : 0≤-1-((316)*k+(316)*r+(-143)*e+(-63)*w+(-311)*g+(775)*i+(44)*b+(-759)*v+(316)*(1*d)+(54)*(2*(a/2))) := by clear * - bad64;omega
 rcases lt_or_ge (a/2) (0) with hh0|hh0
 ·linarith only[h10,h13,hh0]
 ·rcases h23 with h23|h23
  ·rcases h21 with h21|h21
   ·linarith only[bad,h0,h18,h19,h2,h21,h23,h27,h28,hh0]
   ·linarith only[bad,h0,h18,h2,h21,h23,h28,h6,hh0]
  ·rcases h20 with h20|h20
   ·rcases lt_or_ge v (1) with hh6|hh6
    ·linarith only[bad,h18,h2,h20,h23,h25,h8,hh0,hh6]
    ·linarith only[bad,h18,h2,h20,h23,h4,h6,h9,hh0,hh6]
   ·rcases lt_or_ge v (1) with hh5|hh5
    ·linarith only[bad,h18,h2,h20,h23,h25,h26,h9,hh0,hh5]
    ·linarith only[bad,h18,h2,h23,h26,h4,h6,h9,hh0,hh5]
private theorem lowLog1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0) (dp:(-2≤d∧(d<0 → (k-r+w)%4=2))∨(32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d)))
  (ge:4≤g) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) :
  0≤316*k+316*r-143*e-63*w-311*g+775*i+44*b-759*v+316*d+54*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0≤ i := by clear * - ii;omega
 have h2 : 0≤b := by clear * - bn;omega
 have h4 : 0≤1-i-v := by clear * - iv;omega
 have h6 : 0≤1-e := by clear * - eu;omega
 have h8 : 0≤k+i := by clear * - k0;omega
 have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0≤a := by clear * - an;omega
 have h14 : 0≤a-2*(a/2) ∧ 0≤1+2*(a/2)-a := by omega
 have h17 : 0≤d+2 ∨ 0≤g-32*(g/32) ∧ 0≤32*(g/32)-g ∧ 0≤k-r+w-4*((k-r+w)/4) ∧ 0≤4*((k-r+w)/4)-k+r-w ∧ 0≤g+8*d := by omega
 have h23 : 0≤g-16 := by omega
 have h26 : 0≤r-g := by omega
 have h27 : 0≤w+r-2*g ∨ 0≤r+i-2*g := by omega
 by_contra! bad64
 have bad : 0≤-1-((316)*k+(316)*r+(-143)*e+(-63)*w+(-311)*g+(775)*i+(44)*b+(-759)*v+(316)*(1*d)+(54)*(2*(a/2))) := by clear * - bad64;omega
 rcases h17 with h17|h17
 ·rcases h27 with h27|h27
  ·linarith only[bad,h0,h10,h14,h17,h2,h23,h26,h27,h4,h6,h9]
  ·linarith only[bad,h0,h10,h14,h17,h2,h23,h27,h4,h6,h8,h9]
 ·rcases h27 with h27|h27
  ·linarith only[bad,h0,h10,h14,h17,h2,h23,h26,h27,h4,h6,h9]
  ·linarith only[bad,h0,h10,h14,h17,h2,h23,h27,h4,h6,h8,h9]
private theorem lowLog2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0) (dp:(-2≤d∧(d<0 → (k-r+w)%4=2))∨(32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d)))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) :
  0≤316*k+316*r-143*e-63*w-311*g+775*i+44*b-759*v+316*d+54*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0≤ i := by clear * - ii;omega
 have h2 : 0≤b := by clear * - bn;omega
 have h4 : 0≤1-i-v := by clear * - iv;omega
 have h6 : 0≤1-e := by clear * - eu;omega
 have h7 : 0≤r := by clear * - rn;omega
 have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0≤a := by clear * - an;omega
 have h12 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h14 : 0≤a-2*(a/2) ∧ 0≤1+2*(a/2)-a := by omega
 have h23 : 0≤g-16 := by omega
 have h25 : 0≤-v ∨ 0≤e-1 := by omega
 have h26 : 0≤k-r+w ∧ 0≤-(k-r+w) := by omega
 have h29 : 0≤-v ∨ 0≤r-2 := by omega
 have h30 : 0≤r+i-g+1*d := by omega
 by_contra! bad64
 have bad : 0≤-1-((316)*k+(316)*r+(-143)*e+(-63)*w+(-311)*g+(775)*i+(44)*b+(-759)*v+(316)*(1*d)+(54)*(2*(a/2))) := by clear * - bad64;omega
 rcases lt_or_ge (a/2) (0) with hh0|hh0
 ·linarith only[h10,h14,hh0]
 ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
  ·linarith only[h12,h6,h7,hh1]
  ·rcases h29 with h29|h29
   ·linarith only[bad,h0,h12,h2,h23,h26,h29,h30,h6,h9,hh0,hh1]
   ·rcases lt_or_ge ((r-e)/2) (1) with hh3|hh3
    ·linarith only[h12,h29,h6,hh3]
    ·rcases lt_or_ge w (2) with hh4|hh4
     ·rcases h25 with h25|h25
      ·linarith only[bad,h0,h12,h2,h23,h25,h26,h30,h9,hh0,hh3,hh4]
      ·rcases lt_or_ge v (1) with hh6|hh6
       ·linarith only[bad,h0,h12,h2,h23,h25,h26,h30,hh0,hh3,hh4,hh6]
       ·rcases lt_or_ge k (3) with hh7|hh7
        ·linarith only[h12,h2,h25,h26,h4,h9,hh3,hh6,hh7]
        ·linarith only[bad,h0,h2,h23,h30,h4,h6,hh0,hh4,hh7]
     ·linarith only[bad,h0,h2,h23,h30,h4,h6,h9,hh0,hh4]
private theorem lowLog3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0) (dp:(-2≤d∧(d<0 → (k-r+w)%4=2))∨(32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d)))
  (ge:4≤g) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) :
  0≤316*k+316*r-143*e-63*w-311*g+775*i+44*b-759*v+316*d+54*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0≤ i := by clear * - ii;omega
 have h2 : 0≤b := by clear * - bn;omega
 have h3 : 0≤v := by clear * - vn;omega
 have h4 : 0≤1-i-v := by clear * - iv;omega
 have h5 : 0≤e := by clear * - en;omega
 have h6 : 0≤1-e := by clear * - eu;omega
 have h9 : 0≤2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0≤a := by clear * - an;omega
 have h12 : 0≤r-e-2*((r-e)/2) ∧ 0≤-(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0≤g-16*(g/16) ∧ 0≤-(g-16*(g/16)) := by omega
 have h14 : 0≤a-2*(a/2) ∧ 0≤1+2*(a/2)-a := by omega
 have h17 : 0≤d+2 ∨ 0≤g-32*(g/32) ∧ 0≤32*(g/32)-g ∧ 0≤k-r+w-4*((k-r+w)/4) ∧ 0≤4*((k-r+w)/4)-k+r-w ∧ 0≤g+8*d := by omega
 have h18 : 0≤d ∨ 0≤k-r+w-4*((k-r+w)/4)-2 ∧ 0≤2-k+r-w+4*((k-r+w)/4) ∨ 0≤g-32*(g/32) ∧ 0≤32*(g/32)-g ∧ 0≤k-r+w-4*((k-r+w)/4) ∧ 0≤4*((k-r+w)/4)-k+r-w ∧ 0≤g+8*d := by omega
 have h19 : 0≤g-3*(g/3) ∧ 0≤2-g+3*(g/3) := by omega
 have h20 : 0≤g+24*d ∨ 0≤8*d+g ∧ 0≤-8*d-g ∧ 0≤g-3*(g/3)-1 ∨ 0≤16*d+g ∧ 0≤-16*d-g ∧ 0≤g-3*(g/3)-1 ∨ 0≤d+2 ∧ 0≤-d-2 ∧ 0≤40-g ∧ 0≤k-r+w-4*((k-r+w)/4)-2 ∧ 0≤2-k+r-w+4*((k-r+w)/4) := by omega
 have h23 : 0≤g-16 := by omega
 have h26 : 0≤w-2*g-a+r ∧ 0≤-(w-2*g-a+r) := by omega
 have h27 : 0≤2*r+i-4*v-w := by omega
 have h28 : 0≤4*g+4*r-2*e+5*i+2-5*w := by omega
 have h30 : 0≤3*r-2*g-a+2*i-3*v-1 ∨ 0≤3*(g/3)-g := by
  clear * - wm wv wp ii er en eu vn an
  by_cases pos:1≤3*r-2*g-a+2*i-3*v
  ·left;omega
  right
  have iv0:i=0 ∧ v=0:=by omega
  have eq:3*r=2*g+a:=by omega
  have sm:a+e≤1:=by omega
  have ev:a+e=2*(2*e+3*((r-e)/2)-g):=by omega
  have z:a=0 ∧ e=0:=by clear * - sm ev an en;omega
  have gd:g=3*((r-e)/2):=by omega
  clear * - gd
  omega
 have h33 : 0≤16-g ∨ 0≤24*d+g ∨ 0≤8*d+g-1 ∨ 0≤-8*d-g-1 ∨ 0≤9*g-8*(k-r+w) ∨ 0≤8*(k-r+w)-11*g := by clear * - bl ge;omega
 by_contra! bad64
 have bad : 0≤-1-((316)*k+(316)*r+(-143)*e+(-63)*w+(-311)*g+(775)*i+(44)*b+(-759)*v+(316)*(1*d)+(54)*(2*(a/2))) := by clear * - bad64;omega
 rcases lt_or_ge r (11) with hh0|hh0
 ·linarith only[h10,h23,h26,h27,h3,h4,hh0]
 ·rcases h17 with h17|h17
  ·rcases lt_or_ge (a/2) (0) with hh2|hh2
   ·linarith only[h10,h14,hh2]
   ·rcases h18 with h18|h18|h18
    ·linarith only[bad,h0,h10,h18,h2,h26,h27,h28,h6,h9,hh0,hh2]
    ·rcases lt_or_ge ((r-e)/2) (6) with hh4|hh4
     ·rcases lt_or_ge (g/3) (6) with hh5|hh5
      ·rcases lt_or_ge ((k-r+w)/4) (5) with hh6|hh6
       ·linarith only[bad,h10,h12,h17,h18,h2,h23,h26,h3,h6,h9,hh2,hh4,hh6]
       ·rcases h30 with h30|h30
        ·rcases lt_or_ge (g/16) (2) with hh8|hh8
         ·linarith only[bad,h10,h12,h13,h17,h18,h2,h26,h3,h30,h6,hh2,hh4,hh6,hh8]
         ·linarith only[h13,h19,hh5,hh8]
        ·linarith only[h23,h30,hh5]
      ·linarith only[h10,h12,h19,h26,h27,h3,h4,h6,hh4,hh5]
     ·rcases lt_or_ge ((k-r+w)/4) (5) with hh5|hh5
      ·linarith only[bad,h0,h10,h12,h17,h18,h2,h26,h4,h6,h9,hh2,hh4,hh5]
      ·rcases lt_or_ge (g/16) (2) with hh7|hh7
       ·linarith only[bad,h0,h12,h13,h17,h18,h2,h27,h5,h9,hh2,hh4,hh5,hh7]
       ·linarith only[bad,h0,h10,h13,h17,h2,h26,h27,h28,h6,h9,hh2,hh7]
    ·rcases lt_or_ge (g/32) (1) with hh4|hh4
     ·linarith only[h18,h23,hh4]
     ·linarith only[bad,h0,h10,h17,h18,h2,h26,h27,h28,h6,h9,hh2,hh4]
  ·rcases lt_or_ge (g/32) (1) with hh2|hh2
   ·linarith only[h17,h23,hh2]
   ·rcases h20 with h20|h20|h20|h20
    ·linarith only[bad,h0,h10,h14,h17,h2,h20,h26,h27,h28,h6,h9,hh2]
    ·rcases h30 with h30|h30
     ·rcases h33 with h33|h33|h33|h33|h33|h33
      ·linarith only[h17,h33,hh2]
      ·linarith only[h20,h23,h33]
      ·linarith only[h20,h33]
      ·linarith only[h17,h33]
      ·rcases lt_or_ge (a/2) (0) with hh6|hh6
       ·linarith only[h10,h14,hh6]
       ·linarith only[bad,h0,h10,h17,h2,h26,h3,h33,h6,h9,hh2,hh6]
      ·linarith only[bad,h0,h10,h14,h17,h2,h26,h3,h30,h33,h6]
     ·linarith only[h20,h30]
    ·linarith only[bad,h0,h10,h14,h17,h2,h20,h26,h27,h28,h6,h9,hh2]
    ·linarith only[h17,h20]
theorem frll64 (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) :
  0≤316*k+316*r-143*e-63*w-311*g+775*i+44*b-759*v+316*((2:ℤ)^l*D)+54*(a-a%2):=by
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
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact lowLog0 st an dv16 te dp g0 wi zero z3 zl
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact lowLog1 st an dv16 te dp ge gr far
 ·exact lowLog2 st an dv16 te dp ge ve kn vr lg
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
 exact lowLog3 st an dv16 te dp ge wm wv wp bl
end ProximityPrize.SubmissionBinaryLower.T60
