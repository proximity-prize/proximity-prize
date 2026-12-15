import ProximityPrize.SubmissionBinaryLower.EvenGap47
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace AstraLog6430
variable {P i b v kd r e w a G c : ℤ}

theorem evenMiddle47 (p : P=8 ∨ P=128 ∨ P=256) (s : EvenSite47 P i b v kd r e w a G c) :
    177*v-173*i ≤ 86*kd+66*r-87*w-22*e+21*(a-a%2)+22*c := by
  rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
  · have hd : 4∣kd-r+w := by
      have hh : 8∣2*(kd-r+w) := dvd_trans (by clear * - p; rcases p with h|h|h <;> omega) hm
      clear * - hh
      omega
    clear hg hm p
    have re : e≤r := by omega
    have am : 0≤a-a%2 := by omega
    by_cases pos : v=0 ∨ e<r ∨ w<r+i ∨ 4*v-3*i+b<2*kd-w
    · rcases pos with z|z|z|z <;>
        linarith only [ii,bi,bn,vn,iv,en,eu,so,am,hw,cn,re,z]
    have vv : v=1 ∧ i=0 ∧ e=r ∧ w=e ∧ 2*kd=w+4 := by omega
    omega
  clear hg
  have aa : a%2≤1 := by clear * - a; omega
  have am : 0≤a-a%2 := by clear * - an; omega
  rcases gr with ge|⟨gg,gc⟩
  · have gap := gap47 (show 0<P by clear * - p; omega) hm
    clear hm
    subst G
    rcases gap with lt|gt
    · by_cases pos : 2≤a ∨ v=1 ∨ b=1 ∨ 4*v-3*i+b<2*kd-w
      · rcases pos with z|z|z|z <;>
          linarith only [ii,bi,bn,vn,iv,en,eu,so,an,am,aa,we,wu,wp,cn,lt,z]
      have z : a≤1 ∧ v=0 ∧ b=0 ∧ 2*kd=w-3*i := by omega
      by_cases a1 : a=1
      · have ie : i+e≤1 := by clear * - a1 z we er ii iv vn eu en; omega
        linarith only [ii,bi,bn,vn,iv,en,eu,so,an,am,aa,we,wu,wp,cn,lt,a1,ie]
      have a0 : a=0 := by omega
      rcases p with eq|eq|eq <;> subst P <;> by_cases ee : e=1 <;> by_cases iz : i=1 <;> omega
    have pu : P≤256 := by clear * - p; omega
    by_cases v1 : v=1
    · have a1 := av v1
      linarith only [ii,bi,bn,vn,iv,en,eu,so,an,am,aa,we,wu,wp,cn,pu,gt,v1,a1]
    have v0 : v=0 := by clear * - v1 vn iv ii; omega
    by_cases big : w+4≤2*r+i
    · linarith only [ii,bi,bn,v0,iv,en,eu,so,an,am,aa,we,wu,wp,cn,pu,gt,big]
    have sh : w+3≥2*r+i := by omega
    have ah : a≤6 := by omega
    clear pu big
    rcases p with eq|eq|eq <;> subst P
    · have lo : 5≤r := by omega
      have hi : r≤8 := by omega
      interval_cases r <;> by_cases iz : i=1 <;> omega
    · have lo : 85≤r := by omega
      have hi : r≤88 := by omega
      interval_cases r <;> by_cases iz : i=1 <;> omega
    · have lo : 171≤r := by omega
      have hi : r≤173 := by omega
      interval_cases r <;> by_cases iz : i=1 <;> omega
  clear hm p gg
  by_cases pos : b=1 ∨ v=1 ∨ w<2*r+i-4*v ∨ 4*v-3*i+b<2*kd-w
  · rcases pos with z|z|z|z <;>
      linarith only [ii,bi,bn,vn,iv,en,eu,so,an,am,aa,we,wu,wp,gc,z]
  have z : b=0 ∧ v=0 ∧ w=2*r+i ∧ 2*kd=w-3*i := by omega
  have ae : a+e≤1+i := by linarith only [wp,z.2.1,z.2.2.1,we]
  have aa2 : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases aa2 with y|y|y <;> by_cases iz : i=1 <;> by_cases ee : e=1 <;> omega
end AstraLog6430
