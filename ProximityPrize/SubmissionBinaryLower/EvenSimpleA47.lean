import ProximityPrize.SubmissionBinaryLower.EvenGap47
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace AstraLog6430
variable {P i b v kd r e w a G c : ℤ}

theorem evenSmall47 (p : P=16 ∨ P=32 ∨ P=64) (s : EvenSite47 P i b v kd r e w a G c) :
    38*v-44*i+16*b ≤ 15*kd+11*r-15*w-4*e+3*(a-a%2)+4*c := by
  rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
  · have hh : 16∣2*(kd-r+w) := dvd_trans (by clear * - p; rcases p with h|h|h <;> omega) hm
    have ht : kd-r+w≤0 ∨ 8≤ kd-r+w := by clear * - hh; omega
    clear hg hm hh p
    have re : e≤ r := by omega
    have am : 0≤ a-a%2 := by omega
    rcases ht with ht|ht
    · linarith only [re,rn,am,so,ii,bn,bi,vn,cn,ht]
    by_cases vv : v=1
    · by_cases rr : r≤3
      · linarith only [vv,rr,ht,hw,iv,ii,bi,cn,am,eu]
      have rl : 4≤ r := by omega
      linarith only [vv,rl,hw,iv,ii,bi,cn,am,eu,so]
    have v0 : v=0 := by omega
    linarith only [re,rn,eu,am,so,ii,bn,bi,v0,cn,hw]
  clear hg
  have aa : a%2≤1 := by clear * - a; omega
  have am : 0≤ a-a%2 := by clear * - an; omega
  rcases gr with ge|⟨gg,gc⟩
  · have gap := gap47 (show 0< P by clear * - p; omega) hm
    clear hm
    subst G
    rcases p with eq|eq|eq <;> subst P <;> rcases gap with lt|gt <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> grind
  clear hm p gg
  by_cases pos : i=1 ∨ v=1 ∨ w<2*r+i-4*v ∨ 4*v-3*i+b<2*kd-w
  · rcases pos with z|z|z|z <;>
      linarith only [ii,bi,bn,vn,iv,en,eu,so,an,am,aa,we,wu,wp,gc,z]
  have z : i=0 ∧ v=0 ∧ w=2*r ∧ 2*kd=w := by omega
  have ae : a+e≤1 := by linarith only [wp,z.1,z.2.1,z.2.2.1,we]
  have h : a=0 ∧ e=0 := by clear * - ae z er we an en; omega
  linarith only [ii,bi,bn,vn,iv,en,eu,so,an,am,aa,we,wu,wp,gc,h.1,h.2]
end AstraLog6430
