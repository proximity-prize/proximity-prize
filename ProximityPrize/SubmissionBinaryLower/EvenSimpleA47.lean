import ProximityPrize.SubmissionBinaryLower.EvenGap47
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace AstraLog6430
variable {P i b v kd r e w a G c : ℤ}

theorem evenSmall47 (p : P=16 ∨ P=32 ∨ P=64) (s : EvenSite47 P i b v kd r e w a G c) :
    13*v-44*i+12*b ≤ 15*kd+11*r-15*w-4*e+3*(a-a%2)+4*c := by
  rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
  · clear hg hm p
    have re : e≤r := by omega
    have am : 0≤a-a%2 := by omega
    have z : 2*(13*v-44*i+12*b) ≤ 2*(15*kd+11*r-15*w-4*e+3*(a-a%2)+4*c)+1 := by
      linarith only [re,am,so,ii,bn,bi,vn,cn,hw,eu]
    clear * - z
    omega
  clear hg
  have aa : a%2≤1 := by clear * - a; omega
  have am : 0≤a-a%2 := by clear * - an; omega
  rcases gr with ge|⟨gg,gc⟩
  · have gap := gap47 (show 0<P by clear * - p; omega) hm
    clear hm
    subst G
    rcases p with eq|eq|eq <;> subst P <;> rcases gap with lt|gt <;> grind
  clear hm p gg
  by_cases pos : i=1 ∨ v=1 ∨ w<2*r+i-4*v ∨ 4*v-3*i+b<2*kd-w
  · rcases pos with z|z|z|z <;>
      linarith only [ii,bi,bn,vn,iv,en,eu,so,an,am,aa,we,wu,wp,gc,z]
  have z : i=0 ∧ v=0 ∧ w=2*r ∧ 2*kd=w := by omega
  have ae : a+e≤1 := by linarith only [wp,z.1,z.2.1,z.2.2.1,we]
  have h : a=0 ∧ e=0 := by clear * - ae z er we an en; omega
  linarith only [ii,bi,bn,vn,iv,en,eu,so,an,am,aa,we,wu,wp,gc,h.1,h.2]
end AstraLog6430
