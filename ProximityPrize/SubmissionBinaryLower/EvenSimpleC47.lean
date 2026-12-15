import ProximityPrize.SubmissionBinaryLower.EvenGap47
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace AstraLog6430
variable {P i b v kd r e w a G c : ℤ}

private theorem equal_gap47 {k r w : ℤ} (ii : 0 ≤ i) (bi : b ≤ i) (bn : 0≤b) (vn : 0≤v)
    (iv : i+v ≤ 1) (en : 0≤e) (eu : e≤1) (er : (r-e)%2=0)
    (so : 4*v-3*i+b ≤ 2*k-w) (an : 0≤a) (av : v=1 → a=1)
    (we : w=a-r) (wu : w≤2*r+i-4*v) (wp : 5*w≤4*r-2*e+5*i+2)
    (eq : k-r+w=0) :
    499*v-728*i+182*b ≤ 239*k+178*r-238*w-294*e := by
  by_cases vv : v=1 <;> by_cases i1 : i=1 <;> by_cases ee : e=1 <;> grind

theorem evenLarge47 (p : P=512 ∨ P=1024 ∨ P=2048 ∨ 4096≤P) (pd : 512∣P)
    (s : EvenSite47 P i b v kd r e w a G c) :
    499*v-728*i+182*b ≤ 239*kd+178*r-238*w-294*e+0*(a-a%2)+59*c := by
  have hdiv : 512∣G := dvd_trans pd s.gdiv
  have kdiv : 256∣kd-r+w := by
    have d := dvd_trans pd s.gap
    clear * - d
    omega
  rw [zero_mul,add_zero]
  rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
  · clear hg hm hdiv p pd av an
    have t : kd-r+w≤ -256 ∨ kd-r+w=0 ∨ 256≤kd-r+w := by clear * - kdiv; omega
    clear kdiv
    rcases t with l|m|u
    · linarith only [ii,bi,bn,vn,iv,en,eu,rn,kn,so,cn,hw,l]
    · by_cases vv : v=1 <;> by_cases i1 : i=1 <;> by_cases ee : e=1 <;> grind
    · linarith only [ii,bi,bn,vn,iv,en,eu,rn,kn,so,cn,hw,u]
  rcases gr with ge|⟨gg,gc⟩
  · have gap := gap47 (show 0<P by clear * - p; omega) hm
    clear hg hm hdiv kdiv pd
    subst G
    rcases gap with l|u
    · by_cases gx : 2048≤P
      · linarith only [ii,bi,bn,vn,iv,en,eu,so,an,cn,we,wu,wp,gx,l]
      by_cases ax : 4≤a
      · have pp : 512≤P := by clear * - p; omega
        linarith only [ii,bi,bn,vn,iv,en,eu,so,ax,cn,we,wu,wp,pp,l]
      have pp : P=512 ∨ P=1024 := by clear * - p gx; omega
      clear gx p
      rcases pp with eq|eq <;> subst P
      · have lo : 409≤r := by omega
        by_cases hi : r≥412
        · linarith only [ii,bi,bn,vn,iv,en,eu,so,ax,cn,we,hi]
        interval_cases r <;> by_cases iz : i=1 <;> by_cases vv : v=1 <;> omega
      · have lo : 819≤r := by omega
        by_cases hi : r≥822
        · linarith only [ii,bi,bn,vn,iv,en,eu,so,ax,cn,we,hi]
        interval_cases r <;> by_cases iz : i=1 <;> by_cases vv : v=1 <;> omega
    by_cases vv : v=1
    · have a1 := av vv
      have pp : 512≤P := by clear * - p; omega
      linarith only [ii,bi,bn,vn,iv,en,eu,so,a1,cn,we,wu,wp,pp,u,vv]
    have v0 : v=0 := by clear * - vn iv ii vv; omega
    rcases (show P=512 ∨ 1024≤P by clear * - p; omega) with eq|g
    · clear p
      subst P
      grind
    linarith only [ii,bi,bn,v0,iv,en,eu,so,an,cn,we,wu,wp,g,u]
  have div : 256∣3*(kd-r+w)-4*G := by clear * - hdiv kdiv; omega
  clear hg hm p pd hdiv kdiv gg
  have sp : 3*(kd-r+w)-4*G≤ -256 ∨ 256≤3*(kd-r+w)-4*G ∨ 3*(kd-r+w)=4*G := by clear * - div; omega
  clear div
  rcases sp with l|u|eq
  · linarith only [ii,bi,bn,vn,iv,en,eu,so,an,we,wu,wp,gc,l]
  · linarith only [ii,bi,bn,vn,iv,en,eu,so,an,we,wu,wp,gc,u]
  have d : 3∣G := by clear * - eq; omega
  obtain ⟨g,ge⟩ := d
  have small := equal_gap47 (k:=kd-2*g) (r:=r-2*g) (w:=w-4*g) ii bi bn vn iv en eu
    (by clear * - er; omega) (by linarith only [so]) an av (by linarith only [we,ge])
    (by linarith only [wu]) (by linarith only [wp,ge]) (by linarith only [eq,ge])
  linarith only [small,ge,gc]
end AstraLog6430
