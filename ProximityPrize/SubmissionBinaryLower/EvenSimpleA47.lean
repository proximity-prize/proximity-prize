import ProximityPrize.SubmissionBinaryLower.EvenGap47
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15000000
namespace AstraLog6430
variable {P i b v kd r e w a G c:ℤ}

theorem evenSmall32 (p:P=32) (s:EvenSite47 P i b v kd r e w a G c):
    45*v-74*i+(25)*b≤23*kd+15*r-22*w-5*e+4*(a-a%2)+6*c:=by
  subst P
  rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
  · have am:0≤a-a%2:=by omega
    by_cases large:2≤ r
    · linarith only [large,eu,so,ii,bi,bn,iv,vn,cn,hw,am]
    have iu:i≤1:=by omega
    have disj:kd-r+w=0∨4≤ kd-r+w∨kd-r+w≤ -4:=by clear * - hm;omega
    clear hm hg
    have ru:r≤1:=by omega
    interval_cases r <;> rcases disj with hh|hh|hh <;> omega
  rcases gr with ge|⟨gg,gc⟩
  · subst G
    have ap:a%2≤a:=by omega
    have ap1:a%2≤1:=by omega
    have sep:2*(kd-r+w)≤32 ∨ kd-r+w=32 ∨ 2*(kd-r+w)=96 ∨ 64≤kd-r+w:=by
      clear * - hm
      omega
    clear hg hm
    rcases sep with q|q|q|q
    · linarith only [q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
    · by_contra! bad
      have rl:26≤r:=by
        by_contra! c
        have r0:r≤25:=by omega
        linarith only [bad,r0,q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
      have rh:r≤27:=by
        by_contra! c
        have r0:28≤r:=by omega
        linarith only [bad,r0,q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
      interval_cases r <;> first | omega | (by_cases vv:v=1 <;> by_cases iz:i=1 <;> omega)
    · by_contra! bad
      have rl:22≤r:=by
        by_contra! c
        have r0:r≤21:=by omega
        linarith only [bad,r0,q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
      have rh:r≤29:=by
        by_contra! c
        have r0:30≤r:=by omega
        linarith only [bad,r0,q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
      interval_cases r <;> first | omega | (by_cases vv:v=1 <;> by_cases iz:i=1 <;> omega)
    · linarith only [q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
  have ap:a%2≤a:=by omega
  have ap1:a%2≤1:=by omega
  by_cases big:2≤a
  · linarith only [big,gc,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
  by_cases vv:v=1
  · have av1:=av vv
    linarith only [av1,vv,gc,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
  have v0:v=0:=by omega
  have sep:6*(kd-r+w)-8*G≤ -32 ∨ 3*(kd-r+w)=4*G ∨ 32≤6*(kd-r+w)-8*G:=by
    clear * - hm hg
    omega
  rcases sep with h|h|h
  · linarith only [h,gc,v0,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
  · have cut:3*r=2*G ∨ 2*G+3≤3*r:=by
      clear * - we an wu iv vn h
      by_cases c0:r≤2*G-(kd-r+w) <;> omega
    clear * - cut we wu wp gc so big v0 an ii iv bi bn er en eu
    rcases cut with he|he <;> by_cases ae:a=0 <;> omega
  · linarith only [h,gc,v0,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]

theorem evenSmall64 (p:P=64) (s:EvenSite47 P i b v kd r e w a G c):
    117*v-111*i+(-15)*b≤55*kd+42*r-56*w-15*e+7*(a-a%2)+15*c:=by
  subst P
  rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
  · have am:0≤a-a%2:=by omega
    by_cases large:2≤ r
    · linarith only [large,eu,so,ii,bi,bn,iv,vn,cn,hw,am]
    have iu:i≤1:=by omega
    have disj:kd-r+w=0∨4≤ kd-r+w∨kd-r+w≤ -4:=by clear * - hm;omega
    clear hm hg
    have ru:r≤1:=by omega
    interval_cases r <;> rcases disj with hh|hh|hh <;> omega
  rcases gr with ge|⟨gg,gc⟩
  · subst G
    have ap:a%2≤a:=by omega
    have ap1:a%2≤1:=by omega
    have sep:2*(kd-r+w)≤64 ∨ kd-r+w=64 ∨ 2*(kd-r+w)=192 ∨ 128≤kd-r+w:=by
      clear * - hm
      omega
    clear hg hm
    rcases sep with q|q|q|q
    · linarith only [q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
    · by_contra! bad
      have rl:51≤r:=by
        by_contra! c
        have r0:r≤50:=by omega
        linarith only [bad,r0,q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
      have rh:r≤52:=by
        by_contra! c
        have r0:53≤r:=by omega
        linarith only [bad,r0,q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
      interval_cases r <;> first | omega | (by_cases vv:v=1 <;> by_cases iz:i=1 <;> omega)
    · by_contra! bad
      have rl:43≤r:=by
        by_contra! c
        have r0:r≤42:=by omega
        linarith only [bad,r0,q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
      have rh:r≤53:=by
        by_contra! c
        have r0:54≤r:=by omega
        linarith only [bad,r0,q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
      interval_cases r <;> first | omega | (by_cases vv:v=1 <;> by_cases iz:i=1 <;> omega)
    · linarith only [q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
  have ap:a%2≤a:=by omega
  have ap1:a%2≤1:=by omega
  by_cases big:2≤a
  · linarith only [big,gc,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
  by_cases vv:v=1
  · have av1:=av vv
    linarith only [av1,vv,gc,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
  have v0:v=0:=by omega
  have sep:6*(kd-r+w)-8*G≤ -64 ∨ 3*(kd-r+w)=4*G ∨ 64≤6*(kd-r+w)-8*G:=by
    clear * - hm hg
    omega
  rcases sep with h|h|h
  · linarith only [h,gc,v0,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
  · have cut:3*r=2*G ∨ 2*G+3≤3*r:=by
      clear * - we an wu iv vn h
      by_cases c0:r≤2*G-(kd-r+w) <;> omega
    clear * - cut we wu wp gc so big v0 an ii iv bi bn er en eu
    rcases cut with he|he <;> by_cases ae:a=0 <;> omega
  · linarith only [h,gc,v0,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]

end AstraLog6430
