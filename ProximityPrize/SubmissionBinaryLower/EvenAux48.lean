import ProximityPrize.SubmissionBinaryLower.EvenGap47
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace AstraLog6430
variable {P i b v kd r e w a G c:ℤ}

theorem evenAux48 (p:P=8∨P=16) (s:EvenSite47 P i b v kd r e w a G c):
    15*v-13*i+(-3)*b≤6*kd+6*r-7*w-2*e+(a-a%2)+2*c:=by
  rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
  · have re:e≤ r:=by omega
    have am:0≤ a-a%2:=by omega
    by_cases vv:v=1
    · by_cases large:3≤ r
      · linarith only [large,eu,so,ii,bn,cn,hw,am,vv]
      have disj:kd-r+w=0∨4≤ kd-r+w∨kd-r+w≤ -4:=by
        clear * - p hm
        rcases p with p|p <;> subst P <;> omega
      clear hm hg
      interval_cases r <;> rcases disj with hh|hh|hh <;> omega
    have:=show v=0 by omega
    linarith only [re,am,so,ii,bn,cn,hw,this]
  rcases gr with ge|⟨gg,gc⟩
  · subst G
    rcases p with hp|hp
    · subst P
      have ap:a%2≤a:=by omega
      have ap1:a%2≤1:=by omega
      have sep:2*(kd-r+w)≤8 ∨ kd-r+w=8 ∨ 2*(kd-r+w)=24 ∨ 16≤kd-r+w:=by
        clear * - hm
        omega
      clear hg hm
      rcases sep with q|q|q|q
      · linarith only [q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
      · by_contra! bad
        have rl:6≤r:=by
          by_contra! c
          have r0:r≤5:=by omega
          linarith only [bad,r0,q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
        have rh:r≤6:=by
          by_contra! c
          have r0:7≤r:=by omega
          linarith only [bad,r0,q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
        interval_cases r <;> first | omega | (by_cases vv:v=1 <;> by_cases iz:i=1 <;> omega)
      · by_contra! bad
        have rl:6≤r:=by
          by_contra! c
          have r0:r≤5:=by omega
          linarith only [bad,r0,q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
        have rh:r≤8:=by
          by_contra! c
          have r0:9≤r:=by omega
          linarith only [bad,r0,q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
        interval_cases r <;> first | omega | (by_cases vv:v=1 <;> by_cases iz:i=1 <;> omega)
      · linarith only [q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
    · subst P
      have ap:a%2≤a:=by omega
      have ap1:a%2≤1:=by omega
      have sep:2*(kd-r+w)≤16 ∨ kd-r+w=16 ∨ 2*(kd-r+w)=48 ∨ 32≤kd-r+w:=by
        clear * - hm
        omega
      clear hg hm
      rcases sep with q|q|q|q
      · linarith only [q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
      · by_contra! bad
        have rl:13≤r:=by
          by_contra! c
          have r0:r≤12:=by omega
          linarith only [bad,r0,q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
        have rh:r≤13:=by
          by_contra! c
          have r0:14≤r:=by omega
          linarith only [bad,r0,q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
        interval_cases r <;> first | omega | (by_cases vv:v=1 <;> by_cases iz:i=1 <;> omega)
      · by_contra! bad
        have rl:11≤r:=by
          by_contra! c
          have r0:r≤10:=by omega
          linarith only [bad,r0,q,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
        have rh:r≤16:=by
          by_contra! c
          have r0:17≤r:=by omega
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
  have sep:6*(kd-r+w)-8*G≤ -8 ∨ 3*(kd-r+w)=4*G ∨ 8≤6*(kd-r+w)-8*G:=by
    clear * - hm hg p
    rcases p with h|h <;> subst P <;> omega
  rcases sep with h|h|h
  · linarith only [h,gc,v0,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]
  · have cut:3*r=2*G ∨ 2*G+3≤3*r:=by
      clear * - we an wu iv vn h
      by_cases c0:r≤2*G-(kd-r+w) <;> omega
    clear * - cut we wu wp gc so big v0 an ii iv bi bn er en eu
    rcases cut with he|he <;> by_cases ae:a=0 <;> omega
  · linarith only [h,gc,v0,ii,iv,bi,bn,vn,en,eu,so,cn,an,ap,ap1,wp,wu,we]

end AstraLog6430
