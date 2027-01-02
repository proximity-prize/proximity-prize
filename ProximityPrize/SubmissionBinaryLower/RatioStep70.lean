import ProximityPrize.SubmissionBinaryLower.RatioPoint69
import ProximityPrize.SubmissionBinaryLower.RatioCost70
import ProximityPrize.SubmissionBinaryLower.Mid72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh jZ ubQ
lemma miZ{d:oY}{s:TerminalPointNumbers}{db I dt b u n D y:ℤ}
  (l:aaH d s)(W:ukf db I dt d s)
  (j:Frame 5 0 d.qW b d.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (N:d=.zero->b=0)(A:0<=db)
  (H:(s.finalSource+u)%4<=1)(x: -2*((s.finalSource+u)%2)<=y)
  (G:u=0->0<n->0<s.secondNumerator->n-n%2<=D/\D-8<=y /\
    (s.secondNumerator-2*s.finalSource<=y\/2*D-s.secondNumerator+2*s.finalSource<=y))
  (E:0<s.secondNumerator->d.qW<=s.finalSource)
  (t:ads d.qW d.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading)
  (h:∀ c:ℤ,4*c<=s.leading->2*c<=s.middle+d.qW ->
    0<s.secondNumerator->2*s.terminalDenominator+s.finalSource+d.qW<2*s.secondNumerator+3*c ->
    s.secondNumerator-s.firstDirection+(2*s.terminalDenominator+s.finalSource)<s.leading+2*s.secondNumerator ->
    u=0/\0<n/\(s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)<=n \/
      2*s.secondNumerator+3*c-(2*s.terminalDenominator+s.finalSource)-d.qW<=2*n)):
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=d.qW
  let v:=d.RO
  8700*db+4850*I<=3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D+914*y /\
  0<=2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y:=by
 have V:=j.st.k
 have F:=j.st.so
 have rn:=j.st.rn
 have ii:=j.st.ii
 have an:=j.an
 have C:4*(0:ℤ)<=s.leading:=by clear*-an;omega
 have J:2*(0:ℤ)<=s.determinantRoot+d.qW:=by clear*-V;omega
 have L:3*(0:ℤ)<=2*s.determinantRoot-(s.secondNumerator-s.firstDirection)+
     3*d.qW-b-4*d.RO:=by clear*-F;omega
 have K:3*(0:ℤ)<=2*s.terminalDenominator+s.finalSource+d.qW:=by clear*-rn ii;omega
 refine⟨?_,mji j H x G E C J L K (.inl rfl)⟩
 rcases W with ⟨rfl,rfl,_⟩|⟨rfl,_,f⟩|⟨rfl,rfl,B,m,f⟩
 ·have o:=l.middle_lower
  have p:=hPM j H x G E C (by decide) (by clear*-J;omega) L K (.inl rfl) t
    (h 0 C (by clear*-o;omega))
  simpa only[mul_zero,add_zero] using p
 ·obtain⟨k,r,w,e⟩:=f.paid l
  have ord:=j.ord
  have zd:=j.zd
  norm_num at ord zd
  have U:u%2=0:=by clear*-ord k r w zd;omega
  have T:=j.lo
  have bi:=j.st.bi
  have lo:=f.low
  have three:=f.three
  have S:=f.noG
  clear*-U T k r w e S lo three bi A an x
  omega
 have so:=f.so l b j.st.bi N
 have z:=f.a
 have P:=f.det
 have R:3*dt<=2*s.terminalDenominator+s.finalSource+d.qW:=by
  have o:=f.b
  have a:=l.first_factor
  have M:=l.first_source_simple
  have c:=l.second_factor
  have Q:=l.cross_polynomial_nonneg
  have q:=l.D_eq
  clear*-z o a M c Q q ii
  omega
 have O:=f.pos
 have o:=f.b
 have p:=hPM j H x G E (c:=dt) (by clear*-z;omega)
   (by clear*-O;omega) P (by clear*-so;omega) R (.inr f.three) t
   (h dt (by clear*-z;omega) (by clear*-o;omega))
 clear*-p
 omega
