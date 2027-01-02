import ProximityPrize.SubmissionBinaryLower.RatioLocal069
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh jZ ubQ
lemma miW{d:oY}{s:TerminalPointNumbers}{db I dt b u n D y:ℤ}
  (j:aaH d s)(T:ukf db I dt d s)
  (h:Frame 5 0 d.qW b d.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (K:d=.zero->b=0)(z:0<=db)
  (x:(s.finalSource+u)%4<=1)(l: -2*((s.finalSource+u)%2)<=y)
  (t:u=0->0<n->0<s.secondNumerator->n-n%2<=D/\D-8<=y /\
    (s.secondNumerator-2*s.finalSource<=y\/2*D-s.secondNumerator+2*s.finalSource<=y))
  (o:0<s.secondNumerator->d.qW<=s.finalSource):
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=d.qW
  let v:=d.RO
  721*db+373*I<=443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D+132*y /\
  0<=1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y /\
  0<=1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y:=by
 have S:=h.st.k
 have U:=h.st.so
 have rn:=h.st.rn
 have ii:=h.st.ii
 have an:=h.an
 have A:4*(0:ℤ)<=s.leading:=by clear*-an;omega
 have C:2*(0:ℤ)<=s.determinantRoot+d.qW:=by clear*-S;omega
 have G:3*(0:ℤ)<=2*s.determinantRoot-(s.secondNumerator-s.firstDirection)+
     3*d.qW-b-4*d.RO:=by clear*-U;omega
 have E:3*(0:ℤ)<=2*s.terminalDenominator+s.finalSource+d.qW:=by clear*-rn ii;omega
 refine⟨?_,mjg h x l t o A C G E (.inl rfl),mjh h x l t o A C G E (.inl rfl)⟩
 rcases T with ⟨rfl,rfl,_⟩|⟨rfl,_,f⟩|⟨rfl,rfl,B,m,f⟩
 ·have p:=hPL h x l t o A C G E (.inl rfl)
  simpa only[mul_zero,add_zero] using p
 ·obtain⟨k,r,w,e⟩:=f.paid j
  have ord:=h.ord
  have zd:=h.zd
  norm_num at ord zd
  have R:u%2=0:=by clear*-ord k r w zd;omega
  have Q:=h.lo
  have bi:=h.st.bi
  have lo:=f.low
  have three:=f.three
  have P:=f.noG
  clear*-R Q k r w e P lo three bi z an l
  omega
 have so:=f.so j b h.st.bi K
 have H:=f.a
 have M:=f.det
 have O:3*dt<=2*s.terminalDenominator+s.finalSource+d.qW:=by
  have L:=f.b
  have a:=j.first_factor
  have J:=j.first_source_simple
  have c:=j.second_factor
  have N:=j.cross_polynomial_nonneg
  have q:=j.D_eq
  clear*-H L a J c N q ii
  omega
 have p:=hPL h x l t o (c:=dt) (by clear*-H;omega)
   (by clear*-M;omega) (by clear*-so;omega) O (.inr f.three)
 clear*-p
 omega
