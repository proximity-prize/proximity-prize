import ProximityPrize.SubmissionBinaryLower.FlatCost72
import ProximityPrize.SubmissionBinaryLower.RatioStep70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
lemma uCEQ {f:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D d χ:ℤ}(l:TerminalPointRows f s)(mv:ukf db dp dt f s)(h:Frame 5 0 f.lowAllowance b f.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)(bz:f=.zero -> b=0)(aa:0<=db)(tw:(s.finalSource+u)%8<=1)(nd:u=0 -> 0<n -> 0<s.secondNumerator -> n-n%2<=D /\ (D+s.finalSource<=0 \/ 8∣D+2*s.finalSource))(no:0<s.secondNumerator -> f.lowAllowance<=s.finalSource)(y:Middle69 f.lowAllowance f.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading)(x:∀ c:ℤ,4*c<=s.leading -> 2*c<=s.middle+f.lowAllowance ->
    0<s.secondNumerator -> 2*s.terminalDenominator+s.finalSource+f.lowAllowance<2*s.secondNumerator+3*c ->
    s.secondNumerator-s.firstDirection+(2*s.terminalDenominator+s.finalSource)<s.leading+2*s.secondNumerator ->
    u=0 /\ 0<n /\ (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)<=n \/
      2*s.secondNumerator+3*c-(2*s.terminalDenominator+s.finalSource)-f.lowAllowance<=2*n))(pay:let j:=(s.secondNumerator-s.secondDenominator)/32
       2229*(j-j%2+2*(s.secondDenominator/32))-200*((s.finalSource+u)%8)<=d)
  (near:u=0 -> 0<n -> 0<s.secondNumerator -> (n+s.finalSource)%8<=1 /\
    (let j:=(s.secondNumerator-s.secondDenominator)/32
     let t:=(n+s.finalSource)/8
     2229*(j-j%2+2*(s.secondDenominator/32))+800*(t-t%2)-200*s.finalSource<=d))
  (cuts:ush f.lowAllowance (2*s.terminalDenominator+s.finalSource) s.finalSource
    (s.secondNumerator-s.firstDirection) s.secondNumerator s.leading s.secondDenominator u D χ)
  (chi0:s.crossPolynomial=0 -> 0<=χ) :
  let k:=s.determinantRoot;let e:=s.finalSource;let r:=2*s.terminalDenominator+e;let g:=s.secondNumerator;let w:=g-s.firstDirection;let i:=f.lowAllowance;let v:=f.threeCredit
  1676*db+985*dp-24*dt<=522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d:=by
 dsimp only;have ki:=h.st.k;have si:=h.st.so;have rn:=h.st.rn;have ii:=h.st.ii;have an:=h.an;have ha:4*(0:ℤ)<=s.leading:=by clear*-an;omega
 have hk:2*(0:ℤ)<=s.determinantRoot+f.lowAllowance:=by clear*-ki;omega
 have hw:3*(0:ℤ)<=2*s.determinantRoot-(s.secondNumerator-s.firstDirection)+
     3*f.lowAllowance-b-4*f.threeCredit:=by clear*-si;omega
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .have o:=l.middle_lower
  have ne:=x 0 ha (by clear*-o;omega)
  have p:=uAu7 h tw nd no (c:=0) (by clear*-ha;omega) (by decide)
     (by clear*-hk;omega) (by clear*-hw;omega) (by clear*-rn;omega) (.inl rfl) y ne pay near cuts
  clear*-p;omega
 .obtain ⟨k,r,w,e⟩:=raw.paid l
  have ou:=h.ord;have zd:=h.zd;have zn:=h.zn;norm_num at ou zd;have hd:=h.lo;have gg:=raw.noG;have lo:=raw.low;have three:=raw.three;have bi:=h.st.bi;have cx:=raw.cross;have cf:=l.umD;have de:=l.D_eq;have chi:=chi0 (by clear*-cx cf de e r;omega)
  have bound:0<=d:=by
   dsimp only at pay;clear*-ou k r w e zd zn gg pay;omega
  clear*-ou k r w e zd zn hd gg lo three chi bound;omega
 have so:=raw.so l b h.st.bi bz;have ca:=raw.a;have ck:=raw.det;have o:=raw.b;have ch:=raw.pos
 have cr:3*dt<=2*s.terminalDenominator+s.finalSource:=by
  have a:=l.first_factor;have z:=l.first_source_simple;have c:=l.second_factor;have cp:=l.cross_polynomial_nonneg;have q:=l.D_eq;have iv:=h.st.iv;have vn:=h.st.vn
  by_contra! bad
  have ni:f.lowAllowance=1:=by clear*-bad ca o a z c cp q ii iv vn;omega
  have kn:f.isNode=1:=raw.low.trans ni;have fy:=l.originY kn;have sy:=l.originY1 kn;have low:=l.cross_low;have zn:=l.second_denominator_nonneg;have fd:=l.first_denominator_nonneg;clear*-bad ca o a z c cp q ni fy sy low zn fd;split_ifs at fy sy <;> omega
 have ne:=x dt (by clear*-ca;omega) (by clear*-o;omega)
 have p:=uAu7 h tw nd no (c:=dt) ca (by clear*-ch;omega)
   ck (by clear*-so;omega) cr (.inr raw.three) y ne pay near cuts
 clear*-p;omega
open ucl
set_option maxHeartbeats 3500000
lemma uCEQ75 {d:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D d₁ d₂ χ:ℤ}(h:TerminalPointRows d s)(mv:ukf db dp dt d s)(f:Frame 5 0 d.lowAllowance b d.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)(bz:d=.zero -> b=0)(ab:0<=db)(tw:(s.finalSource+u)%8<=1)(nd:u=0 -> 0<n -> 0<s.secondNumerator -> n-n%2<=D /\ (D+s.finalSource<=0 \/ 8∣D+2*s.finalSource))(no:0<s.secondNumerator -> d.lowAllowance<=s.finalSource)(y:s.secondNumerator=0 -> s.secondNumerator-s.firstDirection<=0 \/ 1<=d.lowAllowance \/ 2<=s.leading)(z:s.secondNumerator=0 -> s.finalSource=1 -> d.lowAllowance+d.threeCredit=0)(x:Middle69 d.lowAllowance d.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading)(t:∀ c:ℤ,4*c<=s.leading -> 2*c<=s.middle+d.lowAllowance ->
    0<s.secondNumerator -> 2*s.terminalDenominator+s.finalSource+d.lowAllowance<2*s.secondNumerator+3*c ->
    s.secondNumerator-s.firstDirection+(2*s.terminalDenominator+s.finalSource)<s.leading+2*s.secondNumerator ->
    u=0 /\ 0<n /\ (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)<=n \/
      2*s.secondNumerator+3*c-(2*s.terminalDenominator+s.finalSource)-d.lowAllowance<=2*n))(o:let j:=(s.secondNumerator-s.secondDenominator)/32
       j-j%2+2*(s.secondDenominator/32)<=d₁)
  (pay2:-2*((s.finalSource+u)%8)<=d₂)
  (near:u=0 -> 0<n -> 0<s.secondNumerator -> (n+s.finalSource)%8<=1 /\
    8*((n+s.finalSource)/8-((n+s.finalSource)/8)%2)-2*s.finalSource<=d₂)
  (cuts:ush75 d.lowAllowance (2*s.terminalDenominator+s.finalSource) s.finalSource
    (s.secondNumerator-s.firstDirection) s.secondNumerator s.leading s.secondDenominator u D χ s.middle)
  (chi0:s.crossPolynomial=0 -> 0<=χ) (dpar:-(u%2)<=D) :
  let k:=s.determinantRoot;let e:=s.finalSource;let r:=2*s.terminalDenominator+e;let g:=s.secondNumerator;let w:=g-s.firstDirection;let i:=d.lowAllowance;let v:=d.threeCredit
  0<=(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*d₁+(13)*s.secondDenominator+(6)*db+(-4)*dp+(-10)*dt+(13)*(2*r-s.middle):=by
 dsimp only;have ki:=f.st.k;have si:=f.st.so;have rn:=f.st.rn;have ii:=f.st.ii;have an:=f.an;have ha:4*(0:ℤ)<=s.leading:=by clear*-an;omega
 have hk:2*(0:ℤ)<=s.determinantRoot+d.lowAllowance:=by clear*-ki;omega
 have hw:3*(0:ℤ)<=2*s.determinantRoot-(s.secondNumerator-s.firstDirection)+
     3*d.lowAllowance-b-4*d.threeCredit:=by clear*-si;omega
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .have l:=h.middle_lower
  have ne:=t 0 ha (by clear*-l;omega)
  have p:=uAu775 f tw nd no y z (c:=0) (by clear*-ha;omega) (by decide)
     (by clear*-hk;omega) (by clear*-hw;omega) (by clear*-rn;omega) (.inl rfl) x ne o pay2 near cuts
  clear*-p;omega
 .obtain ⟨k,r,w,e⟩:=raw.paid h
  have ou:=f.ord;have zd:=f.zd;have zn:=f.zn;norm_num at ou zd;have hd:=f.lo;have gg:=raw.noG;have lo:=raw.low;have three:=raw.three;have bi:=f.st.bi;have cx:=raw.cross;have cf:=h.umD;have de:=h.D_eq;have chi:=chi0 (by clear*-cx cf de e r;omega)
  have bb:=f.st.bn
  have aa:0<=d₁/\0<=d₂/\0<=D:=by
   dsimp only at o;clear*-ou k r w e zd zn gg o pay2 dpar;omega
  have mm:=raw.middle;clear*-ou k r w e zd zn hd gg lo three chi aa ab an bi bb mm;omega
 have so:=raw.so h b f.st.bi bz;have ca:=raw.a;have ck:=raw.det;have l:=raw.b;have ch:=raw.pos
 have cr:3*dt<=2*s.terminalDenominator+s.finalSource:=by
  have a:=h.first_factor;have b1:=h.first_source_simple;have c:=h.second_factor;have cp:=h.cross_polynomial_nonneg;have q:=h.D_eq;have iv:=f.st.iv;have vn:=f.st.vn
  by_contra! bad
  have ni:d.lowAllowance=1:=by clear*-bad ca l a b1 c cp q ii iv vn;omega
  have kn:d.isNode=1:=raw.low.trans ni;have fy:=h.originY kn;have sy:=h.originY1 kn;have low:=h.cross_low;have zn:=h.second_denominator_nonneg;have fd:=h.first_denominator_nonneg;clear*-bad ca l a b1 c cp q ni fy sy low zn fd;split_ifs at fy sy <;> omega
 have ne:=t dt (by clear*-ca;omega) (by clear*-l;omega)
 have p:=uAu775 f tw nd no y z (c:=dt) ca (by clear*-ch;omega)
   ck (by clear*-so;omega) cr (.inr raw.three) x ne o pay2 near cuts
 clear*-p;omega
end ProximityPrize.SubmissionBinaryLower.T60
