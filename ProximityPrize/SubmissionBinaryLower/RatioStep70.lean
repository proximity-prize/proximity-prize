import ProximityPrize.SubmissionBinaryLower.RatioPoint69
import ProximityPrize.SubmissionBinaryLower.RatioCost70
import ProximityPrize.SubmissionBinaryLower.Mid72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
lemma uDF6 {d:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D y:ℤ}(h:TerminalPointRows d s)(mv:ukf db dp dt d s)(f:Frame 5 0 d.lowAllowance b d.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)(bz:d=.zero -> b=0)(aa:0<=db)(t:(s.finalSource+u)%4 <= 1)(l: -2*((s.finalSource+u)%2) <= y)(o:u=0 -> 0<n -> 0<s.secondNumerator -> n-n%2 <= D /\ D-8 <= y /\
    (s.secondNumerator-2*s.finalSource <= y \/ 2*D-s.secondNumerator+2*s.finalSource <= y))(no:0<s.secondNumerator -> d.lowAllowance<=s.finalSource)(z:Middle69 d.lowAllowance d.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading)(x:∀ c:ℤ,4*c<=s.leading -> 2*c<=s.middle+d.lowAllowance ->
    0<s.secondNumerator -> 2*s.terminalDenominator+s.finalSource+d.lowAllowance<2*s.secondNumerator+3*c ->
    s.secondNumerator-s.firstDirection+(2*s.terminalDenominator+s.finalSource)<s.leading+2*s.secondNumerator ->
    u=0 /\ 0<n /\ (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)<=n \/
      2*s.secondNumerator+3*c-(2*s.terminalDenominator+s.finalSource)-d.lowAllowance<=2*n)) :
  let k:=s.determinantRoot;let e:=s.finalSource;let r:=2*s.terminalDenominator+e;let g:=s.secondNumerator;let w:=g-s.firstDirection;let i:=d.lowAllowance;let v:=d.threeCredit
  8700*db+4850*dp <= 3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D+914*y /\
  0 <= 2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y:=by
 have ki:=f.st.k;have si:=f.st.so;have rn:=f.st.rn;have ii:=f.st.ii;have an:=f.an;have ha:4*(0:ℤ)<=s.leading:=by clear*-an;omega
 have hk:2*(0:ℤ)<=s.determinantRoot+d.lowAllowance:=by clear*-ki;omega
 have hw:3*(0:ℤ)<=2*s.determinantRoot-(s.secondNumerator-s.firstDirection)+
     3*d.lowAllowance-b-4*d.threeCredit:=by clear*-si;omega
 have hr:3*(0:ℤ)<=2*s.terminalDenominator+s.finalSource+d.lowAllowance:=by clear*-rn ii;omega
 refine ⟨?_,uDFy f t l o no ha hk hw hr (.inl rfl)⟩;rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .have j:=h.middle_lower
  have p:=uBDd f t l o no ha (by decide) (by clear*-hk;omega) hw hr (.inl rfl) z
    (x 0 ha (by clear*-j;omega))
  simpa only[mul_zero,add_zero] using p
 .obtain ⟨k,r,w,e⟩:=raw.paid h
  have ord:=f.ord;have zd:=f.zd;norm_num at ord zd;have hu:u%2=0:=by clear*-ord k r w zd;omega
  have hd:=f.lo;have bi:=f.st.bi;have lo:=raw.low;have three:=raw.three;have gg:=raw.noG;clear*-hu hd k r w e gg lo three bi aa an l;omega
 have so:=raw.so h b f.st.bi bz;have ca:=raw.a;have ck:=raw.det
 have cr:3*dt<=2*s.terminalDenominator+s.finalSource+d.lowAllowance:=by
  have j:=raw.b;have a:=h.first_factor;have b1:=h.first_source_simple;have c:=h.second_factor;have cp:=h.cross_polynomial_nonneg;have q:=h.D_eq;clear*-ca j a b1 c cp q ii;omega
 have ch:=raw.pos;have j:=raw.b
 have p:=uBDd f t l o no (c:=dt) (by clear*-ca;omega) (by clear*-ch;omega) ck (by clear*-so;omega) cr (.inr raw.three) z
   (x dt (by clear*-ca;omega) (by clear*-j;omega))
 clear*-p;omega
