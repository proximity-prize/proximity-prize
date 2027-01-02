import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOddLocal6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
set_option maxHeartbeats 500000
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
lemma mLq (D V S Y zd z a Z G yd f W c:E)
  (h:V≠0) (g:S≠0) (j:Y≠0) (o:f≠0) (n:W≠0)
  (m:z^4=zd) (k:c^4=V*S*Y) (l:D=f*W)
  (e:V*S*Y+zd*(D*V)^4=zd*a*Z^2*S^2/V+(G/D)*S*Y*yd*f*V):
  (z*(D*V)/c+1)^4=zd*a*Z^2*S/(V^2*Y)+G*yd/W:=by
 have b (U:E):(U+1)^4=U^4+1:=by
  simp only[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,one_pow]
 have d:=mul_ne_zero (mul_ne_zero h g) j
 rw[b,div_pow,mul_pow,m,k]
 calc
  _=(V*S*Y+zd*(D*V)^4)/(V*S*Y):=by rw[add_div,div_self d,add_comm]
  _=(zd*a*Z^2*S^2/V+(G/D)*S*Y*yd*f*V)/(V*S*Y):=by rw[e]
  _=_:=by
   rw[l]
   field_simp
   <;> ring
omit [CharP F 2] in
lemma hTI (x:F) (D V S Y zd z a:E)
  (c:D≠0) (b:V≠0) (g:S≠0) (j:Y≠0) (f:z≠0) (h:a≠0)
  (l:z^4=zd) (k:a^4=V*S*Y):
  4*ord x (z*(D*V)/a)=ord x zd+4*ord x D+3*ord x V-ord x S-ord x Y:=by
 have e:=congrArg (ord x) l
 have d:=congrArg (ord x) k
 rw[tI x f] at e
 rw[tI x h,sC x (mul_ne_zero b g) j,sC x b g] at d
 rw[Xq x (mul_ne_zero f (mul_ne_zero c b)) h,
  sC x f (mul_ne_zero c b),sC x c b]
 push_cast at e d
 linarith only[e,d]
