import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Gj.KO
set_option maxHeartbeats 3000000
set_option maxRecDepth 7200
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
lemma ltG(s:agc F)(u:F)(n:∀ z:F,z^2≠u)
 (l:aze s u=0)(g:determinant s u≠0):
 s.c*s.e=s.a*s.i:=by
 have f:middle s=0:=hAL n ((edS s u).symm.trans l)
 rw[edS,f,zero_pow (by decide:8≠0),mul_zero,add_zero] at l
 have A {x y:F}(h:x^8+u^4*y^8=0):x=0/\y=0:=by
  have v:(x^2+u*y^2)^4=0:=by
   rw[show (x^2+u*y^2)^4=(x^2)^4+(u*y^2)^4 from add_pow_char_pow _ _ 2 2]
   convert h using 1;ring
  have k:x^2+u*y^2=0:=by by_contra m;exact pow_ne_zero 4 m v
  have o:y=0:=by
   by_contra t
   apply n (x/y)
   rw[div_pow,div_eq_iff (pow_ne_zero 2 t)]
   linear_combination k-CharTwo.two_eq_zero (R:=F)*(u*y^2)
  rw[o,zero_pow (by decide:2≠0),mul_zero,add_zero] at k
  exact⟨by by_contra m;exact pow_ne_zero 2 m k,o⟩
 obtain⟨h1,h2⟩:=A l
 rw[hIG,f,zero_pow (by decide:8≠0),mul_zero,add_zero] at g
 have w:s.a*s.d+s.b*s.c+u*(s.e*s.j+s.h*s.i)≠0:=by
  intro r
  rw[r,zero_pow (by decide:8≠0)] at g
  exact g rfl
 unfold middle at f
 have p:(s.a*s.d+s.b*s.c)*(s.c*s.e+s.a*s.i)=0:=by
  linear_combination s.a*s.c*f+s.a^2*h2+s.c^2*h1-
    CharTwo.two_eq_zero (R:=F)*(s.a^2*s.c*s.j+s.a*s.c^2*s.h)
 have q:(s.e*s.j+s.h*s.i)*(s.c*s.e+s.a*s.i)=0:=by
  linear_combination s.e*s.i*f+s.e^2*h2+s.i^2*h1-
    CharTwo.two_eq_zero (R:=F)*(s.d*s.e^2*s.i+s.b*s.e*s.i^2)
 apply mul_left_cancel₀ w
 linear_combination p+u*q-CharTwo.two_eq_zero (R:=F)*
   ((s.a*s.d+s.b*s.c+u*(s.e*s.j+s.h*s.i))*s.a*s.i)
variable (p:ael F)(s y:agc F)(u:F)
lemma lsu(r:u≠0)(L:p.ord u=1)(m:g y u≠0)(T:p.ord (g y u)=2)
 (f:y.c*y.e=y.a*y.i):
 p.lb (g1 y u/g y u) 0/\p.lb (g2 y u/g y u) (-2) /\
 p.lb (g3 y u/g y u+g1 y u/g y u/u^2) 0 /\
 p.lb (g2 y u/g y u+1/u^2) 1/\p.lb (g4 y u/g y u) (-1):=by
 obtain⟨a,b,c,d,e,h,i,j⟩:=p.uqY y u r (.inl L) 2 (.inr T.ge)
 have w:=aeh p (b:=8) a oT
 have O:=aeh p (b:=8) b oT
 have G:=aeh p (b:=0) c oT
 have P:=aeh p (b:=0) d oT
 have Q:=aeh p (b:=0) e oT
 have J:=aeh p (b:=0) h oT
 have v:=aeh p (b:=0) i oT
 have K:=aeh p (b:=0) j oT
 have k:p.lb u 1:=Or.inr L.ge
 have C:p.lb (u^2) 2:=by simpa using k.QB 2 oQ
 have I:p.lb (u^3) 3:=by simpa using k.QB 3 oQ
 have l:p.lb (u^4) 4:=by simpa using k.QB 4 oQ
 have M:p.lb (c0 y u) 4:=(w.weaken oQ).add (l.mul Q)
 have t:p.lb (c1 y u) 4:=(O.weaken oQ).add (l.mul J)
 have N:p.lb (c2 y u) 0:=G.add ((l.mul v).weaken oQ)
 have A:p.lb (c3 y u) 0:=P.add ((l.mul K).weaken oQ)
 have H:p.lb (y.e^8) 8:=by
  have E:¬p.lb (y.c^8) 1:=by
   intro lb
   have s:p.lb (c2 y u) 1:=lb.add ((l.mul v).weaken oQ)
   have z:p.lb (g y u) 3:=(((M.weaken oQ).add ((k.mul t).weaken oQ)).add
      ((C.mul s).weaken oQ)).add ((I.mul A).weaken oQ)
   have:=z.resolve_left m
   omega
  have B:y.c^8≠0:=fun h=>E (.inl h)
  have U:p.ord (y.c^8)=0:=by
   have W:=G.resolve_left B
   have V:¬ 1<=p.ord (y.c^8):=fun h=>E (.inr h)
   omega
  have S:y.e^8=y.a^8*y.i^8/y.c^8:=by
   rw[eq_div_iff B,mul_comm,<-mul_pow,f,mul_pow]
  rw[S]
  exact((w.mul v).div B).weaken oT
 have n:p.lb (g1 y u) 2:=(t.weaken oQ).add ((C.mul A).weaken oQ)
 have o:p.lb (g2 y u) 0:=N.add ((k.mul A).weaken oQ)
 have q:p.lb (g4 y u) 1:=(((H.weaken oQ).add ((k.mul J).weaken oQ)).add
    ((C.mul v).weaken oQ)).add ((I.mul K).weaken oQ)
 refine⟨(n.div m).weaken oT,(o.div m).weaken oT,?_,?_,(q.div m).weaken oT⟩
 ·have D:g3 y u/g y u+g1 y u/g y u/u^2=c1 y u/g y u/u^2:=by
   unfold g3 g1
   field_simp
   linear_combination CharTwo.two_eq_zero (R:=F)*(u^2*c3 y u)
  rw[D]
  have h:=p.pow r 2
  norm_num at h
  exact((t.div m).div (pow_ne_zero 2 r)).weaken oT
 ·have D:g2 y u/g y u+1/u^2=(c0 y u+u*c1 y u)/g y u/u^2:=by
   field_simp
   unfold g g2
   linear_combination CharTwo.two_eq_zero (R:=F)*(u^2*(c2 y u+u*c3 y u))
  rw[D]
  have x:p.lb (c0 y u) 8:=w.add ((l.mul H).weaken oQ)
  have h:=p.pow r 2
  norm_num at h
  exact((((x.weaken (show 5<=(8:ℤ) by decide)).add (k.mul t)).div m).div (pow_ne_zero 2 r)).weaken oT
lemma mnz(d:Om F)(du:d.d1 u≠0)
 (a:u≠0)(h:p.ord u=1)(f:g s u≠0)(c:g y u≠0)(b:g s u*g y u=1)
 (e:p.ord (g y u)=2)(t:∀ z:F,z^2≠u)(m:aze y u=0)(l:determinant y u≠0)
 (A:F)(k:p.lb A 0):
 p.lb (akQ s u A) (-3):=by
 obtain⟨bp,bq,br,bt,bm⟩:=lsu p y u a h c e (ltG y u t m l)
 let B:=g1 y u/g y u
 let C:=g2 y u/g y u
 let D:=g3 y u/g y u
 let M:=g4 y u/g y u
 have j:u/g s u=u*g y u:=by rw[div_eq_iff f,mul_assoc,mul_comm (g y u),b,mul_one]
 have r:akQ s u A=A^10*((D+B/u^2)^2+C*(C+1/u^2)^2+(B^2+C)*(M+u*g y u/u^4)):=by
  rw[(hyM s y u d du b f c a A).1,j]
  dsimp only[B,C,D,M]
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  field_simp
<;>ring
 rw[r]
 have o:p.lb (u*g y u/u^4) (-1):=by
  have n:p.lb (u*g y u) 3:=Or.inr (by rw[p.mul a c,h,e];decide)
  have:=p.pow a 4
  norm_num at this
  exact(n.div (pow_ne_zero 4 a)).weaken oT
 have q:p.lb (B^2+C) (-2):=((bp.QB 2 oQ).weaken oQ).add bq
 have v:p.lb ((D+B/u^2)^2+C*(C+1/u^2)^2+(B^2+C)*(M+u*g y u/u^4)) (-3):=
  (((br.QB 2 oQ).weaken oQ).add
    ((bq.mul (bt.QB 2 oQ)).weaken oQ)).add (q.mul (bm.add o))
 exact((k.QB 10 oQ).mul v).weaken oQ
