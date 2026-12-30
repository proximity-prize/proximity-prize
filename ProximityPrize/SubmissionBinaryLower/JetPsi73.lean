import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option maxHeartbeats 3000000
set_option maxRecDepth 7200
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
lemma uBjR (s:Coeff F)(u:F)(m:∀ z:F,z^2≠u)(l:detector s u=0)(g:determinant s u≠0) :
 s.c*s.e=s.a*s.i:=by
 have f:middle s=0:=uA82 m ((uAS6 s u).symm.trans l);rw[uAS6,f,zero_pow (by decide:8≠0),mul_zero,add_zero] at l
 have o {x y:F} (h:x^8+u^4*y^8=0) : x=0 /\ y=0:=by
  have id:(x^2+u*y^2)^4=0:=by
   rw[show (x^2+u*y^2)^4=(x^2)^4+(u*y^2)^4 from add_pow_char_pow _ _ 2 2]
   convert h using 1;ring
  have k:x^2+u*y^2=0:=by by_contra hn;exact pow_ne_zero 4 hn id
  have yy:y=0:=by
   by_contra hy
   apply m (x/y);rw[div_pow,div_eq_iff (pow_ne_zero 2 hy)];linear_combination k-CharTwo.two_eq_zero (R:=F)*(u*y^2)
  rw[yy,zero_pow (by decide:2≠0),mul_zero,add_zero] at k
  exact ⟨by by_contra hn;exact pow_ne_zero 2 hn k,yy⟩
 obtain ⟨h1,h2⟩:=o l;rw[uAtP,f,zero_pow (by decide:8≠0),mul_zero,add_zero] at g
 have n:s.a*s.d+s.b*s.c+u*(s.e*s.j+s.h*s.i)≠0:=by
  intro eq;rw[eq,zero_pow (by decide:8≠0)] at g
  exact g rfl
 unfold middle at f
 have p:(s.a*s.d+s.b*s.c)*(s.c*s.e+s.a*s.i)=0:=by
  linear_combination s.a*s.c*f+s.a^2*h2+s.c^2*h1-
    CharTwo.two_eq_zero (R:=F)*(s.a^2*s.c*s.j+s.a*s.c^2*s.h)
 have q:(s.e*s.j+s.h*s.i)*(s.c*s.e+s.a*s.i)=0:=by
  linear_combination s.e*s.i*f+s.e^2*h2+s.i^2*h1-
    CharTwo.two_eq_zero (R:=F)*(s.d*s.e^2*s.i+s.b*s.e*s.i^2)
 apply mul_left_cancel₀ n
 linear_combination p+u*q-CharTwo.two_eq_zero (R:=F)*
   ((s.a*s.d+s.b*s.c+u*(s.e*s.j+s.h*s.i))*s.a*s.i)
variable (p:Place F) (s y:Coeff F) (u:F)
lemma uBiA (k:u≠0)(us:p.ord u=1)(f:g y u≠0)(go:p.ord (g y u)=2)(w:y.c*y.e=y.a*y.i):
 p.lb (g1 y u/g y u) 0 /\ p.lb (g2 y u/g y u) (-2) /\
 p.lb (g3 y u/g y u+g1 y u/g y u/u^2) 0 /\
 p.lb (g2 y u/g y u+1/u^2) 1 /\ p.lb (g4 y u/g y u) (-1):=by
 obtain ⟨a,b,c,d,e,h,i,j⟩:=p.uqY y u k (.inl us) 2 (.inr go.ge);have n:=improve p (b:=8) a (by omega)
 have bb:=improve p (b:=8) b (by omega)
 have s:=improve p (b:=0) c (by omega)
 have dd:=improve p (b:=0) d (by omega)
 have ee:=improve p (b:=0) e (by omega)
 have t:=improve p (b:=0) h (by omega)
 have m:=improve p (b:=0) i (by omega)
 have v:=improve p (b:=0) j (by omega)
 have h1:p.lb u 1:=Or.inr us.ge;have h2:p.lb (u^2) 2:=by simpa using h1.power 2 (by decide)
 have h3:p.lb (u^3) 3:=by simpa using h1.power 3 (by decide)
 have h4:p.lb (u^4) 4:=by simpa using h1.power 4 (by decide)
 have b0:p.lb (c0 y u) 4:=(n.weaken (by decide)).add (h4.mul ee)
 have l:p.lb (c1 y u) 4:=(bb.weaken (by decide)).add (h4.mul t)
 have b2:p.lb (c2 y u) 0:=s.add ((h4.mul m).weaken (by decide))
 have o:p.lb (c3 y u) 0:=dd.add ((h4.mul v).weaken (by decide))
 have ec:p.lb (y.e^8) 8:=by
  have r:¬p.lb (y.c^8) 1:=by
   intro lb;have ad:p.lb (c2 y u) 1:=lb.add ((h4.mul m).weaken (by decide))
   have z:p.lb (g y u) 3:=(((b0.weaken (by decide)).add ((h1.mul l).weaken (by decide))).add
      ((h2.mul ad).weaken (by decide))).add ((h3.mul o).weaken (by decide))
   have:=z.resolve_left f;omega
  have q:y.c^8≠0:=fun h=>r (.inl h)
  have co:p.ord (y.c^8)=0:=by
   have lo:=s.resolve_left q;have hi:¬ 1<=p.ord (y.c^8):=fun h=>r (.inr h)
   omega
  have eq:y.e^8=y.a^8*y.i^8/y.c^8:=by
   rw[eq_div_iff q,mul_comm,<-mul_pow,w,mul_pow]
  rw[eq];exact ((n.mul m).div q).weaken (by omega)
 have x:p.lb (g1 y u) 2:=(l.weaken (by decide)).add ((h2.mul o).weaken (by decide))
 have ab:p.lb (g2 y u) 0:=b2.add ((h1.mul o).weaken (by decide))
 have ac:p.lb (g4 y u) 1:=(((ec.weaken (by decide)).add ((h1.mul t).weaken (by decide))).add
    ((h2.mul m).weaken (by decide))).add ((h3.mul v).weaken (by decide))
 refine ⟨(x.div f).weaken (by omega),(ab.div f).weaken (by omega),?_,?_,(ac.div f).weaken (by omega)⟩
 .have id:g3 y u/g y u+g1 y u/g y u/u^2=c1 y u/g y u/u^2:=by
   unfold g3 g1;field_simp;linear_combination CharTwo.two_eq_zero (R:=F)*(u^2*c3 y u)
  rw[id];have h:=p.pow k 2;norm_num at h;exact ((l.div f).div (pow_ne_zero 2 k)).weaken (by omega)
 .have id:g2 y u/g y u+1/u^2=(c0 y u+u*c1 y u)/g y u/u^2:=by
   field_simp;unfold g g2;linear_combination CharTwo.two_eq_zero (R:=F)*(u^2*(c2 y u+u*c3 y u))
  rw[id];have ae:p.lb (c0 y u) 8:=n.add ((h4.mul ec).weaken (by decide))
  have h:=p.pow k 2;norm_num at h;exact ((((ae.weaken (show 5<=(8:ℤ) by decide)).add (h1.mul l)).div f).div (pow_ne_zero 2 k)).weaken (by omega)
lemma uDMI (d:Hasse F)(f:d.d1 u≠0)(a:u≠0)(us:p.ord u=1)(e:g s u≠0)(b:g y u≠0)(c:g s u*g y u=1)(go:p.ord (g y u)=2)(o:∀ z:F,z^2≠u)(k:detector y u=0)(j:determinant y u≠0)(A:F)(i:p.lb A 0):
 p.lb (psiV s u A) (-3):=by
 obtain ⟨bp,bq,br,bt,bm⟩:=uBiA p y u a us b go (uBjR y u o k j);let B:=g1 y u/g y u;let C:=g2 y u/g y u;let D:=g3 y u/g y u;let M:=g4 y u/g y u;have h:u/g s u=u*g y u:=by rw[div_eq_iff e,mul_assoc,mul_comm (g y u),c,mul_one]
 have id:psiV s u A=A^10*((D+B/u^2)^2+C*(C+1/u^2)^2+(B^2+C)*(M+u*g y u/u^4)):=by
  rw[(uA0I s y u d f c e b a A).1,h];dsimp only[B,C,D,M];rw[add_pow_char _ _ 2,add_pow_char _ _ 2];field_simp
  <;> ring
 rw[id]
 have m:p.lb (u*g y u/u^4) (-1):=by
  have l:p.lb (u*g y u) 3:=Or.inr (by rw[p.mul a b,us,go];decide)
  have:=p.pow a 4;norm_num at this;exact (l.div (pow_ne_zero 4 a)).weaken (by omega)
 have n:p.lb (B^2+C) (-2):=((bp.power 2 (by decide)).weaken (by decide)).add bq
 have v:p.lb ((D+B/u^2)^2+C*(C+1/u^2)^2+(B^2+C)*(M+u*g y u/u^4)) (-3):=
  (((br.power 2 (by decide)).weaken (by decide)).add
    ((bq.mul (bt.power 2 (by decide))).weaken (by decide))).add (n.mul (bm.add m))
 exact ((i.power 10 (by decide)).mul v).weaken (by decide)
end
