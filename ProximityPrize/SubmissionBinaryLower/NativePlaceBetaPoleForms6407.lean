import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOddLocal6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial
set_option maxHeartbeats 1700000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
lemma uv8 (p q:F[X])(a:ι q≠0):
  rationalDerivative (ι p/ι q)=ι (p*q).derivative/(ι q)^2:=by
 rw[uv7 _ _ a,ufU,ufU,
  derivative_mul,map_add,map_mul,map_mul]
lemma uq2 (x:F) {v:E}(e:v≠0)(h:ord x v%2=1):
  rationalDerivative v≠0/\ord x (rationalDerivative v)=ord x v-1:=by
 obtain ⟨p,q,qreg,repr⟩:=IsFractionRing.div_surjective F[X] v;have a:=nonZeroDivisors.ne_zero qreg;have c:p≠0:=fun z=> e (by rw[<- repr,z,map_zero,zero_div])
 have b (p:F[X]) (c:p≠0):ι p≠0:=fun z=> c
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 have or:=uAV0 (x:=x) c a repr.symm;rw[or] at h
 have d:(p*q).rootMultiplicity x%2=1:=by
  rw[rootMultiplicity_mul (mul_ne_zero c a)];omega
 obtain ⟨nzD,ordD⟩:=(u4G x (p*q) (mul_ne_zero c a)).1 d
 have rationalD:rationalDerivative v=ι (p*q).derivative/(ι q)^2:=by
  rw[<- repr,uv8 _ _ (b _ a)]
 refine ⟨rationalD ▸ div_ne_zero (b _ nzD) (pow_ne_zero 2 (b _ a)),?_⟩;rw[rationalD,ord_div x (b _ nzD) (pow_ne_zero 2 (b _ a))];rw[ord_pow _ (b _ a),ord_algebraMap,ord_algebraMap,or,ordD,rootMultiplicity_mul (mul_ne_zero c a)];omega
lemma ugV (x:F) {v:E}(h:v≠0)(g:rationalDerivative v≠0):
  ord x v-ord x v%2<= ord x (rationalDerivative v):=by
 obtain ⟨p,q,qn,repr⟩:=IsFractionRing.div_surjective F[X] v;have a:=nonZeroDivisors.ne_zero qn;have c:p≠0:=fun z=> h (by rw[<- repr,z,map_zero,zero_div])
 have b (f:F[X]) (hn:f≠0):ι f≠0:=fun z=> hn ((IsFractionRing.injective F[X] E) (by simpa using z))
 have e:(p*q).derivative≠0:=fun z=> g (by
  rw[<- repr,uv8 _ _ (b _ a),z,map_zero,zero_div])
 have d:=(uAc0 x (p*q) (mul_ne_zero c a) e).1;rw[rootMultiplicity_mul (mul_ne_zero c a)] at d
 rw[<- repr,uv8 _ _ (b _ a),ord_div x (b _ e) (pow_ne_zero 2 (b _ a)),
  ord_pow x (b _ a),ord_algebraMap,ord_algebraMap,uo4 _ c a]
 omega
lemma uhJ (v:E):rationalDerivative (v^2)=0:=by
 rw[pow_two,ugO,mul_comm (rationalDerivative v) v];exact CharTwo.add_self_eq_zero _
lemma u5L (v:E):rationalDerivative (v^4)=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,uhJ]
lemma uDF8 (v:E):rationalDerivative (v^3)=v^2*rationalDerivative v:=by rw[show (3:ℕ)=2+1 by decide,pow_add,pow_one,ugO,uhJ,zero_mul,zero_add]
lemma u8Q (x:F)(p q:F[X])(a:q≠0)(f:q.derivative=0)(n:ℕ)(e:(X-C x)^n*q∣p.derivative):
  rationalDerivative (ι p/ι q)=0\/(n:ℤ)<= ord x (rationalDerivative (ι p/ι q)):=by
 have qn:ι q≠0:=fun z=> a ((IsFractionRing.injective F[X] E) (by simpa using z))
 have d:rationalDerivative (ι p/ι q)=ι p.derivative/ι q:=by
  rw[uv7 _ _ qn,ufU,ufU,f,
   map_zero,mul_zero,add_zero]
  field_simp
 by_cases b:p.derivative=0
 .exact Or.inl (by rw[d,b,map_zero,zero_div])
 refine Or.inr ?_;obtain ⟨U,hU⟩:=e;have g:U≠0:=fun z=> b (by rw[hU,z,mul_zero])
 have h:=congrArg (Polynomial.rootMultiplicity x) hU;have c:=pow_ne_zero n (X_sub_C_ne_zero x)
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero c a) g),
  rootMultiplicity_mul (mul_ne_zero c a),rootMultiplicity_X_sub_C_pow] at h
 rw[d,uo4 x b a];omega
omit [PerfectRing F 2] in
lemma u2Z (x:F) {a b c:E}(d:a≠0)(e:b≠0)(f:c≠0)(g:ord x a<ord x b)(i:ord x a<ord x c):ord x (a+b+c)=ord x a:=by
 rw[add_assoc]
 by_cases z:b+c=0
 .rw[z,add_zero]
 have h:=ulG x e f z;exact (uiJ x d z (by omega)).2
end
section
set_option maxRecDepth 4200
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
open Polynomial
local notation "E" => FractionRing F[X]
omit [PerfectRing F 2] in
private lemma uAZ2 (a b c V M d e R:E)(g:d≠0)(h:R≠0)(f:c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8):
  c=a*R^4*(((V+M*e^2*R/d^2)/R)^4+M^3)+b*V^2:=by
 rw[f,div_pow,show (V+M*e^2*R/d^2)^4=V^4+(M*e^2*R/d^2)^4 from
  add_pow_char_pow V (M*e^2*R/d^2) 2 2]
 field_simp;ring
lemma uAul (x:F)(U M lam:E)(a:M≠0)(c:lam≠0)(g:ord x M=0)(d:ord x lam=0)(f:rationalDerivative M=lam):
  U^4+M^3≠0/\ord x (U^4+M^3)<=1:=by
 have e:rationalDerivative (U^4+M^3)=M^2*lam:=by
  rw[ufR,u5L,uDF8,f,zero_add]
 have b:rationalDerivative (U^4+M^3)≠0:=e ▸ mul_ne_zero (pow_ne_zero 2 a) c
 have n:U^4+M^3≠0:=by
  intro z;apply b;rw[z];exact (uh9 _).mpr ⟨0,by simp⟩
 have h:=ugV x n b;rw[e,ord_mul _ (pow_ne_zero 2 a) c,ord_pow _ a,g,d] at h;exact ⟨n,by omega⟩
omit [CharP F 2] [PerfectRing F 2] in
private lemma uBAV (x:F)(U M:E)(a:M≠0)(c:ord x M=1):
  U^4+M^3≠0/\ord x (U^4+M^3)<=3:=by
 have m:ord x (M^3)=3:=by rw[ord_pow _ a,c];norm_num
 by_cases un:U=0
 .simpa only [un,zero_pow (by decide:4≠0),zero_add,m] using
   (show M^3≠0/\(3:ℤ)<=3 from ⟨pow_ne_zero 3 a,le_rfl⟩)
 have u:=ord_pow x un 4
 by_cases h:ord x (U^4)< ord x (M^3)
 .obtain ⟨n,e⟩:=uiJ x (pow_ne_zero 4 un) (pow_ne_zero 3 a) h
  exact ⟨n,by omega⟩
 .have b:ord x (M^3)< ord x (U^4):=by omega
  obtain ⟨n,e⟩:=uiJ x (pow_ne_zero 3 a) (pow_ne_zero 4 un) b;rw[add_comm] at n e;exact ⟨n,by omega⟩
omit [CharP F 2] [PerfectRing F 2] in
private lemma uAjP (x:F)(U M:E)(un:U≠0)(b:M≠0)(c:ord x M=1):ord x (U^4+M^3)=min (4*ord x U) 3:=by
 have m:ord x (M^3)=3:=by rw[ord_pow _ b,c];norm_num
 have u:ord x (U^4)=4*ord x U:=by rw[ord_pow _ un];norm_num
 by_cases h:4*ord x U<3
 .have a:ord x (U^4)< ord x (M^3):=by omega
  rw[(uiJ x (pow_ne_zero 4 un) (pow_ne_zero 3 b) a).2,u,min_eq_left h.le]
 .have a:ord x (M^3)< ord x (U^4):=by omega
  rw[add_comm,(uiJ x (pow_ne_zero 3 b) (pow_ne_zero 4 un) a).2,m,min_eq_right (by omega)]
omit [CharP F 2] [PerfectRing F 2] in
private lemma uAXo (x:F)(a b c:E)(f:a≠0)(g:b≠0)(d:c=a+b)(i:ord x a< ord x c):ord x a=ord x b:=by
 by_contra! h
 rcases lt_or_gt_of_ne h with ls|ls
 .have e:=(uiJ x f g ls).2
  rw[<-d] at e;omega
 .have e:=(uiJ x g f ls).2
  rw[add_comm,<-d] at e;omega
lemma uBVB (x:F)(a b c V M d e R lam:E)(yn τ:ℤ)(h:a≠0)(k:b≠0)(i:V≠0)(s:M≠0)(v:d≠0)(g:R≠0)(w:lam≠0)(m:ord x M=0)(o:ord x lam=0)(y:rationalDerivative M=lam)(bo:0<= ord x b)(co:0<= ord x c)(ad:ord x R<0)(l:c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8)(wr:5*(-ord x V)<= ord x a+ord x b-yn+8*τ)(aa:(ord x a+ord x b-yn)%2=0)(z:0<= yn/\yn<=1):
  3*(-ord x R)<= ord x a\/20*(-ord x R)+3*ord x b-3*yn<=7*ord x a+16*τ:=by
 let U:=(V+M*e^2*R/d^2)/R;let f:=U^4+M^3;obtain ⟨zn,zo⟩:=uAul x U M lam s w m o y;change f≠0 at zn;change ord x f<=1 at zo;have p:c=a*R^4*f+b*V^2:=uAZ2 a b c V M d e R v g l
 have j:ord x (a*R^4*f)=ord x a+4*ord x R+ord x f:=by
  rw[ord_mul _ (mul_ne_zero h (pow_ne_zero 4 g)) zn,ord_mul _ h (pow_ne_zero 4 g),ord_pow _ g];ring
 have t:ord x (b*V^2)=ord x b+2*ord x V:=by rw[ord_mul _ k (pow_ne_zero 2 i),ord_pow _ i];ring
 by_cases n:3*(-ord x R)<= ord x a
 .exact Or.inl n
 have q:ord x (a*R^4*f)< ord x c:=by rw[j];omega
 have r:=uAXo x _ _ _ (mul_ne_zero (mul_ne_zero h (pow_ne_zero 4 g)) zn)
  (mul_ne_zero k (pow_ne_zero 2 i)) p q
 rw[j,t] at r;have ac:20*(-ord x R)<=7*ord x a-3*ord x b+5*ord x f-2*yn+16*τ:=by omega
 by_cases yy:yn=0
 .have ab:ord x f%2=0:=by omega
  exact Or.inr (by omega)
 .exact Or.inr (by omega)
lemma uBVF (a b:ℤ)(e:0< a)(c:20*a<=7*b+3):
  11*a<=4*b:=by
 by_cases d:4<= a
 .omega
 have h:a=1\/a=2\/a=3:=by omega
 rcases h with h|h|h<;>rw[h] at c ⊢<;>omega
omit [PerfectRing F 2] in
lemma uAZ1 (x:F)(a b c V M d e R:E)(h k:ℤ)(i:a≠0)(m:b≠0)(j:V≠0)(s:M≠0)(v:d≠0)(g:R≠0)(p:ord x M=1)(w:h<= ord x c)(n:c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8)(wr:5*(-ord x V)+k<= ord x a+ord x b-1):
  4*(-ord x R)+h-3<= ord x a \/
   20*(-ord x R)<=7*ord x a-3*(ord x b-1)+10-2*k:=by
 let U:=(V+M*e^2*R/d^2)/R;let f:=U^4+M^3;obtain ⟨zn,zo⟩:=uBAV x U M s p;change f≠0 at zn;change ord x f<=3 at zo;have C:c=a*R^4*f+b*V^2:=uAZ2 a b c V M d e R v g n
 have l:ord x (a*R^4*f)=ord x a+4*ord x R+ord x f:=by
  rw[ord_mul _ (mul_ne_zero i (pow_ne_zero 4 g)) zn,ord_mul _ i (pow_ne_zero 4 g),ord_pow _ g];ring
 have t:ord x (b*V^2)=ord x b+2*ord x V:=by rw[ord_mul _ m (pow_ne_zero 2 j),ord_pow _ j];ring
 by_cases o:h<= ord x (a*R^4*f)
 .rw[l] at o
  exact Or.inl (by omega)
 have q:ord x (a*R^4*f)< ord x c:=by omega
 have r:=uAXo x _ _ _ (mul_ne_zero (mul_ne_zero i (pow_ne_zero 4 g)) zn)
  (mul_ne_zero m (pow_ne_zero 2 j)) C q
 rw[l,t] at r;exact Or.inr (by omega)
def BetaNodeRootOrder (a H ρ τ m c₀:ℤ):Prop:=
 ∃ F₀:ℤ,
  ((-m-ρ<1-2*τ/\F₀=a-4*m) \/
   (1-2*τ< -m-ρ/\F₀=a+4+4*ρ-8*τ) \/
   (-m-ρ=1-2*τ/\a+4+4*ρ-8*τ<= F₀/\F₀<= a+4*ρ+3)) /\
  ((c₀<= F₀/\c₀<=1+H-2*m)\/F₀=1+H-2*m)
omit [PerfectRing F 2] in
lemma uBVE (x:F)(a b c V M d e R:E)(p:ℤ)(q:a≠0)(bn:b≠0)(o:V≠0)(i:M≠0)(s:d≠0)(t:e≠0)(j:R≠0)(m:ord x M=1)(ac:ord x e=0)(dr:0< ord x d)(co:p<= ord x c)(ad:c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8):
  BetaNodeRootOrder (ord x a) (ord x b-1) (ord x R) (ord x d) (-ord x V) p:=by
 let l:=V/R;let k:=M*e^2/d^2;let U:=(V+M*e^2*R/d^2)/R;let f:=U^4+M^3;have g:U=l+k:=by unfold U l k;field_simp
 have u₁n:l≠0:=div_ne_zero o j;have u₂n:k≠0:=div_ne_zero (mul_ne_zero i (pow_ne_zero 2 t)) (pow_ne_zero 2 s);have u₁:ord x l=ord x V-ord x R:=ord_div x o j
 have u₂:ord x k=1-2*ord x d:=by
  unfold k
  rw[ord_div _ (mul_ne_zero i (pow_ne_zero 2 t)) (pow_ne_zero 2 s),
   ord_mul _ i (pow_ne_zero 2 t),ord_pow _ t,ord_pow _ s,m,ac]
  ring
 obtain ⟨zn,zo⟩:=uBAV x U M i m;change f≠0 at zn;change ord x f<=3 at zo;have ab:c=a*R^4*f+b*V^2:=uAZ2 a b c V M d e R s j ad
 have y:ord x (a*R^4*f)=ord x a+4*ord x R+ord x f:=by
  rw[ord_mul _ (mul_ne_zero q (pow_ne_zero 4 j)) zn,ord_mul _ q (pow_ne_zero 4 j),ord_pow _ j];ring
 have w:ord x (b*V^2)=ord x b+2*ord x V:=by rw[ord_mul _ bn (pow_ne_zero 2 o),ord_pow _ o];ring
 refine ⟨ord x (a*R^4*f),?_,?_⟩
 .rcases lt_trichotomy (ord x l) (ord x k) with h|h|h
  .obtain ⟨n,e⟩:=uiJ x u₁n u₂n h
   have Un:U≠0:=g.symm ▸ n;have v:4*ord x U<=3:=by rw[g,e];omega
   have xi:ord x f=4*ord x U:=by
    unfold f;rw[uAjP x U M Un i m,min_eq_left v]
   rw[y,xi,g,e];exact Or.inl ⟨by omega,by omega⟩
  .have lo:4*(1-2*ord x d)<= ord x f:=by
    by_cases u:U=0
    .unfold f
     rw[u,zero_pow (by decide:4≠0),zero_add,ord_pow _ i,m]
     omega
    have r:min (ord x l) (ord x k)<= ord x U:=
     g.symm ▸ ulG x u₁n u₂n (g ▸ u)
    unfold f;rw[uAjP x U M u i m];omega
   rw[y];exact Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)
  .obtain ⟨n,e⟩:=uiJ x u₂n u₁n h
   rw[add_comm] at n e;have Un:U≠0:=g.symm ▸ n;have v:4*ord x U<=3:=by rw[g,e];omega
   have xi:ord x f=4*ord x U:=by
    unfold f;rw[uAjP x U M Un i m,min_eq_left v]
   rw[y,xi,g,e];exact Or.inr (Or.inl ⟨by omega,by omega⟩)
 .by_cases hi:p<= ord x (a*R^4*f)
  .by_cases hj:p<=1+(ord x b-1)-2*(-ord x V)
   .exact Or.inl ⟨hi,hj⟩
   have z:ord x (b*V^2)< ord x c:=by rw[w];omega
   have ae:c=b*V^2+a*R^4*f:=ab.trans (add_comm _ _)
   have aa:=uAXo x _ _ _ (mul_ne_zero bn (pow_ne_zero 2 o))
    (mul_ne_zero (mul_ne_zero q (pow_ne_zero 4 j)) zn) ae z
   rw[w] at aa;omega
  .have z:ord x (a*R^4*f)< ord x c:=by omega
   have aa:=uAXo x _ _ _ (mul_ne_zero (mul_ne_zero q (pow_ne_zero 4 j)) zn)
    (mul_ne_zero bn (pow_ne_zero 2 o)) ab z
   rw[w] at aa;exact Or.inr (by omega)
