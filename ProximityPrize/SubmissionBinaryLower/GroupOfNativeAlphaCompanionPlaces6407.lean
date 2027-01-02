import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl lY Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
private lemma uy1(a:K[X])(h:a≠0):ji a≠0:=
 fun z=>h ((IsFractionRing.injective K[X] E) (by simpa using z))
namespace CQ
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma u1t(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (a:A.P=0):
  ∃ k:K,k≠0/\B.den=C k*A.lU.den/\B.num=C k*A.lU.num /\
   A.tA B=C k*A.G /\
   Kr (C A.eta) B.num B.den=(C k)^4*A.Y /\
   A.ag5 B=ji (C k)*A.phi:=by
 have zero:A.ab7 B=0:=by
  have n:ji (A.ab7 B)=0:=
   sq_eq_zero_iff.mp ((mul_eq_zero.mp ((A.aIC B).symm.trans a)).resolve_left B.next_ne)
  exact(IsFractionRing.injective K[X] E) (by simpa using n)
 have ab7:A.lU.num*B.den=B.num*A.lU.den:=
  (eq_neg_of_add_eq_zero_left zero).trans (CharTwo.neg_eq _)
 have c:A.lU.den∣B.den:=by
  apply A.lU.coprime.symm.dvd_of_dvd_mul_right
  rw[mul_comm,ab7,mul_comm]
  exact dvd_mul_right _ _
 have d:B.den∣A.lU.den:=by
  apply B.coprime.symm.dvd_of_dvd_mul_right
  rw[mul_comm,<-ab7,mul_comm]
  exact dvd_mul_right _ _
 have b:B.den.natDegree<=A.lU.den.natDegree:=natDegree_le_of_dvd d A.lU.abU
 obtain⟨g,hg⟩:=c
 have j:g≠0:=fun z=>B.abU (by rw[hg,z,mul_zero])
 have l:g.natDegree=0:=by
  rw[hg,natDegree_mul A.lU.abU j] at b
  clear*-b;omega
 let k:=g.coeff 0
 have h:g=C k:=eq_C_of_natDegree_eq_zero l
 have m:k≠0:=fun z=>j (by rw[h,z,map_zero])
 have e:B.den=C k*A.lU.den:=by rw[hg,h,mul_comm]
 have f:B.num=C k*A.lU.num:=by
  apply mul_right_cancel₀ A.lU.abU
  rw[<-ab7,e]
  ring
 refine⟨k,m,e,f,?_,?_,?_⟩
 ·unfold tA G aDT
  rw[e,f]
  ring
 ·unfold CQ.Y Kr
  rw[e,f]
  ring
 ·unfold ag5 phi tA G aDT
  rw[e,f]
  simp only[map_add,map_mul]
  ring
lemma fvE(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (a:A.P=0)(b:A.ag5 B≠0):
  B.den.natDegree=A.lU.den.natDegree/\A.phi≠0 /\
   jO (A.ag5 B)=jO A.phi /\
   jO (Hj A.lU.next)=jO B.next+2*(A.lU.den.natDegree:ℤ):=by
 obtain⟨k,kn,hd,_,_,_,hp⟩:=A.u1t B a
 have e:=C_ne_zero.mpr kn
 have c:B.den.natDegree=A.lU.den.natDegree:=by
  rw[hd,natDegree_mul e A.lU.abU,natDegree_C,zero_add]
 have f:A.phi≠0:=fun z=>b (by rw[hp,z,mul_zero])
 have g:jO (A.ag5 B)=jO A.phi:=by
  rw[hp,EU (uy1 _ e) f,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add]
 have u:=congrArg jO B.odd_eq
 have d:=uy1 _ B.abU
 rw[EU B.next_ne (pow_ne_zero 2 d),El d,spatialDegree_algebraMap,c] at u
 refine⟨c,f,g,?_⟩
 omega
lemma mmh(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (b:A.P=0)(c:A.ag5 B≠0)(h:D.gj 1≠0)(g:q≠0)
  (r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)
  (e:q^2=(D.gj 2*D.gj 1).derivative)
  (k:r^2=(D.gj 1*D.gj 0).derivative)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (a:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4):
  -2*jO (A.ag5 B)=
   2*(524288+jO A.lU.next+A.lU.den.natDegree)-
    jO (ji q*Uy s q r):=by
 obtain⟨_,yn,yd,_⟩:=A.fvE B b c
 have f:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
 have d:ji A.G≠0:=fun z=>uy1 q g
  (by rw[f,z,zero_pow (by decide),mul_zero])
 have j:ji q*Uy s q r=(A.lU.next*ji A.G*A.phi)^2:=by
  rw[A.bsm r p2 e k a]
  linear_combination (A.lU.next*A.phi^2)*f
 rw[j,El (mul_ne_zero (mul_ne_zero A.lU.next_ne d) yn),
  EU (mul_ne_zero A.lU.next_ne d) yn,EU A.lU.next_ne d,
  spatialDegree_algebraMap,A.cuo h g e width,yd]
 push_cast
 ring
end CQ
end
section
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1700000
set_option maxRecDepth 4200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] jF
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma Mn:jF≠0:=fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega
private lemma u41(x:L)(γ:K)(γn:γ≠0)(d source a:K[X])
  (k:source.Separable)(r:a≠0)
  (l:jF*d^4=(C γ)^4*source+a^4)(b:ord x (ext (ji jF))=1):
  ord x (ext (ji source))=(if 0<ord x (ext (ji a)) then 1 else 0):=by
 let μ:=jK γ
 let n:=(source.map jK).eval x
 let o:=(a.map jK).eval x
 have μn:μ≠0:=(_root_.map_ne_zero jK).mpr γn
 have u:(jF.map jK).rootMultiplicity x=1:=by
  rw[LD] at b
  exact_mod_cast b
 have c:(jF.map jK).eval x=0:=
  (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr Mn)).mp (by omega)
 have h:=congrArg (fun p:K[X]=>(p.map jK).eval x) l
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_C,
  eval_mul,eval_add,eval_pow,eval_C,c,zero_mul] at h
 change 0=μ^4*n+o^4 at h
 have t:=rootMultiplicity_le_one_of_separable (k.map (f:=jK)) x
 have s:=(k.map (f:=jK)).ne_zero
 have g:=(Polynomial.map_ne_zero_iff (jK).injective).mpr r
 rw[LD,LD]
 by_cases z:o=0
 ·have m:n=0:=(mul_eq_zero.mp (by simpa only[z,zero_pow (by decide:(4:ℕ)≠0),add_zero] using h.symm)).resolve_left
   (pow_ne_zero _ μn)
  have q:=(rootMultiplicity_pos s).mpr m
  have j:=(rootMultiplicity_pos g).mpr z
  rw[if_pos (by exact_mod_cast j)]
  omega
 ·have m:n≠0:=fun e=>pow_ne_zero 4 z (by rw[e,mul_zero,zero_add] at h;exact h.symm)
  rw[rootMultiplicity_eq_zero m,rootMultiplicity_eq_zero z,Nat.cast_zero,if_neg (by decide)]
private lemma u8r{D:kA}(s:pX D)(y:K):
  let v:=Ec s+ji (C y)
  (D.f1.map ji).eval (Ec s)=ji (D.gj 2)*v^4+
   ji (D.gj 1)*v^2+ji (D.f1.eval (C y)):=by
 rw[(unF s).1,uuk]
 simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
 exact(u5G _ _ _ _ _).symm
private lemma fvg(x:L){a b c V H M R T:G}{m j:ℤ}
  (f:a≠0)(r:b≠0)(k:M≠0)(l:R≠0)(n:V≠0)
  (A:H/a=M^3*R^4+M^4*T^4)(h:H=a*V^4+b*V^2+c)
  (t:ord x a=1)(B:ord x b=1+4*j)(D:ord x M=1)
  (J:ord x V=1-m)(C:c=0\/3<=ord x c)(z:2*j<m)(p:(2-m)%2=0):False:=by
 have e:ord x (b*V^2)=1+4*j+2*(1-m):=by
  rw[sC x r (pow_ne_zero _ n),tI x n,B,J]<;>
  rfl
 have left:ord x (b*V^2+c)=1+4*j+2*(1-m):=by
  by_cases o:c=0
  ·rw[o,add_zero,e]
  have g:=C.resolve_left o
  exact(uiJ x (mul_ne_zero r (pow_ne_zero _ n)) o
   (by clear*-g e z;omega)).2.trans e
 have v:b*V^2+c=a*(M^3*R^4)+a*(M*T+V)^4:=by
  have y:H=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff f).mp A
  calc
   b*V^2+c=H+a*V^4:=by
    rw[h,add_assoc (a*V^4) (b*V^2) c,add_comm (a*V^4) (b*V^2+c),add_assoc,CharTwo.add_self_eq_zero,add_zero]
   _=_:=by
    rw[y,show (M*T+V)^4=(M*T)^4+V^4 from add_pow_char_pow _ _ 2 2,mul_pow]
    ring
 rw[v] at left
 have s:=mul_ne_zero f (mul_ne_zero (pow_ne_zero 3 k) (pow_ne_zero 4 l))
 have first:ord x (a*(M^3*R^4))=4+4*ord x R:=by
  rw[sC x f (mul_ne_zero (pow_ne_zero _ k) (pow_ne_zero _ l)),
   sC x (pow_ne_zero _ k) (pow_ne_zero _ l),tI x k,tI x l,t,D]
  norm_num<;>ring
 by_cases zero:M*T+V=0
 ·rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero,first] at left
  clear*-left p;omega
 have u:=mul_ne_zero f (pow_ne_zero 4 zero)
 have d:ord x (a*(M*T+V)^4)=1+4*ord x (M*T+V):=by
  rw[sC x f (pow_ne_zero _ zero),tI x zero,t]<;>
  rfl
 obtain q|w:=lt_or_ge (ord x (a*(M^3*R^4))) (ord x (a*(M*T+V)^4))
 ·rw[(uiJ x s u q).2,first] at left
  clear*-left p;omega
 have q:ord x (a*(M*T+V)^4)<ord x (a*(M^3*R^4)):=by
  clear*-w first d;omega
 rw[add_comm (a*(M^3*R^4)),(uiJ x u s q).2,d] at left
 clear*-left p;omega
private lemma fux(x:L){a b c V H M R T:G}{m j α h:ℤ}
  (g:a≠0)(t:b≠0)(n:M≠0)(o:R≠0)(p:V≠0)
  (C:H/a=M^3*R^4+M^4*T^4)(l:H=a*V^4+b*V^2+c)
  (v:ord x a=α)(D:ord x b=1+h)(N:ord x M=1)
  (O:ord x V=1-m)(J:c=0\/3<=ord x c)(B:h<2*m)
  (r:(α+1-m)%2=0)(e:α+h=4*j\/α+h=4*j+1):False:=by
 have f:ord x (b*V^2)=1+h+2*(1-m):=by
  rw[sC x t (pow_ne_zero _ p),tI x p,D,O]<;>
  rfl
 have left:ord x (b*V^2+c)=1+h+2*(1-m):=by
  by_cases q:c=0
  ·rw[q,add_zero,f]
  have k:=J.resolve_left q
  exact(uiJ x (mul_ne_zero t (pow_ne_zero _ p)) q
   (by clear*-k f B;omega)).2.trans f
 have y:b*V^2+c=a*(M^3*R^4)+a*(M*T+V)^4:=by
  have A:H=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff g).mp C
  calc
   b*V^2+c=H+a*V^4:=by
    rw[l,add_assoc (a*V^4) (b*V^2) c,add_comm (a*V^4) (b*V^2+c),add_assoc,CharTwo.add_self_eq_zero,add_zero]
   _=_:=by
    rw[A,show (M*T+V)^4=(M*T)^4+V^4 from add_pow_char_pow _ _ 2 2,mul_pow]
    ring
 rw[y] at left
 have u:=mul_ne_zero g (mul_ne_zero (pow_ne_zero 3 n) (pow_ne_zero 4 o))
 have first:ord x (a*(M^3*R^4))=α+3+4*ord x R:=by
  rw[sC x g (mul_ne_zero (pow_ne_zero _ n) (pow_ne_zero _ o)),
   sC x (pow_ne_zero _ n) (pow_ne_zero _ o),tI x n,tI x o,v,N]
  norm_num<;>ring
 by_cases zero:M*T+V=0
 ·rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero,first] at left
  clear*-left r e;omega
 have w:=mul_ne_zero g (pow_ne_zero 4 zero)
 have d:ord x (a*(M*T+V)^4)=α+4*ord x (M*T+V):=by
  rw[sC x g (pow_ne_zero _ zero),tI x zero,v]<;>
  rfl
 obtain s|z:=lt_or_ge (ord x (a*(M^3*R^4))) (ord x (a*(M*T+V)^4))
 ·rw[(uiJ x u w s).2,first] at left
  clear*-left r e;omega
 have s:ord x (a*(M*T+V)^4)<ord x (a*(M^3*R^4)):=by
  clear*-z first d;omega
 rw[add_comm (a*(M^3*R^4)),(uiJ x w u s).2,d] at left
 clear*-left r e;omega
lemma hBU{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0)(Tn:T≠0)(Φn:A.ag5 B≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap: ∀ i,D.k i<=3)
  (wh: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L):
  ∃ (e m piBound:ℤ),
   let a:=ord x (ext (ji (D.gj 2)))
   let h:=ord x (ext (ji (D.gj 1)))-e
   let g:=ord x (ext (ji A.G))
   let wx:=ord x (ext (ji (A.tA B)))
   let z:=ord x (ext (ji (Kr (C A.eta) B.num B.den)))
   let y:=ord x (ext (ji A.Y))
   let i:=Fb D x
   let θ:=ord x (ext (ji q))
   let ρ:=ord x (ext R)
   let k:=ord x (ext (PE p q r))-4*PA D x
   let wK:=max 0 (-ord x (ext (A.ag5 B)))
   asK (ord x (ext A.lU.next)) g a h y m k (ord x (ext A.Q))
    (-ord x (ext (Uy s q r))) ρ (ord x (ext T)) θ wx z
    (ord x (ext B.next)) wK piBound (ord x (ext (ji B.den))) i e /\
   ord x (ext A.lU.next)+g-a-ρ-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=ord x (ext A.Q) /\
   (-piBound-1+e<=4*ρ) /\
   (0<g->m+i-e<=a+2*ord x (ext A.Q)) /\
   ord x (ext (ji jF))=e /\
   (A.P≠0->g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2<=ord x (ext A.P)) /\
   (e=1->y=(if 0< g then 1 else 0)/\z=(if 0< wx then 1 else 0)) /\
   (e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1) /\
   (e=1->i=0->∀ j:ℤ,ord x (ext A.lU.next)=2*j->m<=a\/2*m<=h) /\
   (TN D x=1->(a=0\/0< m)->m+1<=k+2*i):=by
 let a:=ext (ji (D.gj 2))
 let b:=ext (ji (D.gj 1))
 let t:=ext (ji q)
 let M:=ext (ji jF)
 let H:=ext ((D.f1.map ji).eval (Ec s))
 let g:=ext (ji A.G)
 let N:=ext (ji (A.tA B))
 let yf:=ext (ji A.Y)
 let U:=ext (ji (Kr (C A.eta) B.num B.den))
 let n:=ext A.lU.next
 let F:=ext B.next
 let α:=ord x a
 let i:=Fb D x
 let c:=PA D x
 let γ:=ext (ji (C A.gamma))
 let o:=ext R
 let u:=ext T
 let W:=o^4+M*u^4
 let zd:=ext (ji B.den)
 let Φ:=ext (A.ag5 B)
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have MN:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn)
 have S:t≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have fN:n≠0:=(_root_.map_ne_zero ext).mpr A.lU.next_ne
 have wf:F≠0:=(_root_.map_ne_zero ext).mpr B.next_ne
 have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
 have γ0:ord x γ=0:=uiZ x _
 have wd:o≠0:=(_root_.map_ne_zero ext).mpr Rn
 have wB:u≠0:=(_root_.map_ne_zero ext).mpr Tn
 have Φne:Φ≠0:=(_root_.map_ne_zero ext).mpr Φn
 have wR:zd≠0:=(_root_.map_ne_zero ext).mpr (nz _ B.abU)
 have wl:=(A.uln B bn width).1
 have we:N≠0:=(_root_.map_ne_zero ext).mpr (nz _ wl)
 have Qn:ext A.Q≠0:=(_root_.map_ne_zero ext).mpr (A.cL9 bn width).1
 have yp:A.Y.Separable:=uic A.lU.coprime
 have wE:(Kr (C A.eta) B.num B.den).Separable:=uic B.coprime
 have yn:yf≠0:=(_root_.map_ne_zero ext).mpr (nz _ yp.ne_zero)
 have wM:U≠0:=(_root_.map_ne_zero ext).mpr (nz _ wE.ne_zero)
 have qR:t=n*g^2:=by
  have h:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
  simpa only[t,n,g,map_mul,map_pow] using congrArg ext h
 have gn:g≠0:=fun z=>S (by rw[qR,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have wp:=congrArg (ord x) qR
 rw[sC x fN (pow_ne_zero _ gn),tI x gn] at wp
 change ord x t=ord x n+2*ord x g at wp
 have wD:ext A.Q=F*N^2:=by
  have h:A.Q=B.next*(ji (A.tA B))^2:=B.wronskian
  simpa only[F,N,map_mul,map_pow] using congrArg ext h
 have wb:=congrArg (ord x) wD
 rw[sC x wf (pow_ne_zero _ we),tI x we] at wb
 change ord x (ext A.Q)=ord x F+2*ord x N at wb
 have wC:n=F^2*U:=by
  have h:=B.factor
  simpa only[n,F,U,map_mul,map_pow] using congrArg ext h
 have wa:=congrArg (ord x) wC
 rw[sC x (pow_ne_zero _ wf) wM,tI x wf] at wa
 change ord x n=2*ord x F+ord x U at wa
 have ab:a*b=M*(n^2*yf):=by
  have aa:ji (D.gj 2)*ji (D.gj 1)=ji jF*St D:=by
   unfold St
   rw[mul_comm (ji jF),div_mul_cancel₀ _ (nz _ Mn),map_mul]
  rw[A.lU.factor] at aa
  have h:ji (D.gj 2)*ji (D.gj 1)=ji jF*(A.lU.next^2*ji A.Y):=aa
  simpa only[a,b,M,n,yf,map_mul,map_pow] using congrArg ext h
 have wi:=congrArg (ord x) ab
 rw[sC x aN bN,sC x MN (mul_ne_zero (pow_ne_zero _ fN) yn),
  sC x (pow_ne_zero _ fN) yn,tI x fN] at wi
 change ord x a+ord x b=ord x M+(2*ord x n+ord x yf) at wi
 have md:rationalDerivative M=ext (ji (C (jF.coeff 1))):=by
  dsimp only[M]
  rw[uh8,ufU,ue4.1]
 have Md:rationalDerivative M≠0:=md.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have wN:ord x (rationalDerivative M)=0:=by rw[md,uiZ]
 have O:H/a=M^3*o^4+M^4*u^4:=by
  simpa only[H,a,M,o,u,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have φlin:Φ=zd*o+N*u:=by
  simp only[Φ,zd,o,N,u,CQ.ag5,map_add,map_mul]
 have φfour:Φ^4+γ^4*U*u^4=zd^4*W:=by
  have h:(A.ag5 B)^4+(ji (C A.gamma))^4*ji (Kr (C A.eta) B.num B.den)*T^4=
    (ji B.den)^4*(R^4+ji jF*T^4):=fm0 B.amW R T
  simpa only[Φ,γ,U,u,zd,W,o,M,map_add,map_mul,map_pow] using congrArg ext h
 have wF:ord x (γ^4)=0:=by rw[tI x γN,γ0,mul_zero]
 have z0 (p:K[X]):0<=ord x (ext (ji p)):=by rw[LD];positivity
 have a0:0<=ord x a:=z0 _
 have bo (P:K[X])(sep:P.Separable):
   ord x (ext (ji P))=0\/ord x (ext (ji P))=1:=by
  rw[LD]
  have h:=rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
  clear*-h;omega
 obtain⟨y,e,m,site,me,bh,m0,mθ,kC,uC,vO,pO,positive,aD,bD,cO⟩:=
  ft6 s p0 bn p q r qn p2 q2 r2 cap wh x
 let V:=ext (Ec s+ji (C y))
 let P:=ext (ji (p+q*C y))
 let cY:=ext (ji (D.f1.eval (C y)))
 let h:=ord x b-e
 let piBound:=max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
 have wc:H=a*V^4+b*V^2+cY:=by
  simpa only[H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (u8r s y)
 obtain⟨Wn,Wl,To⟩:=edA (a:=a) (b:=b) (c:=cY) (V:=V) (H:=H)
  (M:=M) (R:=o) (T:=u) x aN bN MN wB Md wN O wc e i m me vO cO
 have cb:=uAo7 (R:=o) (T:=u) (W:=W) (d:=zd) (num:=N)
  (source:=U) (lam:=γ^4) (Φ:=Φ) x wd wB Wn wR we wM (pow_ne_zero 4 γN) Φne
  φlin φfour wF piBound Wl
 obtain⟨l₀,b₀,a₀⟩:=A.cqS qn y
 have wz:t*V+P=M*a*(γ*o)^2:=by
  simpa only[t,V,P,M,a,γ,o,map_add,map_mul,map_pow] using congrArg ext l₀
 have wu:P=0\/(m+1)/2+(e-i)<=ord x P:=by simpa only[add_sub_assoc] using pO
 have wo:=fm2 (a:=a) (p:=P) (q:=t) (v:=V) (M:=M) (gamma:=γ) (R:=o)
  x aN S MN γN wd γ0 wz e i m me m0 (z0 q) vO wu positive
 have sh:i<=e:=by
  change (e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1) at site
  rcases site with h|h|h
  ·rw[h.1,h.2]<;>decide
  ·rw[h.1,h.2]<;>decide
  ·rw[h.1,h.2]<;>decide
 have ad:Hj (a*V)=Hj (a*P/t)+γ*a*o/(n*g)*ext A.Q:=by
  have e:=congrArg ext a₀
  simp only[map_mul,map_add,map_div₀,<-uts] at e
  rw[mul_div_assoc a P t]
  simpa only[a,V,P,t,γ,o,n,g,map_add,map_mul,map_div₀] using e
 have bd:Hj (b*V)=Hj (b*P/t)+γ*M*o/g*ext A.P:=by
  have e:=congrArg ext b₀
  simp only[map_mul,map_add,map_div₀,<-uts] at e
  rw[mul_div_assoc b P t]
  simpa only[b,V,P,t,γ,M,o,g,map_add,map_mul,map_div₀] using e
 have wQ:=dht x aN S gn γN fN wd Qn γ0 ad e i m sh wu aD
 have wy:=dht x aN S gn γN fN wd Qn γ0 ad i i (m+2*(e-i))
   le_rfl (wu.imp_right (by intro hp;clear*-hp;omega)) aD
 rw[show (m+2*(e-i)+1)/2=(m+1)/2+(e-i) by clear*-m e i;omega,
   show ord x t-((m+1)/2+(e-i))-ord x a=ord x t-(m+1)/2-ord x a-e+i by ring] at wy
 have wJ (Pn:A.P≠0):=
  edz x bN S MN gn γN wd ((_root_.map_ne_zero ext).mpr Pn) γ0 bd e i m me
   wu bD
 have factor:α+h=2*ord x n+ord x yf:=by
  rw[me] at wi
  unfold α h
  linarith only[wi]
 change 2*((m+1)/2)-2*i+4*PA D x<=ord x (ext (PE p q r)) at kC
 have J:0 < m→α+e-i < m->(α+e-i-m)%2=0:=by
  intro pos low
  obtain⟨vn,vo⟩:=positive pos
  change V≠0 at vn
  change ord x V=e-i-m at vo
  change rationalDerivative (a*V)=0\/0<=ord x (rationalDerivative (a*V)) at aD
  have eq:ord x (a*V)=α+e-i-m:=by rw[sC x aN vn,vo];unfold α;ring
  by_contra wj
  have wP:(α+e-i-m)%2=1:=by clear*-wj;omega
  have v:=uq2 x (mul_ne_zero aN vn) (by rw[eq];exact wP)
  rcases aD with h|h
  ·exact v.1 h
  ·rw[v.2,eq] at h
   clear*-low h
   omega
 have ww:e=1->i=0→α=1->∀ j:ℤ,h=4*j->2*j<m->m<=1:=by
  intro en iz ao j ho jm
  by_contra! wg
  have hn:ord x b=1+4*j:=by unfold h at ho;clear*-en ho;omega
  obtain⟨vn,vo⟩:=positive (by clear*-wg;omega)
  change V≠0 at vn
  change ord x V=e-i-m at vo
  have wk:(2-m)%2=0:=by
   by_cases mx:m=2
   ·rw[mx];decide
   have hh:=J (by clear*-wg;omega) (by clear*-en iz ao mx wg;omega)
   clear*-en iz ao hh;omega
  refine fvg x (m:=m) (j:=j) aN bN MN wd vn O wc ao hn
   (me.trans en) (by clear*-en iz vo;omega) ?_ jm wk
  rcases cO with cz|cg
  ·exact .inl cz
  ·right
   change 3*(e-i)<=ord x cY at cg
   clear*-en iz cg;omega
 have wv:e=1->i=0->∀ j:ℤ,ord x n=2*j->m<=α\/2*m<=h:=by
  intro en iz j oj
  by_contra! wj
  have pos:0<m:=by change 0<=α at a0;clear*-wj a0;omega
  obtain⟨vn,vo⟩:=positive pos
  change V≠0 at vn
  change ord x V=e-i-m at vo
  have hn:ord x b=1+h:=by unfold h;clear*-en;omega
  have wk:(α+1-m)%2=0:=by
   by_cases wA:α+1=m
   ·rw[wA,sub_self];decide
   have pa:=J pos (by clear*-en iz wj wA;omega)
   clear*-en iz pa;omega
  have wI:α+h=4*j\/α+h=4*j+1:=by
   have wO:ord x yf=0\/ord x yf=1:=bo _ yp
   clear*-factor oj wO;omega
  refine fux x (m:=m) (j:=j) (α:=α) (h:=h) aN bN MN wd vn O wc rfl hn
   (me.trans en) (by clear*-en iz vo;omega) ?_ wj.2 wk wI
  rcases cO with cz|cg
  ·exact .inl cz
  ·right
   change 3*(e-i)<=ord x cY at cg
   clear*-en iz cg;omega
 have wq:=hRq x M o u MN wd wB e piBound me
  (by clear*-site;omega) Wn Wl To
 have wr:0< ord x g->m+i-e<=α+2*ord x (ext A.Q):=by
  intro gp
  let d:=ext (ji A.lU.den)
  have dn:d≠0:=(_root_.map_ne_zero ext).mpr (nz _ A.lU.abU)
  have wG:M*d^4=γ^4*yf+g^4:=by
   have l:jF*A.lU.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.lU.amW
   simpa only[M,d,γ,yf,g,map_mul,map_add,map_pow] using congrArg (fun w=>ext (ji w)) l
  have d0:=z0 A.lU.den
  have wm:=z0 jF
  have wL:ord x d=0:=hOQ x M γ yf d g MN γN yn dn gn wG wm γ0 d0 (bo _ yp) gp
  have dq:rationalDerivative (M*n)=(ext A.Q)^2:=by
   dsimp only[M,n,CQ.Q]
   rw[<-map_mul,uh8,<-map_pow]
   rfl
  have wH:0<=ord x M+ord x n:=by
   have hy:ord x yf=0\/ord x yf=1:=bo _ yp
   have hb:0<=ord x b:=z0 _
   have hm:0<=ord x M:=wm
   change 0<=ord x a at a0
   clear*-wi hy hb hm a0
   omega
  by_cases mp:0< m
  ·obtain⟨vn,vo⟩:=positive mp
   change V≠0 at vn
   change ord x V=e-i-m at vo
   have da:0<=ord x (rationalDerivative (a*V)):=by
    rcases aD with h|h
    ·change rationalDerivative (a*V)=0 at h
     rw[h,uli]
    exact h
   rw[wc] at O
   have h:=hOR x a b cY M γ o u t P V g yf d n (ext A.Q)
    aN MN fN dn Qn ab wG qR O wz dq a0 wm γ0.ge (z0 _) (z0 _) d0 wH da vn
   rw[wL,vo] at h
   unfold α
   clear*-h
   omega
  ·have hq:0<=2*ord x (ext A.Q):=by
    have h:0<=ord x (rationalDerivative (M*n)):=by
     by_cases h:rationalDerivative (M*n)=0
     ·rw[h,uli]
     have low:=ugV x (mul_ne_zero MN fN) h
     rw[sC _ MN fN] at low
     clear*-low wH
     omega
    rw[dq,tI _ Qn] at h
    exact h
   clear*-mp sh a0 hq
   omega
 refine⟨e,m,piBound,⟨site,J,a0,bh,factor,wp,m0,mθ,?_,uC,bo _ yp,bo _ wE,z0 _,wa,wb,
  wo.2,wo.1,wQ,rfl,To,cb⟩,wy,wq,wr,me,wJ,?_,ww,wv,?_⟩
 ·linarith only[kC]
 ·intro en
  have wn:ord x M=1:=me.trans en
  have ws:jF*A.lU.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.lU.amW
  have wt:jF*B.den^4=(C A.gamma)^4*Kr (C A.eta) B.num B.den+(A.tA B)^4:=B.amW
  exact⟨u41 x A.gamma A.gamma_ne A.lU.den A.Y A.G yp
   (fun z=>gn (by dsimp only[g];rw[z,map_zero,map_zero])) ws wn,
   u41 x A.gamma A.gamma_ne B.den _ _ wE wl wt wn⟩
 ·exact eiS s p q r qn p2 q2 r2 R T norm x y e m me m0 mθ positive
lemma ft5{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (p0:s.P0≠0)(l:D.gj 1≠0)(o:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (n:q^2=(D.gj 2*D.gj 1).derivative)(t:r^2=(D.gj 1*D.gj 0).derivative)
  (f:R≠0)(j:T≠0)(Φn:A.ag5 B≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap: ∀ i,D.k i<=3)
  (b: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L):
  ∃ (e m piBound:ℤ),
   let a:=ord x (ext (ji (D.gj 2)))
   let h:=ord x (ext (ji (D.gj 1)))-e
   let g:=ord x (ext (ji A.G))
   let c:=ord x (ext (ji (A.tA B)))
   let z:=ord x (ext (ji (Kr (C A.eta) B.num B.den)))
   let y:=ord x (ext (ji A.Y))
   let i:=Fb D x
   let θ:=ord x (ext (ji q))
   let ρ:=ord x (ext R)
   let k:=ord x (ext (PE p q r))-4*PA D x
   let d:=max 0 (-ord x (ext (A.ag5 B)))
   asK (ord x (ext A.lU.next)) g a h y m k (ord x (ext A.Q))
    (-ord x (ext (Uy s q r))) ρ (ord x (ext T)) θ c z
    (ord x (ext B.next)) d piBound (ord x (ext (ji B.den))) i e /\
   ord x (ext A.lU.next)+g-a-ρ-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=ord x (ext A.Q) /\
   (-piBound-1+e<=4*ρ) /\
   (0<g->m+i-e<=a+2*ord x (ext A.Q)) /\
   ord x (ext (ji jF))=e /\
   (A.P≠0->g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2<=ord x (ext A.P)) /\
   (e=1->y=(if 0< g then 1 else 0)/\z=(if 0< c then 1 else 0)) /\
   (TN D x=1->(a=0\/0< m)->m+1<=k+2*i):=by
 obtain⟨e,m,piBound,data,sharp,right41,sharper,me,pay,node,_,_,lI⟩:=
  hBU A B p0 l o r p2 n t f j Φn norm width cap b x
 exact⟨e,m,piBound,data,sharp,right41,sharper,me,pay,node,lI⟩
lemma l47{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (p0:s.P0≠0)(n:D.gj 1≠0)(t:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (o:q^2=(D.gj 2*D.gj 1).derivative)(u:r^2=(D.gj 1*D.gj 0).derivative)
  (j:R≠0)(l:T≠0)(Φn:A.ag5 B≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap: ∀ i,D.k i<=3)
  (c: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L):
  ∃ (e m piBound:ℤ),
   let a:=ord x (ext (ji (D.gj 2)))
   let h:=ord x (ext (ji (D.gj 1)))-e
   let g:=ord x (ext (ji A.G))
   let d:=ord x (ext (ji (A.tA B)))
   let z:=ord x (ext (ji (Kr (C A.eta) B.num B.den)))
   let y:=ord x (ext (ji A.Y))
   let i:=Fb D x
   let θ:=ord x (ext (ji q))
   let ρ:=ord x (ext R)
   let k:=ord x (ext (PE p q r))-4*PA D x
   let f:=max 0 (-ord x (ext (A.ag5 B)))
   asK (ord x (ext A.lU.next)) g a h y m k (ord x (ext A.Q))
    (-ord x (ext (Uy s q r))) ρ (ord x (ext T)) θ d z
    (ord x (ext B.next)) f piBound (ord x (ext (ji B.den))) i e /\
   ord x (ext (ji jF))=e /\
   (A.P≠0->g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2<=ord x (ext A.P)) /\
   (e=1->y=(if 0< g then 1 else 0)/\z=(if 0< d then 1 else 0)) /\
   (TN D x=1->a=0->m+1<=k+2*i):=by
 obtain⟨e,m,piBound,rows,_,_,_,me,pay,node,lI⟩:=ft5 A B p0 n t r
  p2 o u j l Φn norm width cap c x
 exact⟨e,m,piBound,rows,me,pay,node,fun b z=>lI b (.inl z)⟩
lemma eim{D:kA}(s:pX D)
  (p0:s.P0≠0)(p q r:K[X])(y:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (g:q^2=(D.gj 2*D.gj 1).derivative)(l:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E)(u:R≠0)(norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (b: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L)
  (a:ord x (ext (ji (D.gj 2)))=3)
  (B:2<=ord x (ext (ji q)))
  (C:0<=ord x (ext (Uy s q r)))
  (A:0<=3+2*ord x (ext R)):
  2<=ord x (ext (PE p q r))-4*PA D x:=by
 have z:PA D x=0:=by
  unfold PA
  apply if_neg
  intro h
  obtain⟨j,hj,hx⟩:=Finset.mem_map.mp h
  have v:x=jK (BinaryIRSProfile.domain j):=hx.symm
  have c:D.k j=3:=(Finset.mem_filter.mp hj).2
  have d:=(ujA.u2c j c (b j)).2.2.2
  rw[v,LD,<-eq_rootMultiplicity_map (jK).injective,d] at a
  clear*-a;omega
 have w:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 g l)
 have t:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r g l)
 have n:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have f:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
 have m:=(_root_.map_ne_zero ext).mpr u
 have e:=(_root_.map_ne_zero ext).mpr (nz _ y)
 have o:=congrArg ext (utn s p q r p2 g l R T norm)
 simp only[map_add,map_mul,map_pow] at o
 have h:=(u44 x w
  (mul_ne_zero (mul_ne_zero n (pow_ne_zero 2 f)) (pow_ne_zero 4 m))
  (mul_ne_zero e t) o.symm).2.2
 rw[sC x e t,sC x (mul_ne_zero n (pow_ne_zero 2 f)) (pow_ne_zero 4 m),
  sC x n (pow_ne_zero 2 f),tI x f,tI x m,uiZ] at h
 omega
lemma l5a{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (p0:s.P0≠0)(bn:D.gj 1≠0)(V:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (M:q^2=(D.gj 2*D.gj 1).derivative)(N:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0)(Tn:T≠0)(Φn:A.ag5 B≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap: ∀ i,D.k i<=3)
  (d: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L):
  let k:=ord x (ext (PE p q r))
  let u:=ord x (ext (Uy s q r))
  let n:=max 0 (-ord x (ext (A.ag5 B)))
  let i:=Fb D x
  let c:=PA D x
  (A.P≠0 -> -2*u+2*n<=4*k+ord x (ext A.P)+ord x (ext B.next)+14*i-16*c) /\
  (let a:=ord x (ext (ji (D.gj 2)));
   -u+2*n+ord x (ext A.lU.next)-2*ord x (ext B.next)<=3*k+10*i-12*c+a-a%2) /\
  (A.P=0 ->
   let a:=ord x (ext (ji (D.gj 2)))
   let b:=TN D x;
   -3*u+18*n+max (4*b) (b+3*(a%2))<=18*k+4*a+6*ord x (ext B.next)+60*i-72*c):=by
 obtain⟨e,m,piBound,data,_,pay,node,lI⟩:=l47 A B p0 bn V r p2 M N
  Rn Tn Φn norm width cap d x
 have l:=(_root_.map_ne_zero ext).mpr (A.bQE r p0 p2 M N norm)
 have H:=congrArg ext (A.bsm r p2 M N norm)
 rw[map_mul,map_pow] at H
 have g:=congrArg (ord x) H
 rw[sC x ((_root_.map_ne_zero ext).mpr A.lU.next_ne) (pow_ne_zero 2 l),tI x l] at g
 refine⟨?_,?_,?_⟩
 ·intro Pn
  have ab7:=A.aIC B
  have Wn:ext (ji (A.ab7 B))≠0:=by
   intro z
   have w:=congrArg ext ab7
   simp only[map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at w
   exact(_root_.map_ne_zero ext).mpr Pn w
  have v:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (ji (A.ab7 B))):=by
   have h:=congrArg ext ab7
   simp only[map_mul,map_pow] at h
   rw[h,sC x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),tI x Wn]
   rfl
  have U:0<=ord x (ext (ji (A.ab7 B))):=by rw[LD];positivity
  have h:=data.l6O _ _ U v (pay Pn)
  try dsimp only
  linarith only[h]
 ·have o:=data.second_factor
  have F:=data.second_source
  have h:=data.hBu (by clear*-o F g;omega)
  try dsimp only
  linarith only[o,h]
 ·intro t
  obtain⟨u,un,_,_,Gprop,Yprop,phiProp⟩:=A.u1t B t
  have O:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr un))
  have u0:ord x (ext (ji (C u)))=0:=uiZ x u
  have Gn:ext (ji A.G)≠0:=(_root_.map_ne_zero ext).mpr (nz _
   (fun z=>V ((IsFractionRing.injective K[X] E) (by
    have h:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
    rw[h,z,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero]))))
  have Yn:ext (ji A.Y)≠0:=(_root_.map_ne_zero ext).mpr (nz _ (uic A.lU.coprime).ne_zero)
  have y:ord x (ext (ji A.G))=ord x (ext (ji (A.tA B))):=by
   rw[Gprop,map_mul,map_mul,sC x O Gn,u0,zero_add]
  have J:ord x (ext (ji A.Y))=ord x (ext (ji (Kr (C A.eta) B.num B.den))):=by
   rw[Yprop,map_mul,map_mul,map_pow,map_pow,sC x (pow_ne_zero _ O) Yn,tI x O,u0,mul_zero,zero_add]
  have j:ord x (ext (A.ag5 B))=ord x (ext A.phi):=by
   rw[phiProp,map_mul,sC x O l,u0,zero_add]
  have W: -ord x (ext (Uy s q r)) <=
    2*max 0 (-ord x (ext (A.ag5 B)))-ord x (ext A.lU.next):=by clear*-g j;omega
  have g0:0<=ord x (ext (ji A.G)):=by rw[LD];positivity
  have h:=data.mgc (TN D x) (u0v D x) g0 y J node W lI
   (by
    intro i0 m0 a3 h1 z1
    have f:=data.factor
    have so:=data.source
    have wr:=data.wronskian
    have S:=data.polar_lower
    apply eim s p0 p q r V p2 M N R T Rn norm d x a3<;>(clear*-f so wr S i0 m0 a3 h1 z1 J y g0 g j;omega))
  try dsimp only
  linarith only[h]
