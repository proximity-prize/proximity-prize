import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.TDich60
set_option Elab.async false
set_option linter.all false
section UnitGroupOfHasseCap41
section
namespace ProximityPrize.SubmissionBinaryLower.ufC
open Polynomial ubQ Fl lY
lemma efu{F:Type*} [Field F](x:F){J E P Q:F[X]}
  (d:J≠0)(c:P≠0)(j:Q≠0)(e:IsCoprime P Q)
  (k:ajD J E P Q≠0)(f:J.rootMultiplicity x=0)
  (n:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=-1):
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  (-1:ℤ)<=ord x (ajD J E P Q) - |b|:=by
 have g:P.rootMultiplicity x=0:=by
  by_contra h
  have l:Polynomial.X-Polynomial.C x∣P:=by
   rw[<- pow_one (Polynomial.X-Polynomial.C x),<- le_rootMultiplicity_iff c]
   omega
  have m:Polynomial.X-Polynomial.C x∣Q:=by
   rw[<- pow_one (Polynomial.X-Polynomial.C x),<- le_rootMultiplicity_iff j]
   omega
  exact(irreducible_X_sub_C x).not_isUnit (e.isUnit_of_dvd' l m)
 have a:=(uw1 J E P Q d c).mp k
 dsimp only
 unfold ajD
 rw[<- map_mul,uo4 x a (mul_ne_zero d c),
  rootMultiplicity_mul (mul_ne_zero d c),n,f,g]
 norm_num<;>omega
end ProximityPrize.SubmissionBinaryLower.ufC
end
section
namespace ProximityPrize.SubmissionBinaryLower.ufC
open Polynomial ubl lY Fl ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
lemma fsl(M J E source:F[X])(j i:ℕ)
  (m: ∀ n:ℕ,M.coeff n≠0 -> ∃ r:ℕ,n=2^r)
  (o:J^(2^(j+2))=M*E^(2^(j+2))+source)
  (h:4*(2^j*E.natDegree)<=source.natDegree):
  4*(2^j*(Ny i J E).natDegree)<=4*(2^j*E.natDegree)+source.natDegree:=by
 let ℓ:=2^(j+2)
 have d:ℓ=4*2^j:=by unfold ℓ;rw[pow_add];ring
 have l:=b9O M J E source (j+2) i o
 change (Ny i J E)^ℓ=_ at l
 have a:((Ny i J E)^ℓ).natDegree=ℓ*(Ny i J E).natDegree:=
  natDegree_pow _ _
 have e:(E^ℓ*hasseDeriv (i*ℓ) source).natDegree<=ℓ*E.natDegree+source.natDegree:=by
  calc
   (E^ℓ*hasseDeriv (i*ℓ) source).natDegree
    <= (E^ℓ).natDegree+(hasseDeriv (i*ℓ) source).natDegree:=natDegree_mul_le
   _<=ℓ*E.natDegree+source.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left (natDegree_hasseDeriv_le _ _) _
 have f:((hasseDeriv i E)^ℓ*source).natDegree<=ℓ*E.natDegree+source.natDegree:=by
  calc
   ((hasseDeriv i E)^ℓ*source).natDegree
    <= ((hasseDeriv i E)^ℓ).natDegree+source.natDegree:=natDegree_mul_le
   _=ℓ*(hasseDeriv i E).natDegree+source.natDegree:=by rw[natDegree_pow]
   _<=ℓ*E.natDegree+source.natDegree:=
     Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le i E)) _
 have b:
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree <=
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k v
  have w:1<=k:=(Finset.mem_Icc.mp v).1
  have p:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have q:=u2G M m (k*ℓ) p
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree
    <= (hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E)^ℓ).natDegree:=natDegree_mul_le
   _<=0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_right q _
   _<=ℓ*E.natDegree:=by
     rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have g:
   (E^ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree <=
    2*(ℓ*E.natDegree):=by
  calc
   _<=(E^ℓ).natDegree +
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree:=
     natDegree_mul_le
   _<=ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left b _
   _=2*(ℓ*E.natDegree):=by ring
 have c:((Ny i J E)^ℓ).natDegree<=ℓ*E.natDegree+source.natDegree:=by
  rw[l]
  refine(natDegree_add_le _ _).trans ?_
  have u:=(natDegree_add_le (E^ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E)^ℓ*source)).trans (max_le e f)
  have t:ℓ*E.natDegree<=source.natDegree:=by rw[d,mul_assoc];exact h
  exact max_le u (g.trans (by omega))
 rw[a,d] at c
 have s:4*(2^j*(Ny i J E).natDegree)=4*2^j*(Ny i J E).natDegree:=by ring
 rw[<-s,mul_assoc] at c
 exact c
end CharTwoHasse
section NativeSpecializations
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma hR7(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(w:A.tA B=J^(2^j))(u:B.den=e^(2^j))
  (i:ℕ)
  (d:4*B.den.natDegree<=(Kr (C A.eta) B.num B.den).natDegree):
  4*(2^j*(Ny i J e).natDegree) <=
   4*B.den.natDegree+(Kr (C A.eta) B.num B.den).natDegree:=by
 let b:=Kr (C A.eta) B.num B.den
 let a:=(C A.gamma)^4*b
 have k:b≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have v:a.natDegree=b.natDegree:=by
  unfold a
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) k,natDegree_pow,natDegree_C]
  omega
 have f:(2:ℕ)^(j+2)=2^j*4:=by rw[pow_add];rfl
 have o:J^(2^(j+2))=jF*e^(2^(j+2))+a:=by
  have t:jF*B.den^4=a+(A.tA B)^4:=B.amW
  rw[w,u,<- pow_mul,<- pow_mul,<- f] at t
  linear_combination -t-a*CharTwo.two_eq_zero (R:=K[X])
 have m: ∀ n:ℕ,jF.coeff n≠0 -> ∃ r:ℕ,n=2^r:=by
  have⟨h,_⟩:=uzT 21 le_rfl
  rw[upX] at h
  exact h
 have l:=fsl jF J e a j i m o
 have g:B.den.natDegree=2^j*e.natDegree:=by rw[u,natDegree_pow]
 rw[g,<- v]
 apply l
 rw[v]
 rw[g] at d
 exact d
end NativeSpecializations
end ProximityPrize.SubmissionBinaryLower.ufC
end
end UnitGroupOfHasseCap41
section UnitGroupOfAlphaWallGlobal6435
section
namespace ProximityPrize.SubmissionBinaryLower.jZ
open Polynomial ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
private lemma iFq(H b L h z t:ℤ)
  (d:16<=H)(w:0<=z)(hd:H∣z)(n:H*b=4*(z+t))
  (r:-H<=L)(f:b%2=0->0<=L)
  (o:-2<=h)(g:4∣b->0<=h)(p:b=-1 -> -1<=h):
  (0<=t/\-104*t<=6*L+10*(H*h)) \/
   (4*t <=-H/\64*t<=6*L+10*(H*h)+10*z):=by
 obtain⟨s,hs⟩:=hd
 let u:=b-4*s
 have a:4*t=H*u:=by unfold u;linarith only[hs,n]
 have v:-2*H<=H*h:=by nlinarith only[o,d]
 rcases lt_trichotomy u 0 with c|c|c
 ·have j:4*t <=-H:=by nlinarith only[a,c,d]
  refine Or.inr ⟨j, ?_⟩
  by_cases l:u <=-2
  ·have m:4*t <=-2*H:=by nlinarith only[a,l,d]
   omega
  have q:u=-1:=by omega
  by_cases A:z=0
  ·have x:s=0:=by
    have e:H*s=0:=by omega
    exact(mul_eq_zero.mp e).resolve_left (by omega)
   have k:=p (by unfold u at q;omega)
   have:-H<=H*h:=by nlinarith only[d,k]
   omega
  have:H<=z:=Int.le_of_dvd (by omega) ⟨s,hs⟩
  omega
 ·have j:t=0:=by rw[c,mul_zero] at a;omega
  have hd:4∣b:=⟨s,by unfold u at c;omega⟩
  have y:0<=H*h:=mul_nonneg (by omega) (g hd)
  have:=f (by omega)
  left
  omega
 ·have:H<=4*t:=by nlinarith only[a,c,d]
  left
  omega
private lemma iFp(H b L h t:ℤ)
  (e:16<=H)(d:H*b=4*t)
  (c:b%2=0->0<=L)(g:4∣b -> -1<=h)
  (f:0<b->b%4=1->0<=h):
  4*t<=3*H\/(4*t=4*H/\0<=L/\-H<=H*h) \/
   (4*t=5*H/\0<=H*h)\/(4*t=6*H/\0<=L)\/7*H<=4*t:=by
 have j:b<=3\/b=4\/b=5\/b=6\/7<=b:=by omega
 rcases j with a|rfl|rfl|rfl|a
 ·exact Or.inl (by nlinarith only[e,d,a])
 ·exact Or.inr (Or.inl ⟨by linarith only[d],c (by decide),
   by nlinarith only[e,g (by decide)]⟩)
 ·exact Or.inr (Or.inr (Or.inl ⟨by linarith only[d],
   mul_nonneg (by omega) (f (by decide) (by decide))⟩))
 ·exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only[d],c (by decide)⟩)))
 ·exact Or.inr (Or.inr (Or.inr (Or.inr (by nlinarith only[e,d,a]))))
private lemma lrx(H G c:ℤ)(f:16<=H)(g:H∣G)
  (d:c=G-H*((G/H)%2))(j:G=H\/2*H<=G)
  (h2:2*H<=G->2*G<=3*c):
  G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
 rcases j with a|a
 ·left;exact a
 right
 obtain⟨s,hs⟩:=g
 have b:2<=s:=by
  by_contra! e
  nlinarith only[f,hs,a,e]
 rcases eq_or_lt_of_le b with h|h
 ·have k:G/H=2:=by rw[hs,<- h,Int.mul_ediv_cancel_left _ (by omega)]
  rw[k] at d
  norm_num at d
  exact Or.inl ⟨by rw[hs,<- h,mul_comm],d⟩
 exact Or.inr ⟨by nlinarith only[f,hs,h],h2 a⟩
lemma l1g{g:oY}{n:TerminalPointNumbers}
  (a:aaH g n)
  (j:ℕ)(hj:4<=j)
  (b Λ h c:ℤ):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=g.qW
  let v:=g.RO
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b->b % 4=1->0<=h) ->
  (G=0->b=-1 -> -1<=h) ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h)) ->
  260*v-260*δ<=104*K+95*r-57*w-54*G-38*e+15*c+6*Λ+10*(H*h)+10*n.secondDenominator:=by
 intro H r w δ v G K e d p i A W l hh R x S hp o
 obtain⟨hH,Cl,_,_⟩:=ayb j hj
 obtain⟨hc0,hGcase,hG2⟩:=unj H G c hH a.second_numerator_nonneg d i
 obtain⟨hr,_,hK,hs,aCN,he1,hi,hv,hv1,_⟩:=uod a
 have he:e=0\/e=1:=a.second_source_simple
 have m:0<=δ:=by omega
 have V:0<=n.secondDenominator:=a.second_denominator_nonneg
 have hX:-2*H<=H*h:=by nlinarith only[hH,hh]
 have T:0<=r:=by
  by_cases h:n.secondNumerator=0
  ·exact(ul6 a h).2.1
  have t:0<n.secondNumerator:=by have:=a.second_numerator_nonneg;omega
  by_cases hd:n.secondNumerator<=n.crossPolynomial
  ·have:=(unb a t hd).2.1
   omega
  exact(ukb a t (by omega)).2.2.1
 have wa:v+δ<=1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1;omega
  omega
 have q:ahX K r w e v δ n.leading H G c Λ (H*h):=
  ⟨hH,hc0,W,hX,by omega,m,by omega,T,a.leading_nonneg,hK,hs,
   fun h=>⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h=>by
    rcases he with D|D
    ·omega
    rw[D];exact he1 h D,
   by unfold r e;omega⟩
 rcases hGcase with z|F
 ·obtain⟨_,_,_,hw,hn,hv3⟩:=ul6 a z
  rw[z] at q ⊢
  have h:=q.zero n.secondDenominator V hw hn hv3
   (iFq H b Λ h _ _ hH V p (by linarith only[A]) W l hh (R z) (hp z))
  unfold ux4 at h
  linarith only[h]
 have C:0<G:=by omega
 have zz:n.secondDenominator=0:=by rcases a.coprime_second with h|h<;>omega
 have s:H<=G:=by omega
 have hm:=lrx H G c hH d i F (fun h=>(hG2 h).1)
 have f:0<=ux4 K r w e v δ G c Λ (H*h):=by
  by_cases Q:n.secondNumerator<=n.crossPolynomial
  ·obtain⟨_,h2g,hw⟩:=unb a C Q
   exact q.HZ s hw (Or.inl h2g)
  obtain⟨_,hθ,_,hLs,hv3⟩:=ukb a C (by omega)
  by_cases P:0<n.leading+2*G-w-r
  ·obtain⟨hb0,ν,hν,hMin,hΛ,hx,hx4⟩:=o C P hLs
   have k:K=r-w:=by rw[hb0,zz] at A;linarith only[A]
   have N:3*w<=2*r+3*δ-4*v:=by
    rcases hv with h|h
    ·by_cases u:2*w>r+2*δ
     ·linarith only[aCN u,hθ,k,h]
     linarith only[u,k,hK,m,h]
    have:=(hv1 h).2.2.1
    linarith only[this,h,k,m]
   refine q.KI (by omega) (F.imp_right (fun h=>⟨h,(hG2 h).1⟩)) k N hv3
    (l (by rw[hb0];decide)) (by nlinarith only[hH,x (by rw[hb0];exact dvd_zero 4)]) ?_
   refine⟨H*ν,?_,?_,?_,?_,?_⟩
   ·have:=a.first_denominator_nonneg
    have:=a.uiX
    rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
    ·rw[h.1] at hMin
     exact Or.inl hMin
    rw[h.1] at hMin
    right
    linarith only[a.uiX,a.first_denominator_nonneg,hr,hMin]
   ·have h:ν-1<=ν-ν%2:=by omega
    nlinarith only[h,hH,hΛ]
   ·nlinarith only[hx,hH]
   ·intro h
    have h3:3<=ν:=by nlinarith only[h,hH]
    have h2:2<=ν-ν%2:=by omega
    constructor
    ·nlinarith only[hH,hΛ,h2]
    ·nlinarith only[hH,h3,hx]
   ·intro h
    have h4:4<=ν:=by nlinarith only[h,hH]
    have O:4<=ν-ν%2:=by omega
    constructor
    ·nlinarith only[hH,hΛ,O]
    ·nlinarith only[hH,hx4 h4]
  by_cases hw:w<=r
  ·refine q.HZ s hw (Or.inr ⟨by omega,?_⟩)
   by_cases gt:2*w>r+2*δ
   ·exact Or.inl (by linarith only[aCN gt,hθ])
   exact Or.inr (by omega)
  obtain⟨_,_,_,_,hcase⟩:=uwK a (by omega) (by omega)
  rcases hcase with ⟨U,_,M,J,h5,y⟩|B
  ·exact q.main hm (by omega) U M J h5 y (fun eq =>
    iFp H b Λ h (K-r+w) hH (by linarith only[zz,A]) l x (S eq))
  have:=B.2.2.2.2.2.1
  omega
 unfold ux4 at f
 linarith only[f,V]
end
section
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
def edt(c g b d e f a:ℚ):Prop:=
 4*(111*524288-57*c+66*g-52*b-95*d-260*f+260*a)+127*e<=0
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma nzK(f:K[X])(h:f≠0):ji f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
lemma l6k
  (data:A.OR B r)(p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0)(norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap:∀ i,D.k i<=3)
  (O:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ)(N:4<=j)(J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
  (V:A.tA B=J^(2^j))(u:B.den=e^(2^j))
  (U b:EL)(wD:U^4=ext (A.apl B)*ext data.S*ext (A.Rq B))
  (n:upA A B j e U=b^(2^(j-4)))
  (wr:rationalDerivative b≠0)
  (v:ajD (J.map jK) (e.map jK) (ratModel b).num (ratModel b).denom≠0):
  let wN:ℚ:=jO R
  let wU:ℚ:=(B.den.natDegree:ℤ)
  let wM:ℚ:=jO (PE p q r)
  let wE:ℚ:=((Kr (C A.eta) B.num B.den).natDegree:ℤ)
  let wO:ℚ:=(jO A.P:ℚ)+(jO B.next:ℚ)+wE
  let wT:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let wC:ℚ:=(D.n3:ℤ)
  edt wN wU wM wO wE wT wC:=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel b).num
 let Q:=(ratModel b).denom
 let c:=ajD JL eL P Q
 let l:=rationalDerivative b/b
 have w2:Function.Injective jK:=(algebraMap K L).injective
 have h:JL≠0:=(Polynomial.map_ne_zero_iff w2).mpr Jn
 have wS (w:E)(wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:b≠0:=fun hz=>wr (by
  rw[hz,<- map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have w4:b+1≠0:=fun hz=>wr (by
  have h1:b=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,<- map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,_⟩:=utr b rn
 obtain⟨hWn,hord_log⟩:=hlog_rel wr
 let gV:=ext (ji (A.tA B))
 let rV:=ext R
 let kV:=ext A.adO
 let dV:=ext (A.aeo B)
 let yV:=ext (A.Rq B)
 let zV:=ext (ji B.den)
 let a:Finset L:=
  HQ zV ∪
  ((HQ gV∪HQ rV)∪(HQ kV∪HQ dV)) ∪
  ((HQ yV∪HQ l)∪((HQ c∪HQ b)∪uil D))
 have wz:HQ zV⊆a:=by intro x t;simp only[a,Finset.mem_union,t,true_or,or_true]
 have wv:HQ gV⊆a:=by intro x t;simp only[a,Finset.mem_union,t,true_or,or_true]
 have wx:HQ rV⊆a:=by intro x t;simp only[a,Finset.mem_union,t,true_or,or_true]
 have ww:HQ kV⊆a:=by intro x t;simp only[a,Finset.mem_union,t,true_or,or_true]
 have wu:HQ dV⊆a:=by intro x t;simp only[a,Finset.mem_union,t,true_or,or_true]
 have wy:HQ yV⊆a:=by intro x t;simp only[a,Finset.mem_union,t,true_or,or_true]
 have wc:HQ l⊆a:=by intro x t;simp only[a,Finset.mem_union,t,true_or,or_true]
 have wt:HQ c⊆a:=by intro x t;simp only[a,Finset.mem_union,t,true_or,or_true]
 have M:HQ b⊆a:=by intro x t;simp only[a,Finset.mem_union,t,true_or,or_true]
 have wk:uil D⊆a:=by intro x t;simp only[a,Finset.mem_union,t,true_or,or_true]
 have f:(0:ℤ)<H:=by dsimp only[H];positivity
 have ws:∀ x∈a,
   260*PA D x-260*Fb D x <=
    104*ord x kV+95*(2*ord x dV+ord x yV) -
    57*(ord x gV-ord x rV)-54*ord x gV-38*ord x yV +
    15*uf0 j J x+6*(H*ord x l) +
    10*(H*(ord x c - |ord x b|))+10*ord x zV:=by
  intro x _
  obtain⟨kind,Sp⟩:=ujT D cap x
  obtain⟨m,pr⟩:=data.alx p0 bn qn p2 q2 r2 Tn norm width cap O x Sp
  obtain⟨_,hδ_eq,hv_eq⟩:=Sp.aiF
  rw[hδ_eq,hv_eq]
  have o:=uk9 j J Jn x
  have G:=uk9 j e en x
  dsimp only at o G
  rw[<- V] at o
  rw[<- u] at G
  have we:H∣(data.Em x m).secondNumerator:=
   Int.dvd_iff_emod_eq_zero.mpr o.2.1
  have wL:H∣(data.Em x m).secondDenominator:=
   Int.dvd_iff_emod_eq_zero.mpr G.2.1
  have wI:uf0 j J x =
    (data.Em x m).secondNumerator-H*((data.Em x m).secondNumerator/H % 2):=by
   change uf0 j J x =
    ord x (ext (ji (A.tA B)))-H*(ord x (ext (ji (A.tA B)))/H % 2)
   have wo:((2^j:ℕ):ℤ)∣ord x (ext (ji (A.tA B))):=we
   dsimp only[H]
   rw[o.2.2.1,mul_sub,Int.mul_ediv_cancel' wo]
  have wH:=u1K data j N e en u U b wD n rn x m pr
  have g:=efw x hPn hQn hcopPQ hWn
  have wB:-H<=H*ord x l:=by
   rw[hord_log x,hord_root x]
   have h1:=g.1;nlinarith only[h1,f]
  have wA:ord x b % 2=0->0<=H*ord x l:=by
   intro w6
   rw[hord_log x,hord_root x]
   have h2:=g.2 (by rwa [<- hord_root x]);nlinarith only[h2,f]
  have wJ:-2<=ord x c - |ord x b|:=by
   rw[hord_root x];exact diH x h hPn hQn hcopPQ v
  have d:(data.Em x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (ji (A.tA B)))=_
   rw[V,map_pow,map_pow,tI x (wS _ (nzK _ Jn)),LD]
  have wj:(data.Em x m).secondNumerator=0->4∣ord x b ->
    0<=ord x c - |ord x b|:=by
   intro wF wd
   have wG:JL.rootMultiplicity x=0:=by
    rw[wF] at d
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[d,f]
    omega
   rw[hord_root x] at wd ⊢
   exact(u0Q x h hPn hQn hcopPQ v wd).2 wG
  have wi:(data.Em x m).secondNumerator=0->ord x b=-1 ->
    -1<=ord x c - |ord x b|:=by
   intro wF hb
   have wG:JL.rootMultiplicity x=0:=by
    rw[wF] at d
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[d,f]
    omega
   rw[hord_root x] at hb ⊢
   exact efu x h hPn hQn hcopPQ v wG hb
  have wQ:4∣ord x b -> -1<=ord x c - |ord x b|:=by
   intro wd
   rw[hord_root x] at wd ⊢
   exact(u0Q x h hPn hQn hcopPQ v wd).1
  have wh:(data.Em x m).secondNumerator=H->0<ord x b ->
    ord x b % 4=1->0<=ord x c - |ord x b|:=by
   intro wV wg W
   have wX:JL.rootMultiplicity x=1:=by
    rw[wV] at d
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[d,f]
    omega
   rw[hord_root x] at wg W ⊢
   exact diI x h hPn hQn hcopPQ v wX wg W
  have wK:0<(data.Em x m).secondNumerator ->
    0<(data.Em x m).leading+2*(data.Em x m).secondNumerator -
     ((data.Em x m).secondNumerator-(data.Em x m).firstDirection) -
     (2*(data.Em x m).terminalDenominator+(data.Em x m).finalSource) ->
    0<(data.Em x m).secondNumerator+(data.Em x m).firstDenominator -
     (data.Em x m).crossPolynomial ->
    ord x b=0/\∃ ν:ℤ,0<ν /\
     4*min ((data.Em x m).leading+2*(data.Em x m).secondNumerator -
       ((data.Em x m).secondNumerator-(data.Em x m).firstDirection) -
       (2*(data.Em x m).terminalDenominator+(data.Em x m).finalSource))
      ((data.Em x m).secondNumerator+(data.Em x m).firstDenominator -
       (data.Em x m).crossPolynomial)<=H*ν /\
     H*(ν-ν % 2)<=H*ord x l/\ν-2<=ord x c - |ord x b| /\
     (4<=ν->3<=ord x c - |ord x b|):=by
   intro wW wZ w0
   have w5:(data.Em x m).secondDenominator=0:=by
    rcases pr.coprime_second with h' | h'<;>omega
   obtain⟨hb0,hνpos,hHν⟩ :=
    ehJ data j N e en u U b wD n rn w4 x m w5 wZ w0
   have z:0<(P+Q).rootMultiplicity x:=hνpos
   refine⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast z,hHν, ?_, ?_, ?_⟩
   ·rw[hord_log x,hb0,abs_zero,sub_zero]
    have w3:=efy x hWn
    nlinarith only[w3,f]
   ·rw[hb0,abs_zero,sub_zero]
    have wf:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[<- hord_root x];exact hb0
    exact(u2H x h hPn hQn hcopPQ v wf).1 (Nat.succ_le_of_lt z)
   ·intro wR
    rw[hb0,abs_zero,sub_zero]
    have wf:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[<- hord_root x];exact hb0
    exact(u2H x h hPn hQn hcopPQ v wf).2 (by exact_mod_cast wR)
  exact l1g pr j N (ord x b) (H*ord x l)
   (ord x c - |ord x b|) (uf0 j J x)
   we wL wI wH wB wA wJ wj wQ wh wi wK
 have wl:=Finset.sum_le_sum ws
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
  Fh zV a wz,Fh gV a wv,Fh rV a wx,
  Fh kV a ww,Fh dV a wu,
  Fh yV a wy,Fh l a wc] at wl
 have wm:=uo9 D cap a wk
 have wb:=umP D a
 have wq:=u09 A B j J e Jn en df V u a
 have wp:=di9 A B j J e Jn V u b rn v a wt M
 have F:jO l <=-1:=utG rn wr
 have wa:H*jO l<=0:=by nlinarith only[F,f]
 obtain⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have y:
   4*(H*(∑ x∈a,ord x c - ∑ x∈a, |ord x b|)) <=
    8*(B.den.natDegree:ℤ)+((Kr (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[<- Finset.sum_sub_distrib]
  simpa only[mul_assoc] using wp
 have w1:jO zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[uec _ _ (nzK _ B.abU),spatialDegree_algebraMap]
 have wP:
   444*524288-228*jO R+264*(B.den.natDegree:ℤ) <=
    208*jO (PE p q r) +
    380*(jO A.P+jO B.next+((Kr (C A.eta) B.num B.den).natDegree:ℤ)) -
    127*((Kr (C A.eta) B.num B.den).natDegree:ℤ) +
    1040*((D.n0+D.n1:ℕ):ℤ)-1040*(D.n3:ℤ):=by
  rw[wm,hdG,hdY,hdR,w1] at wl
  linarith only[wl,wb,wq,y,wa,hdK,hdD]
 have hQ:=Int.cast_le (R:=ℚ).mpr wP
 push_cast at hQ
 unfold edt
 push_cast
 linarith only[hQ]
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.jZ
end
end UnitGroupOfAlphaWallGlobal6435
section UnitWallLaw67
section EarlierProof
section
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower.jZ
structure enf (K r w e v i a H G:ℤ):Prop where
 hH:16<=H
 ha:0<=a
 hi:0<=i/\i<=1
 hv:0<=v/\v+i<=1
 he:0<=e/\e<=1
 hr:0<=r
 hp:(r-e) % 2=0
 hK:-i<=K
 aCN:2*w-r-6*i<=4*K
 hv1:v=1->w+4<=2*K/\a=1/\1<=r
 hm:4∣K-r+w
 hG:0=G\/H<=G
