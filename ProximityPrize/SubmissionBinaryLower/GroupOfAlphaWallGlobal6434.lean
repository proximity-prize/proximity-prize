import ProximityPrize.SubmissionBinaryLower.WallMass12869
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 3500000
namespace ProximityPrize.SubmissionBinaryLower.jZ
variable {K r w e v i a H G L c:ℤ}
lemma enf.first(q:enf K r w e v i a H G)
  (h0:G=0->w<=r+i/\(i=1->e=0))
  (b:0<G->r<w->(w<=2*r+i-4*v/\w-3*i<=2*K) \/
    (i=1/\w=r+1/\K=-1/\r<=1)):
  0<=K+r-2*e-w+2*v+2*i:=by
 rcases q with ⟨n,p,t,A,s,z,y,o,c,j,u,h⟩
 rcases h with m|x
 ·obtain⟨hw,hie⟩:=h0 m.symm
  by_cases d:e=1<;>omega
 ·by_cases hw:w<=r
  ·by_cases d:e=1<;>by_cases g:i=1<;>omega
  ·rcases b (by omega) (by omega) with ⟨k,l⟩|f
   ·by_cases d:e=1<;>by_cases g:i=1<;>omega
   ·omega
end ProximityPrize.SubmissionBinaryLower.jZ
end
section
namespace ProximityPrize.SubmissionBinaryLower.jZ
open Polynomial ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
section
set_option maxHeartbeats 3500000
private lemma iCK{a:oY}{n:TerminalPointNumbers}
  (c:aaH a n)(H b:ℤ)(j:16<=H)(d:16∣H)
  (m:H∣n.secondNumerator)(s:H∣n.secondDenominator):
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let K:=n.determinantRoot
  H*b=4*(n.secondDenominator+K-r+w) ->
  enf K r w n.finalSource a.RO a.qW n.leading H n.secondNumerator:=by
 intro r w K k
 obtain⟨hr_eq,_,hK,aCN,_,_,hi,hv,hv1,_⟩:=uod c
 have u:=c.second_source_simple
 have t:a.RO+a.qW<=1:=by
  rcases hv with h|h
  ·omega
  ·have:=(hv1 h).1
   omega
 have p:=c.second_numerator_nonneg
 have e:0=n.secondNumerator\/H<=n.secondNumerator:=by
  rcases eq_or_lt_of_le p with h|h
  ·exact Or.inl h
  ·exact Or.inr (Int.le_of_dvd h m)
 have q:0<=r:=by
  by_cases h:n.secondNumerator=0
  ·exact(ul6 c h).2.1
  have g:0<n.secondNumerator:=by omega
  by_cases l:n.secondNumerator<=n.crossPolynomial
  ·have f:=(unb c g l).2.1
   omega
  ·exact(ukb c g (by omega)).2.2.1
 have o:4∣K-r+w:=by
  obtain⟨qH,hqH⟩:=d
  obtain⟨qz,hqz⟩:=s
  have f:H*b=4*(H*qz+K-r+w):=by rw[<- hqz];exact k
  rw[hqH] at f
  refine⟨qH*(b-4*qz), ?_⟩
  linarith only[f]
 exact⟨j,c.leading_nonneg,by omega,by omega,by omega,q,by unfold r;omega,hK,aCN,
  fun h=>⟨(hv1 h).2.2.1,(hv1 h).2.1,(hv1 h).2.2.2.1⟩,o,e⟩
lemma l1h{a:oY}{n:TerminalPointNumbers}
  (d:aaH a n)
  (j:ℕ)(g:4<=j)(b:ℤ):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  H∣G->H∣n.secondDenominator ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  0<=K+r-2*n.finalSource-w+2*a.RO+2*a.qW:=by
 intro H r w G K f k e
 obtain⟨hH,hd,_,_⟩:=ayb j g
 have q:=iCK d H b hH hd f k e
 apply q.first
 ·intro h
  obtain⟨_,_,hi,c,_,_⟩:=ul6 d h
  exact⟨c,hi⟩
 ·intro l c
  have:=q.hG
  obtain⟨_,_,_,_,hmain⟩:=uwK d (by omega) c
  rcases hmain with h|h
  ·exact Or.inl ⟨h.2.2.1,h.2.2.2.1⟩
  ·exact Or.inr ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
def dhq(c g b d e f a:ℚ):Prop:=
 524288+g+2*e<=b/2+d+c+2*a+2*f
def u9w(c g b d e f a:ℚ):Prop:=
 edt c g b d e f a /\
 524288+g+2*e<=b/2+d+c+2*a+2*f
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
attribute [local irreducible] jF
lemma fue
  (data:A.OR B r)(p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0)(norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap: ∀ i,D.k i<=3)
  (h: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ)(y:4<=j)(J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
  (wi:A.tA B=J^(2^j))(wa:B.den=e^(2^j))
  (c l:EL)(F:c^4=ext (A.apl B)*ext data.S*ext (A.Rq B))
  (b:upA A B j e c=l^(2^(j-4))):
  let wg:ℚ:=jO R
  let wl:ℚ:=(B.den.natDegree:ℤ)
  let wf:ℚ:=jO (PE p q r)
  let wb:ℚ:=((Kr (C A.eta) B.num B.den).natDegree:ℤ)
  let wh:ℚ:=(jO A.P:ℚ)+(jO B.next:ℚ)+wb
  let wk:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let V:ℚ:=(D.n3:ℤ)
  dhq wg wl wf wh wb wk V:=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 have d (w:E)(wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have Dn:=d _ data.abU
 have Vn:=d _ data.aMX
 have Sn:=d _ data.aL9
 have Yn:=d _ (A.ulL B)
 have zn:(ext (ji e))^(2^(j-2))≠0:=pow_ne_zero _ (d _ (nzK _ en))
 have cn:c≠0:=fun z=>mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[<- F,z,zero_pow (by decide)])
 have W:upA A B j e c≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn
 have rn:l≠0:=fun hz=>W (by rw[b,hz,zero_pow (by positivity)])
 let gV:=ext (ji (A.tA B))
 let rV:=ext R
 let kV:=ext A.adO
 let dV:=ext (A.aeo B)
 let yV:=ext (A.Rq B)
 let a:Finset L:=
  ((HQ gV∪HQ rV)∪(HQ kV∪HQ dV)) ∪
  (HQ yV∪uil D)
 have N:HQ gV⊆a:=by intro x v;simp[a,v]
 have Q:HQ rV⊆a:=by intro x v;simp[a,v]
 have O:HQ kV⊆a:=by intro x v;simp[a,v]
 have M:HQ dV⊆a:=by intro x v;simp[a,v]
 have U:HQ yV⊆a:=by intro x v;simp[a,v]
 have o:uil D⊆a:=by intro x v;simp[a,v]
 have G: ∀ x∈a,
   0<=ord x kV+(2*ord x dV+ord x yV)-2*ord x yV -
    (ord x gV-ord x rV)+2*PA D x+2*Fb D x:=by
  intro x _
  obtain⟨kind,Sp⟩:=ujT D cap x
  obtain⟨m,pr⟩:=data.alx p0 bn qn p2 q2 r2 Tn norm width cap h x Sp
  obtain⟨_,hδ_eq,hv_eq⟩:=Sp.aiF
  rw[hδ_eq,hv_eq]
  have g:=uk9 j J Jn x
  have f:=uk9 j e en x
  dsimp only at g f
  rw[<- wi] at g
  rw[<- wa] at f
  have wc:H∣(data.Em x m).secondNumerator:=
   Int.dvd_iff_emod_eq_zero.mpr g.2.1
  have we:H∣(data.Em x m).secondDenominator:=
   Int.dvd_iff_emod_eq_zero.mpr f.2.1
  have wd:=u1K data j y e en wa c l F b rn x m pr
  apply l1h pr j y (ord x l) wc we wd
 have t:=Finset.sum_le_sum G
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
  Fh gV a N,Fh rV a Q,
  Fh kV a O,Fh dV a M,
  Fh yV a U,Finset.sum_const_zero] at t
 have u:=uo9 D cap a o
 have n:=umP D a
 obtain⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have wj:
   2*(524288+(B.den.natDegree:ℤ)+2*((Kr (C A.eta) B.num B.den).natDegree:ℤ)) <=
    jO (PE p q r) +
    2*(jO A.P+jO B.next+((Kr (C A.eta) B.num B.den).natDegree:ℤ)) +
    2*jO R+4*(D.n3:ℤ)+4*((D.n0+D.n1:ℕ):ℤ):=by
  rw[u,hdG,hdY,hdR] at t
  linarith only[t,n,hdK,hdD]
 have hQ:=Int.cast_le (R:=ℚ).mpr wj
 push_cast at hQ
 dsimp only[dhq]
 push_cast
 linarith only[hQ]
lemma hCd
  (data:A.OR B r)(p0:s.P0≠0)(M:D.gj 1≠0)(U:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (Q:q^2=(D.gj 2*D.gj 1).derivative)(V:r^2=(D.gj 1*D.gj 0).derivative)
  (G:T≠0)(norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap: ∀ i,D.k i<=3)
  (a: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ)(f:4<=j)(J e:K[X])(z:J≠0)(O:e≠0)(N:(J*e).derivative≠0)
  (n:A.tA B=J^(2^j))(l:B.den=e^(2^j))
  (d c:EL)(h:d^4=ext (A.apl B)*ext data.S*ext (A.Rq B))
  (b:upA A B j e d=c^(2^(j-4)))
  (y:rationalDerivative c≠0)
  (x:ajD (J.map jK) (e.map jK) (ratModel c).num (ratModel c).denom≠0):
  let t:ℚ:=jO R
  let w:ℚ:=(B.den.natDegree:ℤ)
  let o:ℚ:=jO (PE p q r)
  let m:ℚ:=((Kr (C A.eta) B.num B.den).natDegree:ℤ)
  let u:ℚ:=(jO A.P:ℚ)+(jO B.next:ℚ)+m
  let v:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let g:ℚ:=(D.n3:ℤ)
  u9w t w o u m v g:=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 refine⟨l6k data p0 M U p2 Q V G norm
  width cap a j f J e z O N n l d c h b y x, ?_⟩
 exact fue data p0 M U p2 Q V G norm
  width cap a j f J e z O N n l d c h b
