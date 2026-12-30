import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.TDich60
set_option Elab.async false
set_option linter.all false
section UnitGroupOfHasseCap41
section
namespace ProximityPrize.SubmissionBinaryLower.ufC
open Polynomial ubQ ucB ubY
lemma uAUI {F:Type*} [Field F](x:F) {J E P Q:F[X]}(c:J≠0)(a:P≠0)(i:Q≠0)(e:IsCoprime P Q)(j:hasseR J E P Q≠0)(f:J.rootMultiplicity x=0)(m:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ) = -1) :
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  (-1:ℤ)≤ord x (hasseR J E P Q) - |b|:=by
 have g:P.rootMultiplicity x=0:=by
  by_contra h
  have k:Polynomial.X-Polynomial.C x∣P:=by
   rw[← pow_one (Polynomial.X-Polynomial.C x),← le_rootMultiplicity_iff a];omega
  have l:Polynomial.X-Polynomial.C x∣Q:=by
   rw[← pow_one (Polynomial.X-Polynomial.C x),← le_rootMultiplicity_iff i];omega
  exact (irreducible_X_sub_C x).not_isUnit (e.isUnit_of_dvd' k l)
 have d:=(uw1 J E P Q c a).mp j;dsimp only;unfold hasseR
 rw[← map_mul,uo4 x d (mul_ne_zero c a),
  rootMultiplicity_mul (mul_ne_zero c a),m,f,g]
 norm_num<;>omega
end ProximityPrize.SubmissionBinaryLower.ufC
end
section
namespace ProximityPrize.SubmissionBinaryLower.ufC
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
lemma uAg9 (M J E source:F[X])(j i:ℕ)(m: ∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2^r)(o:J^(2^(j+2))=M*E^(2^(j+2))+source)(l:4*(2^j*E.natDegree)≤source.natDegree):
  4*(2^j*(hasseD i J E).natDegree)≤4*(2^j*E.natDegree)+source.natDegree:=by
 let ℓ:=2^(j+2)
 have b:ℓ=4*2^j:=by unfold ℓ;rw[pow_add];ring
 have c:=uAAy M J E source (j+2) i o
 change (hasseD i J E)^ℓ=_ at c
 have d:((hasseD i J E)^ℓ).natDegree=ℓ*(hasseD i J E).natDegree:=
  natDegree_pow _ _
 have f:(E^ℓ*hasseDeriv (i*ℓ) source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   (E^ℓ*hasseDeriv (i*ℓ) source).natDegree
    ≤ (E^ℓ).natDegree+(hasseDeriv (i*ℓ) source).natDegree:=natDegree_mul_le
   _≤ℓ*E.natDegree+source.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left (natDegree_hasseDeriv_le _ _) _
 have g:((hasseDeriv i E)^ℓ*source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   ((hasseDeriv i E)^ℓ*source).natDegree
    ≤ ((hasseDeriv i E)^ℓ).natDegree+source.natDegree:=natDegree_mul_le
   _=ℓ*(hasseDeriv i E).natDegree+source.natDegree:=by rw[natDegree_pow]
   _≤ℓ*E.natDegree+source.natDegree:=
     Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le i E)) _
 have e:
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree ≤
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have v:1≤k:=(Finset.mem_Icc.mp hk).1
  have p:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have q:=u2G M m (k*ℓ) p
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree
    ≤ (hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E)^ℓ).natDegree:=natDegree_mul_le
   _≤0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_right q _
   _≤ℓ*E.natDegree:=by
     rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have h:
   (E^ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree ≤
    2*(ℓ*E.natDegree):=by
  calc
   _≤(E^ℓ).natDegree +
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree:=
     natDegree_mul_le
   _≤ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left e _
   _=2*(ℓ*E.natDegree):=by ring
 have a:((hasseD i J E)^ℓ).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  rw[c]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E^ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E)^ℓ*source)).trans (max_le f g)
  have t:ℓ*E.natDegree≤source.natDegree:=by rw[b,mul_assoc];exact l
  exact max_le ha (h.trans (by omega))
 rw[d,b] at a
 have s:4*(2^j*(hasseD i J E).natDegree)=4*2^j*(hasseD i J E).natDegree:=by ring
 rw[←s,mul_assoc] at a
 exact a
end CharTwoHasse
section NativeSpecializations
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
lemma uBFi (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(j:ℕ)(J e:K[X])(v:A.secondG B=J^(2^j))(f:B.den=e^(2^j))(i:ℕ)(b:4*B.den.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree):
  4*(2^j*(hasseD i J e).natDegree) ≤
   4*B.den.natDegree+(alphaY (C A.eta) B.num B.den).natDegree:=by
 let a:=alphaY (C A.eta) B.num B.den;let source:=(C A.gamma)^4*a;have l:a≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have g:source.natDegree=a.natDegree:=by
  unfold source;rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) l,natDegree_pow,natDegree_C];omega
 have k:(2:ℕ)^(j+2)=2^j*4:=by rw[pow_add];rfl
 have t:J^(2^(j+2))=Ndom*e^(2^(j+2))+source:=by
  have loc:Ndom*B.den^4=source+(A.secondG B)^4:=B.locator;rw[v,f,← pow_mul,← pow_mul,← k] at loc;linear_combination -loc-source*CharTwo.two_eq_zero (R:=K[X])
 have o: ∀ n:ℕ,Ndom.coeff n≠0 → ∃ r:ℕ,n=2^r:=by
  have ⟨h,_⟩:=uzT 21 le_rfl;rw[upX] at h;exact h
 have m:=uAg9 Ndom J e source j i o t;have d:B.den.natDegree=2^j*e.natDegree:=by rw[f,natDegree_pow]
 rw[d,← g];apply m;rw[g];rw[d] at b;exact b
end NativeSpecializations
end ProximityPrize.SubmissionBinaryLower.ufC
end
end UnitGroupOfHasseCap41

section UnitGroupOfAlphaWallGlobal6435
section
namespace ProximityPrize.SubmissionBinaryLower.ube
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
private lemma cost_zero (H b L h z t:ℤ)(a:16≤H)(p:0≤z)(d:H∣z)(i:H*b=4*(z+t))(n : -H≤L)(f:b%2=0 → 0≤L)(j : -2≤h)(g:4∣b → 0≤h)(k:b = -1 → -1≤h) :
  (0≤t ∧ -104*t≤6*L+10*(H*h)) ∨
   (4*t ≤ -H∧64*t≤6*L+10*(H*h)+10*z):=by
 obtain ⟨s,hs⟩:=d;let u:=b-4*s;have c:4*t=H*u:=by unfold u;linarith only[hs,i]
 have o : -2*H≤H*h:=by nlinarith only[j,a]
 rcases lt_trichotomy u 0 with hn|hn|hn
 .have ht:4*t ≤ -H:=by nlinarith only[c,hn,a]
  refine Or.inr ⟨ht,?_⟩
  by_cases h2:u ≤ -2
  .have m:4*t ≤ -2*H:=by nlinarith only[c,h2,a]
   omega
  have l:u = -1:=by omega
  by_cases zz:z=0
  .have q:s=0:=by
    have e:H*s=0:=by omega
    exact (mul_eq_zero.mp e).resolve_left (by omega)
   have h1:=k (by unfold u at l;omega)
   have : -H≤H*h:=by nlinarith only[a,h1]
   omega
  have:H≤z:=Int.le_of_dvd (by omega) ⟨s,hs⟩
  omega
 .have ht:t=0:=by rw[hn,mul_zero] at c;omega
  have d:4∣b:=⟨s,by unfold u at hn;omega⟩
  have r:0≤H*h:=mul_nonneg (by omega) (g d)
  have:=f (by omega)
  left
  omega
 .have:H≤4*t:=by nlinarith only[c,hn,a]
  left
  omega
private lemma cost_main (H b L h t:ℤ)(c:16≤H)(a:H*b=4*t)(d:b%2=0 → 0≤L)(f:4∣b → -1≤h)(e:0<b → b%4=1 → 0≤h) :
  4*t≤3*H∨(4*t=4*H∧0≤L ∧ -H≤H*h) ∨
   (4*t=5*H∧0≤H*h)∨(4*t=6*H∧0≤L)∨7*H≤4*t:=by
 have g:b≤3∨b=4∨b=5∨b=6∨7≤b:=by omega
 rcases g with hb'|rfl|rfl|rfl|hb'
 .exact Or.inl (by nlinarith only[c,a,hb'])
 .exact Or.inr (Or.inl ⟨by linarith only[a],d (by decide),
   by nlinarith only[c,f (by decide)]⟩)
 .exact Or.inr (Or.inr (Or.inl ⟨by linarith only[a],
   mul_nonneg (by omega) (e (by decide) (by decide))⟩))
 .exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only[a],d (by decide)⟩)))
 .exact Or.inr (Or.inr (Or.inr (Or.inr (by nlinarith only[c,a,hb']))))
private lemma uBh8 (H G c:ℤ)(b:16≤H)(e:H∣G)(a:c=G-H*((G/H)%2))(f:G=H∨2*H≤G)(h2:2*H≤G → 2*G≤3*c) :
  G=H∨(G=2*H∧c=G)∨(3*H≤G∧2*G≤3*c):=by
 rcases f with hh'|hh'
 .left;exact hh'
 right
 obtain ⟨s,hs⟩:=e
 have d:2 ≤ s:=by
  by_contra! hs'
  nlinarith only[b,hs,hh',hs']
 rcases eq_or_lt_of_le d with h|h
 .have g:G/H=2:=by rw[hs,← h,Int.mul_ediv_cancel_left _ (by omega)]
  rw[g] at a;norm_num at a;exact Or.inl ⟨by rw[hs,← h,mul_comm],a⟩
 exact Or.inr ⟨by nlinarith only[b,hs,h],h2 hh'⟩
lemma uCTk {f:TerminalSiteKind} {n:TerminalPointNumbers}(a:TerminalPointRows f n)(j:ℕ)(hj:4≤j)(b Λ h c:ℤ) :
  let H:ℤ:=((2 ^ j:ℕ):ℤ);let r:=2*n.terminalDenominator+n.finalSource;let w:=n.secondNumerator-n.firstDirection;let δ:=f.lowAllowance;let v:=f.threeCredit;let G:=n.secondNumerator;let K:=n.determinantRoot;let e:=n.finalSource
  H∣G → H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H≤Λ → (b % 2=0 → 0≤Λ) →
  -2≤h → (G=0 → 4∣b → 0≤h) → (4∣b → -1≤h) →
  (G=H → 0<b → b % 4=1 → 0≤h) →
  (G=0 → b = -1 → -1≤h) →
  (0<G → 0<n.leading+2*G-w-r → 0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν → 3≤h)) →
  260*v-260*δ≤104*K+95*r-57*w-54*G-38*e+15*c+6*Λ+10*(H*h)+10*n.secondDenominator:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp hnear;obtain ⟨hH,h16,_,_⟩:=H_properties j hj;obtain ⟨hc0,hGcase,hG2⟩:=unj H G c hH a.second_numerator_nonneg hGdiv hc;obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,_⟩:=uod a;have he:e=0∨e=1:=a.second_source_simple;have g:0≤δ:=by omega
 have hz:0≤n.secondDenominator:=a.second_denominator_nonneg;have y : -2*H≤H*h:=by nlinarith only[hH,hh]
 have x:0 ≤ r:=by
  by_cases h:n.secondNumerator=0
  .exact (ul6 a h).2.1
  have l:0<n.secondNumerator:=by have:=a.second_numerator_nonneg;omega
  by_cases z:n.secondNumerator≤n.crossPolynomial
  .have:=(unb a l z).2.1
   omega
  exact (ukb a l (by omega)).2.2.1
 have aa:v+δ≤1:=by
  by_cases h:v=1
  .have:=(hv1 h).1;omega
  omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h) :=
  ⟨hH,hc0,hL,y,by omega,g,by omega,x,a.leading_nonneg,hK,hs,
   fun h=>⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h=>by
    rcases he with h'|h'
    .omega
    rw[h'];exact he1 h h',
   by unfold r e;omega⟩
 rcases hGcase with h0|hg
 .obtain ⟨_,_,_,hw,hn,hv3⟩:=ul6 a h0
  rw[h0] at q ⊢
  have h:=q.zero n.secondDenominator hz hw hn hv3
   (cost_zero H b Λ h _ _ hH hz hzdiv (by linarith only[hb]) hL hL0 hh (hh0 h0) (hp h0))
  unfold ux4 at h;linarith only[h]
 have gp:0<G:=by omega
 have zz:n.secondDenominator=0:=by rcases a.coprime_second with h|h<;>omega
 have k:H≤G:=by omega
 have hm:=uBh8 H G c hH hGdiv hc hg (fun h=>(hG2 h).1)
 have i:0 ≤ ux4 K r w e v δ G c Λ (H*h):=by
  by_cases t:n.secondNumerator≤n.crossPolynomial
  .obtain ⟨_,h2g,hw⟩:=unb a gp t
   exact q.far k hw (Or.inl h2g)
  obtain ⟨_,hθ,_,hLs,hv3⟩:=ukb a gp (by omega)
  by_cases s:0<n.leading+2*G-w-r
  .obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4⟩:=hnear gp s hLs
   have d:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
   have o:3*w≤2*r+3*δ-4*v:=by
    rcases hv with h|h
    .by_cases m:2*w>r+2*δ
     .linarith only[hshift m,hθ,d,h]
     linarith only[m,d,hK,g,h]
    have:=(hv1 h).2.2.1;linarith only[this,h,d,g]
   refine q.near (by omega) (hg.imp_right (fun h=>⟨h,(hG2 h).1⟩)) d o hv3
    (hL0 (by rw[hb0];decide)) (by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]) ?_
   refine ⟨H*ν,?_,?_,?_,?_,?_⟩
   .have:=a.first_denominator_nonneg
    have:=a.uiX;rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
    .rw[h.1] at hMin
     exact Or.inl hMin
    rw[h.1] at hMin
    right
    linarith only[a.uiX,a.first_denominator_nonneg,hr,hMin]
   .have h:ν-1≤ν-ν%2:=by omega
    nlinarith only[h,hH,hΛ]
   .nlinarith only[hx,hH]
   .intro h
    have h3:3≤ν:=by nlinarith only[h,hH]
    have h2:2≤ν-ν%2:=by omega
    constructor
    .nlinarith only[hH,hΛ,h2]
    .nlinarith only[hH,h3,hx]
   .intro h
    have h4:4≤ν:=by nlinarith only[h,hH]
    have p:4≤ν-ν%2:=by omega
    constructor
    .nlinarith only[hH,hΛ,p]
    .nlinarith only[hH,hx4 h4]
  by_cases hw:w ≤ r
  .refine q.far k hw (Or.inr ⟨by omega,?_⟩)
   by_cases gt:2*w>r+2*δ
   .exact Or.inl (by linarith only[hshift gt,hθ])
   exact Or.inr (by omega)
  obtain ⟨_,_,_,_,hcase⟩:=uwK a (by omega) (by omega)
  rcases hcase with ⟨hwr,_,h2r,h2K,h5,hodd⟩|bad
  .exact q.main hm (by omega) hwr h2r h2K h5 hodd (fun eq =>
    cost_main H b Λ h (K-r+w) hH (by linarith only[zz,hb]) hL0 hh4 (hh1 eq))
  have:=bad.2.2.2.2.2.1;omega
 unfold ux4 at i;linarith only[i,hz]
end
section
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
def uARY (c g b d e f a:ℚ):Prop :=
 4*(111*524288-57*c+66*g-52*b-95*d-260*f+260*a)+127*e≤0
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma nzK (f:K[X])(h:f≠0):planeMap f≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
lemma uCat
  (data:A.TerminalData B r)(p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(p2:p ^ 2=(D.gj 2*D.gj 0).derivative)(q2:q ^ 2=(D.gj 2*D.gj 1).derivative)(r2:r ^ 2=(D.gj 1*D.gj 0).derivative)(Tn:T≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(cap:∀ i,D.k i≤3)(au:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(j:ℕ)(af:4≤j)(J e:K[X])(v:J≠0)(en:e≠0)(df:(J*e).derivative≠0)(ac:A.secondG B=J ^ (2 ^ j))(t:B.den=e ^ (2 ^ j))(ab a:EL)(ao:ab ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))(al:upA A B j e ab=a ^ (2 ^ (j-4)))(ad:rationalDerivative a≠0)(g:hasseR (J.map jK) (e.map jK) (ratModel a).num (ratModel a).denom≠0) :
  let aY:ℚ:=spatialDegree R;let a5:ℚ:=(B.den.natDegree:ℤ);let aX:ℚ:=spatialDegree (udG p q r);let ap:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ);let aZ:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+ap;let a4:ℚ:=((D.n0+D.n1:ℕ):ℤ);let aR:ℚ:=(D.n3:ℤ)
  uARY aY a5 aX aZ ap a4 aR:=by
 let H:ℤ:=((2 ^ j:ℕ):ℤ);let f:=J.map jK;let eL:=e.map jK;let P:=(ratModel a).num;let Q:=(ratModel a).denom;let c:=hasseR f eL P Q;let d:=rationalDerivative a/a;have a9:Function.Injective jK:=(algebraMap K L).injective;have l:f≠0:=(Polynomial.map_ne_zero_iff a9).mpr v;have a3 (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have z:a≠0:=fun hz=>ad (by
  rw[hz,← map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have ba:a+1≠0:=fun hz=>ad (by
  have h1:a=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _);rw[h1,← map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain ⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,_⟩:=utr a z;obtain ⟨hWn,hord_log⟩:=hlog_rel ad;let y:=ext (planeMap (A.secondG B));let rV:=ext R;let kV:=ext A.terminalK;let dV:=ext (A.terminalD B);let yV:=ext (A.terminalY B);let o:=ext (planeMap B.den)
 let b:Finset L :=
  terminalSupport o ∪
  ((terminalSupport y ∪ terminalSupport rV) ∪ (terminalSupport kV ∪ terminalSupport dV)) ∪
  ((terminalSupport yV ∪ terminalSupport d) ∪ ((terminalSupport c ∪ terminalSupport a) ∪ uil D))
 have aO:terminalSupport o ⊆ b:=by intro x hx;simp only[b,Finset.mem_union,hx,true_or,or_true]
 have aK:terminalSupport y ⊆ b:=by intro x hx;simp only[b,Finset.mem_union,hx,true_or,or_true]
 have aM:terminalSupport rV ⊆ b:=by intro x hx;simp only[b,Finset.mem_union,hx,true_or,or_true]
 have aL:terminalSupport kV ⊆ b:=by intro x hx;simp only[b,Finset.mem_union,hx,true_or,or_true]
 have aJ:terminalSupport dV ⊆ b:=by intro x hx;simp only[b,Finset.mem_union,hx,true_or,or_true]
 have aN:terminalSupport yV ⊆ b:=by intro x hx;simp only[b,Finset.mem_union,hx,true_or,or_true]
 have ay:terminalSupport d ⊆ b:=by intro x hx;simp only[b,Finset.mem_union,hx,true_or,or_true]
 have aI:terminalSupport c ⊆ b:=by intro x hx;simp only[b,Finset.mem_union,hx,true_or,or_true]
 have ar:terminalSupport a ⊆ b:=by intro x hx;simp only[b,Finset.mem_union,hx,true_or,or_true]
 have aC:uil D ⊆ b:=by intro x hx;simp only[b,Finset.mem_union,hx,true_or,or_true]
 have h:(0:ℤ)<H:=by dsimp only[H];positivity
 have aH:∀ x∈b,
   260*udQ D x-260*ucY D x ≤
    104*ord x kV+95*(2*ord x dV+ord x yV) -
    57*(ord x y-ord x rV)-54*ord x y-38*ord x yV +
    15*uf0 j J x+6*(H*ord x d) +
    10*(H*(ord x c - |ord x a|))+10*ord x o:=by
  intro x _;obtain ⟨kind,atSite⟩:=ujT D cap x;obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap au x atSite;obtain ⟨_,hδ_eq,hv_eq⟩:=atSite.site_values;rw[hδ_eq,hv_eq];have aa:=uk9 j J v x;have ae:=uk9 j e en x;dsimp only at aa ae;rw[← ac] at aa;rw[← t] at ae
  have an:H∣(data.pointNumbers x m).secondNumerator :=
   Int.dvd_iff_emod_eq_zero.mpr aa.2.1
  have aW:H∣(data.pointNumbers x m).secondDenominator :=
   Int.dvd_iff_emod_eq_zero.mpr ae.2.1
  have aT:uf0 j J x =
    (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change uf0 j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have aE:((2 ^ j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=an;dsimp only[H];rw[aa.2.2.1,mul_sub,Int.mul_ediv_cancel' aE]
  have aS:=u1K data j af e en t ab a ao al z x m pr;have ak:=uAUJ x hPn hQn hcopPQ hWn
  have aQ : -H≤H*ord x d:=by
   rw[hord_log x,hord_root x];have h1:=ak.1;nlinarith only[h1,h]
  have aP:ord x a % 2=0 → 0≤H*ord x d:=by
   intro bd;rw[hord_log x,hord_root x];have h2:=ak.2 (by rwa[←hord_root x]);nlinarith only[h2,h]
  have aU : -2≤ord x c - |ord x a|:=by
   rw[hord_root x];exact uAFp x l hPn hQn hcopPQ g
  have n:(data.pointNumbers x m).secondNumerator=H*(f.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_;rw[ac,map_pow,map_pow,ord_pow x (a3 _ (nzK _ v)),ucj]
  have aB:(data.pointNumbers x m).secondNumerator=0 → 4∣ord x a →
    0≤ord x c - |ord x a|:=by
   intro ai h4b
   have aj:f.rootMultiplicity x=0:=by
    rw[ai] at n;have:(f.rootMultiplicity x:ℤ)=0:=by nlinarith only[n,h]
    omega
   rw[hord_root x] at h4b ⊢;exact (u0Q x l hPn hQn hcopPQ g h4b).2 aj
  have aA:(data.pointNumbers x m).secondNumerator=0 → ord x a = -1 →
    -1≤ord x c - |ord x a|:=by
   intro ai hb
   have aj:f.rootMultiplicity x=0:=by
    rw[ai] at n;have:(f.rootMultiplicity x:ℤ)=0:=by nlinarith only[n,h]
    omega
   rw[hord_root x] at hb ⊢;exact uAUI x l hPn hQn hcopPQ g aj hb
  have a1:4∣ord x a → -1≤ord x c - |ord x a|:=by
   intro h4b;rw[hord_root x] at h4b ⊢;exact (u0Q x l hPn hQn hcopPQ g h4b).1
  have az:(data.pointNumbers x m).secondNumerator=H → 0<ord x a →
    ord x a % 4=1 → 0≤ord x c - |ord x a|:=by
   intro a6 hbpos hbmod1
   have a7:f.rootMultiplicity x=1:=by
    rw[a6] at n;have:(f.rootMultiplicity x:ℤ)=1:=by nlinarith only[n,h]
    omega
   rw[hord_root x] at hbpos hbmod1 ⊢;exact uAFq x l hPn hQn hcopPQ g a7 hbpos hbmod1
  have aV:0<(data.pointNumbers x m).secondNumerator →
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) →
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial →
    ord x a=0∧∃ ν:ℤ,0<ν ∧
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)≤H*ν ∧
     H*(ν-ν % 2)≤H*ord x d∧ν-2≤ord x c - |ord x a| ∧
     (4≤ν → 3≤ord x c - |ord x a|):=by
   intro bc hLF hLS
   have bb:(data.pointNumbers x m).secondDenominator=0:=by
    rcases pr.coprime_second with h' | h'<;>omega
   obtain ⟨hb0,hνpos,hHν⟩ :=
    uAX3 data j af e en t ab a ao al z ba x m bb hLF hLS
   have am:0<(P+Q).rootMultiplicity x:=hνpos;refine ⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast am,hHν,?_,?_,?_⟩
   .rw[hord_log x,hb0,abs_zero,sub_zero]
    have hne:=uAUK x hWn;nlinarith only[hne,h]
   .rw[hb0,abs_zero,sub_zero]
    have ag:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← hord_root x];exact hb0
    exact (u2H x l hPn hQn hcopPQ g ag).1 (Nat.succ_le_of_lt am)
   .intro a2
    rw[hb0,abs_zero,sub_zero]
    have ag:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← hord_root x];exact hb0
    exact (u2H x l hPn hQn hcopPQ g ag).2 (by exact_mod_cast a2)
  exact uCTk pr j af (ord x a) (H*ord x d)
   (ord x c - |ord x a|) (uf0 j J x)
   an aW aT aS aQ aP aU aB a1 az aA aV
 have ah:=Finset.sum_le_sum aH
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
  ucW o b aO,ucW y b aK,ucW rV b aM,
  ucW kV b aL,ucW dV b aJ,
  ucW yV b aN,ucW d b ay] at ah
 have aD:=uo9 D cap b aC;have ax:=umP D b;have aG:=u09 A B j J e v en df ac t b;have aF:=uAGf A B j J e v ac t a z g b aI ar;have av:spatialDegree d ≤ -1:=utG z ad;have aw:H*spatialDegree d≤0:=by nlinarith only[av,h]
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have aq :
   4*(H*(∑ x∈b,ord x c - ∑ x∈b,|ord x a|)) ≤
    8*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[← Finset.sum_sub_distrib];simpa only[mul_assoc] using aF
 have a8:spatialDegree o=(B.den.natDegree:ℤ):=by
  unfold o;rw[uec _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
 have a0 :
   444*524288-228*spatialDegree R+264*(B.den.natDegree:ℤ) ≤
    208*spatialDegree (udG p q r) +
    380*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) -
    127*((alphaY (C A.eta) B.num B.den).natDegree:ℤ) +
    1040*((D.n0+D.n1:ℕ):ℤ)-1040*(D.n3:ℤ):=by
  rw[aD,hdG,hdY,hdR,a8] at ah;linarith only[ah,ax,aG,aq,aw,hdK,hdD]
 have hQ:=Int.cast_le (R:=ℚ).mpr a0
 push_cast at hQ
 unfold uARY
 push_cast
 linarith only[hQ]
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.ube
end
end UnitGroupOfAlphaWallGlobal6435

section UnitWallLaw67
section EarlierProof
section
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower.ube
structure WallPoint6434 (K r w e v i a H G:ℤ):Prop where
 hH:16≤H
 ha:0≤a
 hi:0 ≤ i∧i≤1
 hv:0≤v∧v+i≤1
 he:0≤e∧e≤1
 hr:0 ≤ r
 hp:(r-e) % 2=0
 hK : -i≤K
 hshift:2*w-r-6*i≤4*K
 hv1:v=1 → w+4≤2*K∧a=1∧1 ≤ r
 hm:4∣K-r+w
 hG:0=G∨H≤G
end ProximityPrize.SubmissionBinaryLower.ube
end
