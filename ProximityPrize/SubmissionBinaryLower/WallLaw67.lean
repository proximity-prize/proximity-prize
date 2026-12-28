import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.TDich60
set_option Elab.async false
set_option linter.all false
section UnitGroupOfHasseCap41
section
namespace ProximityPrize.SubmissionBinaryLower.ufC
open Polynomial ubQ ucB ubY
theorem K0j {F:Type*} [Field F] (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
  (Rn:YRr J E P Q≠0) (a9:J.rootMultiplicity x=0)
  (hb:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ) = -1) :
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  (-1:ℤ)<=ord x (YRr J E P Q) - |b|:=by
 have ab:P.rootMultiplicity x=0:=by
  by_contra h
  have dp:Polynomial.X-Polynomial.C x∣P:=by
   rw[← pow_one (Polynomial.X-Polynomial.C x),← le_rootMultiplicity_iff Pn]
   omega
  have dq:Polynomial.X-Polynomial.C x∣Q:=by
   rw[← pow_one (Polynomial.X-Polynomial.C x),← le_rootMultiplicity_iff Qn]
   omega
  exact (irreducible_X_sub_C x).not_isUnit (cop.isUnit_of_dvd' dp dq)
 have a8:=(uw1 J E P Q Jn Pn).mp Rn
 dsimp only
 unfold YRr
 rw[← map_mul,uo4 x a8 (mul_ne_zero Jn Pn),
  rootMultiplicity_mul (mul_ne_zero Jn Pn),hb,a9,ab]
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
local notation (priority:=high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
theorem K0l (M J E source:F[X]) (j i:ℕ)
  (hlin: ∀ n:ℕ,M.coeff n≠0-> ∃ r:ℕ,n=2^r)
  (ak:J^(2^(j+2))=M*E^(2^(j+2))+source)
  (lower:4*(2^j*E.natDegree)<=source.natDegree):
  4*(2^j*(hasseD i J E).natDegree)<=4*(2^j*E.natDegree)+source.natDegree:=by
 let ℓ:=2^(j+2)
 have hℓ:ℓ=4*2^j:=by unfold ℓ;rw[pow_add];ring
 have am:=uAAy M J E source (j+2) i ak
 change (hasseD i J E)^ℓ=_ at am
 have a9:((hasseD i J E)^ℓ).natDegree=ℓ*(hasseD i J E).natDegree:=
  natDegree_pow _ _
 have aj:(E^ℓ*hasseDeriv (i*ℓ) source).natDegree<=ℓ*E.natDegree+source.natDegree:=by
  calc
   (E^ℓ*hasseDeriv (i*ℓ) source).natDegree
    <=(E^ℓ).natDegree+(hasseDeriv (i*ℓ) source).natDegree:=natDegree_mul_le
   _<=ℓ*E.natDegree+source.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left (natDegree_hasseDeriv_le _ _) _
 have hdeg2:((hasseDeriv i E)^ℓ*source).natDegree<=ℓ*E.natDegree+source.natDegree:=by
  calc
   ((hasseDeriv i E)^ℓ*source).natDegree
    <=((hasseDeriv i E)^ℓ).natDegree+source.natDegree:=natDegree_mul_le
   _=ℓ*(hasseDeriv i E).natDegree+source.natDegree:=by rw[natDegree_pow]
   _<=ℓ*E.natDegree+source.natDegree:=
     Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le i E)) _
 have a8:
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree<=
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk1:1<=k:=(Finset.mem_Icc.mp hk).1
  have al:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have ap:=u2G M hlin (k*ℓ) al
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree
    <=(hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E)^ℓ).natDegree:=natDegree_mul_le
   _<=0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_right ap _
   _<=ℓ*E.natDegree:=by
     rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have ai:
   (E^ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree<=
    2*(ℓ*E.natDegree):=by
  calc
   _<=(E^ℓ).natDegree +
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree:=
     natDegree_mul_le
   _<=ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left a8 _
   _=2*(ℓ*E.natDegree):=by ring
 have ab:((hasseD i J E)^ℓ).natDegree<=ℓ*E.natDegree+source.natDegree:=by
  rw[am]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E^ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E)^ℓ*source)).trans (max_le aj hdeg2)
  have hden:ℓ*E.natDegree<=source.natDegree:=by rw[hℓ,mul_assoc];exact lower
  exact max_le ha (ai.trans (by omega))
 rw[a9,hℓ] at ab
 have ao:4*(2^j*(hasseD i J E).natDegree)=4*2^j*(hasseD i J E).natDegree:=by ring
 rw[←ao,mul_assoc] at ab
 exact ab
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
theorem K0m (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (i:ℕ)
  (lower:4*B.den.natDegree<=(k3t (C A.eta) B.num B.den).natDegree):
  4*(2^j*(hasseD i J e).natDegree)<=
   4*B.den.natDegree+(k3t (C A.eta) B.num B.den).natDegree:=by
 let Y₁:=k3t (C A.eta) B.num B.den
 let source:=(C A.gamma)^4*Y₁
 have Y_ne:Y₁≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have a8:(2:ℕ)^(j+2)=2^j*4:=by rw[pow_add];rfl
 have ab:J^(2^(j+2))=Ndom*e^(2^(j+2))+source:=by
  have loc:Ndom*B.den^4=source+(A.secondG B)^4:=B.locator
  rw[gd,ed,← pow_mul,← pow_mul,← a8] at loc
  linear_combination -loc-source*CharTwo.two_eq_zero (R:=K[X])
 have hlin: ∀ n:ℕ,Ndom.coeff n≠0-> ∃ r:ℕ,n=2^r:=by
  have ⟨h,_⟩:=uzT 21 le_rfl
  rw[upX] at h
  exact h
 have hcap:=K0l Ndom J e source j i hlin ab
 have a9:B.den.natDegree=2^j*e.natDegree:=by rw[ed,natDegree_pow]
 rw[a9,← sd]
 apply hcap
 rw[sd]
 rw[a9] at lower
 exact lower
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
private theorem cost_zero (H b L h z t:ℤ)
  (hH:16<=H) (hz:0<=z) (hd:H∣z) (hb:H*b=4*(z+t))
  (hL : -H<=L) (a9:b%2=0->0<=L)
  (hh : -2<=h) (ab:4∣b->0<=h) (hp:b = -1-> -1<=h) :
  (0<=t/\ -104*t<=6*L+10*(H*h))\/
   (4*t<= -H/\64*t<=6*L+10*(H*h)+10*z):=by
 obtain ⟨s,hs⟩:=hd
 let u:=b-4*s
 have a8:4*t=H*u:=by unfold u;linarith only[hs,hb]
 have hX : -2*H<=H*h:=by nlinarith only[hh,hH]
 rcases lt_trichotomy u 0 with hn|hn|hn
 ·have ht:4*t<= -H:=by nlinarith only[a8,hn,hH]
  refine Or.inr ⟨ht,?_⟩
  by_cases h2:u<= -2
  ·have h2':4*t<= -2*H:=by nlinarith only[a8,h2,hH]
   omega
  have hu:u = -1:=by omega
  by_cases zz:z=0
  ·have sz:s=0:=by
    have ai:H*s=0:=by omega
    exact (mul_eq_zero.mp ai).resolve_left (by omega)
   have h1:=hp (by unfold u at hu;omega)
   have : -H<=H*h:=by nlinarith only[hH,h1]
   omega
  have:H<=z:=Int.le_of_dvd (by omega) ⟨s,hs⟩
  omega
 ·have ht:t=0:=by rw[hn,mul_zero] at a8;omega
  have hd:4∣b:=⟨s,by unfold u at hn;omega⟩
  have xl:0<=H*h:=mul_nonneg (by omega) (ab hd)
  have:=a9 (by omega)
  left
  omega
 ·have:H<=4*t:=by nlinarith only[a8,hn,hH]
  left
  omega
private theorem cost_main (H b L h t:ℤ)
  (hH:16<=H) (hb:H*b=4*t)
  (a8:b%2=0->0<=L) (ab:4∣b-> -1<=h)
  (a9:0<b->b%4=1->0<=h) :
  4*t<=3*H\/(4*t=4*H/\0<=L/\ -H<=H*h)\/
   (4*t=5*H/\0<=H*h)\/(4*t=6*H/\0<=L)\/7*H<=4*t:=by
 have hs:b<=3\/b=4\/b=5\/b=6\/7<=b:=by omega
 rcases hs with hb'|rfl|rfl|rfl|hb'
 ·exact Or.inl (by nlinarith only[hH,hb,hb'])
 ·exact Or.inr (Or.inl ⟨by linarith only[hb],a8 (by decide),
   by nlinarith only[hH,ab (by decide)]⟩)
 ·exact Or.inr (Or.inr (Or.inl ⟨by linarith only[hb],
   mul_nonneg (by omega) (a9 (by decide) (by decide))⟩))
 ·exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only[hb],a8 (by decide)⟩)))
 ·exact Or.inr (Or.inr (Or.inr (Or.inr (by nlinarith only[hH,hb,hb']))))
private theorem a7 (H G c:ℤ) (hh:16<=H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:G=H\/2*H<=G)
  (h2:2*H<=G->2*G<=3*c) :
  G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
 rcases hg with hh'|hh'
 ·left;exact hh'
 right
 obtain ⟨s,hs⟩:=hd
 have a8:2<=s:=by
  by_contra! hs'
  nlinarith only[hh,hs,hh',hs']
 rcases eq_or_lt_of_le a8 with h|h
 ·have hq:G/H=2:=by rw[hs,← h,Int.mul_ediv_cancel_left _ (by omega)]
  rw[hq] at hc
  norm_num at hc
  exact Or.inl ⟨by rw[hs,← h,mul_comm],hc⟩
 exact Or.inr ⟨by nlinarith only[hh,hs,h],h2 hh'⟩
theorem x4B {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4<=j)
  (b Λ h c:ℤ) :
  let H:ℤ:=((2 ^ j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H<=Λ ->(b % 2=0->0<=Λ) →
  -2<=h->(G=0->4∣b->0<=h)->(4∣b-> -1<=h) →
  (G=H->0<b->b % 4=1->0<=h) →
  (G=0->b = -1-> -1<=h) →
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial →
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν ->3<=h)) →
  260*v-260*δ<=104*K+95*r-57*w-54*G-38*e+15*c+6*Λ+10*(H*h)+10*n.secondDenominator:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp hnear
 obtain ⟨hH,h16,_,_⟩:=YRf j hj
 obtain ⟨aq,ab,am⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 obtain ⟨hr,_,hK,hs,hshift,aC,hi,hv,hv1,_⟩:=uod pr
 have he:e=0\/e=1:=pr.second_source_simple
 have hi':0<=δ:=by omega
 have hz:0<=n.secondDenominator:=pr.second_denominator_nonneg
 have hX : -2*H<=H*h:=by nlinarith only[hH,hh]
 have aD:0<=r:=by
  by_cases h:n.secondNumerator=0
  ·exact (ul6 pr h).2.1
  have ap:0<n.secondNumerator:=by have:=pr.second_numerator_nonneg;omega
  by_cases hd:n.secondNumerator<=n.crossPolynomial
  ·have:=(unb pr ap hd).2.1
   omega
  exact (ukb pr ap (by omega)).2.2.1
 have hv':v+δ<=1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1;omega
  omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h):=
  ⟨hH,aq,hL,hX,by omega,hi',by omega,aD,pr.leading_nonneg,hK,hs,
   fun h => ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h => by
    rcases he with h'|h'
    ·omega
    rw[h'];exact aC h h',
   by unfold r e;omega⟩
 rcases ab with h0|hg
 ·obtain ⟨_,_,_,hw,hn,al⟩:=ul6 pr h0
  rw[h0] at q ⊢
  have h:=q.zero n.secondDenominator hz hw hn al
   (cost_zero H b Λ h _ _ hH hz hzdiv (by linarith only[hb]) hL hL0 hh (hh0 h0) (hp h0))
  unfold ux4 at h
  linarith only[h]
 have gp:0<G:=by omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>omega
 have ao:H<=G:=by omega
 have hm:=a7 H G c hH hGdiv hc hg (fun h => (am h).1)
 have a9:0<=ux4 K r w e v δ G c Λ (H*h):=by
  by_cases hcG:n.secondNumerator<=n.crossPolynomial
  ·obtain ⟨_,aB,hw⟩:=unb pr gp hcG
   exact q.far ao hw (Or.inl aB)
  obtain ⟨_,hθ,_,aA,al⟩:=ukb pr gp (by omega)
  by_cases hLf:0<n.leading+2*G-w-r
  ·obtain ⟨ak,ν,hν,a8,hΛ,hx,av⟩:=hnear gp hLf aA
   have ai:K=r-w:=by rw[ak,zz] at hb;linarith only[hb]
   have aw:3*w<=2*r+3*δ-4*v:=by
    rcases hv with h|h
    ·by_cases hgt:2*w>r+2*δ
     ·linarith only[hshift hgt,hθ,ai,h]
     linarith only[hgt,ai,hK,hi',h]
    have:=(hv1 h).2.2.1
    linarith only[this,h,ai,hi']
   refine q.near (by omega) (hg.imp_right (fun h => ⟨h,(am h).1⟩)) ai aw al
    (hL0 (by rw[ak];decide)) (by nlinarith only[hH,hh4 (by rw[ak];exact dvd_zero 4)]) ?_
   refine ⟨H*ν,?_,?_,?_,?_,?_⟩
   ·have:=pr.first_denominator_nonneg
    have:=pr.uiX
    rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
    ·rw[h.1] at a8
     exact Or.inl a8
    rw[h.1] at a8
    right
    linarith only[pr.uiX,pr.first_denominator_nonneg,hr,a8]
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
    have h4':4<=ν-ν%2:=by omega
    constructor
    ·nlinarith only[hH,hΛ,h4']
    ·nlinarith only[hH,av h4]
  by_cases hw:w<=r
  ·refine q.far ao hw (Or.inr ⟨by omega,?_⟩)
   by_cases gt:2*w>r+2*δ
   ·exact Or.inl (by linarith only[hshift gt,hθ])
   exact Or.inr (by omega)
  obtain ⟨_,_,_,_,aj⟩:=uwK pr (by omega) (by omega)
  rcases aj with ⟨hwr,_,h2r,h2K,h5,hodd⟩|bad
  ·exact q.main hm (by omega) hwr h2r h2K h5 hodd (fun eq =>
    cost_main H b Λ h (K-r+w) hH (by linarith only[zz,hb]) hL0 hh4 (hh1 eq))
  have:=bad.2.2.2.2.2.1
  omega
 unfold ux4 at a9
 linarith only[a9,hz]
end
section
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
def K0k (degR zDen degK degU degY nLow nThree:ℚ):Prop:=
 4*(111*524288-57*degR+66*zDen-52*degK-95*degU-260*nLow+260*nThree)+127*degY<=0
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem K0n
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067)
  (cap:∀ i,D.k i<=3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:upA A B j e C₄=root ^ (2 ^ (j-4)))
  (aW:xmE root≠0)
  (aq:YRr (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0) :
  let degR:ℚ:=xdc R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=xdc (udG p q r)
  let degY:ℚ:=((k3t (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(xdc A.P:ℚ)+(xdc B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  K0k degR zDen degK degU degY nLow nThree:=by
 let H:ℤ:=((2 ^ j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let Rexpr:=YRr JL eL P Q
 let log:=xmE root/root
 have bB:Function.Injective jK:=(algebraMap K L).injective
 have al:JL≠0:=(Polynomial.map_ne_zero_iff bB).mpr Jn
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz => aW (by
  rw[hz,← map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have bx:root+1≠0:=fun hz => aW (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,← map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain ⟨aw,av,a9,a8,aI,_,_⟩:=utr root rn
 obtain ⟨bl,ak⟩:=aI aW
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let zV:=ext (planeMap B.den)
 let sites:Finset L:=
  YKJ zV ∪
  ((YKJ gV ∪ YKJ rV) ∪ (YKJ kV ∪ YKJ dV)) ∪
  ((YKJ yV ∪ YKJ log) ∪ ((YKJ Rexpr ∪ YKJ root) ∪ uil D))
 have aQ:YKJ zV ⊆ sites:=by intro x hx;simp[sites,hx]
 have aX:YKJ gV ⊆ sites:=by intro x hx;simp[sites,hx]
 have aT:YKJ rV ⊆ sites:=by intro x hx;simp[sites,hx]
 have aP:YKJ kV ⊆ sites:=by intro x hx;simp[sites,hx]
 have aR:YKJ dV ⊆ sites:=by intro x hx;simp[sites,hx]
 have aZ:YKJ yV ⊆ sites:=by intro x hx;simp[sites,hx]
 have aD:YKJ log ⊆ sites:=by intro x hx;simp[sites,hx]
 have aU:YKJ Rexpr ⊆ sites:=by intro x hx;simp[sites,hx]
 have aB:YKJ root ⊆ sites:=by intro x hx;simp[sites,hx]
 have aM:uil D ⊆ sites:=by intro x hx;simp[sites,hx]
 have ai:(0:ℤ)<H:=by dsimp only[H];positivity
 have aV:∀ x∈sites,
   260*udQ D x-260*ucY D x<=
    104*ord x kV+95*(2*ord x dV+ord x yV) -
    57*(ord x gV-ord x rV)-54*ord x gV-38*ord x yV +
    15*uf0 j J x+6*(H*ord x log) +
    10*(H*(ord x Rexpr - |ord x root|))+10*ord x zV:=by
  intro x _
  obtain ⟨kind,atSite⟩:=ujT D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain ⟨_,hδ_eq,b7⟩:=atSite.site_values
  rw[hδ_eq,b7]
  have ao:=uk9 j J Jn x
  have aC:=uk9 j e en x
  dsimp only at ao aC
  rw[← gPow] at ao
  rw[← dPow] at aC
  have ap:H∣(data.pointNumbers x m).secondNumerator:=
   Int.dvd_iff_emod_eq_zero.mpr ao.2.1
  have bj:H∣(data.pointNumbers x m).secondDenominator:=
   Int.dvd_iff_emod_eq_zero.mpr aC.2.1
  have ba:uf0 j J x =
    (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change uf0 j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have ap':((2 ^ j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=ap
   dsimp only[H]
   rw[ao.2.2.1,mul_sub,Int.mul_ediv_cancel' ap']
  have a_:=u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have aj:=YRI x aw av a9 bl
  have hΛ_lo : -H<=H*ord x log:=by
   rw[ak x,a8 x]
   have h1:=aj.1;nlinarith only[h1,ai]
  have hΛ_ev:ord x root % 2=0->0<=H*ord x log:=by
   intro hev
   rw[ak x,a8 x]
   have h2:=aj.2 (by rwa [← a8 x]);nlinarith only[h2,ai]
  have bf : -2<=ord x Rexpr - |ord x root|:=by
   rw[a8 x];exact YRD x al aw av a9 aq
  have ab:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),ucj]
  have aN:(data.pointNumbers x m).secondNumerator=0->4∣ord x root →
    0<=ord x Rexpr - |ord x root|:=by
   intro hG0 h4b
   have b9:JL.rootMultiplicity x=0:=by
    rw[hG0] at ab
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[ab,ai]
    omega
   rw[a8 x] at h4b ⊢
   exact (u0Q x al aw av a9 aq h4b).2 b9
  have aL:(data.pointNumbers x m).secondNumerator=0->ord x root = -1 →
    -1<=ord x Rexpr - |ord x root|:=by
   intro hG0 hb
   have b9:JL.rootMultiplicity x=0:=by
    rw[hG0] at ab
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[ab,ai]
    omega
   rw[a8 x] at hb ⊢
   exact K0j x al aw av a9 aq b9 hb
  have bo:4∣ord x root-> -1<=ord x Rexpr - |ord x root|:=by
   intro h4b
   rw[a8 x] at h4b ⊢
   exact (u0Q x al aw av a9 aq h4b).1
  have aJ:(data.pointNumbers x m).secondNumerator=H->0<ord x root →
    ord x root % 4=1->0<=ord x Rexpr - |ord x root|:=by
   intro hGH hbpos hbmod1
   have bF:JL.rootMultiplicity x=1:=by
    rw[hGH] at ab
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[ab,ai]
    omega
   rw[a8 x] at hbpos hbmod1 ⊢
   exact YRE x al aw av a9 aq bF hbpos hbmod1
  have be:0<(data.pointNumbers x m).secondNumerator →
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) →
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial →
    ord x root=0/\∃ ν:ℤ,0<ν /\
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)<=H*ν /\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Rexpr - |ord x root| /\
     (4<=ν ->3<=ord x Rexpr - |ord x root|):=by
   intro hGpos hLF hLS
   have bG:(data.pointNumbers x m).secondDenominator=0:=by
    rcases pr.coprime_second with h' | h'<;>omega
   obtain ⟨am,hνpos,hHν⟩:=
    YRL data j level e en dPow C₄ root cPow ratioPow rn bx x m bG hLF hLS
   have hνpos':0<(P+Q).rootMultiplicity x:=hνpos
   refine ⟨am,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast hνpos',hHν,?_,?_,?_⟩
   ·rw[ak x,am,abs_zero,sub_zero]
    have bD:=YRJ x bl
    nlinarith only[bD,ai]
   ·rw[am,abs_zero,sub_zero]
    have am':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← a8 x];exact am
    exact (u2H x al aw av a9 aq am').1 (Nat.succ_le_of_lt hνpos')
   ·intro hν4
    rw[am,abs_zero,sub_zero]
    have am':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← a8 x];exact am
    exact (u2H x al aw av a9 aq am').2 (by exact_mod_cast hν4)
  exact x4B pr j level (ord x root) (H*ord x log)
   (ord x Rexpr - |ord x root|) (uf0 j J x)
   ap bj ba a_ hΛ_lo hΛ_ev bf aN bo aJ aL be
 have aK:=Finset.sum_le_sum aV
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
  ucW zV sites aQ,ucW gV sites aX,ucW rV sites aT,
  ucW kV sites aP,ucW dV sites aR,
  ucW yV sites aZ,ucW log sites aD] at aK
 have aO:=uo9 D cap sites aM
 have aG:=umP D sites
 have aY:=u09 A B j J e Jn en df gPow dPow sites
 have aS:=YRy A B j J e Jn gPow dPow root rn aq sites aU aB
 have aF:xdc log<= -1:=utG rn aW
 have aH:H*xdc log<=0:=by nlinarith only[aF,ai]
 obtain ⟨bE,bu,bA,bt,bq⟩:=utx data bn qn q2 width
 have aA :
   4*(H*(∑ x∈sites,ord x Rexpr - ∑ x∈sites,|ord x root|))<=
    8*(B.den.natDegree:ℤ)+((k3t (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[← Finset.sum_sub_distrib]
  simpa only [mul_assoc] using aS
 have bC:xdc zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[uec _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
 have bm :
   444*524288-228*xdc R+264*(B.den.natDegree:ℤ)<=
    208*xdc (udG p q r) +
    380*(xdc A.P+xdc B.next+((k3t (C A.eta) B.num B.den).natDegree:ℤ)) -
    127*((k3t (C A.eta) B.num B.den).natDegree:ℤ) +
    1040*((D.n0+D.n1:ℕ):ℤ)-1040*(D.n3:ℤ):=by
  rw[aO,bE,bA,bt,bC] at aK
  linarith only[aK,aG,aY,aA,aH,bu,bq]
 have hQ:=Int.cast_le (R:=ℚ).mpr bm
 push_cast at hQ
 unfold K0k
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
 hH:16<=H
 ha:0<=a
 hi:0<=i/\i<=1
 hv:0<=v/\v+i<=1
 he:0<=e/\e<=1
 hr:0<=r
 hp:(r-e) % 2=0
 hK : -i<=K
 hshift:2*w-r-6*i<=4*K
 hv1:v=1->w+4<=2*K/\a=1/\1<=r
 hm:4∣K-r+w
 hG:0=G\/H<=G
end ProximityPrize.SubmissionBinaryLower.ube
end
end EarlierProof
end UnitWallLaw67
