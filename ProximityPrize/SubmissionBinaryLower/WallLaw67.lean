import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.TDich60
set_option Elab.async false
set_option linter.all false
section UnitGroupOfHasseCap41
section
namespace ProximityPrize.SubmissionBinaryLower.ufC
open Polynomial ubQ ucB ubY
theorem IBs {F:Type*} [Field F] (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (WU:IsCoprime P Q)
  (Rn:Axb J E P Q≠0) (hj0:J.rootMultiplicity x=0)
  (hb:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)= -1):
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  (-1:ℤ)≤ord x (Axb J E P Q) - |b|:=by
 have hp0:P.rootMultiplicity x=0:=by
  by_contra h
  have dp:Polynomial.X-Polynomial.C x∣P:=by
   rw[← pow_one (Polynomial.X-Polynomial.C x),← le_rootMultiplicity_iff Pn]
   omega
  have dq:Polynomial.X-Polynomial.C x∣Q:=by
   rw[← pow_one (Polynomial.X-Polynomial.C x),← le_rootMultiplicity_iff Qn]
   omega
  exact (irreducible_X_sub_C x).not_isUnit (WU.isUnit_of_dvd' dp dq)
 have Drr:=(uw1 J E P Q Jn Pn).mp Rn
 dsimp only
 unfold Axb
 rw[← map_mul,uo4 x Drr (mul_ne_zero Jn Pn),
  rootMultiplicity_mul (mul_ne_zero Jn Pn),hb,hj0,hp0]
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
theorem Jn1 (M J E source:F[X]) (j i:ℕ)
  (ASi:∀ n:ℕ,M.coeff n≠0→∃ r:ℕ,n=2^r)
  (AxE:J^(2^(j+2))=M*E^(2^(j+2))+source)
  (lower:4*(2^j*E.natDegree)≤source.natDegree):
  4*(2^j*(AFK i J E).natDegree)≤4*(2^j*E.natDegree)+source.natDegree:=by
 let ℓ:=2^(j+2)
 have D7O:ℓ=4*2^j:=by unfold ℓ;rw[pow_add];ring
 have hid:=FWm M J E source (j+2) i AxE
 change (AFK i J E)^ℓ=_ at hid
 have Dm5:((AFK i J E)^ℓ).natDegree=ℓ*(AFK i J E).natDegree:=
  natDegree_pow _ _
 have CRu:(E^ℓ*hasseDeriv (i*ℓ) source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   (E^ℓ*hasseDeriv (i*ℓ) source).natDegree
    ≤(E^ℓ).natDegree+(hasseDeriv (i*ℓ) source).natDegree:=natDegree_mul_le
   _≤ℓ*E.natDegree+source.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left (natDegree_hasseDeriv_le _ _) _
 have B1W:((hasseDeriv i E)^ℓ*source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   ((hasseDeriv i E)^ℓ*source).natDegree
    ≤((hasseDeriv i E)^ℓ).natDegree+source.natDegree:=natDegree_mul_le
   _=ℓ*(hasseDeriv i E).natDegree+source.natDegree:=by rw[natDegree_pow]
   _≤ℓ*E.natDegree+source.natDegree:=
     Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le i E)) _
 have DaA:
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree≤
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk1:1≤k:=(Finset.mem_Icc.mp hk).1
  have AGG:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have hM0:=u2G M ASi (k*ℓ) AGG
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree
    ≤(hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E)^ℓ).natDegree:=natDegree_mul_le
   _≤0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_right hM0 _
   _≤ℓ*E.natDegree:=by
     rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have D21:
   (E^ℓ*∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree≤
    2*(ℓ*E.natDegree):=by
  calc
   _≤(E^ℓ).natDegree+
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree:=
     natDegree_mul_le
   _≤ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left DaA _
   _=2*(ℓ*E.natDegree):=by ring
 have Bko:((AFK i J E)^ℓ).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  rw[hid]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E^ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E)^ℓ*source)).trans (max_le CRu B1W)
  have BSg:ℓ*E.natDegree≤source.natDegree:=by rw[D7O,mul_assoc];exact lower
  exact max_le ha (D21.trans (by omega))
 rw[Dm5,D7O] at Bko
 have hl1:4*(2^j*(AFK i J E).natDegree)=4*2^j*(AFK i J E).natDegree:=by ring
 rw[←hl1,mul_assoc] at Bko
 exact Bko
end CharTwoHasse
section NativeSpecializations
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] LY
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
theorem M41 (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (j:ℕ) (J e:K[X]) (gd:A.WT B=J^(2^j)) (ed:B.den=e^(2^j))
  (i:ℕ)
  (lower:4*B.den.natDegree≤(ACN (C A.eta) B.num B.den).natDegree):
  4*(2^j*(AFK i J e).natDegree)≤
   4*B.den.natDegree+(ACN (C A.eta) B.num B.den).natDegree:=by
 let ARw:=ACN (C A.eta) B.num B.den
 let source:=(C A.gamma)^4*ARw
 have Dc4:ARw≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=ARw.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.AoP)) Dc4,natDegree_pow,natDegree_C]
  omega
 have Erv:(2:ℕ)^(j+2)=2^j*4:=by rw[pow_add];rfl
 have AxE:J^(2^(j+2))=LY*e^(2^(j+2))+source:=by
  have loc:LY*B.den^4=source+(A.WT B)^4:=B.A1h
  rw[gd,ed,← pow_mul,← pow_mul,← Erv] at loc
  linear_combination -loc-source*CharTwo.two_eq_zero (R:=K[X])
 have ASi:∀ n:ℕ,LY.coeff n≠0→∃ r:ℕ,n=2^r:=by
  have ⟨h,_⟩:=uzT 21 le_rfl
  rw[upX] at h
  exact h
 have Abb:=Jn1 LY J e source j i ASi AxE
 have BSg:B.den.natDegree=2^j*e.natDegree:=by rw[ed,natDegree_pow]
 rw[BSg,← sd]
 apply Abb
 rw[sd]
 rw[BSg] at lower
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
private theorem K4 (H b L h z t:ℤ)
  (hH:16≤H) (hz:0≤z) (hd:H∣z) (hb:H*b=4*(z+t))
  (hL: -H≤L) (hL0:b%2=0→0≤L)
  (hh: -2≤h) (SX:4∣b→0≤h) (hp:b= -1→ -1≤h):
  (0≤t∧ -104*t≤6*L+10*(H*h))∨
   (4*t≤ -H∧64*t≤6*L+10*(H*h)+10*z):=by
 obtain ⟨s,hs⟩:=hd
 let u:=b-4*s
 have K2:4*t=H*u:=by unfold u;linarith only[hs,hb]
 have hX: -2*H≤H*h:=by nlinarith only[hh,hH]
 rcases lt_trichotomy u 0 with hn|hn|hn
 ·have ht:4*t≤ -H:=by nlinarith only[K2,hn,hH]
  refine Or.inr ⟨ht,?_⟩
  by_cases h2:u≤ -2
  ·have h2':4*t≤ -2*H:=by nlinarith only[K2,h2,hH]
   omega
  have hu:u= -1:=by omega
  by_cases zz:z=0
  ·have sz:s=0:=by
    have K6:H*s=0:=by omega
    exact (mul_eq_zero.mp K6).resolve_left (by omega)
   have h1:=hp (by unfold u at hu;omega)
   have: -H≤H*h:=by nlinarith only[hH,h1]
   omega
  have:H≤z:=Int.le_of_dvd (by omega) ⟨s,hs⟩
  omega
 ·have ht:t=0:=by rw[hn,mul_zero] at K2;omega
  have hd:4∣b:=⟨s,by unfold u at hn;omega⟩
  have xl:0≤H*h:=mul_nonneg (by omega) (SX hd)
  have:=hL0 (by omega)
  left
  omega
 ·have:H≤4*t:=by nlinarith only[K2,hn,hH]
  left
  omega
private theorem K3 (H b L h t:ℤ)
  (hH:16≤H) (hb:H*b=4*t)
  (hL0:b%2=0→0≤L) (SX:4∣b→ -1≤h)
  (mZ:0<b→b%4=1→0≤h):
  4*t≤3*H∨(4*t=4*H∧0≤L∧ -H≤H*h)∨
   (4*t=5*H∧0≤H*h)∨(4*t=6*H∧0≤L)∨7*H≤4*t:=by
 have hs:b≤3∨b=4∨b=5∨b=6∨7≤b:=by omega
 rcases hs with hb'|rfl|rfl|rfl|hb'
 ·exact Or.inl (by nlinarith only[hH,hb,hb'])
 ·exact Or.inr (Or.inl ⟨by linarith only[hb],hL0 (by decide),
   by nlinarith only[hH,SX (by decide)]⟩)
 ·exact Or.inr (Or.inr (Or.inl ⟨by linarith only[hb],
   mul_nonneg (by omega) (mZ (by decide) (by decide))⟩))
 ·exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only[hb],hL0 (by decide)⟩)))
 ·exact Or.inr (Or.inr (Or.inr (Or.inr (by nlinarith only[hH,hb,hb']))))
private theorem K5 (H G c:ℤ) (hh:16≤H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:G=H∨2*H≤G)
  (h2:2*H≤G→2*G≤3*c):
  G=H∨(G=2*H∧c=G)∨(3*H≤G∧2*G≤3*c):=by
 rcases hg with hh'|hh'
 ·left;exact hh'
 right
 obtain ⟨s,hs⟩:=hd
 have h2s:2≤s:=by
  by_contra! hs'
  nlinarith only[hh,hs,hh',hs']
 rcases eq_or_lt_of_le h2s with h|h
 ·have hq:G/H=2:=by rw[hs,← h,Int.mul_ediv_cancel_left _ (by omega)]
  rw[hq] at hc
  norm_num at hc
  exact Or.inl ⟨by rw[hs,← h,mul_comm],hc⟩
 exact Or.inr ⟨by nlinarith only[hh,hs,h],h2 hh'⟩
theorem SOy {kind:ZR} {n:lI}
  (pr:AIk kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ):
  let H:ℤ:=((2 ^ j:ℕ):ℤ)
  let r:=2*n.Xq+n.RE
  let w:=n.Np-n.W4
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.Np
  let K:=n.tE
  let e:=n.RE
  H∣G→H∣n.kU→
  c=G-H*((G/H) % 2)→
  H*b=4*(n.kU+K-r+w)→
  -H≤Λ→(b % 2=0→0≤Λ)→
  -2≤h→(G=0→4∣b→0≤h)→(4∣b→ -1≤h)→
  (G=H→0<b→b % 4=1→0≤h)→
  (G=0→b= -1→ -1≤h)→
  (0<G→0<n.leading+2*G-w-r→0<G+n.AOs-n.ABa→
   b=0∧∃ ν:ℤ,0<ν∧
    4*min (n.leading+2*G-w-r) (G+n.AOs-n.ABa)≤H*ν∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν→3≤h))→
  260*v-260*δ≤104*K+95*r-57*w-54*G-38*e+15*c+6*Λ+10*(H*h)+10*n.kU:=by
 intro H r w δ v G K e AQT Ab2 hc hb hL hL0 hh Tj SX mZ hp A8T
 obtain ⟨hH,YF,_,_⟩:=BhO j hj
 obtain ⟨hc0,hGcase,hG2⟩:=unj H G c hH pr.Awx AQT hc
 obtain ⟨hr,_,hK,hs,BQq,he1,hi,hv,hv1,_⟩:=uod pr
 have he:e=0∨e=1:=pr.A7M
 have hi':0≤δ:=by omega
 have hz:0≤n.kU:=pr.BFv
 have hX: -2*H≤H*h:=by nlinarith only[hH,hh]
 have hr0:0≤r:=by
  by_cases h:n.Np=0
  ·exact (ul6 pr h).2.1
  have hgp:0<n.Np:=by have:=pr.Awx;omega
  by_cases hd:n.Np≤n.ABa
  ·have:=(unb pr hgp hd).2.1
   omega
  exact (ukb pr hgp (by omega)).2.2.1
 have hv':v+δ≤1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1;omega
  omega
 have q:AtH K r w e v δ n.leading H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by omega,hi',by omega,hr0,pr.BL8,hK,hs,
   fun h=>⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h=>by
    rcases he with h'|h'
    ·omega
    rw[h'];exact he1 h h',
   by unfold r e;omega⟩
 rcases hGcase with h0|hg
 ·obtain ⟨_,_,_,hw,hn,hv3⟩:=ul6 pr h0
  rw[h0] at q ⊢
  have h:=q.zero n.kU hz hw hn hv3
   (K4 H b Λ h _ _ hH hz Ab2 (by linarith only[hb]) hL hL0 hh (Tj h0) (hp h0))
  unfold ux4 at h
  linarith only[h]
 have gp:0<G:=by omega
 have zz:n.kU=0:=by rcases pr.A3N with h|h<;>omega
 have hgh:H≤G:=by omega
 have hm:=K5 H G c hH AQT hc hg (fun h=>(hG2 h).1)
 have Bmh:0≤ux4 K r w e v δ G c Λ (H*h):=by
  by_cases hcG:n.Np≤n.ABa
  ·obtain ⟨_,h2g,hw⟩:=unb pr gp hcG
   exact q.X4 hgh hw (Or.inl h2g)
  obtain ⟨_,hθ,_,hLs,hv3⟩:=ukb pr gp (by omega)
  by_cases hLf:0<n.leading+2*G-w-r
  ·obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4⟩:=A8T gp hLf hLs
   have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
   have h3w:3*w≤2*r+3*δ-4*v:=by
    rcases hv with h|h
    ·by_cases hgt:2*w>r+2*δ
     ·linarith only[BQq hgt,hθ,hkw,h]
     linarith only[hgt,hkw,hK,hi',h]
    have:=(hv1 h).2.2.1
    linarith only[this,h,hkw,hi']
   refine q.Wu (by omega) (hg.imp_right (fun h=>⟨h,(hG2 h).1⟩)) hkw h3w hv3
    (hL0 (by rw[hb0];decide)) (by nlinarith only[hH,SX (by rw[hb0];exact dvd_zero 4)]) ?_
   refine ⟨H*ν,?_,?_,?_,?_,?_⟩
   ·have:=pr.AmB
    have:=pr.uiX
    rcases min_cases (n.leading+2*G-w-r) (G+n.AOs-n.ABa) with h|h
    ·rw[h.1] at hMin
     exact Or.inl hMin
    rw[h.1] at hMin
    right
    linarith only[pr.uiX,pr.AmB,hr,hMin]
   ·have h:ν-1≤ν-ν%2:=by omega
    nlinarith only[h,hH,hΛ]
   ·nlinarith only[hx,hH]
   ·intro h
    have h3:3≤ν:=by nlinarith only[h,hH]
    have h2:2≤ν-ν%2:=by omega
    constructor
    ·nlinarith only[hH,hΛ,h2]
    ·nlinarith only[hH,h3,hx]
   ·intro h
    have h4:4≤ν:=by nlinarith only[h,hH]
    have h4':4≤ν-ν%2:=by omega
    constructor
    ·nlinarith only[hH,hΛ,h4']
    ·nlinarith only[hH,hx4 h4]
  by_cases hw:w≤r
  ·refine q.X4 hgh hw (Or.inr ⟨by omega,?_⟩)
   by_cases gt:2*w>r+2*δ
   ·exact Or.inl (by linarith only[BQq gt,hθ])
   exact Or.inr (by omega)
  obtain ⟨_,_,_,_,ATR⟩:=uwK pr (by omega) (by omega)
  rcases ATR with ⟨hwr,_,h2r,h2K,h5,A1z⟩|KG
  ·exact q.main hm (by omega) hwr h2r h2K h5 A1z (fun eq=>
    K3 H b Λ h (K-r+w) hH (by linarith only[zz,hb]) hL0 SX (mZ eq))
  have:=KG.2.2.2.2.2.1
  omega
 unfold ux4 at Bmh
 linarith only[Bmh,hz]
end
section
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
def IAB (AEy lU AE7 AEq mY AHD ADw:ℚ):Prop:=
 4*(111*524288-57*AEy+66*lU-52*AE7-95*AEq-260*AHD+260*ADw)+127*mY≤0
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma nzK (f:K[X]) (h:f≠0):KT f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
theorem STF
  (data:A.AFC B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i≤3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (lB:A.WT B=J ^ (2 ^ j)) (Zm:B.den=e ^ (2 ^ j))
  (AeR root:EL) (BFC:AeR ^ 4=ext (A.BAv B)*ext data.S*ext (A.AHp B))
  (BG0:upA A B j e AeR=root ^ (2 ^ (j-4)))
  (hdr:Ou root≠0)
  (hRn:Axb (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0):
  let AEy:ℚ:=Mb R
  let lU:ℚ:=(B.den.natDegree:ℤ)
  let AE7:ℚ:=Mb (udG p q r)
  let mY:ℚ:=((ACN (C A.eta) B.num B.den).natDegree:ℤ)
  let AEq:ℚ:=(Mb A.P:ℚ)+(Mb B.next:ℚ)+mY
  let AHD:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let ADw:ℚ:=(D.n3:ℤ)
  IAB AEy lU AE7 AEq mY AHD ADw:=by
 let H:ℤ:=((2 ^ j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let Awz:=Axb JL eL P Q
 let log:=Ou root/root
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have BUG:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz=>hdr (by
  rw[hz,← map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have hr1:root+1≠0:=fun hz=>hdr (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,← map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain ⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,_⟩:=utr root rn
 obtain ⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (KT (A.WT B))
 let rV:=ext R
 let kV:=ext A.AY2
 let dV:=ext (A.AZE B)
 let yV:=ext (A.AHp B)
 let zV:=ext (KT B.den)
 let ON:Finset L:=
  AAa zV ∪
  ((AAa gV ∪ AAa rV) ∪ (AAa kV ∪ AAa dV)) ∪
  ((AAa yV ∪ AAa log) ∪ ((AAa Awz ∪ AAa root) ∪ uil D))
 have Brm:AAa zV ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have BYw:AAa gV ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have Bfc:AAa rV ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have Bfb:AAa kV ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have Bfa:AAa dV ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have Bfd:AAa yV ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have B4z:AAa log ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have FH0:AAa Awz ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have EGm:AAa root ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have DaY:uil D ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have AiW:(0:ℤ)<H:=by dsimp only[H];positivity
 have BXJ:∀ x∈ON,
   260*udQ D x-260*oM D x≤
    104*ord x kV+95*(2*ord x dV+ord x yV) -
    57*(ord x gV-ord x rV)-54*ord x gV-38*ord x yV+
    15*uf0 j J x+6*(H*ord x log)+
    10*(H*(ord x Awz - |ord x root|))+10*ord x zV:=by
  intro x _
  obtain ⟨kind,AGx⟩:=ujT D Kw x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx
  obtain ⟨_,hδ_eq,hv_eq⟩:=AGx.site_values
  rw[hδ_eq,hv_eq]
  have BbE:=uk9 j J Jn x
  have Brx:=uk9 j e en x
  dsimp only at BbE Brx
  rw[← lB] at BbE
  rw[← Zm] at Brx
  have AQT:H∣(data.pointNumbers x m).Np:=
   Int.dvd_iff_emod_eq_zero.mpr BbE.2.1
  have Ab2:H∣(data.pointNumbers x m).kU:=
   Int.dvd_iff_emod_eq_zero.mpr Brx.2.1
  have BLB:uf0 j J x=
    (data.pointNumbers x m).Np-H*((data.pointNumbers x m).Np/H % 2):=by
   change uf0 j J x=
    ord x (ext (KT (A.WT B)))-H*(ord x (ext (KT (A.WT B)))/H % 2)
   have Da4:((2 ^ j:ℕ):ℤ)∣ord x (ext (KT (A.WT B))):=AQT
   dsimp only[H]
   rw[BbE.2.2.1,mul_sub,Int.mul_ediv_cancel' Da4]
  have BYz:=u1K data j level e en Zm AeR root BFC BG0 rn x m pr
  have DzP:=IBt x hPn hQn hcopPQ hWn
  have CMI: -H≤H*ord x log:=by
   rw[hord_log x,hord_root x]
   have h1:=DzP.1;nlinarith only[h1,AiW]
  have CMH:ord x root % 2=0→0≤H*ord x log:=by
   intro hev
   rw[hord_log x,hord_root x]
   have h2:=DzP.2 (by rwa [← hord_root x]);nlinarith only[h2,AiW]
  have CMh: -2≤ord x Awz - |ord x root|:=by
   rw[hord_root x];exact G2j x BUG hPn hQn hcopPQ hRn
  have BBr:(data.pointNumbers x m).Np=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (KT (A.WT B)))=_
   rw[lB,map_pow,map_pow,Vj x (lift _ (nzK _ Jn)),ucj]
  have CL9:(data.pointNumbers x m).Np=0→4∣ord x root→
    0≤ord x Awz - |ord x root|:=by
   intro hG0 h4b
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at BBr
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[BBr,AiW]
    omega
   rw[hord_root x] at h4b ⊢
   exact (u0Q x BUG hPn hQn hcopPQ hRn h4b).2 hJ0
  have Cim:(data.pointNumbers x m).Np=0→ ord x root= -1→
    -1≤ord x Awz - |ord x root|:=by
   intro hG0 hb
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at BBr
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[BBr,AiW]
    omega
   rw[hord_root x] at hb ⊢
   exact IBs x BUG hPn hQn hcopPQ hRn hJ0 hb
  have COj:4∣ord x root→ -1≤ord x Awz - |ord x root|:=by
   intro h4b
   rw[hord_root x] at h4b ⊢
   exact (u0Q x BUG hPn hQn hcopPQ hRn h4b).1
  have CRS:(data.pointNumbers x m).Np=H→0<ord x root→
    ord x root % 4=1→0≤ord x Awz - |ord x root|:=by
   intro hGH hbpos hbmod1
   have hJ1:JL.rootMultiplicity x=1:=by
    rw[hGH] at BBr
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[BBr,AiW]
    omega
   rw[hord_root x] at hbpos hbmod1 ⊢
   exact G2k x BUG hPn hQn hcopPQ hRn hJ1 hbpos hbmod1
  have A8T:0<(data.pointNumbers x m).Np→
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
     ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
     (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE)→
    0<(data.pointNumbers x m).Np+(data.pointNumbers x m).AOs -
     (data.pointNumbers x m).ABa→
    ord x root=0∧∃ ν:ℤ,0<ν∧
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
       ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
       (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE))
      ((data.pointNumbers x m).Np+(data.pointNumbers x m).AOs -
       (data.pointNumbers x m).ABa)≤H*ν∧
     H*(ν-ν % 2)≤H*ord x log∧ν-2≤ord x Awz - |ord x root| ∧
     (4≤ν→3≤ord x Awz - |ord x root|):=by
   intro CyY hLF hLS
   have hz0:(data.pointNumbers x m).kU=0:=by
    rcases pr.A3N with h' | h'<;>omega
   obtain ⟨hb0,hνpos,hHν⟩:=
    IDe data j level e en Zm AeR root BFC BG0 rn hr1 x m hz0 hLF hLS
   have D1L:0<(P+Q).rootMultiplicity x:=hνpos
   refine ⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast D1L,hHν,?_,?_,?_⟩
   ·rw[hord_log x,hb0,abs_zero,sub_zero]
    have UA:=IBu x hWn
    nlinarith only[UA,AiW]
   ·rw[hb0,abs_zero,sub_zero]
    have C1M:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← hord_root x];exact hb0
    exact (u2H x BUG hPn hQn hcopPQ hRn C1M).1 (Nat.succ_le_of_lt D1L)
   ·intro hν4
    rw[hb0,abs_zero,sub_zero]
    have C1M:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← hord_root x];exact hb0
    exact (u2H x BUG hPn hQn hcopPQ hRn C1M).2 (by exact_mod_cast hν4)
  exact SOy pr j level (ord x root) (H*ord x log)
   (ord x Awz - |ord x root|) (uf0 j J x)
   AQT Ab2 BLB BYz CMI CMH CMh CL9 COj CRS Cim A8T
 have ACa:=Finset.sum_le_sum BXJ
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
  yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
  yA kV ON Bfb,yA dV ON Bfa,
  yA yV ON Bfd,yA log ON B4z] at ACa
 have BmS:=uo9 D Kw ON DaY
 have CiY:=umP D ON
 have Cxz:=u09 A B j J e Jn en df lB Zm ON
 have FHs:=G3K A B j J e Jn lB Zm root rn hRn ON FH0 EGm
 have FFg:Mb log≤ -1:=utG rn hdr
 have DaC:H*Mb log≤0:=by nlinarith only[FFg,AiW]
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have Dmc:
   4*(H*(∑ x∈ON,ord x Awz -∑ x∈ON, |ord x root|))≤
    8*(B.den.natDegree:ℤ)+((ACN (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[← Finset.sum_sub_distrib]
  simpa only [mul_assoc] using FHs
 have hdZ:Mb zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[uec _ _ (nzK _ B.ASI),AAJ]
 have FRe:
   444*524288-228*Mb R+264*(B.den.natDegree:ℤ)≤
    208*Mb (udG p q r)+
    380*(Mb A.P+Mb B.next+((ACN (C A.eta) B.num B.den).natDegree:ℤ)) -
    127*((ACN (C A.eta) B.num B.den).natDegree:ℤ)+
    1040*((D.n0+D.n1:ℕ):ℤ)-1040*(D.n3:ℤ):=by
  rw[BmS,hdG,hdY,hdR,hdZ] at ACa
  linarith only[ACa,CiY,Cxz,Dmc,DaC,hdK,hdD]
 have hQ:=Int.cast_le (R:=ℚ).mpr FRe
 push_cast at hQ
 unfold IAB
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
structure IaR (K r w e v i a H G:ℤ):Prop where
 hH:16≤H
 ha:0≤a
 hi:0≤ i∧i≤1
 hv:0≤v∧v+i≤1
 he:0≤e∧e≤1
 hr:0≤r
 hp:(r-e) % 2=0
 hK: -i≤K
 BQq:2*w-r-6*i≤4*K
 hv1:v=1→w+4≤2*K∧a=1∧1≤r
 hm:4∣K-r+w
 hG:0=G∨H≤G
end ProximityPrize.SubmissionBinaryLower.ube
end
end EarlierProof
end UnitWallLaw67
