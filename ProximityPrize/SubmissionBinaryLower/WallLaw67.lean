import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.TDich60

set_option linter.all false

section UnitGroupOfHasseCap41
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
open Polynomial B6407NativePlace B6407TerminalResultant B6407Table4Common
theorem hasse_h_simple_pole {F:Type*} [Field F] (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
  (Rn:hasseR J E P Q≠0) (hj0:J.rootMultiplicity x=0)
  (hb:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ) = -1) :
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  (-1:ℤ)≤ord x (hasseR J E P Q) - |b|:=by
 have hp0:P.rootMultiplicity x=0:=by
  by_contra h
  have dp:Polynomial.X-Polynomial.C x∣P:=by
   rw[← pow_one (Polynomial.X-Polynomial.C x),← le_rootMultiplicity_iff Pn]
   omega
  have dq:Polynomial.X-Polynomial.C x∣Q:=by
   rw[← pow_one (Polynomial.X-Polynomial.C x),← le_rootMultiplicity_iff Qn]
   omega
  exact (irreducible_X_sub_C x).not_isUnit (cop.isUnit_of_dvd' dp dq)
 have hnum:=(hasseR_ne_zero_iff J E P Q Jn Pn).mp Rn
 dsimp only
 unfold hasseR
 rw[← map_mul,ord_fraction x hnum (mul_ne_zero Jn Pn),
  rootMultiplicity_mul (mul_ne_zero Jn Pn),hb,hj0,hp0]
 norm_num<;>omega
end ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
theorem hasseD_degree_cap41 (M J E source:F[X]) (j i:ℕ)
  (hlin: ∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2^r)
  (hloc:J^(2^(j+2))=M*E^(2^(j+2))+source)
  (lower:4*(2^j*E.natDegree)≤source.natDegree):
  4*(2^j*(hasseD i J E).natDegree)≤4*(2^j*E.natDegree)+source.natDegree:=by
 let ℓ:=2^(j+2)
 have hℓ:ℓ=4*2^j:=by unfold ℓ;rw[pow_add];ring
 have hid:=hasseD_pow_locator_identity M J E source (j+2) i hloc
 change (hasseD i J E)^ℓ=_ at hid
 have hdeg_lhs:((hasseD i J E)^ℓ).natDegree=ℓ*(hasseD i J E).natDegree:=
  natDegree_pow _ _
 have hdeg1:(E^ℓ*hasseDeriv (i*ℓ) source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   (E^ℓ*hasseDeriv (i*ℓ) source).natDegree
    ≤ (E^ℓ).natDegree+(hasseDeriv (i*ℓ) source).natDegree:=natDegree_mul_le
   _≤ℓ*E.natDegree+source.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left (natDegree_hasseDeriv_le _ _) _
 have hdeg2:((hasseDeriv i E)^ℓ*source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   ((hasseDeriv i E)^ℓ*source).natDegree
    ≤ ((hasseDeriv i E)^ℓ).natDegree+source.natDegree:=natDegree_mul_le
   _=ℓ*(hasseDeriv i E).natDegree+source.natDegree:=by rw[natDegree_pow]
   _≤ℓ*E.natDegree+source.natDegree:=
     Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le i E)) _
 have hdeg_sum:
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree ≤
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk1:1≤k:=(Finset.mem_Icc.mp hk).1
  have hpos:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have hM0:=hasseDeriv_linearized_natDegree_le_zero M hlin (k*ℓ) hpos
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree
    ≤ (hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E)^ℓ).natDegree:=natDegree_mul_le
   _≤0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_right hM0 _
   _≤ℓ*E.natDegree:=by
     rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have hdeg3:
   (E^ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree ≤
    2*(ℓ*E.natDegree):=by
  calc
   _≤(E^ℓ).natDegree +
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree:=
     natDegree_mul_le
   _≤ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left hdeg_sum _
   _=2*(ℓ*E.natDegree):=by ring
 have htot:((hasseD i J E)^ℓ).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  rw[hid]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E^ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E)^ℓ*source)).trans (max_le hdeg1 hdeg2)
  have hden:ℓ*E.natDegree≤source.natDegree:=by rw[hℓ,mul_assoc];exact lower
  exact max_le ha (hdeg3.trans (by omega))
 rw[hdeg_lhs,hℓ] at htot
 have hl1:4*(2^j*(hasseD i J E).natDegree)=4*2^j*(hasseD i J E).natDegree:=by ring
 rw[←hl1,mul_assoc] at htot
 exact htot
end CharTwoHasse
section NativeSpecializations
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem second_ratio_hasseD_cap41 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (i:ℕ)
  (lower:4*B.den.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree):
  4*(2^j*(hasseD i J e).natDegree) ≤
   4*B.den.natDegree+(alphaY (C A.eta) B.num B.den).natDegree:=by
 let Y₁:=alphaY (C A.eta) B.num B.den
 let source:=(C A.gamma)^4*Y₁
 have Y_ne:Y₁≠0:=(alphaY_separable (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have hpowEq:(2:ℕ)^(j+2)=2^j*4:=by rw[pow_add];rfl
 have hloc:J^(2^(j+2))=Ndom*e^(2^(j+2))+source:=by
  have loc:Ndom*B.den^4=source+(A.secondG B)^4:=B.locator
  rw[gd,ed,← pow_mul,← pow_mul,← hpowEq] at loc
  linear_combination -loc-source*CharTwo.two_eq_zero (R:=K[X])
 have hlin: ∀ n:ℕ,Ndom.coeff n≠0 → ∃ r:ℕ,n=2^r:=by
  have ⟨h,_⟩:=subDomPoly_linearized_and_coeff1 21 le_rfl
  rw[subDomPoly_21] at h
  exact h
 have hcap:=hasseD_degree_cap41 Ndom J e source j i hlin hloc
 have hden:B.den.natDegree=2^j*e.natDegree:=by rw[ed,natDegree_pow]
 rw[hden,← sd]
 apply hcap
 rw[sd]
 rw[hden] at lower
 exact lower
end NativeSpecializations
end ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
end
end UnitGroupOfHasseCap41

section UnitGroupOfAlphaWallGlobal6435
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
private theorem cost_zero (H b L h z t:ℤ)
  (hH:16≤H) (hz:0≤z) (hd:H∣z) (hb:H*b=4*(z+t))
  (hL : -H≤L) (hL0:b%2=0 → 0≤L)
  (hh : -2≤h) (hh4:4∣b → 0≤h) (hp:b = -1 → -1≤h) :
  (0≤t ∧ -104*t≤6*L+10*(H*h)) ∨
   (4*t ≤ -H∧64*t≤6*L+10*(H*h)+10*z):=by
 obtain ⟨s,hs⟩:=hd
 let u:=b-4*s
 have htu:4*t=H*u:=by unfold u; linarith only[hs,hb]
 have hX : -2*H≤H*h:=by nlinarith only[hh,hH]
 rcases lt_trichotomy u 0 with hn|hn|hn
 ·have ht:4*t ≤ -H:=by nlinarith only[htu,hn,hH]
  refine Or.inr ⟨ht, ?_⟩
  by_cases h2:u ≤ -2
  ·have h2':4*t ≤ -2*H:=by nlinarith only[htu,h2,hH]
   omega
  have hu:u = -1:=by omega
  by_cases zz:z=0
  ·have sz:s=0:=by
    have hHs:H*s=0:=by omega
    exact (mul_eq_zero.mp hHs).resolve_left (by omega)
   have h1:=hp (by unfold u at hu; omega)
   have : -H≤H*h:=by nlinarith only[hH,h1]
   omega
  have:H≤z:=Int.le_of_dvd (by omega) ⟨s,hs⟩
  omega
 ·have ht:t=0:=by rw[hn,mul_zero] at htu; omega
  have hd:4∣b:=⟨s,by unfold u at hn; omega⟩
  have xl:0≤H*h:=mul_nonneg (by omega) (hh4 hd)
  have:=hL0 (by omega)
  left
  omega
 ·have:H≤4*t:=by nlinarith only[htu,hn,hH]
  left
  omega
private theorem cost_main (H b L h t:ℤ)
  (hH:16≤H) (hb:H*b=4*t)
  (hL0:b%2=0 → 0≤L) (hh4:4∣b → -1≤h)
  (hh1:0<b → b%4=1 → 0≤h) :
  4*t≤3*H∨(4*t=4*H∧0≤L ∧ -H≤H*h) ∨
   (4*t=5*H∧0≤H*h)∨(4*t=6*H∧0≤L)∨7*H≤4*t:=by
 have hs:b≤3∨b=4∨b=5∨b=6∨7≤b:=by omega
 rcases hs with hb'|rfl|rfl|rfl|hb'
 ·exact Or.inl (by nlinarith only[hH,hb,hb'])
 ·exact Or.inr (Or.inl ⟨by linarith only[hb],hL0 (by decide),
   by nlinarith only[hH,hh4 (by decide)]⟩)
 ·exact Or.inr (Or.inr (Or.inl ⟨by linarith only[hb],
   mul_nonneg (by omega) (hh1 (by decide) (by decide))⟩))
 ·exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only[hb],hL0 (by decide)⟩)))
 ·exact Or.inr (Or.inr (Or.inr (Or.inr (by nlinarith only[hH,hb,hb']))))
private theorem cost_charge (H G c:ℤ) (hh:16≤H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:G=H∨2*H≤G)
  (h2:2*H≤G → 2*G≤3*c) :
  G=H∨(G=2*H∧c=G)∨(3*H≤G∧2*G≤3*c):=by
 rcases hg with hh'|hh'
 ·left; exact hh'
 right
 obtain ⟨s,hs⟩:=hd
 have h2s:2 ≤ s:=by
  by_contra! hs'
  nlinarith only[hh,hs,hh',hs']
 rcases eq_or_lt_of_le h2s with h|h
 ·have hq:G/H=2:=by rw[hs,← h,Int.mul_ediv_cancel_left _ (by omega)]
  rw[hq] at hc
  norm_num at hc
  exact Or.inl ⟨by rw[hs,← h,mul_comm],hc⟩
 exact Or.inr ⟨by nlinarith only[hh,hs,h],h2 hh'⟩
theorem local_wall1_I_6435 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) :
  let H:ℤ:=((2 ^ j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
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
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp hnear
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 obtain ⟨hc0,hGcase,hG2⟩:=charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
 obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,_⟩:=wall1_basic pr
 have he:e=0∨e=1:=pr.second_source_simple
 have hi':0≤δ:=by omega
 have hz:0≤n.secondDenominator:=pr.second_denominator_nonneg
 have hX : -2*H≤H*h:=by nlinarith only[hH,hh]
 have hr0:0 ≤ r:=by
  by_cases h:n.secondNumerator=0
  ·exact (wall1_caseA_bounds pr h).2.1
  have hgp:0<n.secondNumerator:=by have:=pr.second_numerator_nonneg; omega
  by_cases hd:n.secondNumerator≤n.crossPolynomial
  ·have:=(wall1_caseB_ge pr hgp hd).2.1
   omega
  exact (wall1_caseB_lt pr hgp (by omega)).2.2.1
 have hv':v+δ≤1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1; omega
  omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h) :=
  ⟨hH,hc0,hL,hX,by omega,hi',by omega,hr0,pr.leading_nonneg,hK,hs,
   fun h => ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h => by
    rcases he with h'|h'
    ·omega
    rw[h']; exact he1 h h',
   by unfold r e; omega⟩
 rcases hGcase with h0|hg
 ·obtain ⟨_,_,_,hw,hn,hv3⟩:=wall1_caseA_bounds pr h0
  rw[h0] at q ⊢
  have h:=q.zero n.secondDenominator hz hw hn hv3
   (cost_zero H b Λ h _ _ hH hz hzdiv (by linarith only[hb]) hL hL0 hh (hh0 h0) (hp h0))
  unfold cost6435 at h
  linarith only[h]
 have gp:0<G:=by omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>omega
 have hgh:H≤G:=by omega
 have hm:=cost_charge H G c hH hGdiv hc hg (fun h => (hG2 h).1)
 have hcost:0 ≤ cost6435 K r w e v δ G c Λ (H*h):=by
  by_cases hcG:n.secondNumerator≤n.crossPolynomial
  ·obtain ⟨_,h2g,hw⟩:=wall1_caseB_ge pr gp hcG
   exact q.far hgh hw (Or.inl h2g)
  obtain ⟨_,hθ,_,hLs,hv3⟩:=wall1_caseB_lt pr gp (by omega)
  by_cases hLf:0<n.leading+2*G-w-r
  ·obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4⟩:=hnear gp hLf hLs
   have hkw:K=r-w:=by rw[hb0,zz] at hb; linarith only[hb]
   have h3w:3*w≤2*r+3*δ-4*v:=by
    rcases hv with h|h
    ·by_cases hgt:2*w>r+2*δ
     ·linarith only[hshift hgt,hθ,hkw,h]
     linarith only[hgt,hkw,hK,hi',h]
    have:=(hv1 h).2.2.1
    linarith only[this,h,hkw,hi']
   refine q.near (by omega) (hg.imp_right (fun h => ⟨h,(hG2 h).1⟩)) hkw h3w hv3
    (hL0 (by rw[hb0]; decide)) (by nlinarith only[hH,hh4 (by rw[hb0]; exact dvd_zero 4)]) ?_
   refine ⟨H*ν,?_,?_,?_,?_,?_⟩
   ·have:=pr.first_denominator_nonneg
    have:=pr.source_lower
    rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
    ·rw[h.1] at hMin
     exact Or.inl hMin
    rw[h.1] at hMin
    right
    linarith only[pr.source_lower,pr.first_denominator_nonneg,hr,hMin]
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
  by_cases hw:w ≤ r
  ·refine q.far hgh hw (Or.inr ⟨by omega,?_⟩)
   by_cases gt:2*w>r+2*δ
   ·exact Or.inl (by linarith only[hshift gt,hθ])
   exact Or.inr (by omega)
  obtain ⟨_,_,_,_,hcase⟩:=wall1_caseC_dichotomy pr (by omega) (by omega)
  rcases hcase with ⟨hwr,_,h2r,h2K,h5,hodd⟩|bad
  ·exact q.main hm (by omega) hwr h2r h2K h5 hodd (fun eq =>
    cost_main H b Λ h (K-r+w) hH (by linarith only[zz,hb]) hL0 hh4 (hh1 eq))
  have:=bad.2.2.2.2.2.1
  omega
 unfold cost6435 at hcost
 linarith only[hcost,hz]
end
section
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
def Wall1PoleRow6435 (degR zDen degK degU degY nLow nThree:ℚ):Prop :=
 4*(111*524288-57*degR+66*zDen-52*degK-95*degU-260*nLow+260*nThree)+127*degY≤0
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem native_terminal_wall1_pole_global_6435
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<512401)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root ^ (2 ^ (j-4)))
  (hdr:rationalDerivative root≠0)
  (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0) :
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  Wall1PoleRow6435 degR zDen degK degU degY nLow nThree:=by
 let H:ℤ:=((2 ^ j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let Rexpr:=hasseR JL eL P Q
 let log:=rationalDerivative root/root
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have hJnL:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz => hdr (by
  rw[hz,← map_zero (algebraMap L[X] EL),rationalDerivative_algebraMap,derivative_zero,map_zero])
 have hr1:root+1≠0:=fun hz => hdr (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,← map_one (algebraMap L[X] EL),rationalDerivative_algebraMap,derivative_one,map_zero])
 obtain ⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,_⟩:=ratModel_root_relations root rn
 obtain ⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let zV:=ext (planeMap B.den)
 let sites:Finset L :=
  terminalSupport zV ∪
  ((terminalSupport gV ∪ terminalSupport rV) ∪ (terminalSupport kV ∪ terminalSupport dV)) ∪
  ((terminalSupport yV ∪ terminalSupport log) ∪ ((terminalSupport Rexpr ∪ terminalSupport root) ∪ alphaThreeSites D))
 have hsub_z:terminalSupport zV ⊆ sites:=by intro x hx; simp[sites,hx]
 have hsub_g:terminalSupport gV ⊆ sites:=by intro x hx; simp[sites,hx]
 have hsub_r:terminalSupport rV ⊆ sites:=by intro x hx; simp[sites,hx]
 have hsub_k:terminalSupport kV ⊆ sites:=by intro x hx; simp[sites,hx]
 have hsub_d:terminalSupport dV ⊆ sites:=by intro x hx; simp[sites,hx]
 have hsub_y:terminalSupport yV ⊆ sites:=by intro x hx; simp[sites,hx]
 have hsub_log:terminalSupport log ⊆ sites:=by intro x hx; simp[sites,hx]
 have hsub_R:terminalSupport Rexpr ⊆ sites:=by intro x hx; simp[sites,hx]
 have hsub_root:terminalSupport root ⊆ sites:=by intro x hx; simp[sites,hx]
 have hsub_th:alphaThreeSites D ⊆ sites:=by intro x hx; simp[sites,hx]
 have hHpos:(0:ℤ)<H:=by dsimp only[H]; positivity
 have hpoint:∀ x∈sites,
   260*alphaThreeCredit D x-260*squarePolarAllowance D x ≤
    104*ord x kV+95*(2*ord x dV+ord x yV) -
    57*(ord x gV-ord x rV)-54*ord x gV-38*ord x yV +
    15*terminalDerivativeCharge j J x+6*(H*ord x log) +
    10*(H*(ord x Rexpr - |ord x root|))+10*ord x zV:=by
  intro x _
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain ⟨_,hδ_eq,hv_eq⟩:=atSite.site_values
  rw[hδ_eq,hv_eq]
  have hpowG:=terminal_power_order j J Jn x
  have hpowE:=terminal_power_order j e en x
  dsimp only at hpowG hpowE
  rw[← gPow] at hpowG
  rw[← dPow] at hpowE
  have hGdiv:H∣(data.pointNumbers x m).secondNumerator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
  have hzdiv:H∣(data.pointNumbers x m).secondDenominator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
  have hc_eq:terminalDerivativeCharge j J x =
    (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change terminalDerivativeCharge j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hGdiv':((2 ^ j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hpowG.2.2.1,mul_sub,Int.mul_ediv_cancel' hGdiv']
  have hb_eq:=wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have hlog_bounds:=hasse_log_local_bounds x hPn hQn hcopPQ hWn
  have hΛ_lo : -H≤H*ord x log:=by
   rw[hord_log x,hord_root x]
   have h1:=hlog_bounds.1; nlinarith only[h1,hHpos]
  have hΛ_ev:ord x root % 2=0 → 0≤H*ord x log:=by
   intro hev
   rw[hord_log x,hord_root x]
   have h2:=hlog_bounds.2 (by rwa [← hord_root x]); nlinarith only[h2,hHpos]
  have hh_lo : -2≤ord x Rexpr - |ord x root|:=by
   rw[hord_root x]; exact hasse_h_always x hJnL hPn hQn hcopPQ hRn
  have hJmult:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),extended_polynomial_order]
  have hh_unit:(data.pointNumbers x m).secondNumerator=0 → 4∣ord x root →
    0≤ord x Rexpr - |ord x root|:=by
   intro hG0 h4b
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    omega
   rw[hord_root x] at h4b ⊢
   exact (hasse_h_four_dvd x hJnL hPn hQn hcopPQ hRn h4b).2 hJ0
  have hh_pole:(data.pointNumbers x m).secondNumerator=0 → ord x root = -1 →
    -1≤ord x Rexpr - |ord x root|:=by
   intro hG0 hb
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    omega
   rw[hord_root x] at hb ⊢
   exact hasse_h_simple_pole x hJnL hPn hQn hcopPQ hRn hJ0 hb
  have hh_4:4∣ord x root → -1≤ord x Rexpr - |ord x root|:=by
   intro h4b
   rw[hord_root x] at h4b ⊢
   exact (hasse_h_four_dvd x hJnL hPn hQn hcopPQ hRn h4b).1
  have hh_mod1:(data.pointNumbers x m).secondNumerator=H → 0<ord x root →
    ord x root % 4=1 → 0≤ord x Rexpr - |ord x root|:=by
   intro hGH hbpos hbmod1
   have hJ1:JL.rootMultiplicity x=1:=by
    rw[hGH] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[hJmult,hHpos]
    omega
   rw[hord_root x] at hbpos hbmod1 ⊢
   exact hasse_h_simple_J_mod1 x hJnL hPn hQn hcopPQ hRn hJ1 hbpos hbmod1
  have hnear:0<(data.pointNumbers x m).secondNumerator →
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) →
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial →
    ord x root=0∧∃ ν:ℤ,0<ν ∧
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)≤H*ν ∧
     H*(ν-ν % 2)≤H*ord x log∧ν-2≤ord x Rexpr - |ord x root| ∧
     (4≤ν → 3≤ord x Rexpr - |ord x root|):=by
   intro hGpos hLF hLS
   have hz0:(data.pointNumbers x m).secondDenominator=0:=by
    rcases pr.coprime_second with h' | h'<;>omega
   obtain ⟨hb0,hνpos,hHν⟩ :=
    wall1_fourth_error_near data j level e en dPow C₄ root cPow ratioPow rn hr1 x m hz0 hLF hLS
   have hνpos':0<(P+Q).rootMultiplicity x:=hνpos
   refine ⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast hνpos',hHν, ?_, ?_, ?_⟩
   ·rw[hord_log x,hb0,abs_zero,sub_zero]
    have hne:=hasse_log_near_even x hWn
    nlinarith only[hne,hHpos]
   ·rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← hord_root x]; exact hb0
    exact (hasse_h_near_nu x hJnL hPn hQn hcopPQ hRn hb0').1 (Nat.succ_le_of_lt hνpos')
   ·intro hν4
    rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← hord_root x]; exact hb0
    exact (hasse_h_near_nu x hJnL hPn hQn hcopPQ hRn hb0').2 (by exact_mod_cast hν4)
  exact local_wall1_I_6435 pr j level (ord x root) (H*ord x log)
   (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x)
   hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1 hh_pole hnear
 have hsum:=Finset.sum_le_sum hpoint
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
  terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
  terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,
  terminal_sum_degree yV sites hsub_y,terminal_sum_degree log sites hsub_log] at hsum
 have hth_sum:=sum_three_credit D cap sites hsub_th
 have hlow_sum:=sum_allowance_le D sites
 have hc_cap:=second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
 have hR_cap:=native_hasseR_global_divisor_cap A B j J e Jn gPow dPow root rn hRn sites hsub_R hsub_root
 have hlog_deg:spatialDegree log ≤ -1:=terminal_log_degree rn hdr
 have hlog_le0:H*spatialDegree log≤0:=by nlinarith only[hlog_deg,hHpos]
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=wall1_global_degrees data bn qn q2 width
 have hsum_R_mul :
   4*(H*(∑ x∈sites,ord x Rexpr - ∑ x∈sites, |ord x root|)) ≤
    8*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[← Finset.sum_sub_distrib]
  simpa only [mul_assoc] using hR_cap
 have hdZ:spatialDegree zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[spatialDegree_extend _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
 have hInt :
   444*524288-228*spatialDegree R+264*(B.den.natDegree:ℤ) ≤
    208*spatialDegree (nativeDeterminantValue p q r) +
    380*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) -
    127*((alphaY (C A.eta) B.num B.den).natDegree:ℤ) +
    1040*((D.n0+D.n1:ℕ):ℤ)-1040*(D.n3:ℤ):=by
  rw[hth_sum,hdG,hdY,hdR,hdZ] at hsum
  linarith only[hsum,hlow_sum,hc_cap,hsum_R_mul,hlog_le0,hdK,hdD]
 have hQ:=Int.cast_le (R:=ℚ).mpr hInt
 push_cast at hQ
 unfold Wall1PoleRow6435
 push_cast
 linarith only[hQ]
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
end UnitGroupOfAlphaWallGlobal6435

section UnitWallLaw67
section EarlierProof
section
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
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
variable {K r w e v i a H G L c:ℤ}

def wallFee63 (H G e:ℤ):ℤ:=if H=64 then (if 0<G then e else 0) else 0
def wallPrice63 (H K r _w G e c L i v:ℤ):Prop :=
 79*v-51*i≤8*K+53*r-36*G-42*e+22*c+6*L+9*wallFee63 H G e
private lemma fee63nonneg (H G e:ℤ) (n:0≤e) : 0≤wallFee63 H G e:=by
 unfold wallFee63
 split_ifs <;> omega
theorem WallPoint6434.zero63 (q:WallPoint6434 K r w e v i a H 0)
  (wi:w ≤ r+i) (ei:i=1 → e=0)
  (neg:w<0 → -w≤K)
  (vh:v=1 → 2 ≤ r∧w≤0∧(w<0 → 1-w≤K))
  (cost : -4*(K-r+w)≤3*L∨4*(K-r+w)≤L ∨ -c≤L) :
  0 ≤ c → wallPrice63 H K r w 0 e c L i v:=by
 intro hc
 have nf:=fee63nonneg H 0 e q.he.1
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 unfold wallPrice63
 have re:e≤r:=by omega
 by_cases vv:v=1
 ·obtain ⟨r2,wn,wk⟩:=vh vv
  have st:=(hv1 vv).1
  rcases cost with h|h|h <;> by_cases hw:w<0 <;> omega
 have vz:v=0:=by omega
 by_cases hw:w<0 <;> rcases cost with h|h|h <;>
  first | omega | by_cases ix:i=1<;>by_cases ex:e=1<;>by_cases rr:r=1<;>omega
theorem WallPoint6434.far63 (q:WallPoint6434 K r w e v i a H G)
  (so:4*v-3*i≤2*K-w) (hg:H≤G) (hr:G ≤ r) (hc:0≤c)
  (hl : -H≤L) (hh:2*G≤w+r∨2*G-i≤r) :
  wallPrice63 H K r w G e c L i v:=by
 have nf:=fee63nonneg H G e q.he.1
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 unfold wallPrice63
 linarith only[hr,hg,hH,hK,he.2,hi.1,hv.2,hl,hc,nf]
theorem WallPoint6434.near63 (q:WallPoint6434 K r w e v i a H G)
  (hd:16∣H) (so:4*v-3*i≤2*K-w) (sv:v=1 → e=1)
  (pos:H≤G)
  (hc:0 ≤ c) (hc2:2*H≤G → 2*G≤3*c∧15*G+12*H≤30*c)
  (casesG:G=H∨2*H≤G)
  (kr:K=r-w) (hvr:v=1 → 2 ≤ r)
  (l0:0≤L) (l1:G=H → 2*H≤L)
  (l2:4*(2*G-w-r)≤L+H∨4*G-2*(r+i)≤L+H)
  (l3:G=H → 4*(2*G-w-r)≤3*H∨4*G-2*(r+i)≤3*H∨6*H≤L)
  (hb:32<H → 64∣H) (ei:i=1→e=1) :
  wallPrice63 H K r w G e c L i v:=by
 have nf:=fee63nonneg H G e q.he.1
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 unfold wallPrice63
 have re:e≤r:=by omega
 have link:4*v≤2*r:=by by_cases vv:v=1<;>omega
 rcases casesG with h|h
 ·have u:=l1 h
  rcases l3 h with a1|a1|a1 <;>
   first | linarith only[kr,h,a1,hH,re,hi.1,hi.2,hv.1,hv.2,he.1,he.2,hc,u,link,so,nf] |
     by_cases vv:v=1<;> by_cases ee:e=1<;> by_cases rr:r=1<;> omega
 obtain ⟨cc,cc'⟩:=hc2 h
 rcases l2 with a1|a1 <;>
  first | linarith only[kr,h,a1,hH,re,hi.1,hi.2,hv.1,hv.2,he.1,he.2,hc,l0,cc,cc',link,so,nf] |
    by_cases vv:v=1<;>by_cases ee:e=1<;>by_cases rr:r=1<;>omega
theorem WallPoint6434.main63 (q:WallPoint6434 K r w e v i a H G)
  (so:4*v-3*i≤2*K-w)
  (size:H=16∨H=32∨H=64∨128≤H) (hd:16∣H)
  (hc:0 ≤ c) (hc2:2*H≤G → 2*G≤3*c∧15*G+12*H≤30*c)
  (casesG:G=H∨2*H≤G)
  (hwr:r<w) (we:w=2*G+a-r)
  (w1:w≤2*r+i-4*v) (w2:w-3*i≤2*K)
  (w5:5*w≤4*G+4*r-2*e+5*i+2) (ei:i=1 → e=1)
  (l0 : -H≤L)
  (g1:G=H → 4*(K-r+w)≤G∨(K-r+w=G∧0≤L) ∨
   4*(K-r+w)=5*G∨2*G≤K-r+w) :
  wallPrice63 H K r w G e c L i v:=by
 have nf:=fee63nonneg H G e q.he.1
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 unfold wallPrice63
 have va:v≤a:=by by_cases vv:v=1<;>omega
 have hu:v≤1:=by omega
 rcases casesG with h|h
 ·rcases g1 h with a1|a1|a1|a1
  ·linarith only[h,a1,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,va,hu,nf]
  ·linarith only[h,a1.1,a1.2,so,hc,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu,nf]
  ·have pos:0<G:=by omega
   unfold wallFee63
   rw[if_pos pos]
   rcases size with h16|h32|h64|hbig <;>
    split <;> first | omega | by_cases vv:v=1<;>by_cases ee:e=1<;>by_cases ii:i=1<;> first | omega | by_cases f:r≤11<;>by_cases g:r≤23<;>by_cases k:(r-e)/2≤4<;>omega
  ·linarith only[h,a1,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu,nf]
 obtain ⟨h2,h4⟩:=hc2 h
 linarith only[h2,h4,h,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu,nf]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
end EarlierProof
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
variable {K r w e v i a H G L c:ℤ}
def fee65 (G e:ℤ):ℤ:=if 0<G then e else 0
def sizes65 (H:ℤ):Prop:=H=16∨H=32∨H=64∨H=128∨H=256∨512≤H
/-- Keep the degree of the source and the common zeros with the
second numerator until the height of the power has been fixed. -/
def wallPrice65 (H K r _w G e c L i v:ℤ):Prop :=
 (H=16 → 12*v-12*i≤2*K+8*r-6*G-6*e+4*c+1*L) ∧
 (H=32 → 93*v-11*i≤11*K+68*r-48*G-63*e+32*c+8*L+60*fee65 G e) ∧
 (H=32 → 62*v-5*i≤5*K+26*r-18*G-31*e+13*c+3*L) ∧
 (H=64 → 80*v-7*i≤7*K+41*r-29*G+37*e+17*c+5*L) ∧
 (H=64 → 96*v-11*i≤11*K+68*r-48*G-76*e+36*c+8*L+146*fee65 G e) ∧
 (H=64 → 96*v-11*i≤11*K+68*r-48*G-76*e+29*c+8*L+138*fee65 G e) ∧
 (H=64 → 219*v-24*i≤24*K+157*r-108*G-181*e+54*c+18*L+172*fee65 G e) ∧
 (H=64 → 188*v-20*i≤20*K+134*r-90*G-150*e+45*c+15*L) ∧
 (H=128 → 232*v-174*i≤26*K+165*r-114*G-191*e+69*c+19*L+224*fee65 G e) ∧
 (H=128 → 468*v-356*i≤52*K+335*r-228*G-387*e+139*c+38*L) ∧
 (H=256 → 207*v-138*i≤23*K+148*r-102*G-171*e+62*c+17*L+187*fee65 G e) ∧
 (H=256 → 209*v-146*i≤23*K+149*r-102*G-171*e+62*c+17*L) ∧
 (H=512 → 300*v-22*i≤22*K+139*r-96*G-157*e+58*c+16*L+274*fee65 G e) ∧
 (H=512 → 224*v-25*i≤25*K+157*r-108*G-176*e+66*c+18*L) ∧
 (H=1024 → 135*v-15*i≤15*K+96*r-66*G-111*e+33*c+11*L+184*fee65 G e) ∧
 (1024≤H → 113*v-12*i≤12*K+79*r-54*G-86*e+32*c+9*L)
theorem wallPrice65.increase {u:ℤ} (q:wallPrice65 H K r w G e c L i v) (hu:0≤u) :
  wallPrice65 H K r w G e c (L+u) i v:=by
 refine ⟨fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_⟩
 ·linarith only[q.1 h,hu]
 ·linarith only[q.2.1 h,hu]
 ·linarith only[q.2.2.1 h,hu]
 ·linarith only[q.2.2.2.1 h,hu]
 ·linarith only[q.2.2.2.2.1 h,hu]
 ·linarith only[q.2.2.2.2.2.1 h,hu]
 ·linarith only[q.2.2.2.2.2.2.1 h,hu]
 ·linarith only[q.2.2.2.2.2.2.2.1 h,hu]
 ·linarith only[q.2.2.2.2.2.2.2.2.1 h,hu]
 ·linarith only[q.2.2.2.2.2.2.2.2.2.1 h,hu]
 ·linarith only[q.2.2.2.2.2.2.2.2.2.2.1 h,hu]
 ·linarith only[q.2.2.2.2.2.2.2.2.2.2.2.1 h,hu]
 ·linarith only[q.2.2.2.2.2.2.2.2.2.2.2.2.1 h,hu]
 ·linarith only[q.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h,hu]
 ·linarith only[q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h,hu]
 ·linarith only[q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h,hu]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
end UnitWallLaw67
