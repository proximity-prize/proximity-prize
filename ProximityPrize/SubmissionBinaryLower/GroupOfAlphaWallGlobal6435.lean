import ProximityPrize.SubmissionBinaryLower.GroupOfHasseCap41
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.mul 4 (.v 1)) (.mul 4 (.v 0))
private noncomputable def fr1:FQ.R:=.eq (.mulr (.v 1) 4) (.mul 4 (.v 0))
private noncomputable def fr2:FQ.R:=.lt (.mul 4 (.v 0)) (.mul 4 (.v 1))
private noncomputable def fr3:FQ.R:=.lt (.mul 5 (.v 1)) (.mul 4 (.v 0))
private noncomputable def fr4:FQ.R:=.eq (.mulr (.v 1) 5) (.mul 4 (.v 0))
private noncomputable def fr5:FQ.R:=.lt (.mul 4 (.v 0)) (.mul 5 (.v 1))
private noncomputable def fr6:FQ.R:=.lt (.mul 6 (.v 1)) (.mul 4 (.v 0))
private noncomputable def fr7:FQ.R:=.eq (.mulr (.v 1) 6) (.mul 4 (.v 0))
private noncomputable def fr8:FQ.R:=.lt (.mul 4 (.v 0)) (.mul 6 (.v 1))
private noncomputable def fr9:FQ.R:=.lt (.mul 4 (.add (.v 1) (.add (.sub (.v 2) (.v 3)) (.v 4)))) (.v 0)
private noncomputable def fr10:FQ.R:=.eq (.v 0) (.mul 4 (.add (.sub (.add (.v 1) (.v 2)) (.v 3)) (.v 4)))
private noncomputable def fr11:FQ.R:=.lt (.v 0) (.mul 4 (.add (.v 1) (.add (.sub (.v 2) (.v 3)) (.v 4))))
private noncomputable def fr12:FQ.R:=.lt (.add (.add (.add (.add (.sub (.sub (.sub (.add (.mul 104 (.v 1)) (.mul 95 (.v 2))) (.mul 57 (.v 3))) (.mul 54 (.k 0))) (.mul 38 (.v 6))) (.mul 15 (.v 7))) (.mul 6 (.v 8))) (.mul 10 (.v 9))) (.mul 10 (.v 0))) (.sub (.mul 260 (.v 4)) (.mul 260 (.v 5)))
private noncomputable def fr13:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.add (.add (.sub (.sub (.sub (.add (.mul 104 (.v 1)) (.mul 95 (.v 2))) (.mul 57 (.v 3))) (.mul 54 (.k 0))) (.mul 38 (.v 6))) (.mul 15 (.v 7))) (.mul 6 (.v 8))) (.mul 10 (.v 9))) (.mul 260 (.v 5))) (.mul 260 (.v 4))) (.mul 10 (.v 0)))
private noncomputable def fr14:FQ.R:=.lt (.sub (.v 2) (.v 3)) (.v 1)
private noncomputable def fr15:FQ.R:=.eq (.mulr (.v 0) 0) (.mul 4 (.add (.sub (.add (.k 0) (.v 1)) (.v 2)) (.v 3)))
private noncomputable def fr16:FQ.R:=.lt (.v 1) (.sub (.v 2) (.v 3))
private noncomputable def fr17:FQ.R:=.lt (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 4))) (.v 0)
private noncomputable def fr18:FQ.R:=.eq (.v 1) (.k 0)
private noncomputable def fr19:FQ.R:=.lt (.v 0) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def fr20:FQ.R:=.lt (.add (.add (.add (.add (.sub (.sub (.sub (.add (.mul 104 (.v 1)) (.mul 95 (.v 2))) (.mul 57 (.v 3))) (.mul 54 (.v 9))) (.mul 38 (.v 6))) (.mul 15 (.v 7))) (.mul 6 (.v 8))) (.mul 10 (.v 10))) (.mul 10 (.v 0))) (.sub (.mul 260 (.v 4)) (.mul 260 (.v 5)))
private noncomputable def fr21:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.add (.sub (.sub (.sub (.add (.mul 104 (.v 1)) (.mul 95 (.v 2))) (.mul 57 (.v 3))) (.mul 54 (.v 9))) (.mul 38 (.v 6))) (.mul 15 (.v 7))) (.mul 6 (.v 8))) (.mul 10 (.v 10))) (.mul 260 (.v 5))) (.mul 260 (.v 4)))
private noncomputable def fr22:FQ.R:=.le (.k 0) (.v 0)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1],[1,(-1)]⟩,⟨[fr2,fr1],[1,1]⟩,⟨[fr3,fr4],[1,(-1)]⟩,⟨[fr5,fr4],[1,1]⟩,⟨[fr6,fr7],[1,(-1)]⟩,⟨[fr8,fr7],[1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr9,fr10],[1,1]⟩,⟨[fr11,fr10],[1,(-1)]⟩,⟨[fr17,fr18,fr10],[1,4,1]⟩,⟨[fr19,fr18,fr10],[1,(-4),(-1)]⟩]
private theorem frk1:FQ.allOk 5 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr12,fr13],[1,1]⟩]
private theorem frk2:FQ.allOk 10 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr14,fr15],[4,(-1)]⟩,⟨[fr16,fr15],[4,1]⟩]
private theorem frk3:FQ.allOk 4 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr20,fr21,fr22],[1,1,10]⟩]
private theorem frk4:FQ.allOk 11 frc4=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false
set_option Elab.async false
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
 ·exact Or.inr (Or.inl ⟨by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 ⟨ζ,hb,trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 ⟨ζ,hb,trivial⟩),hL0 (by decide),
   by nlinarith only[hH,hh4 (by decide)]⟩)
 ·exact Or.inr (Or.inr (Or.inl ⟨by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f2 frk0 2 ⟨ζ,hb,trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f2 frk0 3 ⟨ζ,hb,trivial⟩),
   mul_nonneg (by omega) (hh1 (by decide) (by decide))⟩))
 ·exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f2 frk0 4 ⟨ζ,hb,trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f2 frk0 5 ⟨ζ,hb,trivial⟩),hL0 (by decide)⟩)))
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
   (cost_zero H b Λ h _ _ hH hz hzdiv (by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 ⟨ζ,hb,trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f5 frk1 1 ⟨ζ,hb,trivial⟩)) hL hL0 hh (hh0 h0) (hp h0))
  unfold cost6435 at h
  exact Int.not_lt.mp fun ζ=>FQ.f10 frk2 0 ⟨ζ,h,trivial⟩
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
   have hkw:K=r-w:=by rw[hb0,zz] at hb; exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 ⟨ζ,hb,trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f4 frk3 1 ⟨ζ,hb,trivial⟩)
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
    cost_main H b Λ h (K-r+w) hH (by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f5 frk1 2 ⟨ζ,zz,hb,trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f5 frk1 3 ⟨ζ,zz,hb,trivial⟩)) hL0 hh4 (hh1 eq))
  have:=bad.2.2.2.2.2.1
  omega
 unfold cost6435 at hcost
 exact Int.not_lt.mp fun ζ=>FQ.f11 frk4 0 ⟨ζ,hcost,hz,trivial⟩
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
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<508141)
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
