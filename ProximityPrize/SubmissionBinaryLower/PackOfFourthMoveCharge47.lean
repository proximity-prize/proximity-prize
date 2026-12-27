import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.TDich60
set_option Elab.async false

set_option linter.all false

section UnitAlphaApply43
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace Point39
def Range43 (t H:ℤ):Prop :=
 if t=0 then H=512∨1024≤ H else if t= -512 then H=512 else if t= -1 then 32≤ H else H=t
structure Valid43 (t:ℤ) (d:Spec) (P:Weight):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤ z → (t= -512 → z=0) →
  H%16=0 → w≤ r+i → (e=1 → w< r) → (w<0 → -w≤ K) → (v=1 → e=0∧2≤ r∧w≤0∧(w<0 → 1-w≤ K)) →
  Zero d H (K-r+w) z L xT yT → 0≤ P.localPrice K r w 0 e c L xT yT z v i b 0
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z → 16∣H → H≤ G → w≤ r →
  (2*G-i≤ r∨2*G+a≤ w+r) →
  (4*(K-r+w)≤ H∨(4*(K-r+w)=2*H∧0≤ L)∨3*H≤4*(K-r+w)) →
  d.low*H+d.penalty*min 0 (4*(K-r+w))≤ yT →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c)) →
  K=r-w → 3*w≤2*r+3*i-4*v → (16∣H∧(v=1 → 2≤ r∧e=1)) → 0≤ L → -H≤ xT →
  Near d G H a r w i L xT yT → 0≤ P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c)) →
  r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
  (2*H≤ G → d.rest*H≤ yT) →
  (G=2*H → 4*(K-r+w)≤9*H∨(4*(K-r+w)=10*H∧0≤ L)∨11*H≤4*(K-r+w)) →
  (G=3*H → (4*(K-r+w)≤15*H∧(4*(K-r+w)≤14*H∨4*(K-r+w)=15*H))∨(4*(K-r+w)=16*H∧0≤ L ∧ -H≤ xT)∨17*H≤4*(K-r+w)) →
  (G=H → Main d H (K-r+w) L xT yT) →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
end Point39
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitAlphaApply43

section UnitGroupOfG45512Two
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
open FifthJet.Trial
def gSpec45:Spec:=⟨-12,0,0,-3,-4,-5,2,9,-12,-12,-9,-6,-3,0,-4,-12,-3,false,9,3⟩
variable {m b ν y z H G L h K r w a i:ℤ}
theorem condense45 (tab:Table45 m z b ν y) (lo:min 0 b≤ν) :
  Table45 m z b (min 0 b) y:=by
 obtain ⟨a,b0,c,d⟩:=tab
 refine ⟨a,b0,fun h => ?_,fun h => by have:=d h; omega⟩
 obtain ⟨l,r,s,t,u,v,w,_⟩:=c h
 exact ⟨l,r,s,t,u,v,w,by omega⟩
theorem gInfo45 (hm:1≤ m) (hb:0≤ b) (hn:0≤ν)
  (p:Table45 m z b ν y):Info gSpec45 m b ν y z:=by
 obtain ⟨_,_,simple,multi⟩:=p
 have rest:2≤ m → -3+3*ν≤ y:=by intro h; have:=multi h; omega
 have floor : -12≤y:=by
  rcases eq_or_lt_of_le hm with h|h
  ·have:=(simple h.symm).1; omega
  ·have:=rest (by omega); omega
 constructor<;>(try simp only[gSpec45])<;>try omega
 all_goals try exact Or.inl trivial
 all_goals
  intro h
  obtain ⟨h0,h2,h3,h4,h5,h6,h7,hZ⟩:=simple h
  first | omega | (intro hh; exact ⟨h6 hh,trivial⟩)
def Zero45 (H t L xT yT:ℤ):Prop :=
 (t=0∧0≤ L∧0≤ xT∧0≤ yT)∨(4*t=H ∧ -4*H≤ yT) ∨
 (4*t=2*H ∧ -8*H≤ yT)∨(3*H≤4*t ∧ -12*H≤ yT) ∨
 (4*t≤ -H∧3*(4*t)≤ yT)
theorem zero45 (t:ℤ) (hH:16≤ H) (hz:0≤ z) (hd:H∣z) (hb:H*b=4*(z+t))
  (hL0:b%2=0 → 0≤L) (hh4:4∣b → 0≤ h)
  (p:Table45 (0/H) (z/H) b (min 0 b) y):Zero45 H t L (H*h) (H*y):=by
 obtain ⟨s,rfl⟩:=hd
 have hn:0≤ s:=by by_contra! h; nlinarith
 rw[Int.zero_ediv,Int.mul_ediv_cancel_left s (by omega:H≠0)] at p
 let v:=b-4*s
 have hv:H*v=4*t:=by unfold v; linarith
 have big:(if v≤0 then 3*v else max (-4*v) (-12))≤y:=by
  by_cases h:s=0
  ·subst s; simpa [v] using (p.1 rfl rfl)
  have h1:=p.2.1 rfl (by omega)
  unfold v
  split<;>omega
 rcases (show v=0∨v=1∨v=2∨3≤ v∨v≤ -1 by omega) with x|x|x|x|x
 ·have hb4:4∣b:=⟨s,by unfold v at x; omega⟩
  have hl:=hL0 (by unfold v at x; omega)
  have hx:=hh4 hb4
  have hy:0≤ y:=by rw[x] at big; norm_num at big; omega
  rw[x,mul_zero] at hv
  exact .inl ⟨by omega,hl,mul_nonneg (by omega) hx,mul_nonneg (by omega) hy⟩
 ·have hy : -4≤ y:=by rw[x] at big; norm_num at big; omega
  exact .inr (.inl ⟨by rw[x,mul_one] at hv; omega,by nlinarith only[hH,hy]⟩)
 ·have hy : -8≤ y:=by rw[x] at big; norm_num at big; omega
  exact .inr (.inr (.inl ⟨by rw[x] at hv; omega,by nlinarith only[hH,hy]⟩))
 ·have hy : -12≤ y:=by split at big<;>omega
  exact .inr (.inr (.inr (.inl ⟨by nlinarith only[hH,hv,x],by nlinarith only[hH,hy]⟩)))
 have hy:3*v≤ y:=by split at big<;>omega
 exact .inr (.inr (.inr (.inr ⟨by nlinarith only[hH,hv,x],by nlinarith only[hH,hy,hv]⟩)))
def Far45 (H t yT:ℤ):Prop :=
 (4*t≤0 ∧ -12*H+3*(4*t)≤ yT)∨(4*t=H ∧ -12*H≤ yT) ∨
 (2*H≤4*t∧4*t≤4*H∧3*(4*t)-15*H≤ yT) ∨
 (5*H≤4*t∧4*t≤6*H ∧ -4*H≤ yT)∨(7*H≤4*t ∧ -12*H≤ yT)
theorem far45 {t:ℤ} (hH:16≤ H) (hb:H*b=4*t)
  (hm:1≤ m) (p:Table45 m z b (min 0 b) y):Far45 H t (H*y):=by
 have h : -12+3*min 0 b≤ y∧(2≤ b → b≤4 → 3*b-15≤ y)∧(5≤ b → b≤6 → -4≤ y):=by
  rcases eq_or_lt_of_le hm with h|h
  ·obtain ⟨h0,h2,h3,h4,h5,h6,_,_⟩:=p.2.2.1 h.symm; omega
  have:=p.2.2.2 (by omega); omega
 rcases (show b≤0∨b=1∨(2≤ b∧b≤4)∨(5≤ b∧b≤6)∨7≤ b by omega) with x|x|x|x|x
 ·have hy : -12+3*b≤ y:=by omega
  exact .inl ⟨by nlinarith only[hb,hH,x],by nlinarith only[hH,hy,hb]⟩
 ·have hy : -12≤ y:=by omega
  exact .inr (.inl ⟨by rw[x,mul_one] at hb; omega,by nlinarith only[hH,hy]⟩)
 ·have hy:=h.2.1 x.1 x.2
  exact .inr (.inr (.inl ⟨by nlinarith only[hH,hb,x.1],by nlinarith only[hH,hb,x.2],
   by nlinarith only[hH,hy,hb]⟩))
 ·have hy:=h.2.2 x.1 x.2
  exact .inr (.inr (.inr (.inl ⟨by nlinarith only[hH,hb,x.1],by nlinarith only[hH,hb,x.2],
   by nlinarith only[hH,hy]⟩)))
 have hy : -12≤ y:=by omega
 exact .inr (.inr (.inr (.inr ⟨by nlinarith only[hH,hb,x],by nlinarith only[hH,hy]⟩)))
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem threeSource {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hx:kind.threeCredit=1) :
  n.finalSource=(if 0< n.secondNumerator then 1 else 0):=by
 apply pr.originY1
 cases kind<;>simp[TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hx ⊢
private theorem charge4 {H G c:ℤ} (hH:16≤H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:4*H≤G):4*H ≤ c:=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4 ≤ m:=by by_contra! h; nlinarith only[h,hg,hH]
 have mm:4 ≤ m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem bucket15 {H b t:ℤ} (hH:16≤H) (ht:H*b=4*t)
  (le:4*t≤15*H):4*t≤14*H∨4*t=15*H:=by
 by_cases hb:b≤14
 ·left; nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
private theorem zero_gap43 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hg:n.secondNumerator=0) (he:n.finalSource=1) :
  n.secondNumerator-n.firstDirection<2*n.terminalDenominator+n.finalSource:=by
 obtain ⟨wf,hr,src,hw,_,_⟩:=wall1_caseA_bounds pr hg
 have ha:=pr.first_numerator_nonneg
 have hc:=pr.cross_polynomial_nonneg
 have hv:=pr.wronskian
 have hD:=pr.D_eq
 have hF:=pr.second_factor
 have hE:=pr.cross_formula
 have hi:kind.lowAllowance=0:=by
  have hh:kind.lowAllowance=0∨kind.lowAllowance=1:=by cases kind<;>decide
  rcases hh with h|h
  ·exact h
  exact (by have:=src h; omega)
 have hc1:=pr.phi_eq
 have hl:=pr.loss
 have shift:=pr.shift_cap
 have hm:=pr.middle_plane
 have low:=pr.middle_lower
 have en:=pr.effective_pole_nonneg
 unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at hm
 omega
namespace Point39
structure Valid45 (t:ℤ) (d:Spec) (P:Weight):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤ z → (t= -512 → z=0) →
  H%16=0 → w≤ r+i → (e=1 → w< r) → (w<0 → -w≤ K) → (v=1 → e=0∧2≤ r∧w≤0∧(w<0 → 1-w≤ K)) →
  Zero45 H (K-r+w) L xT yT → 0≤ P.localPrice K r w 0 e c L xT yT z v i b 0
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z → 16∣H → H≤ G → (G=H∨2*H≤ G) → w≤ r →
  (2*G-i≤ r∨2*G+a≤ w+r) →
  (4*(K-r+w)≤ H∨(4*(K-r+w)=2*H∧0≤ L)∨3*H≤4*(K-r+w)) →
  Far45 H (K-r+w) yT →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c)) →
  K=r-w → 3*w≤2*r+3*i-4*v → (16∣H∧(v=1 → 2≤ r∧e=1)) → 0≤ L → -H≤ xT →
  Near d G H a r w i L xT yT → 0≤ P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c)) →
  r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
  (2*H≤ G → d.rest*H≤ yT) →
  (G=2*H → 4*(K-r+w)≤9*H∨(4*(K-r+w)=10*H∧0≤ L)∨11*H≤4*(K-r+w)) →
  (G=3*H → (4*(K-r+w)≤15*H∧(4*(K-r+w)≤14*H∨4*(K-r+w)=15*H))∨(4*(K-r+w)=16*H∧0≤ L ∧ -H≤ xT)∨17*H≤4*(K-r+w)) →
  (G=H → Main d H (K-r+w) L xT yT) →
  (G=H → 7*H≤4*(K-r+w) → (4*(K-r+w)=7*H ∧ -8*H≤ yT)∨8*H≤4*(K-r+w)) →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
end Point39
theorem Point39.apply45 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (pzero:P.V=0) (val:Valid45 t gSpec45 P)
  (range:Range43 t ((2^j:ℕ):ℤ)) (bc0:0≤bc) (bci:bc≤kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (hsp:t= -512 → n.secondDenominator=0) :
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
  FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b (min 0 b) S →
  (0<G → 0<n.leading+2*G-w-r → 0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν → 3≤h) ∧
    FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b ν S) →
  0≤P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S):=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear
 let spec:=gSpec45
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[pzero]
  ring
 rw[eq]
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 obtain ⟨hc0,hGcase,hG2⟩:=charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
 obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=wall1_basic pr
 have he:e=0∨e=1:=pr.second_source_simple
 have hi':0≤δ:=by clear * - hi; omega
 have hz:0≤n.secondDenominator:=pr.second_denominator_nonneg
 have hX : -2*H≤H*h:=by nlinarith only[hH,hh]
 have hr0:0 ≤ r:=by
  by_cases h:n.secondNumerator=0
  ·exact (wall1_caseA_bounds pr h).2.1
  have hgp:0<n.secondNumerator:=by have:=pr.second_numerator_nonneg; clear * - this h; omega
  by_cases hd:n.secondNumerator≤n.crossPolynomial
  ·have:=(wall1_caseB_ge pr hgp hd).2.1
   clear * - this hgp hi; omega
  exact (wall1_caseB_lt pr hgp (lt_of_not_ge hd)).2.2.1
 have hv':v+δ≤1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1; clear * - this h; omega
  clear * - h hv hi; omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h) :=
  ⟨hH,hc0,hL,hX,by clear * - he; omega,hi',by clear * - hv hv'; omega,hr0,pr.leading_nonneg,hK,hs,
   fun h => ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h => by
    rcases he with h'|h'
    ·rw[h']; exact hr0
    rw[h']; exact he1 h h',
   by unfold r e; clear * - hj; omega⟩
 have so':4*v-3*δ+bc≤2*K-w:=by
  unfold v δ K w
  linarith only[so,pr.S_eq,pr.det_eq]
 rcases hGcase with h0|hg
 ·obtain ⟨_,_,src0,hw,hn,hv3⟩:=wall1_caseA_bounds pr h0
  rw[h0] at q fresh ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=zero45 (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) fresh
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  have src3:v=1 → e=0:=by
   intro hx
   have hY:=threeSource pr hx
   change n.secondNumerator=0 at h0
   rw[h0] at hY
   simpa [e] using hY
  exact val.zero q range bc0 bci so' src0 hz hsp mod16 hw (zero_gap43 pr h0) hn (fun h => ⟨src3 h,hv3 h⟩) zz
 have gp:0<G:=by clear * - hH hg; omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear * - h gp<;>omega
 have hgh:H≤G:=by clear * - hH hg; omega
 have mg:1≤ G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul]; exact hgh)
 have hm:=charge37 hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=src gp
 have ve44:v=1 → e=1:=by
  intro hx
  have hY:=threeSource pr hx
  change 0< n.secondNumerator at gp
  rw[ite_eq_left gp] at hY
  exact hY
 have far:w≤ r → (2*G-δ≤ r∨2*G+n.leading≤ w+r) →
   0≤P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=far_parity6438 (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh (by clear * - hH hm; omega) hw ca py
   (far45 hH (by linarith only[hb,zz]) mg fresh)
 by_cases hcG:n.secondNumerator≤n.crossPolynomial
 ·obtain ⟨_,h2g,hw⟩:=wall1_caseB_ge pr gp hcG
  exact far hw (Or.inl h2g)
 obtain ⟨_,hθ,_,hLs,hv3⟩:=wall1_caseB_lt pr gp (lt_of_not_ge hcG)
 by_cases hLf:0<n.leading+2*G-w-r
 ·obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb; linarith only[hb]
  have h3w:3*w≤2*r+3*δ-4*v:=by
   rcases hv with h|h
   ·by_cases hgt:2*w>r+2*δ
    ·linarith only[hshift hgt,hθ,hkw,h]
    linarith only[hgt,hkw,hK,hi',h]
   have:=(hv1 h).2.2.1
   linarith only[this,h,hkw,hi']
  have hwit:4*(n.leading+2*G-w-r)≤H*ν∨4*G-2*(r+δ)≤H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=pr.source_lower
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[pr.source_lower,pr.first_denominator_nonneg,hr,hMin]
  have hhL:0≤Λ:=hL0 (by rw[hb0]; decide)
  have hhX : -H≤H*h:=by nlinarith only[hH,hh4 (by rw[hb0]; exact dvd_zero 4)]
  have haG:G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear * - hs' hH; omega,by clear * - hs' hH; omega⟩)
  have nw:=nearCost hH hGdiv hg (gInfo45 mg (by omega) hν.le two) hb0 hν hwit hΛ hx hx4
  have src3:v=1 → e=1:=by
   intro hx
   have hY:=threeSource pr hx
   change 0< n.secondNumerator at gp
   rw[ite_eq_left gp] at hY
   exact hY
  exact val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h => ⟨hv3 h,src3 h⟩⟩ hhL hhX nw
 by_cases hw:w ≤ r
 ·exact far hw (Or.inr (by clear * - hLf; omega))
 obtain ⟨_,_,_,_,hcase⟩:=wall1_caseC_dichotomy pr (by clear * - hH hgh; omega) (lt_of_not_ge hw)
 rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0≤K-r+w:=by clear * - hw' hK hi; omega
  have tm:=costMainMult37 hH ht hL0 hh4
  have bt:0≤b:=by by_contra! h'; nlinarith only[ht,ht0,h',hH]
  have lp:=gInfo45 mg bt (by omega) fresh
  rw[min_eq_left bt] at lp
  have m2:2*H≤ G → spec.rest*H≤H*τ:=by
   intro mg
   have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH; omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H ≤ c:=by
   have m0:(G/H)%2≤1:=by clear * - hH; omega
   nlinarith only[hc,hH,m0]
  have hm':G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,charge4 hH hGdiv hc hs'.1,ch⟩))
  refine val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _ => tm.1)
   (fun _ => tm.2.imp (fun le => ⟨le,bucket15 hH ht le⟩) id)
   (fun hq => mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ?_
  intro hq seven
  have bg:7≤ b:=by by_contra! h'; nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(fresh.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
   exact .inl ⟨by rw[←b7] at ht; omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8≤ b by omega])
 exact False.elim (hLf bad.2.2.2.2.2.1)
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
end UnitGroupOfG45512Two

section UnitPackOfFourthMoveCharge47
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
structure MoveRaw47 (d:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers):Prop where
 low:kind.lowAllowance=0
 three:kind.threeCredit=0
 middle:n.middle=n.leading+2*d
 det:n.determinant=2*n.leading+4*d
 wr:n.wronskianOrder=n.leading+d
 cross:2*n.crossOrder=n.leading+d
 noG:n.secondNumerator=0
theorem MoveRaw47.paid {d:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (raw:MoveRaw47 d kind n) (pr:TerminalPointRows kind n) :
  n.determinantRoot-2*d=n.leading ∧
  2*n.terminalDenominator+n.finalSource-d=n.leading ∧
  n.secondNumerator-n.firstDirection+d=0∧n.finalSource=0:=by
 obtain ⟨_,_,a,b,c,e,f⟩:=raw
 have a1:=pr.first_factor
 have a2:=pr.first_source_simple
 have a3:=pr.second_factor
 have a4:=pr.second_source_simple
 have a5:=pr.wronskian
 have a6:=pr.cross_formula
 have a7:=pr.w_eq
 have a8:=pr.phi_eq
 have a9:=pr.det_eq
 have a10:=pr.polar_eq
 have a11:=pr.polar_triangle
 have a12:=pr.root_triangle
 have a13:=pr.shift_triangle
 have a14:=pr.D_eq
 omega
end
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem zero_site47 {x:L} (site:TerminalSiteAt D x .zero):orderOneCredit D x=0:=by
 cases site with
 | zero i hx hi =>
  rw[orderOneCredit,ite_eq_right]
  intro h
  obtain ⟨j,hj,h⟩:=Finset.mem_map.mp h
  have e:j=i:=BinaryIRSProfile.domain.injective
   ((jK).injective (h.trans hx))
  subst j
  have hj:=(Finset.mem_filter.mp hj).2
  omega
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
structure TShape47 (i a h u y g G e p m K w r:ℤ):Prop where
 low:i=0∨i=1
 lead:0≤ a
 mid : -i≤ h
 first : -i≤ u
 org:y=0∨y=1
 src:e=0∨e=1
 num:0≤ g
 poly:0≤ p
 nonneg:0≤ m
 factor:a+h=2*u+y
 pay:r=u+2*p
 parity:(r-e)%2=0
 wr:m≤2*(u+2*g)
 det:m≤2*K+2*i
 shift:2*w-r≤ max 0 (2*m-(u+2*g))+2*i
 midpay:g-i-G+w-(max 0 (u+2*g-(m+1)/2-h-i)+1)/2≤(u-e)/2+2*p
 origin:i=1 → y=(if 0< g then 1 else 0)
 zero:G=0 → i=1 → e=0
 pos:0< G → i=1 → e=1
 cross:0< G → (p< G → g=p)∧(G≤ p → G≤ g)
 triP:min K (u+g+p-w)≤ a+2*G-2*w
 triK:min (a+2*G-2*w) (u+g+p-w)≤ K
 triS:min K (a+2*G-2*w)≤ u+g+p-w
namespace TShape47
variable {i a h u y g G e p m K w r:ℤ} (s:TShape47 i a h u y g G e p m K w r)
include s
theorem basic (gn:0≤ G):0≤ r ∧ -i≤ K∧2*w-r-6*i≤4*K:=by
 have i0:=s.low
 have m0:=s.nonneg
 have d:=s.det
 have b:=s.shift
 have v:=s.wr
 have ur:=s.pay
 have n:=s.num
 have first:=s.first
 have p0:=s.poly
 have e0:=s.src
 have par:=s.parity
 have ge:0≤ r:=by
  rcases eq_or_lt_of_le gn with z|l
  ·have h:=s.zero z.symm
   omega
  by_cases h:p< G
  ·have :=(s.cross l).1 h
   omega
  omega
 omega
theorem atZero (z:G=0) :
  w≤ r+i∧(e=1 → w< r)∧(w<0 → -w≤ K):=by
 have h0:=s.basic z.ge
 have a0:=s.lead
 have b0:=s.mid
 have u0:=s.first
 have p0:=s.poly
 have g0:=s.num
 have i0:=s.low
 have y0:=s.org
 have e0:=s.src
 have o:=s.origin
 have d:=s.zero z
 have m0:=s.nonneg
 have fa:=s.factor
 have ur:=s.pay
 have pe:=s.parity
 have mp:=s.midpay
 have t:=s.triP
 have k:=s.triK
 have sh:=s.shift
 have wr:=s.wr
 have nn:0≤ u:=by omega
 refine ⟨?_,?_,?_⟩
 ·split_ifs at o<;>omega
 ·intro he
  omega
 ·omega
theorem atFar (pos:0< G) (pg:G≤ p):2*G-i≤ r∧w≤ r:=by
 have h0:=s.basic pos.le
 have gg:=(s.cross pos).2 pg
 have i0:=s.low
 have fa:=s.factor
 have mi:=s.mid
 have fs:=s.first
 have yo:=s.org
 have ur:=s.pay
 have t:=s.triP
 omega
theorem atNear (pos:0< G) (pg:p< G) (kw:K=r-w):3*w≤2*r+3*i:=by
 have gg:=(s.cross pos).1 pg
 have ur:=s.pay
 have sh:=s.shift
 have det:=s.det
 have nn:=s.nonneg
 have i0:=s.low
 omega
theorem atMain (pos:16≤ G) (pg:p< G) (lf:a+2*G-w-r≤0) (rw:r< w) :
  w=2*G+a-r∧w≤2*r+i∧5*w≤4*G+4*r-2*e+5*i+2:=by
 have gg:=(s.cross (by omega)).1 pg
 have ur:=s.pay
 have sh:=s.shift
 have wr:=s.wr
 have tp:=s.triP
 have ts:=s.triS
 have a0:=s.lead
 have i0:=s.low
 have br:=s.basic (by omega)
 have he:=s.mid
 have mp:=s.midpay
 have par:=s.parity
 have eq:w=2*G+a-r:=by omega
 have mw:w-i≤ m:=by omega
 refine ⟨eq,by omega,?_⟩
 have mp4:4*((max 0 (u+2*g-(m+1)/2-h-i)+1)/2)≤2*r-m+2:=by omega
 omega
end TShape47
end
section
theorem t_s47 (d L i B a b u y wr m K w e:ℤ)
  (l0:0≤L) (l1:L≤1) (i0:0 ≤ i) (i1:i≤1) (bc:0≤B) (bi:B ≤ i)
  (al:4*d+L≤a) (bl:2*d+L≤b+i)
  (ff:a+b=2*u+y) (ya:y≤1) (wy:u≤wr) (wl:i=1 → y=1 → u+2≤wr)
  (pe:(u-3*d+L-e)%2=0) (e0:0≤e) (e1:e≤1)
  (k0:2*d+L≤K+i)
  (km:m+3*d+L+B≤2*K+2*i)
  (ka:min (a-1+max L B) (wr+(b+i+max L B)/2)≤2*K+2*i)
  (qw:4*w≤e+max (a+3*i-max L B) (max (4*m+3*i) (2*m+a+2*i-b))) :
  B-3*i≤2*(K-2*d)-(w-d+L):=by
 have wu:a+b+i≤2*wr+1:=by omega
 have ak:a-4*d+2*L≤4*(K-2*d)+4*i+1:=by
  clear * - al bl k0 ka wu l0 bc i1
  omega
 have ex:B=1 → K-2*d= -1 → a-4*d+e≤1:=by
  intro b1 k
  have:=min_le_iff.mp ka
  have wr0:3*d-1≤u:=by omega
  have wr1:a>4*d → wr≤3*d:=by omega
  by_cases gt:a>4*d
  ·have uu:u=3*d:=by omega
   omega
  omega
 rcases le_total (max (4*m+3*i) (2*m+a+2*i-b)) (a+3*i-max L B) with h|h
 ·rw[max_eq_left h] at qw
  clear * - qw ak k0 i1 i0 bc bi e1 l0 l1 ex
  omega
 rw[max_eq_right h] at qw
 clear * - qw ak k0 km bl i1 i0 bc bi e1 l0 l1
 omega
structure TPoint47 (d:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers) (B m:ℤ):Prop where
 low:kind.isNode=kind.lowAllowance
 three:kind.threeCredit=0
 b0:0≤B
 bi:B≤kind.lowAllowance
 one:kind=.one → B=1
 pos:1≤d
 a:4*d+d%2≤n.leading
 b:2*d+d%2≤n.middle+kind.lowAllowance
 m0:0 ≤ m
 wr:3*d+d%2≤n.wronskianOrder
 wrm:m+5*d+2*(d%2)≤2*n.wronskianOrder
 det:2*d+d%2≤n.determinantRoot+kind.lowAllowance
 detm:m+3*d+d%2+B≤2*n.determinantRoot+2*kind.lowAllowance
 deta:min (n.leading-1+max (d%2) B) (n.wronskianOrder+(n.middle+kind.lowAllowance+max (d%2) B)/2) ≤
  2*n.determinantRoot+2*kind.lowAllowance
 slope:4*(n.secondNumerator-n.firstDirection)≤n.finalSource+
  max (n.leading+3*kind.lowAllowance-max (d%2) B)
   (max (4*m+3*kind.lowAllowance) (2*m+n.leading+2*kind.lowAllowance-n.middle))
 shift:n.shiftedLoss ≤ max (-d-d%2) (2*m-n.wronskianOrder)+2*kind.lowAllowance
 middle:n.firstNumerator-kind.lowAllowance-n.firstDirection+
  min ((d+1)/2) ((n.middle+kind.lowAllowance+max (2*d) ((m+3*d+2*(d%2)+1)/2)-n.wronskianOrder)/2)
    ≤ n.crossOrder
namespace TPoint47
variable {kind:TerminalSiteKind} {n:TerminalPointNumbers} {d B m:ℤ}
  (raw:TPoint47 d kind n B m) (pr:TerminalPointRows kind n)
include raw pr
theorem so (bc:ℤ) (bci:bc≤kind.lowAllowance) (bcz:kind=.zero → bc=0) :
  4*kind.threeCredit-3*kind.lowAllowance+bc ≤
  2*(n.determinantRoot-2*d)-(n.secondNumerator-n.firstDirection-d+d%2):=by
 have bi:=raw.bi
 have b0:=raw.b0
 have bo:=raw.one
 have le:bc≤B:=by
  clear * - bi b0 bo bci bcz
  cases kind<;>simp[TerminalSiteKind.lowAllowance] at *<;>omega
 have i0:0≤kind.lowAllowance:=by cases kind<;>decide
 have i1:kind.lowAllowance≤1:=by cases kind<;>decide
 have org:=pr.originY
 have low:=raw.low
 have wf:=pr.wronskian
 have oo:=pr.first_numerator_nonneg
 have sf:=pr.second_factor
 have y:=pr.first_source_simple
 have e:=pr.second_source_simple
 have s:=t_s47 d (d%2) _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)
  i0 i1 b0 bi raw.a raw.b pr.first_factor (by omega) (by omega) (by
   intro one hy
   have z:=org (by omega)
   split_ifs at z<;>omega) (by omega) (by omega) (by omega) raw.det raw.detm raw.deta raw.slope
 rw[raw.three]
 omega
end TPoint47
end
namespace TPoint47
variable {kind:TerminalSiteKind} {n:TerminalPointNumbers} {d B m:ℤ}
  (raw:TPoint47 d kind n B m) (pr:TerminalPointRows kind n)
include raw pr
theorem normalize :
  TShape47 kind.lowAllowance (n.leading-4*d+2*(d%2)) (n.middle-2*d)
   (n.firstCoefficient-3*d+d%2) n.initialSource n.firstNumerator n.secondNumerator n.finalSource
   n.crossPolynomial (max 0 (m-d+d%2)) (n.determinantRoot-2*d)
   (n.secondNumerator-n.firstDirection-d+d%2) (2*n.terminalDenominator+n.finalSource-3*d+d%2):=by
 obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=wall1_basic pr
 have pe:=pr.second_factor
 have org:=pr.first_source_simple
 have ff:=pr.first_factor
 have a:=raw.a
 have b:=raw.b
 have low:=raw.low
 have v:=raw.three
 have ow:=pr.wronskian
 refine ⟨hi,by omega,by omega,by omega,org,pr.second_source_simple,pr.first_numerator_nonneg,
  pr.cross_polynomial_nonneg,le_max_left _ _,by omega,by omega,by omega,?_,?_,?_,?_,
  fun i=>pr.originY (low.trans i),?_,src,?_,?_,?_,?_⟩
 ·have x:=raw.wr
  have y:=raw.wrm
  omega
 ·have x:=raw.det
  have y:=raw.detm
  have z:=raw.b0
  omega
 ·have x:=raw.shift
  have y:=pr.loss
  have z:=pr.phi_eq
  omega
 ·have x:=raw.middle
  have y:=pr.cross_formula
  clear * - x y ow pe
  omega
 ·intro z i
  have o:=pr.originY1 (low.trans i)
  simp[z] at o
  exact o
 ·intro pos
  exact ⟨fun h=>(wall1_caseB_lt pr pos h).1,fun h=>(wall1_caseB_ge pr pos h).1⟩
 all_goals
  have x:=pr.w_eq
  have y:=pr.phi_eq
  have z:=pr.polar_eq
  first
  | have t:=pr.polar_triangle; clear * - x y z t; omega
  | have t:=pr.root_triangle; clear * - x y z t; omega
  | have t:=pr.shift_triangle; clear * - x y z t; omega
end TPoint47
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
def MoveAt48 (db dt:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers):Prop:=
 (db=0∧dt=0)∨(dt=n.leading∧MoveRaw47 db kind n) ∨
  (db=0∧∃d B m:ℤ,dt=2*d∧TPoint47 d kind n B m)
def ChargeSupport47 (data:A.TerminalData B r) (cut pole:K[X]):Prop:=
 ∀ (x:L) (m:ℤ) (kind:TerminalSiteKind),TerminalSiteAt D x kind →
  TerminalPointRows kind (data.pointNumbers x m) →
  MoveAt48 (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) kind (data.pointNumbers x m)
theorem freeSupport48 (data:A.TerminalData B r):ChargeSupport47 data 1 1:=by
 intro x m kind _ _
 left
 rw[map_one,map_one,ord_one]
 exact ⟨rfl,rfl⟩
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
end UnitPackOfFourthMoveCharge47
