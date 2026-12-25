import ProximityPrize.SubmissionBinaryLower.WallPrice64
import ProximityPrize.SubmissionBinaryLower.FarkasCheck
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fz0:FQC.R:=.lt (.sub (.mul 2 (.v 3)) (.sub (.v 4) (.v 5))) (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 2))
private noncomputable def fz1:FQC.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 2)) (.v 6)
private noncomputable def fz2:FQC.R:=.eq (.v 6) (.sub (.add (.v 7) (.v 5)) (.v 4))
private noncomputable def fz3:FQC.R:=.eq (.v 7) (.mul 2 (.v 3))
private noncomputable def fz4:FQC.R:=.lt (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 3))) (.v 4)
private noncomputable def fz5:FQC.R:=.eq (.v 4) (.mul 4 (.add (.sub (.add (.v 0) (.v 1)) (.v 2)) (.v 3)))
private noncomputable def fz6:FQC.R:=.eq (.v 0) (.k 0)
private noncomputable def fz7:FQC.R:=.lt (.v 4) (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 3)))
private noncomputable def fz8:FQC.R:=.lt (.sub (.v 1) (.v 2)) (.v 0)
private noncomputable def fz9:FQC.R:=.eq (.mulr (.v 3) 0) (.mul 4 (.add (.sub (.add (.k 0) (.v 0)) (.v 1)) (.v 2)))
private noncomputable def fz10:FQC.R:=.lt (.v 0) (.sub (.v 1) (.v 2))
private noncomputable def fz11:FQC.R:=.lt (.mul 4 (.add (.v 0) (.add (.sub (.k 0) (.k 0)) (.k 0)))) (.v 4)
private noncomputable def fz12:FQC.R:=.eq (.sub (.v 1) (.mul 2 (.v 5))) (.v 6)
private noncomputable def fz13:FQC.R:=.eq (.sub (.v 2) (.v 5)) (.v 6)
private noncomputable def fz14:FQC.R:=.eq (.add (.v 3) (.v 5)) (.k 0)
private noncomputable def fz15:FQC.R:=.lt (.v 4) (.mul 4 (.add (.v 0) (.add (.sub (.k 0) (.k 0)) (.k 0))))
private noncomputable def fz16:FQC.R:=.lt (.add (.add (.add (.sub (.add (.sub (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.k 0)) (.v 3)) (.k 0)) (.k 0)) (.k 0)) (.k 0)) (.v 4)) (.v 5)) (.k 0)
private noncomputable def fz17:FQC.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 4)) (.v 3)) (.k 0)) (.k 0)) (.k 0)) (.k 0)) (.v 5))
@[reducible] private noncomputable def fzc0:List FQC.C:=[⟨[fz0,fz1,fz2,fz3],[1,1,1,1]⟩]
private theorem fzk0:FQC.allOk 8 fzc0=true:=by decide +kernel
@[reducible] private noncomputable def fzc1:List FQC.C:=[⟨[fz4,fz5,fz6],[1,1,4]⟩,⟨[fz7,fz5,fz6],[1,(-1),(-4)]⟩,⟨[fz4,fz6,fz5],[1,4,1]⟩,⟨[fz7,fz6,fz5],[1,(-4),(-1)]⟩]
private theorem fzk1:FQC.allOk 5 fzc1=true:=by decide +kernel
@[reducible] private noncomputable def fzc2:List FQC.C:=[⟨[fz8,fz9],[4,(-1)]⟩,⟨[fz10,fz9],[4,1]⟩]
private theorem fzk2:FQC.allOk 4 fzc2=true:=by decide +kernel
@[reducible] private noncomputable def fzc3:List FQC.C:=[⟨[fz11,fz5,fz12,fz13,fz14],[1,1,4,(-4),4]⟩,⟨[fz15,fz5,fz12,fz13,fz14],[1,(-1),(-4),4,(-4)]⟩]
private theorem fzk3:FQC.allOk 7 fzc3=true:=by decide +kernel
@[reducible] private noncomputable def fzc4:List FQC.C:=[⟨[fz16,fz17],[1,1]⟩]
private theorem fzk4:FQC.allOk 6 fzc4=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
private theorem threeSource {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hx:kind.threeCredit=1):
  n.finalSource=(if 0< n.secondNumerator then 1 else 0):=by
 apply pr.originY1
 cases kind<;>simp[TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hx ⊢
private theorem charge4 {H G c:ℤ} (hH:16≤H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:4*H≤G):4*H≤c:=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4≤m:=by by_contra! h;nlinarith only[h,hg,hH]
 have mm:4≤m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem bucket15 {H b t:ℤ} (hH:16≤H) (ht:H*b=4*t)
  (le:4*t≤15*H):4*t≤14*H∨4*t=15*H:=by
 by_cases hb:b≤14
 ·left;nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
private theorem zero_gap43 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hg:n.secondNumerator=0) (he:n.finalSource=1):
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
  exact (by have:=src h;omega)
 have hc1:=pr.phi_eq
 have hl:=pr.loss
 have shift:=pr.shift_cap
 have hm:=pr.middle_plane
 have low:=pr.middle_lower
 have en:=pr.effective_pole_nonneg
 unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at hm
 omega
theorem Point39.apply49 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0≤ Q) (val:Valid49 t gSpec45 P Q)
  (range:Range43 t ((2^j:ℕ):ℤ)) (bc0:0≤bc) (bci:bc≤kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (hsp:t= -512→n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G→H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H≤Λ→(b % 2=0→0≤Λ) →
  -2≤h→(G=0→4∣b→0≤h)→(4∣b → -1≤h) →
  (G=H→0<b→b % 4=1→0≤h) →
  FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b (min 0 b) S →
  (0<G→0<n.leading+2*G-w-r→0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν→3≤h) ∧
    FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b ν S) →
  ∀ρ:ℤ,0≤ρ→8*K-4*w-34-31*δ≤ρ →
  0≤P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear ρ n0 n1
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
 have hi':0≤δ:=by clear * - hi;omega
 have hz:0≤n.secondDenominator:=pr.second_denominator_nonneg
 have hX: -2*H≤H*h:=by nlinarith only[hH,hh]
 have hr0:0≤r:=by
  by_cases h:n.secondNumerator=0
  ·exact (wall1_caseA_bounds pr h).2.1
  have hgp:0<n.secondNumerator:=by have:=pr.second_numerator_nonneg;clear * - this h;omega
  by_cases hd:n.secondNumerator≤n.crossPolynomial
  ·have:=(wall1_caseB_ge pr hgp hd).2.1
   clear * - this hgp hi;omega
  exact (wall1_caseB_lt pr hgp (lt_of_not_ge hd)).2.2.1
 have hv':v+δ≤1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1;clear * - this h;omega
  clear * - h hv hi;omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear * - he;omega,hi',by clear * - hv hv';omega,hr0,pr.leading_nonneg,hK,hs,
   fun h=> ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h=> by
    rcases he with h'|h'
    ·rw[h'];exact hr0
    rw[h'];exact he1 h h',
   by unfold r e;clear * - hj;omega⟩
 have so':4*v-3*δ+bc≤2*K-w:=by
  unfold v δ K w
  exact Int.not_lt.mp fun ζ=>FQC.f8 fzk0 0 ⟨ζ,so,pr.S_eq,pr.det_eq,trivial⟩
 rcases hGcase with h0|hg
 ·obtain ⟨_,_,src0,hw,hn,hv3⟩:=wall1_caseA_bounds pr h0
  rw[h0] at q fresh ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=zero45 (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) fresh
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  have src3:v=1→e=0:=by
   intro hx
   have hY:=threeSource pr hx
   change n.secondNumerator=0 at h0
   rw[h0] at hY
   simpa [e] using hY
  exact val.zero q range bc0 bci so' src0 hz hsp mod16 hw (zero_gap43 pr h0) hn (fun h=> ⟨src3 h,hv3 h⟩) zz ρ n0 n1
 have gp:0<G:=by clear * - hH hg;omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear * - h gp<;>omega
 have hgh:H≤G:=by clear * - hH hg;omega
 have mg:1≤ G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact hgh)
 have hm:=charge37 hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=src gp
 have ve44:v=1→e=1:=by
  intro hx
  have hY:=threeSource pr hx
  change 0< n.secondNumerator at gp
  rw[ite_eq_left gp] at hY
  exact hY
 have far:w≤ r→(2*G-δ≤ r∨2*G+n.leading≤ w+r) →
   0≤P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=far_parity6438 (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh (by clear * - hH hm;omega) hw ca py
   (far45 hH (by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQC.f5 fzk1 0 ⟨ζ,hb,zz,trivial⟩) (Int.not_lt.mp fun ζ=>FQC.f5 fzk1 1 ⟨ζ,hb,zz,trivial⟩)) mg fresh)
 by_cases hcG:n.secondNumerator≤n.crossPolynomial
 ·obtain ⟨_,h2g,hw⟩:=wall1_caseB_ge pr gp hcG
  exact add_nonneg (far hw (Or.inl h2g)) (mul_nonneg qp n0)
 obtain ⟨_,hθ,_,hLs,hv3⟩:=wall1_caseB_lt pr gp (lt_of_not_ge hcG)
 by_cases hLf:0<n.leading+2*G-w-r
 ·obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQC.f4 fzk2 0 ⟨ζ,hb,trivial⟩) (Int.not_lt.mp fun ζ=>FQC.f4 fzk2 1 ⟨ζ,hb,trivial⟩)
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
  have hhL:0≤Λ:=hL0 (by rw[hb0];decide)
  have hhX: -H≤H*h:=by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear * - hs' hH;omega,by clear * - hs' hH;omega⟩)
  have nw:=nearCost hH hGdiv hg (gInfo45 mg (by omega) hν.le two) hb0 hν hwit hΛ hx hx4
  have src3:v=1→e=1:=by
   intro hx
   have hY:=threeSource pr hx
   change 0< n.secondNumerator at gp
   rw[ite_eq_left gp] at hY
   exact hY
  exact add_nonneg (val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h=> ⟨hv3 h,src3 h⟩⟩ hhL hhX nw) (mul_nonneg qp n0)
 by_cases hw:w≤r
 ·exact add_nonneg (far hw (Or.inr (by clear * - hLf;omega))) (mul_nonneg qp n0)
 obtain ⟨_,_,_,_,hcase⟩:=wall1_caseC_dichotomy pr (by clear * - hH hgh;omega) (lt_of_not_ge hw)
 rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
 ·have ht:H*b=4*(K-r+w):=by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQC.f5 fzk1 2 ⟨ζ,zz,hb,trivial⟩) (Int.not_lt.mp fun ζ=>FQC.f5 fzk1 3 ⟨ζ,zz,hb,trivial⟩)
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0≤K-r+w:=by clear * - hw' hK hi;omega
  have tm:=costMainMult37 hH ht hL0 hh4
  have bt:0≤b:=by by_contra! h';nlinarith only[ht,ht0,h',hH]
  have lp:=gInfo45 mg bt (by omega) fresh
  rw[min_eq_left bt] at lp
  have m2:2*H≤ G→spec.rest*H≤H*τ:=by
   intro mg
   have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H≤c:=by
   have m0:(G/H)%2≤1:=by clear * - hH;omega
   nlinarith only[hc,hH,m0]
  have hm':G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,charge4 hH hGdiv hc hs'.1,ch⟩))
  refine val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _=> tm.1)
   (fun _=> tm.2.imp (fun le=> ⟨le,bucket15 hH ht le⟩) id)
   (fun hq=> mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ?_ ρ n0 n1
  intro hq seven
  have bg:7≤ b:=by by_contra! h';nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(fresh.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
   exact .inl ⟨by rw[←b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8≤ b by omega])
 exact False.elim (hLf bad.2.2.2.2.2.1)
end
section
def MoveCharge49 (db dt:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers):Prop:= ∀
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0≤ Q) (val:Valid49 t gSpec45 P Q) (plus:0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B)
  (range:Range43 t ((2^j:ℕ):ℤ)) (bc0:0≤bc) (bci:bc≤kind.lowAllowance) (bcz:kind=.zero→bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (hsp:t= -512→n.secondDenominator=0),
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G→H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H≤Λ→(b % 2=0→0≤Λ) →
  -2≤h→(G=0→4∣b→0≤h)→(4∣b → -1≤h) →
  (G=H→0<b→b % 4=1→0≤h) →
  FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b (min 0 b) S →
  (0<G→0<n.leading+2*G-w-r→0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν→3≤h) ∧
    FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b ν S) →
  ∀ρ:ℤ,0≤ρ→8*(K-2*db-dt)-4*(w+db)-34-31*δ≤ρ →
  0≤P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ
theorem MoveCharge49.free {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n):MoveCharge49 0 0 kind n:=by
 intro j hj b Λ h c t bc V S P pzero Q qp val plus range bc0 bci bcz so hsp
 simpa only [mul_zero,sub_zero,add_zero] using
  Point39.apply49 pr j hj b Λ h c t bc V S P pzero Q qp val range bc0 bci so hsp
theorem Point39.move_full49 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (db:ℤ) (raw:MoveRaw47 db kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0≤ Q) (val:Valid49 t gSpec45 P Q) (plus:0≤ P.A∧0≤ P.B)
  (range:Range43 t ((2^j:ℕ):ℤ)) (bc0:0≤bc) (bci:bc≤kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (hsp:t= -512→n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G→H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H≤Λ→(b % 2=0→0≤Λ) →
  -2≤h→(G=0→4∣b→0≤h)→(4∣b → -1≤h) →
  (G=H→0<b→b % 4=1→0≤h) →
  FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b (min 0 b) S →
  (0<G→0<n.leading+2*G-w-r→0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν→3≤h) ∧
    FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b ν S) →
  ∀ρ:ℤ,0≤ρ→8*(K-2*db-n.leading)-4*(w+db)-34-31*δ≤ρ →
  0≤P.score (K-2*db-n.leading) (r-db-n.leading) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear ρ n0 n1
 obtain ⟨dK,dr,dw,de⟩:=raw.paid pr
 change K-2*db=_ at dK
 change r-db=_ at dr
 change w+db=_ at dw
 change e=0 at de
 have d0:δ=0:=raw.low
 have v0:v=0:=raw.three
 have g0:G=0:=raw.noG
 have i0:bc=0:=by change bc≤δ at bci;omega
 have h0:=hh0 g0
 rw[g0] at fresh hc
 rw[dK,dr,dw,g0,de,d0,v0,i0]
 have hzd:=pr.second_denominator_nonneg
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 change 16≤ H at hH
 change 16∣H at h16
 have c0:c=0:=by simpa using hc
 have hX: -2*H≤ H*h:=by nlinarith only[hH,hh]
 have q:Point6435 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
  ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   by decide,by decide,by decide⟩
 have zz:=zero45 (0-0+0) hH hzd hzdiv
  (by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQC.f7 fzk3 0 ⟨ζ,hb,dK,dr,dw,trivial⟩) (Int.not_lt.mp fun ζ=>FQC.f7 fzk3 1 ⟨ζ,hb,dK,dr,dw,trivial⟩)) hL0 h0 fresh
 have v:=val.zero (b:=0) q range (by decide) (by decide) (by decide)
  (by decide) hzd hsp (Int.emod_eq_zero_of_dvd h16) (by decide) (by decide)
  (by decide) (by decide) zz ρ n0 (by omega)
 simp only[Weight.score,Weight.localPrice,pzero,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
 exact Int.not_lt.mp fun ζ=>FQC.f6 fzk4 0 ⟨ζ,v,trivial⟩
theorem MoveRaw47.charge49 {db:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (raw:MoveRaw47 db kind n) (pr:TerminalPointRows kind n):MoveCharge49 db n.leading kind n:=by
 intro j hj b Λ h c t bc V S P pzero Q qp val plus range bc0 bci bcz so hsp
 exact Point39.move_full49 pr db raw j hj b Λ h c t bc V S P pzero Q qp val
  ⟨plus.1,plus.2.1⟩ range bc0 bci so hsp
