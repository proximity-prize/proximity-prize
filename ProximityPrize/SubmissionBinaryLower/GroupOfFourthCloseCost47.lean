import ProximityPrize.SubmissionBinaryLower.FourthJetCharge49
import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
import ProximityPrize.SubmissionBinaryLower.AlphaWallHeight6436
import ProximityPrize.SubmissionBinaryLower.FarkasCheck
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fz0:FQC.R:=.lt (.mul 4 (.add (.sub (.add (.v 1) (.sub (.v 2) (.mul 2 (.v 3)))) (.add (.sub (.v 4) (.mul 3 (.v 3))) (.v 5))) (.add (.sub (.v 6) (.v 3)) (.v 5)))) (.v 0)
private noncomputable def fz1:FQC.R:=.eq (.v 0) (.mul 4 (.add (.sub (.add (.v 1) (.v 2)) (.v 4)) (.v 6)))
private noncomputable def fz2:FQC.R:=.lt (.v 0) (.mul 4 (.add (.sub (.add (.v 1) (.sub (.v 2) (.mul 2 (.v 3)))) (.add (.sub (.v 4) (.mul 3 (.v 3))) (.v 5))) (.add (.sub (.v 6) (.v 3)) (.v 5))))
private noncomputable def fz3:FQC.R:=.lt (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 4))) (.v 0)
private noncomputable def fz4:FQC.R:=.eq (.v 0) (.mul 4 (.add (.sub (.add (.v 1) (.v 2)) (.v 3)) (.v 4)))
private noncomputable def fz5:FQC.R:=.eq (.v 1) (.k 0)
private noncomputable def fz6:FQC.R:=.lt (.v 0) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def fz7:FQC.R:=.lt (.sub (.v 1) (.v 2)) (.v 0)
private noncomputable def fz8:FQC.R:=.eq (.mulr (.v 3) 0) (.mul 4 (.add (.sub (.add (.k 0) (.v 0)) (.v 1)) (.v 2)))
private noncomputable def fz9:FQC.R:=.lt (.v 0) (.sub (.v 1) (.v 2))
@[reducible] private noncomputable def fzc0:List FQC.C:=[⟨[fz0,fz1],[1,1]⟩,⟨[fz2,fz1],[1,(-1)]⟩]
private theorem fzk0:FQC.allOk 7 fzc0=true:=by decide +kernel
@[reducible] private noncomputable def fzc1:List FQC.C:=[⟨[fz3,fz4,fz5],[1,1,4]⟩,⟨[fz6,fz4,fz5],[1,(-1),(-4)]⟩,⟨[fz3,fz5,fz4],[1,4,1]⟩,⟨[fz6,fz5,fz4],[1,(-4),(-1)]⟩]
private theorem fzk1:FQC.allOk 5 fzc1=true:=by decide +kernel
@[reducible] private noncomputable def fzc2:List FQC.C:=[⟨[fz7,fz8],[4,(-1)]⟩,⟨[fz9,fz8],[4,1]⟩]
private theorem fzk2:FQC.allOk 4 fzc2=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower

section Batch68FourthJetTCharge49
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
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
theorem TPoint47.price49 {kind:TerminalSiteKind} {n:TerminalPointNumbers} {d B m:ℤ}
  (raw:TPoint47 d kind n B m) (pr:TerminalPointRows kind n):MoveCharge49 0 (2*d) kind n:=by
 intro j hj b Λ h c t bc V S P pzero Q qp val plus range bc0 bci bcz so hsp
 intro H r₀ w₀ δ v G K₀ e hGdiv hzdiv hc hb₀ hL hL0 hh hh0 hh4 hh1 fresh hnear cash cn cn1
 let r:=r₀-3*d+d%2
 let w:=w₀-d+d%2
 let K:=K₀-2*d
 let a:=n.leading-4*d+2*(d%2)
 have sh:=raw.normalize pr
 have v0:v=0:=raw.three
 have hb:H*b=4*(n.secondDenominator+K-r+w):=by
  unfold K r w
  exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f7 ProximityPrize.SubmissionBinaryLower.fzk0 0 ⟨ζ,hb₀,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f7 ProximityPrize.SubmissionBinaryLower.fzk0 1 ⟨ζ,hb₀,trivial⟩)
 let ρ:=cash+4*(d-d%2)
 have n0:0≤ρ:=by have:=raw.pos;unfold ρ;omega
 have n1:8*K-4*w-34-31*δ≤ρ:=by
  unfold ρ K w
  omega
 suffices hh:0≤P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)+Q*ρ by
  have le:=mul_nonneg (sub_nonneg.mpr plus.2.2)
   (show 0≤ d-d%2 by have:=raw.pos;omega)
  unfold Weight.score K r w ρ at hh
  unfold Weight.score
  linarith only[le,hh]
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
 have ⟨hr0,hK,hs⟩:=sh.basic pr.second_numerator_nonneg
 have he:e=0∨e=1:=pr.second_source_simple
 have hi:δ=0∨δ=1:=sh.low
 have hi':0≤δ:=by omega
 have hz:0≤n.secondDenominator:=pr.second_denominator_nonneg
 have hX: -2*H≤H*h:=by nlinarith only[hH,hh]
 have v1:v=1→False:=by omega
 have q:Point6435 K r w e v δ a H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear * - he;omega,hi',by clear * - v0 hi;omega,hr0,sh.lead,hK,hs,
   fun h=> (v1 h).elim,fun _=> by have par:=sh.parity;clear * - par he hr0;omega,sh.parity⟩
 have so':4*v-3*δ+bc≤2*K-w:=raw.so pr bc bci bcz
 rcases hGcase with h0|hg
 ·obtain ⟨hw,gap,hn⟩:=sh.atZero h0
  rw[h0] at q fresh ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=zero45 (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) fresh
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  exact val.zero q range bc0 bci so' (sh.zero h0) hz hsp mod16 hw gap hn (fun h=> (v1 h).elim) zz ρ n0 n1
 have gp:0<G:=by clear * - hH hg;omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear * - h gp<;>omega
 have hgh:H≤G:=by clear * - hH hg;omega
 have mg:1≤ G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact hgh)
 have hm:=charge37 hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=sh.pos gp
 have ve44:v=1→e=1:=fun h=> (v1 h).elim
 have far:w≤ r→(2*G-δ≤ r∨2*G+a≤ w+r) →
   0≤P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=far_parity6438 (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh (by clear * - hH hm;omega) hw ca py
   (far45 hH (by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk1 0 ⟨ζ,hb,zz,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk1 1 ⟨ζ,hb,zz,trivial⟩)) mg fresh)
 by_cases hcG:n.secondNumerator≤n.crossPolynomial
 ·obtain ⟨h2g,hw⟩:=sh.atFar gp hcG
  exact add_nonneg (far hw (Or.inl h2g)) (mul_nonneg qp n0)
 have hLs:=(wall1_caseB_lt pr gp (lt_of_not_ge hcG)).2.2.2.1
 by_cases hLf:0<a+2*G-w-r
 ·have eq:n.leading+2*G-w₀-r₀=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at hnear
  obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f4 ProximityPrize.SubmissionBinaryLower.fzk2 0 ⟨ζ,hb,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f4 ProximityPrize.SubmissionBinaryLower.fzk2 1 ⟨ζ,hb,trivial⟩)
  have h3w:3*w≤2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero]
   exact sh.atNear gp (lt_of_not_ge hcG) hkw
  have hwit:4*(a+2*G-w-r)≤H*ν∨4*G-2*(r+δ)≤H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=sh.first
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[sh.first,pr.first_denominator_nonneg,sh.pay,hMin]
  have hhL:0≤Λ:=hL0 (by rw[hb0];decide)
  have hhX: -H≤H*h:=by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear * - hs' hH;omega,by clear * - hs' hH;omega⟩)
  have nw:=nearCost hH hGdiv hg (gInfo45 mg (by omega) hν.le two) hb0 hν hwit hΛ hx hx4
  exact add_nonneg (val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h=> (v1 h).elim⟩ hhL hhX nw) (mul_nonneg qp n0)
 by_cases hw:w≤r
 ·exact add_nonneg (far hw (Or.inr (by clear * - hLf;omega))) (mul_nonneg qp n0)
 obtain ⟨hwr,h2r₀,h5⟩:=sh.atMain (hH.trans hgh) (lt_of_not_ge hcG) (le_of_not_gt hLf) (lt_of_not_ge hw)
 have h2r:w≤2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 ·have ht:H*b=4*(K-r+w):=by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk1 2 ⟨ζ,zz,hb,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk1 3 ⟨ζ,zz,hb,trivial⟩)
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
theorem MoveAt48.charge49 {db dt:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (a:MoveAt48 db dt kind n) (pr:TerminalPointRows kind n):MoveCharge49 db dt kind n:=by
 rcases a with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,d,B,m,rfl,h⟩
 ·exact MoveCharge49.free pr
 ·exact h.charge49 pr
 ·exact h.price49 pr
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end Batch68FourthJetTCharge49

section Batch68GroupOfFourthCloseCost47
set_option linter.all false

section UnitGroupOfFourthMoveGlobal47
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "SL48" => Finset.subset_union_left
local notation "SR48" => Finset.subset_union_right
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] refund49 rebate49 Ndom
theorem native_terminal_window_move47
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:TSupport51 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root ^ (2 ^ (j-4)))
  (hdr:rationalDerivative root≠0)
  (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
  (t:Point39.Window) (range:t.bound ((2^j:ℕ):ℤ))
  (tnsp:t≠.sp)
  (hrange:t=.h512 → ((2^j:ℕ):ℤ)=512∨1024≤((2^j:ℕ):ℤ))
  (nonzero45:¬ FifthJet.Trial.Zero45 (J.map jK) (e.map jK) root) :
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  Point39.Extra53 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)):=by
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
 obtain ⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,rootPlus⟩:=ratModel_root_relations root rn
 obtain ⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let zV:=ext (planeMap B.den)
 have hHpos:0<H:=by unfold H; positivity
 have henL:eL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have dfL:(JL*eL).derivative≠0:=by
  unfold JL eL
  rw[← Polynomial.map_mul,derivative_map]
  exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have copL (x:L) (hx:(JL.rootMultiplicity x:ℤ)=1):(eL.rootMultiplicity x:ℤ)=0:=by
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have hg:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),extended_polynomial_order]
  have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap B.den))=_
   rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),extended_polynomial_order]
  rw[hx,mul_one] at hg
  have nz:(data.pointNumbers x m).secondNumerator≠0:=by rw[hg]; exact hHpos.ne'
  have h0:(data.pointNumbers x m).secondDenominator=0:=by
   exact pr.coprime_second.resolve_left nz
  rw[h0] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
 have denL:(B.den.natDegree:ℤ)=H*(eL.natDegree:ℤ):=by
  unfold eL H
  rw[dPow,natDegree_pow,natDegree_map_eq_of_injective hjK,Nat.cast_mul]
 have minY43:2*2^j+4*B.den.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree:=by
  have hj:=A.locator_height_le_6422 B bn width j J e gPow dPow
  obtain ⟨low,high,ld,_,split⟩:=native_locator_exact_split j hj
  have deg:=A.locator_degree_exact_6422 B j J e gPow dPow low high ld split
  rw[deg]
  exact le_max_left _ _
 have minY:4*B.den.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree :=
  (Nat.le_add_left _ _).trans minY43
 let Y41:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)-4*(B.den.natDegree:ℤ)
 have Y41n:0≤Y41:=by clear * - minY Y41;unfold Y41;omega
 have capsL (i:ℕ) :
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ) ≤
   8*(B.den.natDegree:ℤ)+Y41:=by
  change 4*H*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)≤_
  rw[hasseD_map,natDegree_map_eq_of_injective hjK]
  have h:=Int.ofNat_le.mpr (second_ratio_hasseD_cap41 A B j J e gPow dPow i minY)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H Y41
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 have hdeg39:eL.natDegree≤JL.natDegree:=by
  unfold eL JL
  rw[natDegree_map_eq_of_injective hjK,natDegree_map_eq_of_injective hjK]
  have dg:=(A.second_G_degree B bn width).2
  rw[gPow,dPow,natDegree_pow,natDegree_pow] at dg
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0<2 ^ j)
  clear * - dg
  omega
 obtain ⟨mode,jet,jetNZ,jetCap0,jetLocal,sel,W,Wn,capW,atW,R2,R2nz,cap20,at2⟩ :=
  FifthJet.Trial.native_certificate41 JL eL hJnL henL dfL copL root rn hr1 hdr H (B.den.natDegree:ℤ)
   Y41 hHpos denL Y41n capsL hdeg39
 obtain ⟨Wg,Wgn,capG,atG⟩ :=
  (FifthJet.Trial.native_certificate45 JL eL hJnL henL dfL copL root rn hr1 H (B.den.natDegree:ℤ)
   Y41 hHpos denL Y41n capsL hdeg39).resolve_left nonzero45
 have jetCap:H*spatialDegree jet≤FifthJet.Price mode (B.den.natDegree:ℤ)
   ((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  refine jetCap0.trans ?_
  clear * - mode Y41
  unfold Y41
  cases mode<;>simp only[FifthJet.Price]<;>omega
 have cap2:4*H*spatialDegree R2≤3*(8*(B.den.natDegree:ℤ)+
   ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
  refine cap20.trans ?_
  clear * - Y41
  unfold Y41
  omega
 let dp:=ext (planeMap pole)
 let dc:=ext (planeMap cut)
 let ds:=ext (planeMap T₀)
 let lead:=planeMap (D.gj 2)
 let sites:Finset L:=((((((terminalSupport dp ∪ (terminalSupport (ext lead) ∪ ((D.gj 2).map jK).roots.toFinset)) ∪ terminalSupport dc) ∪ terminalSupport ds) ∪ (terminalSupport Wg ∪ terminalSupport R2)) ∪ ((terminalSupport W ∪ terminalSupport zV) ∪ (terminalSupport gV ∪ terminalSupport rV))) ∪ (((terminalSupport kV ∪ terminalSupport dV) ∪ (terminalSupport yV ∪ terminalSupport log)) ∪ ((terminalSupport Rexpr ∪ terminalSupport root) ∪ (alphaThreeSites D ∪ (terminalSupport jet ∪ orderOneSites D)))))
 have hsub_ds:terminalSupport ds ⊆ sites:=((((SR48).trans SL48).trans SL48).trans SL48)
 have hdS:spatialDegree ds=(T₀.natDegree:ℤ):=by
  unfold ds
  rw[spatialDegree_extend _ _ (nzK _ tn),spatialDegree_algebraMap]
 have hsub_dp:terminalSupport dp ⊆ sites:=(((((SL48).trans SL48).trans SL48).trans SL48).trans SL48).trans SL48
 have hdP:spatialDegree dp=(pole.natDegree:ℤ):=by
  unfold dp
  rw[spatialDegree_extend _ _ (nzK _ pn),spatialDegree_algebraMap]
 have hsub_dc:terminalSupport dc ⊆ sites:=(((((((SR48).trans SL48)).trans SL48)).trans SL48)).trans SL48
 have hdC:spatialDegree dc=(cut.natDegree:ℤ):=by
  unfold dc
  rw[spatialDegree_extend _ _ (nzK _ cn),spatialDegree_algebraMap]
 have hsub_Wg:terminalSupport Wg ⊆ sites:=((((((SL48).trans SR48)).trans SL48)).trans SL48)
 have hsub_2:terminalSupport R2 ⊆ sites:=((((((SR48).trans SR48)).trans SL48)).trans SL48)
 have hsub_W:terminalSupport W ⊆ sites:=((((((SL48).trans SL48)).trans SR48)).trans SL48)
 have hsub_z:terminalSupport zV ⊆ sites:=((((((SR48).trans SL48)).trans SR48)).trans SL48)
 have hsub_g:terminalSupport gV ⊆ sites:=((((((SL48).trans SR48)).trans SR48)).trans SL48)
 have hsub_r:terminalSupport rV ⊆ sites:=((((((SR48).trans SR48)).trans SR48)).trans SL48)
 have hsub_k:terminalSupport kV ⊆ sites:=((((((SL48).trans SL48)).trans SL48)).trans SR48)
 have hsub_d:terminalSupport dV ⊆ sites:=((((((SR48).trans SL48)).trans SL48)).trans SR48)
 have hsub_y:terminalSupport yV ⊆ sites:=((((((SL48).trans SR48)).trans SL48)).trans SR48)
 have hsub_log:terminalSupport log ⊆ sites:=((((((SR48).trans SR48)).trans SL48)).trans SR48)
 have hsub_R:terminalSupport Rexpr ⊆ sites:=((((((SL48).trans SL48)).trans SR48)).trans SR48)
 have hsub_root:terminalSupport root ⊆ sites:=((((((SR48).trans SL48)).trans SR48)).trans SR48)
 have hsub_th:alphaThreeSites D ⊆ sites:=((((((SL48).trans SR48)).trans SR48)).trans SR48)
 have hsub_jet:terminalSupport jet ⊆ sites:=((((((((SL48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have hsub_one:orderOneSites D ⊆ sites:=((((((((SR48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx; simp[sites,hx]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero sites (by intro x hx;simp[sites,hx])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[extended_polynomial_order]; omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[terminal_sum_degree (ext lead) sites sa,spatialDegree_extend jK lead (nzK _ D.g2_ne_zero)]
  exact spatialDegree_algebraMap _
 have hpoint:∀ x∈sites,
   ((∀(p':ℤ) (d':Point39.Line53),Point39.Level53 p' H → Point39.Eligible53 .g p' d' →
    0≤d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (terminalDerivativeCharge j J x)
     (orderOneCredit D x) (alphaThreeCredit D x) (squarePolarAllowance D x) (refund49 D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)) ∧
   (∀(p':ℤ) (d':Point39.Line53) (C':ℤ),Point39.Level53 p' H → Point39.MixEligible62 sel p' d' C' →
    0≤d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (terminalDerivativeCharge j J x)
     (orderOneCredit D x) (alphaThreeCredit D x) (squarePolarAllowance D x) (refund49 D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W))) ∧
   (∀ (t':ℤ) (P':Point39.Weight) (Q':ℤ),0≤ Q' → Point39.Range43 t' H → (t'= -512 → (B.den.natDegree:ℤ)=0) →
    P'.V=0 → 0≤ P'.A∧0≤ P'.B∧P'.C+4*Q'≤ P'.B → Point39.Valid49 t' Point39.gSpec45 P' Q' →
   0≤P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
    (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (alphaThreeCredit D x)
    (squarePolarAllowance D x) (orderOneCredit D x) (if 0< ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*(refund49 D cut pole x:ℤ)) ∧
   (∀ (t':ℤ) (P':Point39.Weight) (Q':ℤ),0≤ Q' → Point39.Range43 t' H → (t'= -512 → (B.den.natDegree:ℤ)=0) →
    P'.V=0 → 0≤ P'.A∧0≤ P'.B∧P'.C+4*Q'≤ P'.B → Point39.Valid51 t' Point39.gSpec45 P' Q' →
   0≤P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds) (ord x gV-ord x rV+ord x dc-ord x ds)
    (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (alphaThreeCredit D x)
    (squarePolarAllowance D x) (orderOneCredit D x) (if 0< ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*((refund49 D cut pole x:ℤ)+4*ord x ds+8*ord x dp)):=by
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
    clear * - this
    omega
   rw[hord_root x] at h4b ⊢
   exact (hasse_h_four_dvd x hJnL hPn hQn hcopPQ hRn h4b).2 hJ0
  have hh_pole:(data.pointNumbers x m).secondNumerator=0 → ord x root = -1 →
    -1≤ord x Rexpr - |ord x root|:=by
   intro hG0 hb
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    clear * - this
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
    clear * - this
    omega
   rw[hord_root x] at hbpos hbmod1 ⊢
   exact hasse_h_simple_J_mod1 x hJnL hPn hQn hcopPQ hRn hJ1 hbpos hbmod1
  have jloc:FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) ((H*ord x log)/H) (ord x jet):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
   exact (jetLocal x).1
  have poleJ:0<(data.pointNumbers x m).secondDenominator → 0≤ord x jet:=by
   intro hx
   apply (jetLocal x).2
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),extended_polynomial_order]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear * - ht; omega
   rw[ht',mul_zero] at he
   exact hx.ne' he
  have gloc:FifthJet.Trial.Table45 ((data.pointNumbers x m).secondNumerator/H)
    ((data.pointNumbers x m).secondDenominator/H) (ord x root) (ord x (root+1)) (ord x Wg):=by
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),extended_polynomial_order]
   rw[hJmult,he,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
   exact atG x
  have lowg:min 0 (ord x root)≤ord x (root+1):=by
   rw[min_comm]
   have hv:=(FifthJet.finite x).add rn one_ne_zero hr1
   rw[FifthJet.Trial.one_zero] at hv
   exact hv
  have wloc:FifthJet.Trial.Higher42 sel ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) (ord x W):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   exact (atW x).1
  have strongPole:sel=.psi → (data.pointNumbers x m).secondNumerator/H=0 →
    0<(data.pointNumbers x m).secondDenominator → min 0 (ord x root)≤ord x W:=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   intro hsel hz0 hpole
   refine (atW x).2 hsel hz0 ?_
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),extended_polynomial_order]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear * - ht; omega
   rw[ht',mul_zero] at he
   exact hpole.ne' he
  have tloc (hm:mode≠.z) (hk:sel=.skip) :
    FifthJet.Trial.Skip41 ((data.pointNumbers x m).secondNumerator/H)
     (ord x root) (ord x (root+1)) (ord x R2):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   exact at2 hm hk x
  have hnearAll:0<(data.pointNumbers x m).secondNumerator →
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
     (4≤ν → 3≤ord x Rexpr - |ord x root|) ∧
     FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet) ∧
     FifthJet.Trial.Higher42 sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W) ∧
     FifthJet.Trial.Table45 ((data.pointNumbers x m).secondNumerator/H)
       ((data.pointNumbers x m).secondDenominator/H) (ord x root) ν (ord x Wg) ∧
     (mode≠.z → sel=.skip → FifthJet.Trial.Skip41 ((data.pointNumbers x m).secondNumerator/H)
       (ord x root) ν (ord x R2)):=by
   intro hGpos hLF hLS
   have hz0:(data.pointNumbers x m).secondDenominator=0:=by
    exact pr.coprime_second.resolve_left hGpos.ne'
   obtain ⟨hb0,hνpos,hHν⟩ :=
    wall1_fourth_error_near data j level e en dPow C₄ root cPow ratioPow rn hr1 x m hz0 hLF hLS
   have hνpos':0<(P+Q).rootMultiplicity x:=hνpos
   refine ⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast hνpos',hHν, ?_, ?_, ?_, ?_⟩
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
   ·rw[rootPlus hr1 x hb0] at jloc wloc gloc
    refine ⟨jloc,wloc,gloc,?_⟩
    intro hm hk
    have h:=tloc hm hk
    rw[rootPlus hr1 x hb0] at h
    exact h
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
     (4≤ν → 3≤ord x Rexpr - |ord x root|) ∧
     FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet) ∧
     FifthJet.Trial.Higher42 sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W):=by
   intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,ww,jj,_⟩:=hnearAll a b c
   exact ⟨w,z,wt,jt,yt,xt,uv,ww,jj⟩
  have one:=one_le_allowance_6436 (D:=D) x
  have one0:0≤orderOneCredit D x:=by unfold orderOneCredit; split<;>decide
  have hs:=data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
  rw[hδ_eq] at one
  rw[hδ_eq,hv_eq] at hs
  have zd:t=.sp → (data.pointNumbers x m).secondDenominator=0 :=
   fun h => (tnsp h).elim
  constructor
  ·constructor
   ·intro p' d' lev eligible
    have valid:=eligible.2.2.2
    have ne:(.g:Point39.Mode53)≠.even:=by decide
    rw[ite_eq_right ne] at valid
    have direct:=data.direct53 p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
    have ticket:=data.ticket53 p2 q2 r2 cut pole x atSite pr bn qn direct
    obtain ⟨hH,h16,_,_⟩:=H_properties j level
    have value:= (moved x m kind atSite pr).local53 (m:=.g) (S:=ord x Wg) pr
     one0 one (fun eq => zero_site47 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
     hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
     (Point39.condense45 gloc lowg) (fun _ => hh_pole) (fun h=>by cases h)
     (by
      intro h1 h2 h3
      obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
      exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
     lev valid
    unfold Point39.Line53.atSite at value
    exact value
   ·intro p' d' C' lev eligible
    have valid:=eligible.2.2.2
    have direct:=data.direct53 p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
    have ticket:=data.ticket53 p2 q2 r2 cut pole x atSite pr bn qn direct
    obtain ⟨hH,h16,_,_⟩:=H_properties j level
    have value:= (moved x m kind atSite pr).localMix62 (sel:=sel) (S:=ord x Wg) pr
     one0 one (fun eq => zero_site47 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
     hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
     (Point39.condense45 gloc lowg) hh_pole (Point39.infoMix62 wloc.forget strongPole)
     (by
      intro h1 h2 h3
      obtain ⟨w,z,wt,jt,yt,xt,uv,_,aux1,fresh,_⟩:=hnearAll h1 h2 h3
      exact ⟨w,z,wt,jt,yt,xt,uv,fresh,Point39.infoMix62 aux1 strongPole⟩)
     lev valid
    unfold Point39.Line53.atSite at value
    exact value
  constructor
  ·intro t' P' Q' qp rg sp vz plus val
   have zv:t'= -512 → (data.pointNumbers x m).secondDenominator=0:=by
    intro h
    exact extended_constant_zero_6436 x B.den (by exact_mod_cast sp h)
   refine (moved x m kind atSite pr).old.charge49 pr j level (ord x root) (H*ord x log)
    (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t' (orderOneCredit D x)
    (ord x jet) (ord x Wg) P' vz Q' qp val plus rg one0 one (fun eq => zero_site47 (eq ▸ atSite)) hs zv hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
    hh_lo hh_unit hh_4 hh_mod1 (Point39.condense45 gloc lowg) ?_ (refund49 D cut pole x:ℤ) (Int.natCast_nonneg _) (data.paypoint49 p2 q2 r2 cut pole x atSite pr)
   intro h1 h2 h3
   obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
   exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩
  intro t' P' Q' qp rg sp vz plus val
  have zv:t'= -512 → (data.pointNumbers x m).secondDenominator=0:=by
   intro h
   exact extended_constant_zero_6436 x B.den (by exact_mod_cast sp h)
  refine (moved x m kind atSite pr).charge pr j level (ord x root) (H*ord x log)
   (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t' (orderOneCredit D x)
   (ord x jet) (ord x Wg) P' vz Q' qp val plus rg one0 one (fun eq => zero_site47 (eq ▸ atSite)) hs zv hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
   hh_lo hh_unit hh_4 hh_mod1 (Point39.condense45 gloc lowg) ?_ (refund49 D cut pole x:ℤ) (Int.natCast_nonneg _) (data.paypoint49 p2 q2 r2 cut pole x atSite pr)
   (data.paypointBoost51 p2 q2 r2 cut pole x atSite pr bn (moved x m kind atSite pr).old)
  intro h1 h2 h3
  obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
  exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩
 have hone_sum:=sum_one_credit D sites hsub_one
 have hth_sum:=sum_three_credit D cap sites hsub_th
 have hlow_sum:=sum_allowance_le D sites
 have hc_cap:=second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
 have hR_cap:=native_hasseR_global_divisor_cap A B j J e Jn gPow dPow root rn hRn sites hsub_R hsub_root
 have hlog_deg:spatialDegree log ≤ -1:=terminal_log_degree rn hdr
 have hlog_le0:H*spatialDegree log ≤ -H:=by nlinarith only[hlog_deg,hHpos]
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=wall1_global_degrees data bn qn q2 width
 have hsum_R_mul :
   4*(H*(∑ x∈sites,ord x Rexpr - ∑ x∈sites, |ord x root|)) ≤
    8*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[← Finset.sum_sub_distrib]
  simpa only [mul_assoc] using hR_cap
 have hdZ:spatialDegree zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[spatialDegree_extend _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
 have hroot_sum :
   H*spatialDegree root=4*((B.den.natDegree:ℤ)+spatialDegree kV -
    (2*spatialDegree dV+spatialDegree yV)+(spatialDegree gV-spatialDegree rV)):=by
  have hx:∀ x∈sites,H*ord x root=4*(ord x zV+ord x kV -
    (2*ord x dV+ord x yV)+(ord x gV-ord x rV)):=by
   intro x _
   obtain ⟨kind,site⟩:=exists_terminalSiteAt D cap x
   obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
   exact wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have eq:=Finset.sum_congr (rfl:sites=sites) hx
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
   terminal_sum_degree root sites hsub_root,terminal_sum_degree zV sites hsub_z,hdZ,
   terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,
   terminal_sum_degree gV sites hsub_g,terminal_sum_degree yV sites hsub_y,
   terminal_sum_degree rV sites hsub_r] using eq
 have numL:H*(JL.natDegree:ℤ)=524288+(B.den.natDegree:ℤ):=by
  have dg:=(A.second_G_degree B bn width).2
  rw[gPow,natDegree_pow] at dg
  unfold H JL
  rw[natDegree_map_eq_of_injective hjK]
  exact_mod_cast dg
 let U:ℤ:=spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 have heq:H*(spatialDegree root-4*((JL.natDegree:ℤ)-(eL.natDegree:ℤ))) =
   8*(B.den.natDegree:ℤ)+2*spatialDegree (nativeDeterminantValue p q r)-4*U-4*spatialDegree R:=by
  unfold U
  unfold kV dV yV gV rV at hroot_sum
  linarith only[hroot_sum,numL,denL,hdK,hdD,hdR,hdY,hdG]
 rw[heq] at capG
 rw[mul_assoc] at capG
 have num43:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B bn width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have caps44:=B6444Jet.caps52 A B j J e Jn en gPow dPow num43 sites
 have min43:4*(B.den.natDegree:ℤ)+2*H≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold H
  rw[add_comm]
  exact_mod_cast minY43
 have additional:=Point39.beginG53 t (cut.natDegree:ℤ) (pole.natDegree:ℤ) (rebate49 D cut pole:ℤ) (T₀.natDegree:ℤ) H (spatialDegree R) (B.den.natDegree:ℤ)
   (spatialDegree (nativeDeterminantValue p q r)) U ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ hdK hc_cap hlog_le0 hsum_R_mul hlow_sum
   capG range min43
   (fun t' P' Q' qp rg sp vz plus val => by
    have sum43:=Finset.sum_le_sum (fun x hx => (hpoint x hx).2.1 t' P' Q' qp rg sp vz plus val)
    simp only[Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
     terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
     terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,terminal_sum_degree dc sites hsub_dc,hdC,terminal_sum_degree dp sites hsub_dp,hdP,
     hone_sum,hth_sum,hdZ] at sum43
    rw[hdG,hdY,hdR,hdD] at sum43
    have rec49:(∑x∈sites,(refund49 D cut pole x:ℤ))≤(rebate49 D cut pole:ℤ):=by
     exact_mod_cast refund49_sum D cut pole sites
    exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left rec49 qp) _))
   (fun t' P' Q' qp rg sp vz plus val => by
    have sum43:=Finset.sum_le_sum (fun x hx => (hpoint x hx).2.2 t' P' Q' qp rg sp vz plus val)
    simp only[Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
     terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
     terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,terminal_sum_degree dc sites hsub_dc,hdC,terminal_sum_degree dp sites hsub_dp,hdP,terminal_sum_degree ds sites hsub_ds,hdS,
     hone_sum,hth_sum,hdZ] at sum43
    rw[hdG,hdY,hdR,hdD] at sum43
    have rec49:(∑x∈sites,(refund49 D cut pole x:ℤ))≤(rebate49 D cut pole:ℤ):=by
     exact_mod_cast refund49_sum D cut pole sites
    have grow:=add_le_add_left (add_le_add_left rec49 (4*(T₀.natDegree:ℤ))) (8*(pole.natDegree:ℤ))
    exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left grow qp) _))
 dsimp only
 obtain ⟨mn,dz,dy,dc'⟩:=sourceParts53 A B bn width j J e gPow dPow sites
 have caps:=B6444Jet.joint53 A B j J e Jn en gPow dPow num43 sites
 have rec49:(∑x∈sites,(refund49 D cut pole x:ℤ))≤(rebate49 D cut pole:ℤ):=by
  exact_mod_cast refund49_sum D cut pole sites
 have claim:=Point39.aggregateMix62 (sel:=sel) (W:=H*spatialDegree W) (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=spatialDegree R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=(((D.gj 2).natDegree:ℤ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ))) (S:=H*spatialDegree Wg) caps (by positivity) mn hc_cap hsum_R_mul dz dy dc'
  (dvd_mul_right _ _) hdK hlow_sum rec49 hlog_le0 (by
  simp only[Point39.Fee53]
  have cast:=(Int.cast_le (R:=ℚ)).mpr capG
  unfold Y41 at cast
  push_cast at cast ⊢
  exact cast) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1.1 p' d' lev eligible)
   simp only[Point39.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,terminal_sum_degree dc sites hsub_dc,
    hdC,terminal_sum_degree dp sites hsub_dp,hdP,terminal_sum_degree ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   rw[heq,mul_assoc] at capW
   have cast:=(Int.cast_le (R:=ℚ)).mpr capW
   unfold Y41 at cast
   cases sel <;> simp only[FifthJet.Trial.price42,Point39.MixFee62] at cast ⊢ <;>
    push_cast at cast ⊢ <;> exact cast) (by
   intro p' d' C' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1.2 p' d' C' lev eligible)
   simp only[Point39.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,terminal_sum_degree W sites hsub_W,terminal_sum_degree dc sites hsub_dc,
    hdC,terminal_sum_degree dp sites hsub_dp,hdP,terminal_sum_degree ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total)
 rcases additional with ⟨h16,early⟩|⟨lo,guard⟩
 ·left
  rw[show min H 2048=16 by omega] at claim
  unfold U at early claim
  push_cast at early claim ⊢
  exact ⟨early,claim⟩
 have levels:=(Point39.choose53 j H rfl lo).1
 right
 unfold U at claim guard
 push_cast at claim guard ⊢
 refine ⟨.g,min H 2048,by decide,levels,(fun _=>⟨guard,claim⟩),?_⟩
 obtain ⟨_,j',c',x',S',_,band,fee,total,_⟩:=claim
 exact ⟨j',c',x',S',band,fee,total⟩
end GlobalBridge
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 210000
open Polynomial
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
def TOrd47 (x:F) (a:E) (d:ℤ):Prop:=a≠0 → d≤ ord x a
namespace TOrd47
variable {x:F} {a b v:FractionRing F[X]} {m n:ℤ}
theorem mk {d:ℤ} (h:a=0∨d≤ ord x a):TOrd47 x a d :=
 fun hn=>h.resolve_left hn
theorem ws (h:TOrd47 x a m):a=0∨m≤ ord x a:=or_iff_not_imp_left.mpr h
theorem here (x:F) (a:E):TOrd47 x a (ord x a):=fun _=>le_rfl
theorem we (h:TOrd47 x a m) (l:n≤ m):TOrd47 x a n:=fun hn=>l.trans (h hn)
theorem mul (ha:TOrd47 x a m) (hb:TOrd47 x b n):TOrd47 x (a*b) (m+n):=by
 intro hn
 obtain ⟨an,bn⟩:=mul_ne_zero_iff.mp hn
 rw[ord_mul x an bn]
 exact add_le_add (ha an) (hb bn)
theorem add (ha:TOrd47 x a m) (hb:TOrd47 x b n):TOrd47 x (a+b) (min m n) :=
 fun hn=>general_ord_add_lower x hn ha.ws hb.ws
theorem pow (h:TOrd47 x a m) (i:ℕ) (z:i≠0:=by decide):TOrd47 x (a^i) (i*m):=by
 intro hn
 have an:a≠0:=by intro az;rw[az,zero_pow z] at hn;exact hn rfl
 rw[ord_pow x an]
 exact mul_le_mul_of_nonneg_left (h an) (by positivity)
theorem root (h:TOrd47 x a m) (e:rationalDerivative a=b^2):TOrd47 x b (m/2) :=
 mk (terminal_wronskian_order_bound x e _ h.ws)
theorem quotient (h:TOrd47 x a m) (bn:b≠0):TOrd47 x (a/b) (m-ord x b):=by
 intro hn
 have an:a≠0:=by intro z; rw[z,zero_div] at hn;exact hn rfl
 rw[ord_div x an bn]
 have :=h an; omega
theorem numerator (h:TOrd47 x (a^2*v) n) (ha:TOrd47 x a m)
  {r:ℤ} (d:0≤ r) (pr:0< r → v≠0∧ord x v= -r) (ar:n≤2*m) :
  TOrd47 x a ((r+n+1)/2):=by
 intro an
 rcases eq_or_lt_of_le d with z|p
 ·have :=ha an
  omega
 obtain ⟨vn,ov⟩:=pr p
 have e:=h (mul_ne_zero (pow_ne_zero _ an) vn)
 rw[ord_mul x (pow_ne_zero _ an) vn,ord_pow x an,ov] at e
 omega
end TOrd47
end
section
open Polynomial
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
section
structure TWr47 (x:F) (a b c p q r: E) (d B m:ℤ):Prop where
 p0:TOrd47 x p (max (2*d+d%2) ((m+3*d+d%2+max (d%2) B+1)/2))
 q0:3*d+d%2≤ ord x q
 r0:TOrd47 x r (max (d+d%2) ((m+d+d%2+max (d%2) B+1)/2))
 p1:TOrd47 x p ((ord x a+max (d%2) B)/2)
 q1:m+5*d+2*(d%2)≤2*ord x q
 r1:TOrd47 x r ((ord x b+max (d%2) B)/2)
theorem twr47 (x:F) {a b c p q r v m₂ m₁ m₀: E} (qn:q≠0)
  {d B m:ℤ} (dp:1≤ d) (b0:0≤ B) (b1:B≤1)
  (fa:4*d+d%2≤ ord x a) (fb:2*d+d%2≤ ord x b) (fc:TOrd47 x c (max (d%2) B))
  (f₂:TOrd47 x m₂ (3*d+d%2)) (f₁:TOrd47 x m₁ (d+d%2)) (f₀:TOrd47 x m₀ 0)
  (m0:0≤ m) (mv:0< m → v≠0∧ord x v= -m)
  (pd:rationalDerivative (a*c)=p^2) (qd:rationalDerivative (a*b)=q^2)
  (rd:rationalDerivative (b*c)=r^2)
  (pv:p^2*v=a*m₀+c*m₂) (qv:q^2*v=a*m₁+b*m₂) (rv:r^2*v=b*m₀+c*m₁) :
  TWr47 x a b c p q r d B m:=by
 have oa:=TOrd47.here x a
 have ob:=TOrd47.here x b
 have ap:=(oa.mul fc).root pd
 have aq:=((oa.mul ob).root qd) qn
 have ar:=(ob.mul fc).root rd
 have ha:=oa.we fa
 have hb:=ob.we fb
 have ep:TOrd47 x (p^2*v) (3*d+d%2+max (d%2) B):=by
  rw[pv]
  exact ((ha.mul f₀).add (fc.mul f₂)).we (by omega)
 have eq:TOrd47 x (q^2*v) (5*d+2*(d%2)):=by
  rw[qv]
  exact ((ha.mul f₁).add (hb.mul f₂)).we (by omega)
 have er:TOrd47 x (r^2*v) (d+d%2+max (d%2) B):=by
  rw[rv]
  exact ((hb.mul f₀).add (fc.mul f₁)).we (by omega)
 have a0:TOrd47 x p (2*d+d%2):=ap.we (by omega)
 have q0:3*d+d%2≤ ord x q:=by omega
 have b2:TOrd47 x r (d+d%2):=ar.we (by omega)
 have cp:=ep.numerator a0 m0 mv (by omega)
 have cq:=eq.numerator ((TOrd47.here x q).we q0) m0 mv (by omega) qn
 have cr:=er.numerator b2 m0 mv (by omega)
 refine ⟨?_,q0,?_,ap,by omega,ar⟩
 ·intro hn
  have :=cp hn
  exact max_le (a0 hn) (by omega)
 ·intro hn
  have :=cr hn
  exact max_le (b2 hn) (by omega)
theorem TWr47.det {x:F} {a b c p q r M k: E} {d B m:ℤ} (h:TWr47 x a b c p q r d B m)
  (qn:q≠0) (Mn:M≠0) (kn:k≠0) (eq:M^2*k=p^2+q*r) (b1:B≤1) :
  4*d+2*(d%2)≤ ord x k+2*ord x M∧m+3*d+d%2+B≤ ord x k+2*ord x M ∧
  min (ord x a-1+max (d%2) B) (ord x q+(ord x b+max (d%2) B)/2)≤ ord x k+2*ord x M:=by
 have f (u:ℤ) (pc:p≠0 → u≤2*ord x p) (rc:r≠0 → u≤ ord x q+ord x r) :
   u≤ ord x k+2*ord x M:=by
  have :=terminal_determinant_order_lower x qn Mn kn eq u
   (or_iff_not_imp_left.mpr pc) (or_iff_not_imp_left.mpr rc)
  omega
 have q0:=h.q0
 have q1:=h.q1
 refine ⟨f _ ?_ ?_,f _ ?_ ?_,f _ ?_ ?_⟩
 ·intro hn;have :=h.p0 hn;omega
 ·intro hn;have :=h.r0 hn;omega
 ·intro hn;have :=h.p0 hn;omega
 ·intro hn;have :=h.r0 hn;omega
 ·intro hn;have :=h.p1 hn;omega
 ·intro hn;have :=h.r1 hn;omega
end
section
theorem TWr47.shift {x:F} {a b c p q r M v U: E} {d B m:ℤ} (h:TWr47 x a b c p q r d B m)
  (Mn:M≠0) (Un:U≠0) (eq:U=(r+q*v^2)/M^2)
  (vo:TOrd47 x v (-m)) :
  -ord x U≤ max (-d-d%2) (2*m-ord x q)+2*ord x M:=by
 have z:=((h.r0.add ((TOrd47.here x q).mul (vo.pow 2))).quotient (pow_ne_zero 2 Mn))
 rw[←eq,ord_pow x Mn] at z
 have :=z Un
 omega
private theorem odd_scaled_quotient (x:F) {a p q:E}
  (an:a≠0) (qn:q≠0) {v:ℤ}
  (pad:p=0∨v≤ ord x p) :
  rationalOdd (a*p/q)=0∨(ord x a+v-ord x q)/2≤ ord x (rationalOdd (a*p/q)):=by
 apply alpha_odd_order_regular
 by_cases pz:p=0
 ·exact Or.inl (by rw[pz,mul_zero,zero_div])
 rw[ord_div x (mul_ne_zero an pz) qn,ord_mul x an pz]
 exact Or.inr (by have h:=pad.resolve_left pz; omega)
private theorem odd_contact (x:F) (u:E) (h:ℤ)
  (reg:rationalDerivative u=0∨2*h≤ ord x (rationalDerivative u)) :
  rationalOdd u=0∨h≤ ord x (rationalOdd u):=by
 by_cases z:rationalOdd u=0
 ·exact Or.inl z
 have dn:rationalDerivative u≠0:=pow_ne_zero _ z
 have e:=reg.resolve_left dn
 change 2*h≤ ord x ((rationalOdd u)^2) at e
 rw[ord_pow x z] at e
 change 2*h≤2*ord x (rationalOdd u) at e
 exact Or.inr (by omega)
theorem TWr47.middle {x:F} {a b c p q r g R M gamma P v: E} {d B m:ℤ}
  (h:TWr47 x a b c p q r d B m)
  (bn:b≠0) (qn:q≠0) (Mn:M≠0) (gn:g≠0) (γn:gamma≠0)
  (Rn:R≠0) (pn:P≠0) (γ0:ord x gamma=0)
  (bEq:rationalOdd (b*v)=rationalOdd (b*p/q)+gamma*M*R/g*P)
  (bD:TOrd47 x (rationalDerivative (b*v)) (d+d%2)) :
  ord x g-ord x M-ord x R+min ((d+1)/2)
   ((ord x b+max (2*d) ((m+3*d+2*(d%2)+1)/2)-ord x q)/2)≤ ord x P:=by
 let term:=gamma*M*R/g*P
 have termN:term≠0:=mul_ne_zero
  (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn
 have left:=odd_contact x (b*v) ((d+1)/2) (bD.we (by omega)).ws
 have right:=odd_scaled_quotient x bn qn (h.p0.we
  (show max (2*d) ((m+3*d+2*(d%2)+1)/2)≤_ from by omega)).ws
 have sum:term=rationalOdd (b*v)+rationalOdd (b*p/q):=by
  have bb:rationalOdd (b*v)=rationalOdd (b*p/q)+term:=bEq
  rw[bb,add_comm (rationalOdd (b*p/q)) term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have z:=general_ord_add_lower x (sum ▸ termN) left right
 rw[←sum] at z
 unfold term at z
 rw[ord_mul x (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn,
  ord_div x (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn,
  ord_mul x (mul_ne_zero γn Mn) Rn,ord_mul x γn Mn,γ0,zero_add] at z
 omega
end
section
theorem t_slope47 (x:F) {a b c v M gamma Y₁ U H g R: E}
  (an:a≠0) (Mn:M≠0) (γn:gamma≠0) (γ0:ord x gamma=0) (yn:Y₁≠0)
  (Un:U≠0) (gn:g≠0)
  (slope:H=gamma^4*a*M^3*Y₁*U^4)
  (form:H=a*v^4+b*v^2+c) (re:R=g*U)
  {m k:ℤ} (vo:TOrd47 x v (-m)) (co:TOrd47 x c k) :
  4*(ord x g-ord x R)≤ord x Y₁ +
   max (ord x a+3*ord x M-k)
    (max (4*m+3*ord x M) (2*m+ord x a+3*ord x M-ord x b)):=by
 have hn:H≠0:=slope.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (pow_ne_zero 4 γn) an) (pow_ne_zero 3 Mn)) yn) (pow_ne_zero 4 Un)
 have f:=(((TOrd47.here x a).mul (vo.pow 4)).add
  ((TOrd47.here x b).mul (vo.pow 2))).add co
 rw[←form] at f
 have l:=f hn
 rw[slope,ord_mul x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γn) an)
  (pow_ne_zero 3 Mn)) yn) (pow_ne_zero 4 Un),
  ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γn) an) (pow_ne_zero 3 Mn)) yn,
  ord_mul x (mul_ne_zero (pow_ne_zero 4 γn) an) (pow_ne_zero 3 Mn),
  ord_mul x (pow_ne_zero 4 γn) an,ord_pow x γn,ord_pow x Mn,ord_pow x Un,γ0] at l
 rw[re,ord_mul x gn Un]
 omega
end
end
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
open B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47 B6407ExteriorNative
open B6407ExteriorHasse
attribute [local irreducible] Ndom
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
structure TInput47 (D:KerD45Data) (t:K[X]):Prop where
 tn:t≠0
 charges:t^3∣Mi D 2∧t∣Mi D 1∧∃A B:K[X],D.gj 2=t^4*A∧D.gj 1=t^2*B∧t∣t.derivative*A ∧
  t∣t.derivative*B∧t∣t.derivative*D.gj 0
 clear:∀i,2≤ D.k i→ t.eval (BinaryIRSProfile.domain i)≠0
namespace TInput47
variable {t:K[X]} (f:TInput47 D t)
theorem at_node {i:I} (hi:D.k i=1) {x:L} (xi:x=jK (BinaryIRSProfile.domain i))
  (d:0< ord x (ext (planeMap t))) (f:TInput47 D t) :
  TOrd47 x (ext (planeMap (D.gj 0))) 1:=by
 rw[xi,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at d
 have tx: t.eval (BinaryIRSProfile.domain i)=0:=
  (rootMultiplicity_pos f.tn).mp (by omega)
 obtain ⟨_,_,a,b,ea,eb,_⟩:=f.charges
 have h:=native_shifted_slope_contact (D:=D) i
 rw[hi,show 2*1-1=1 by decide,pow_one,native_quartic_at_scalar,ea,eb] at h
 have e:=(dvd_iff_isRoot.mp h)
 simp only[IsRoot,eval_add,eval_mul,eval_pow,tx,zero_pow (by decide:(4:ℕ)≠0),
  zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
 intro ne
 have nn:D.gj 0≠0:=by intro z; rw[z,map_zero,map_zero] at ne; exact ne rfl
 have one:=(rootMultiplicity_pos nn).mpr e
 rw[xi,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
 omega
theorem at_site {x:L} {kind:TerminalSiteKind} (site:TerminalSiteAt D x kind)
  (d:0< ord x (ext (planeMap t))) (f:TInput47 D t) :
  kind.isNode=kind.lowAllowance∧kind.threeCredit=0 ∧
  ∃ B:ℤ,0≤ B∧B≤ kind.lowAllowance∧(kind=.one → B=1) ∧
   TOrd47 x (ext (planeMap (D.gj 0))) B:=by
 have nh (i:I) (xi:x=jK (BinaryIRSProfile.domain i)) (hk:2≤ D.k i):False:=by
  rw[xi,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at d
  exact f.clear i hk ((rootMultiplicity_pos f.tn).mp (by omega))
 have c0:TOrd47 x (ext (planeMap (D.gj 0))) 0 :=
  fun _=>by rw[extended_polynomial_order]; positivity
 cases site with
 | high i xi hi _ => exact (nh i xi hi.ge).elim
 | exception i xi ex => exact (nh i xi ex.1.ge).elim
 | three i xi hi => exact (nh i xi (by omega)).elim
 | one i xi hi => exact ⟨rfl,rfl,1,by decide,by decide,fun _=>rfl,f.at_node hi xi d⟩
 | zero i xi hi => exact ⟨rfl,rfl,0,by decide,by decide,by simp,c0⟩
 | exterior h => exact ⟨rfl,rfl,0,by decide,by decide,by simp,c0⟩
end TInput47
end
namespace TInput47
section
theorem nz {u:K[X]} (pn:u≠0):planeMap u≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr pn
theorem nzL {u:K[X]} (pn:u≠0):ext (planeMap u)≠0 :=
 (_root_.map_ne_zero ext).mpr (nz pn)
theorem nL:ext (planeMap Ndom)≠0:=nzL (fun z=>by
 have h:=locator_degree
 rw[z,natDegree_zero] at h
 omega)
theorem wrD (D:KerD45Data) (i j:Fin 3) (z:K[X]) (e:z^2=(D.gj i*D.gj j).derivative) :
  rationalDerivative (ext (planeMap (D.gj i))*ext (planeMap (D.gj j)))=ext (planeMap z)^2:=by
 rw[←map_mul,←map_mul,rationalDerivative_extend,rationalDerivative_algebraMap,
  ←e,map_pow,map_pow]
theorem wrV (s:KerD45Syzygy D) (i j:Fin 3) (z:K[X]) (e:z^2=(D.gj i*D.gj j).derivative) :
  ext (planeMap z)^2*ext (planeValue s)=
   ext (planeMap (D.gj i))*ext (planeMap (Mi D j))+
   ext (planeMap (D.gj j))*ext (planeMap (Mi D i)):=by
 have h:=congrArg ext (native_plane_wronskian_product s i j)
 rw[←e] at h
 simpa only [Mi,map_add,map_mul,map_pow] using h
noncomputable def mpole (x:L) (v:EL):ℤ:=max 0 (-ord x v)
theorem mreg (x:L) (v:EL):TOrd47 x v (-mpole x v):=by
 intro vn
 unfold mpole
 omega
theorem mp (x:L) (v:EL) (pos:0< mpole x v):v≠0∧ord x v= -mpole x v:=by
 unfold mpole at pos ⊢
 refine ⟨?_,by omega⟩
 intro z
 rw[z,general_ord_zero] at pos
 omega
theorem wr47 {t:K[X]} (f:TInput47 D t) (s:KerD45Syzygy D) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L) (B:ℤ)
  (dp:0< ord x (ext (planeMap t))) (b0:0≤ B) (b1:B≤1)
  (fb:TOrd47 x (ext (planeMap (D.gj 0))) B) :
  let d:=ord x (ext (planeMap t))
  4*d+d%2≤ ord x (ext (planeMap (D.gj 2))) ∧
  2*d+d%2≤ ord x (ext (planeMap (D.gj 1))) ∧
  TOrd47 x (ext (planeMap (D.gj 0))) (max (d%2) B) ∧
  TOrd47 x (rationalDerivative (ext (planeMap (D.gj 1))*ext (planeValue s))) (d+d%2) ∧
  TWr47 x (ext (planeMap (D.gj 2))) (ext (planeMap (D.gj 1))) (ext (planeMap (D.gj 0)))
   (ext (planeMap p)) (ext (planeMap q)) (ext (planeMap r)) d B (mpole x (ext (planeValue s))):=by
 intro d
 obtain ⟨fa,fb',fc,fd,fe⟩:=tval47 x f.tn D.g2_ne_zero bn
  (miEven47 D x 2) (miEven47 D x 1) f.charges
 have mul {u:K[X]} {n:ℤ} (h:u=0∨n≤ ord x (ext (planeMap u))):TOrd47 x (ext (planeMap u)) n:=by
  intro hn
  exact h.resolve_left (by intro z;rw[z,map_zero,map_zero] at hn;exact hn rfl)
 have f0:TOrd47 x (ext (planeMap (D.gj 0))) (max (d%2) B):=fun hn=>max_le (mul fc hn) (fb hn)
 refine ⟨fa,fb',f0,?_,?_⟩
 ·rw[←map_mul,rationalDerivative_extend,native_plane_coefficient_derivative]
  exact mul fe
 ·exact twr47 x (nzL qn) dp b0 b1 fa fb' f0 (mul fd) (mul fe)
   (fun _=>by rw[extended_polynomial_order]; positivity) (le_max_left _ _) (mp x _)
   (wrD D 2 0 p p2) (wrD D 2 1 q q2) (wrD D 1 0 r r2)
   (wrV s 2 0 p p2) (wrV s 2 1 q q2) (wrV s 1 0 r r2)
end
section
theorem price {t:K[X]} (f:TInput47 D t) (data:A.TerminalData B r) (p0:s.P0≠0)
  (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L) (m:ℤ) (kind:TerminalSiteKind)
  (site:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)) :
  TMove51 0 (2*ord x (ext (planeMap t))) (ord x (ext (planeMap t))) kind (data.pointNumbers x m):=by
 let d:=ord x (ext (planeMap t))
 have dn:0≤ d:=by unfold d; rw[extended_polynomial_order]; positivity
 rcases eq_or_lt_of_le dn with dz|dp
 ·unfold d at dz
  rw[←dz]
  exact .inl ⟨rfl,mul_zero 2,rfl⟩
 obtain ⟨low,three,l,l0,li,one,cl⟩:=f.at_site site dp
 have l1:l≤1:=li.trans (by cases kind<;>decide)
 obtain ⟨aa,bb,cc,bd,h⟩:=f.wr47 s bn qn p2 q2 r2 x l dp l0 l1 cl
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let c:=ext (planeMap (D.gj 0))
 let q₀:=ext (planeMap q)
 let p₀:=ext (planeMap p)
 let r₀:=ext (planeMap r)
 let v:=ext (planeValue s)
 let k:=ext (nativeDeterminantValue p q r)
 let M:=ext (planeMap Ndom)
 let γ:=ext (planeMap (C A.gamma))
 let Y₁:=ext (planeMap (alphaY (C A.eta) B.num B.den))
 let U:=ext data.direction
 let H:=ext ((D.f1.map planeMap).eval (planeValue s))
 let n:=data.pointNumbers x m
 have Mn:M≠0:=nL
 have qn':q₀≠0:=nzL qn
 have kn:k≠0:=(_root_.map_ne_zero ext).mpr data.det_ne
 have kn':M^2*k=p₀^2+q₀*r₀:=by
  unfold k nativeDeterminantValue
  rw[map_div₀,map_add,map_pow,map_mul,map_pow]
  exact mul_div_cancel₀ _ (pow_ne_zero _ Mn)
 have me:ord x M=kind.lowAllowance:=site.site_values.1.trans low
 obtain ⟨k0,km,ka⟩:=h.det qn' Mn kn kn' l1
 have ke:ord x k=2*n.determinantRoot:=pr.det_eq
 have γn:γ≠0:=nzL (C_ne_zero.mpr A.gamma_ne)
 have γz:ord x γ=0:=extended_constant_order x _
 have un:U≠0:=(_root_.map_ne_zero ext).mpr data.direction_ne
 have gn:ext (planeMap (A.secondG B))≠0:=nzL data.secondG_ne
 have yn:Y₁≠0:=nzL (alphaY_separable B.coprime).ne_zero
 have sl:H=γ^4*a*M^3*Y₁*U^4:=by
  simpa only [H,γ,a,M,Y₁,U,map_mul,map_pow] using congrArg ext data.slope_eq
 have form:H=a*v^4+b*v^2+c:=by
  unfold H
  rw[(mapped_native_contact_forms s).1]
  simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
  rfl
 have re:ext R=ext (planeMap (A.secondG B))*U:=by simpa only [U,map_mul] using congrArg ext data.R_eq
 have sp:=t_slope47 x (nzL D.g2_ne_zero) Mn γn γz yn un gn sl form re (mreg x v) cc
 have sh:=(native_shifted_quotient_nonzero s p0 q r q2 r2)
 have us:=h.shift Mn ((_root_.map_ne_zero ext).mpr sh) (by
  simp only[nativeShiftedQuotient,M,v,map_div₀,map_add,map_mul,map_pow]) (mreg x v)
 have pn:A.P≠0:=by
  intro z
  have eq:=A.cross_eq B
  rw[z] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz data.cross_ne)) eq.symm
 have gne:ext (planeMap A.G)≠0:=by
  have e:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
  intro z
  apply qn'
  unfold q₀
  rw[e,map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero]
 have bd':rationalOdd (b*v)=rationalOdd (b*p₀/q₀)+γ*M*ext R/ext (planeMap A.G)*ext A.P:=by
  have bo:=congrArg ext (A.shifted_odd_plane_equations qn 0).2.1
  rw[mul_div_assoc b p₀ q₀]
  simpa only [b,v,p₀,q₀,γ,M,map_add,map_zero,mul_zero,add_zero,map_mul,map_div₀,←rationalOdd_extend] using bo
 have md:=h.middle (nzL bn) qn' Mn gne γn ((_root_.map_ne_zero ext).mpr data.R_ne)
  ((_root_.map_ne_zero ext).mpr pn) γz bd' bd
 have br:n.middle+kind.lowAllowance=ord x b:=by
  change ord x b-ord x M+kind.lowAllowance=_
  rw[me,sub_add_cancel]
 have ad:ord x a=n.leading:=rfl
 have qd:ord x q₀=n.wronskianOrder:=rfl
 change 4*d+d%2≤ ord x a at aa
 change 2*d+d%2≤ ord x b at bb
 change 4*d+2*(d%2)≤ ord x k+2*ord x M at k0
 change _≤ ord x k+2*ord x M at km ka
 have pt:TPoint47 d kind n l (mpole x v):=by
  refine ⟨low,three,l0,li,one,dp,aa,?_,le_max_left _ _,h.q0,h.q1,?_,?_,?_,?_,?_,?_⟩
  ·rw[br]; exact bb
  ·rw[ke,me] at k0;omega
  ·rw[ke,me] at km;exact km
  ·rw[ke,me] at ka;rw[br];exact ka
  ·change 4*(n.secondNumerator-n.firstDirection)≤ n.finalSource+
    max (n.leading+3*ord x M-max (d%2) l) (max (4*mpole x v+3*ord x M)
     (2*mpole x v+n.leading+3*ord x M-ord x b)) at sp
   rw[me,←br,show ∀z:ℤ,z+3*kind.lowAllowance-(n.middle+kind.lowAllowance)=
    z+2*kind.lowAllowance-n.middle from fun z=>by ring] at sp
   exact sp
  ·rw[me] at us;exact us
  ·rw[br]
   rw[me] at md;exact md
 exact .inr (.inr ⟨rfl,rfl,l,mpole x v,pt⟩)
end
end TInput47
end GlobalBridge
end
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
end UnitGroupOfFourthMoveGlobal47

section UnitGroupOfFourthCloseCost47
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
def MoveRows47 (db dt back δ:ℚ) (_count:ℕ) (a degR zDen degK degU degY nLow nOne nThree:ℚ):Prop :=
  Point39.Extra53 db dt back δ degR zDen degK degU degY nLow nOne nThree a ∨
  Point39.Witness53 .f 16 db dt back δ degR zDen degK degU degY nLow nOne nThree a ∨
  DirectCaps67 degR zDen degK degU degY nLow nOne nThree a ∨
  Point39.Witness53 .p 16 db dt back δ degR zDen degK degU degY nLow nOne nThree a
def MoveRowsX47 (db dt back δ:ℚ) (count:ℕ) (a:ℚ) (x:ℕ → ℚ):Prop :=
 MoveRows47 db dt back δ count a (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
  (x 4+x 5) (x 5) (x 6)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem native_terminal_rows_move47
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:TSupport51 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261)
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
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  MoveRows47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU degY nLow nOne nThree:=by
 have all (t:Point39.Window) (range:t.bound ((2^j:ℕ):ℤ))
   (tnsp:t≠.sp)
   (hrange:t=.h512 → ((2^j:ℕ):ℤ)=512∨1024≤((2^j:ℕ):ℤ)) :
   let degR:ℚ:=spatialDegree R
   let zDen:ℚ:=(B.den.natDegree:ℤ)
   let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
   let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
   let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
   let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
   let nOne:ℚ:=(D.n1:ℤ)
   let nThree:ℚ:=(D.n3:ℤ)
   MoveRows47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU degY nLow nOne nThree:=by
  unfold MoveRows47
  by_cases g45:FifthJet.Trial.Zero45 (J.map jK) (e.map jK) root
  ·by_cases s45:FifthJet.Trial.ZeroE45 (J.map jK) (e.map jK) root
   ·rcases native_terminal_wall1_window_global_E45
     data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm width cap primitive j level J e Jn en df gPow dPow
     C₄ root cPow ratioPow hdr hRn t range tnsp hrange s45 with hp48|hg48
    ·exact Or.inr (Or.inr hp48)
    ·exact Or.inl hg48
   rcases native_terminal_wall1_window_global_P45 data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn
    t range tnsp hrange g45 s45 with hp48|hg48
   ·exact Or.inr (Or.inl hp48)
   ·exact Or.inl hg48
  exact Or.inl (native_terminal_window_move47 data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm
   width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn
   t range tnsp hrange g45)
 by_cases hj4:j=4
 ·subst j
  exact all .h16 (by simp[Point39.Window.bound]) (fun h => by cases h) (fun h => by cases h)
 by_cases hj5:j=5
 ·subst j
  exact all .h32 (by simp[Point39.Window.bound]) (fun h => by cases h) (fun h => by cases h)
 by_cases hj6:j=6
 ·subst j
  exact all .h64 (by simp[Point39.Window.bound]) (fun h => by cases h) (fun h => by cases h)
 by_cases mid:j≤8
 ·have range:Point39.Window.h128.bound ((2^j:ℕ):ℤ):=by
   have h:j=7∨j=8:=by omega
   rcases h with rfl|rfl<;>simp[Point39.Window.bound]
  exact all _ range (fun h => by cases h) (fun h => by cases h)
 have h9:9≤j:=by omega
 have h512:(512:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<2) h9
 have range:Point39.Window.h512.bound ((2^j:ℕ):ℤ):=by
  unfold Point39.Window.bound
  exact_mod_cast h512
 refine all _ range (fun h => by cases h) ?_
 intro _
 by_cases hj9:j=9
 ·left; subst j; norm_num
 right
 have h1024:(1024:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<2) (by omega:10≤ j)
 exact_mod_cast h1024
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1Cuts
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R
open ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 4000
section GlobalBridgeCuts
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
theorem native_terminal_complete_move47
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:TSupport51 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root ^ (2 ^ (j-4))) :
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  (Wall1RowI6434 degR zDen degK degU degY nLow nThree ∧
   MoveRows47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU degY nLow ((D.n1:ℤ):ℚ) nThree) ∨
  Wall1RowII6434 degR zDen degK degU degY nLow nThree ∨
  (Wall1RowIII6438 degR zDen degK degU degY nLow nThree ((D.n1:ℤ):ℚ) ∧
   Wall1RowLossEven72_6430 degR zDen degK degU degY nLow nThree ∧
   Wall1RowMass6435 degR zDen degK degU degY nLow nThree∧rationalDerivative root=0):=by
 by_cases hdr:rationalDerivative root=0
 ·exact Or.inr (Or.inr ⟨
   native_terminal_wall1_III_global_6438 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   native_terminal_wall1_lossEven72_global_6430 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   native_terminal_wall1_mass_global_6435 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow,hdr⟩)
 ·by_cases hR:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0
  ·exact Or.inr (Or.inl (native_terminal_wall1_II_global_6434 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR))
  ·exact Or.inl ⟨native_terminal_wall1_I_global_6434 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR,
    native_terminal_rows_move47 data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm
     width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR⟩
end GlobalBridgeCuts
end ProximityPrize.SubmissionBinaryLower.B6430Wall1Cuts
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private theorem move_complement47 (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:TSupport51 data cut pole T₀) (input:NativeInputs A r)
  (j:ℕ) (j4:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))) :
  let x:=terminalCoordinates A B r
  (wall1RowI x∧wall1Correction x∧lossE x∧MoveRowsX47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) x)∨wall1RowII48 x∨(wall1RowIII x∧lossEven72 x∧wall1Correction x∧(EvenSmall51 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)∨EvenProof53 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole) (T₀.natDegree:ℚ))):=by
 obtain ⟨C₄,cp,rp⟩:=rho_power_normalized data j j4 e dPow f hf
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩:=input
 have hw:=native_terminal_complete_move47 data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm width
  cap primitive j j4 J e Jn en df gPow dPow C₄ f cp rp
 let x:=terminalCoordinates A B r
 dsimp only at hw
 push_cast at hw
 rw[denominator_coordinate (A:=A) (B:=B) (r:=r),
  source_coordinate (A:=A) (B:=B) (r:=r),
  u_coordinate (A:=A) (B:=B) (r:=r)] at hw
 change (Wall1RowI_x34 x∧MoveRowsX47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) x)∨Wall1RowII_x34 x∨(Wall1RowIII_x38 x∧Wall1RowLossEven72_x x∧Wall1RowMass_x35 x∧rationalDerivative f=0) at hw
 have qeq:qDegree x-524288=(x 18-x 19)/2:=by unfold qDegree; ring
 change (wall1RowI x∧wall1Correction x∧lossE x∧MoveRowsX47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) x)∨wall1RowII48 x∨(wall1RowIII x∧lossEven72 x∧wall1Correction x∧(EvenSmall51 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)∨EvenProof53 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole) (T₀.natDegree:ℚ)))
 rcases hw with ⟨hI,ar⟩ | hII | ⟨hIII,h72,mass,hdr⟩
 ·left
  unfold Wall1RowI_x34 Wall1RowI6434 at hI
  obtain ⟨hI,cor⟩:=hI
  refine ⟨?_, ?_, ?_,ar⟩
  ·unfold Wall1PoleRow6435 at hI
   unfold wall1RowI uDegree yDegree
   rw[qeq]
   linarith only[hI]
  ·unfold wall1Correction qDegree uDegree yDegree
   linarith only[cor]
  ·exact native_terminal_lossE_global_6430 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j j4 J e Jn en df gPow dPow C₄ f cp rp
 ·right
  left
  unfold Wall1RowII_x34 Wall1RowII6434 at hII
  unfold wall1RowII48 uDegree yDegree
  rw[qeq]
  exact hII
 ·right
  right
  unfold Wall1RowIII_x38 Wall1RowIII6438 at hIII
  unfold Wall1RowLossEven72_x Wall1RowLossEven72_6430 at h72
  unfold wall1RowIII lossEven72 uDegree yDegree
  rw[qeq]
  have n1:0≤x 5:=by simp[x,terminalCoordinates]
  have n3:0≤x 6:=by simp[x,terminalCoordinates]
  exact ⟨by linarith only[hIII,n1,n3],by linarith only[h72],mass,
   third53 data ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩ cut pole T₀ cn pn tn moved
    j j4 J e Jn en df gPow dPow f hf hdr⟩
/-  The native terminal case yields one of the 64.47 leading objectives or the nonflat Hasse case at the exact maximal level. -/
theorem terminal_move_reduction47 (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:∀data:A.TerminalData B r,TSupport51 data cut pole T₀) (input:NativeInputs A r) (zero:A.secondPhi B=0)
  (short39:1000*((D.W_F:ℤ)-5242874)+1308*(2*(D.n0:ℤ)+(D.n1:ℤ))≤313142000+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤315700000+1145*(D.n3:ℤ))
  (extra65:StableGuard63 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))
  (e8gate:eighthGuard64 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) :
  terminalPrices (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∨
   (let x:=terminalCoordinates A B r
    wall1Correction x∧Strong53 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole) (T₀.natDegree:ℚ)):=by
 obtain ⟨data⟩:=A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=native_degree_rows data input
 have hz:=reduced_leading_coordinate (A:=A) (B:=B) (r:=r)
 have hshort:let x:=terminalCoordinates A B r
        1000*x 1+1308*(2*x 4+x 5)≤313142000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have htight:let x:=terminalCoordinates A B r
        1000*x 1+1317*(x 4+x 5)≤315700000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have finish:=expense_cut rows hz hshort htight extra65 e8gate
 have even:=even_cut47 rows hz hshort htight
 obtain ⟨j,J,e,_,Jn,en,_,gPow,dPow,df⟩:=A.second_exact_level B input.bn input.width
 rcases T60.alternatives data input j J e Jn en gPow dPow df with bill | ⟨j4,f,hf⟩
 ·exact Or.inl (finish (Or.inl bill))
 ·rcases move_complement47 data cut pole T₀ tn cn pn (moved data) input j j4 J e Jn en df gPow dPow f hf with h | h | h
  ·obtain ⟨ri,cor,le,ar⟩:=h
   unfold MoveRowsX47 MoveRows47 at ar
   rcases ar with g|p|e|f
   ·have ag:=g
    rw[show ((D.gj 2).natDegree:ℚ)=(terminalCoordinates A B r) 8 by simp[terminalCoordinates]] at ag
    exact Or.inr ⟨cor,.inl (.inl ⟨ri,le,ag⟩)⟩
   ·rw[show ((D.gj 2).natDegree:ℚ)=(terminalCoordinates A B r) 8 by simp[terminalCoordinates]] at p
    exact Or.inr ⟨cor,.inr ⟨ri,le,.inl p⟩⟩
   ·rw[show ((D.gj 2).natDegree:ℚ)=(terminalCoordinates A B r) 8 by simp[terminalCoordinates]] at e
    exact Or.inl (ec_enough47 rows hz hshort htight extra65 ri cor le e)
   ·rw[show ((D.gj 2).natDegree:ℚ)=(terminalCoordinates A B r) 8 by simp[terminalCoordinates]] at f
    exact Or.inr ⟨cor,.inr ⟨ri,le,.inr f⟩⟩
  ·exact Or.inl (finish (Or.inr h))
  ·rcases h with ⟨ri,le,cor,h|h⟩
   ·exact Or.inl (even ⟨ri,le,cor,h⟩)
   exact Or.inr ⟨cor,.inl (.inr ⟨ri,le,h⟩)⟩
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
namespace Motion47
section
theorem nm47:Ndom≠0:=by
 intro hn
 have v:=B6407ExteriorNative.locator_degree
 rw[hn,natDegree_zero] at v
 omega
theorem inh (p:K[X]) (h:p≠0):planeMap p≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
noncomputable def omegaM (q:K[X]):K[X]:=(Ndom*q).derivative
noncomputable def jM (a b q:K[X]):K[X]:=((a*b)*(Ndom*q)).derivative
noncomputable def hM (p q r:K[X]):K[X]:=p^2+q*r
theorem omegaM_eq (A:NativeAlphaData s p q R T) :
  planeMap (omegaM q)=(planeMap A.G)^2*A.Q^2:=by
 have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 rw[omegaM,←rationalDerivative_algebraMap,map_mul,h,
  show planeMap Ndom*(A.layer.next*(planeMap A.G)^2)=
   (planeMap A.G)^2*(planeMap Ndom*A.layer.next) by ring,
  rationalDerivative_mul,rationalDerivative_square,zero_mul,zero_add]
 rfl
theorem jM_eq (A:NativeAlphaData s p q R T) :
  planeMap (jM (D.gj 2) (D.gj 1) q)=(planeMap Ndom*A.layer.next*planeMap A.G)^2*A.P^2:=by
 have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 have ab:planeMap (D.gj 2*D.gj 1)=planeMap Ndom*nativeBetaCoefficient D:=by
  unfold nativeBetaCoefficient
  rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ (inh _ nm47)]
 have fac:nativeBetaCoefficient D=A.layer.next^2*planeMap A.Y:=A.layer.factor
 rw[jM,←rationalDerivative_algebraMap,map_mul,ab.trans (congrArg (planeMap Ndom * ·) fac),(map_mul planeMap Ndom q).trans (congrArg (planeMap Ndom * ·) h),
  show planeMap Ndom*(A.layer.next^2*planeMap A.Y)*
   (planeMap Ndom*(A.layer.next*(planeMap A.G)^2))=
   (planeMap Ndom*A.layer.next*planeMap A.G)^2*(A.layer.next*planeMap A.Y) by ring,
  rationalDerivative_mul,rationalDerivative_square,zero_mul,zero_add]
 rfl
theorem hM_eq (data:A.TerminalData B r) :
  planeMap (hM p q r)=(planeMap Ndom)^2*A.terminalK^2:=by
 have h:=data.det
 unfold nativeDeterminantValue at h
 rw[hM,map_add,map_mul,map_pow,(div_eq_iff (pow_ne_zero 2 (inh _ nm47))).mp h,mul_comm]
theorem Gne (A:NativeAlphaData s p q R T) (qn:q≠0):planeMap A.G≠0:=by
 have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 intro z
 exact inh _ qn (by rw[h,z];ring)
theorem Pnne (data:A.TerminalData B r):A.P≠0:=by
 intro z
 have eq:=A.cross_eq B
 rw[z] at eq
 exact mul_ne_zero B.next_ne (pow_ne_zero 2 (inh _ data.cross_ne)) eq.symm
theorem Qnne (data:A.TerminalData B r):A.Q≠0:=by
 have e:A.Q=B.next*(planeMap (A.secondG B))^2:=B.wronskian
 rw[e]
 exact mul_ne_zero B.next_ne (pow_ne_zero 2 (inh _ data.secondG_ne))
theorem factors_ne (data:A.TerminalData B r) (qn:q≠0) :
  hM p q r≠0∧omegaM q≠0∧jM (D.gj 2) (D.gj 1) q≠0:=by
 refine ⟨?_,?_,?_⟩
 ·intro hn
  have e:=hM_eq data
  rw[hn,map_zero] at e
  exact mul_ne_zero (pow_ne_zero 2 (inh _ nm47)) (pow_ne_zero 2 data.root_ne) e.symm
 ·intro hn
  have e:=omegaM_eq A
  rw[hn,map_zero] at e
  exact mul_ne_zero (pow_ne_zero 2 (Gne A qn)) (pow_ne_zero 2 (Qnne data)) e.symm
 ·intro hn
  have e:=jM_eq A
  rw[hn,map_zero] at e
  exact mul_ne_zero (pow_ne_zero 2
   (mul_ne_zero (mul_ne_zero (inh _ nm47) A.layer.next_ne) (Gne A qn)))
   (pow_ne_zero 2 (Pnne data)) e.symm
end
section
noncomputable abbrev ordK (x:L) (p:K[X]):=ord x (ext (planeMap p))
noncomputable abbrev ordE (x:L) (p:E):=ord x (ext p)
theorem lift {a:E} (an:a≠0):ext a≠0:=(_root_.map_ne_zero ext).mpr an
theorem om (x:L) {a b:E} (an:a≠0) (bn:b≠0) :
  ordE x (a*b)=ordE x a+ordE x b:=by
 unfold ordE
 rw[map_mul,ord_mul x (lift an) (lift bn)]
theorem opw (x:L) {a:E} (an:a≠0) (n:ℕ) :
  ordE x (a^n)=(n:ℤ)*ordE x a:=by
 unfold ordE
 rw[map_pow,ord_pow x (lift an)]
theorem km (x:L) {a b:K[X]} (an:a≠0) (bn:b≠0) :
  ordK x (a*b)=ordK x a+ordK x b:=by
 change ordE x _=_
 rw[map_mul,om x (inh _ an) (inh _ bn)]
theorem kpw (x:L) {a:K[X]} (an:a≠0) (n:ℕ) :
  ordK x (a^n)=(n:ℤ)*ordK x a:=by
 change ordE x _=_
 rw[map_pow,opw x (inh _ an)]
structure MoveLoc (D:KerD45Data) (p q r:K[X]) (x:L) (d:ℤ):Prop where
 nm:ordK x Ndom=0
 b:ordK x (D.gj 1)=ordK x (D.gj 2)+2*d
 ql:ordK x q=ordK x (D.gj 2)+d
 hl:ordK x (hM p q r)=2*ordK x (D.gj 2)+4*d
 jl:ordK x (jM (D.gj 2) (D.gj 1) q)=3*(ordK x (D.gj 2)+d)
 wl:ordK x (omegaM q)=ordK x (D.gj 2)+d
theorem MoveLoc.raw (data:A.TerminalData B r) (qn:q≠0)
  {x:L} {d m:ℤ} (w:MoveLoc D p q r x d)
  (pr:TerminalPointRows .exterior (data.pointNumbers x m)) :
  MoveRaw47 d .exterior (data.pointNumbers x m):=by
 obtain ⟨nm,b,ql,hl,jl,wl⟩:=w
 have mg:=Gne A qn
 have nx:=A.layer.next_ne
 have mn:=inh _ nm47
 have cp:=Pnne data
 have cq:=Qnne data
 have nz:=inh _ data.secondG_ne
 have hn:=inh _ (factors_ne data qn).1
 have hD:ordE x (nativeDeterminantValue p q r)=2*ordK x (D.gj 2)+4*d:=by
  have e:nativeDeterminantValue p q r*(planeMap Ndom)^2=planeMap (hM p q r):=by
   rw[data.det,hM_eq data,mul_comm]
  have hn':nativeDeterminantValue p q r≠0:=by
   rw[data.det]
   exact pow_ne_zero _ data.root_ne
  have ee:=congrArg (ordE x) e
  rw[om x hn' (pow_ne_zero _ mn),opw x mn] at ee
  change ordE x (planeMap Ndom)=_ at nm
  change ordE x (planeMap (hM p q r))=_ at hl
  rw[hl,nm] at ee
  simpa using ee
 have e1:=congrArg (ordE x) (jM_eq A)
 rw[om x (pow_ne_zero _ (mul_ne_zero (mul_ne_zero mn nx) mg))
   (pow_ne_zero _ cp),opw x (mul_ne_zero (mul_ne_zero mn nx) mg),opw x cp,
  om x (mul_ne_zero mn nx) mg,om x mn nx] at e1
 have e2:=congrArg (ordE x) (omegaM_eq A)
 rw[om x (pow_ne_zero _ mg) (pow_ne_zero _ cq),opw x mg,opw x cq] at e2
 have qq:A.Q=B.next*(planeMap (A.secondG B))^2:=B.wronskian
 rw[qq,om x B.next_ne (pow_ne_zero _ nz),opw x nz] at e2
 have i1:=pr.first_factor
 have i2:=pr.first_source_simple
 have i3:=pr.second_factor
 have i4:=pr.second_source_simple
 have i5:=pr.wronskian
 change ordK x (D.gj 2)+(ordK x (D.gj 1)-ordK x Ndom)=2*ordE x A.layer.next+ordK x A.Y at i1
 change ordK x A.Y=0∨ordK x A.Y=1 at i2
 change ordE x A.layer.next=2*ordE x B.next+_ at i3
 change ordK x q=ordE x A.layer.next+2*ordE x (planeMap A.G) at i5
 change ordE x (planeMap Ndom)=_ at nm
 change ordE x (planeMap (jM (D.gj 2) (D.gj 1) q))=_ at jl
 change ordE x (planeMap (omegaM q))=_ at wl
 rw[nm,jl] at e1
 rw[wl] at e2
 have nh:ordK x Ndom=0:=nm
 rw[nh] at i1
 refine ⟨rfl,rfl,?_,hD,ql,?_,?_⟩
 ·change ordK x (D.gj 1)-ordK x Ndom=_
  rw[nh,sub_zero]; exact b
 ·change 2*ordE x A.P=ordK x (D.gj 2)+d
  omega
 ·change ordE x (planeMap (A.secondG B))=0
  omega
end
end Motion47
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
open AlphaTerminalLog6430 AlphaTerminalLog6430.Motion47
section
theorem move_disc_aux47 (A G g U V P Q C D:K[X])
  (gn:g≠0) (gp:g*P=Q^2)
  (e:g^2*V^4*C+g^2*U^4*D+A*P^2+G*g^2*U^2*V^2*P=0) :
  V^8*discr A (G*g*U^2) C=U^8*discr A (G*g*V^2) D:=by
 have pm:g*(A*G*P).derivative=P*(A*G*g).derivative:=by
  have d:=congrArg derivative gp
  rw[derivative_square,derivative_mul] at d
  rw[derivative_mul,derivative_mul (f:=A*G) (g:=g)]
  linear_combination A*G*d-A*G*g.derivative*P*CharTwo.two_eq_zero (R:=K[X])
 have ec:g^2*(V^4*(A*C)+U^4*(A*D)+U^2*V^2*(A*G*P))= (A*P)^2:=by
  linear_combination A*e-(A*P)^2*CharTwo.two_eq_zero (R:=K[X])
 have dc:=congrArg derivative ec
 rw[derivative_square,derivative_mul,derivative_square,zero_mul,zero_add,
  derivative_add,derivative_add,derivative_mul (f:=V^4),derivative_fourth,
  zero_mul,zero_add,derivative_mul (f:=U^4),derivative_fourth,zero_mul,zero_add,
  derivative_mul (f:=U^2*V^2),derivative_mul (f:=U^2),derivative_square,derivative_square,
  zero_mul,mul_zero,zero_add,zero_mul,zero_add] at dc
 have cd:=(mul_eq_zero.mp dc).resolve_left (pow_ne_zero _ gn)
 have ed:g^2*(V^4*(G*g*C)+U^4*(G*g*D))+P^2*(A*G*g)=
   (G*g*U*V)^2*Q^2:=by
  rw[←gp]
  linear_combination G*g*e-(G*g*U*V)^2*(g*P)*CharTwo.two_eq_zero (R:=K[X])
 have dd:=congrArg derivative ed
 simp only[derivative_add,derivative_mul,derivative_square,derivative_fourth,
   zero_mul,mul_zero,zero_add,add_zero] at dd
 have dd':g^2*(V^4*(G*g*C).derivative+U^4*(G*g*D).derivative)+
   P^2*(A*G*g).derivative=0:=by
  simpa only [derivative_mul] using dd
 have ee:V^4*(A*C).derivative=U^4*(A*D).derivative+U^2*V^2*(A*G*P).derivative:=by
  linear_combination cd-(U^4*(A*D).derivative+
   U^2*V^2*(A*G*P).derivative)*CharTwo.two_eq_zero (R:=K[X])
 have norm (X₁ X₂:K[X]) :
   discr A (G*g*X₁^2) X₂=(A*X₂).derivative^2+
    X₁^4*(A*G*g).derivative*(G*g*X₂).derivative:=by
  unfold discr
  rw[show A*(G*g*X₁^2)=A*G*g*X₁^2 by ring,
    show G*g*X₁^2*X₂=G*g*X₂*X₁^2 by ring,
    derivative_mul (f:=A*G*g),derivative_square,mul_zero,add_zero,
    derivative_mul (f:=G*g*X₂),derivative_square,mul_zero,add_zero]
  ring
 rw[norm,norm]
 have e2:=congrArg (fun t:K[X] => t^2) ee
 change (_:K[X])^2=(_+_)^2 at e2
 rw[add_pow_char _ _ 2] at e2
 have p2:=congrArg (fun t:K[X] => t^2) pm
 change (_:K[X])^2=_^2 at p2
 apply mul_left_cancel₀ (pow_ne_zero 2 gn)
 linear_combination g^2*e2+U^4*V^4*p2+U^4*V^4*(A*G*g).derivative*dd' -
  (g^2*U^8*V^4*(A*G*g).derivative*(G*g*D).derivative)*CharTwo.two_eq_zero (R:=K[X])
theorem move_disc_z47 (z:K) (hz:z∈S) :
  discr (f.a z) (f.H*f.b z) (f.c z) =
   (j.h z)^4*discr j.A (f.H*p.g*(p.r z)^2) (j.Pz z):=by
  rw[j.ea _ hz,p.br z hz,show f.c z=j.h z*j.Pz z from j.ec _ hz]
  have rule (h u v:K[X]):(h*u*(h*v)).derivative=h^2*(u*v).derivative:=by
   rw[show h*u*(h*v)=h^2*(u*v) by ring,derivative_mul,
    derivative_square,zero_mul,zero_add]
  rw[show f.H*(j.h z*p.g*(p.r z)^2)=j.h z*(f.H*p.g*(p.r z)^2) by ring]
  unfold discr
  rw[rule,rule,rule]
  ring
theorem move_disc_transport47 (z y:K) (hz:z∈S) (hy:y∈S) :
  (j.h z)^4*(p.r z)^8*discr (f.a y) (f.H*f.b y) (f.c y) =
   (j.h y)^4*(p.r y)^8*discr (f.a z) (f.H*f.b z) (f.c z):=by
 let c:=x q y+x q z
 have gp:p.g*(j.P*c^2)=(p.L*c)^2:=by rw[←mul_assoc,p.lp,mul_pow]
 have e:p.g^2*p.r z^4*j.Pz y+p.g^2*p.r y^4*j.Pz z+j.A*(j.P*c^2)^2+
   f.H*p.g^2*p.r y^2*p.r z^2*(j.P*c^2)=0:=by
  unfold c
  rw[mul_pow,←pow_mul]
  exact (by convert Reduced.pair_p (p:=p) y z using 1;ring)
 have f0:=move_disc_aux47 _ _ _ _ _ _ _ _ _ p.gn gp e
 rw[p.move_disc_z47 _ hz,p.move_disc_z47 _ hy]
 linear_combination (j.h z)^4*(j.h y)^4*f0
theorem move_prod47 (z:K) (hz:z∈S) :
  f.a z*(f.H*f.b z)=p.xh z^2*(j.A*f.H*p.g):=by
 rw[j.ea _ hz,p.br z hz,xh]
 ring
end
section
theorem move_derive47 {A B C D:K[X]} (f0:(A*B).derivative=0)
  (an:A≠0) (e:A*C=B*D):A*C.derivative=B*D.derivative:=by
 apply mul_left_cancel₀ an
 have t:=congrArg derivative (show A^2*C=A*B*D by linear_combination A*e)
 rw[derivative_mul,derivative_square,zero_mul,zero_add,derivative_mul (f:=A*B),
  f0,zero_mul,zero_add] at t
 convert t using 1<;>ring
theorem move_q47 {z y:K} (hz:z∈S) (hy:y∈S) (m n:K[X])
  (m2:m^2=(f.a z*(f.H*f.b z)).derivative)
  (n2:n^2=(f.a y*(f.H*f.b y)).derivative):p.xh z*n=p.xh y*m:=by
 rw[p.move_prod47 _ hz,derivative_mul,derivative_square,zero_mul,zero_add] at m2
 rw[p.move_prod47 _ hy,derivative_mul,derivative_square,zero_mul,zero_add] at n2
 apply Twin.sq_inj47
 rw[mul_pow,mul_pow,m2,n2]
 ring
theorem move_omega47 {z y:K} (flat:p.d z y=0) (zn:p.xh z≠0) {m n:K[X]}
  (e:p.xh z*n=p.xh y*m):p.xh z*omegaM n=p.xh y*omegaM m:=by
 apply move_derive47 flat zn
 linear_combination Ndom*e
theorem move_j47 {z y:K} (hz:z∈S) (hy:y∈S)
  (flat:p.d z y=0) (zn:p.xh z≠0) {m n:K[X]}
  (e:p.xh z*n=p.xh y*m) :
  p.xh z^3*jM (f.a y) (f.H*f.b y) n=p.xh y^3*jM (f.a z) (f.H*f.b z) m:=by
 apply move_derive47 _ (pow_ne_zero _ zn)
 ·rw[p.move_prod47 _ hz,p.move_prod47 _ hy]
  linear_combination (p.xh z)^2*(p.xh y)^2*(j.A*f.H*p.g)*Ndom*e
 ·rw[←mul_pow,derivative_pow]
  unfold Pencil.d at flat
  rw[flat,mul_zero]
end
section
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
theorem kroot47 (x:L₀) {a:K[X]} (an:a≠0) :
  0< ordK x a↔(a.map ι₀).eval x=0:=by
 unfold ordK
 rw[extended_polynomial_order,Int.natCast_pos,rootMultiplicity_pos
  ((Polynomial.map_ne_zero_iff (ι₀).injective).mpr an)]
 rfl
theorem kpos47 (x:L₀) (a:K[X]):0≤ ordK x a:=by
 unfold ordK
 rw[extended_polynomial_order]
 positivity
theorem kcop47 {x:L₀} {a b:K[X]} (an:a≠0) (c:IsCoprime a b) (h:ordK x a≠0) :
  ordK x b=0:=by
 have ha:=(kroot47 x an).mp (lt_of_le_of_ne (kpos47 x a) (Ne.symm h))
 have hb:(b.map ι₀).eval x≠0:=by
  intro hz
  obtain ⟨u,v,e⟩:=c
  have hh:=congrArg (fun p:K[X]=>(p.map ι₀).eval x) e
  simp only[Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,ha,hz,
   mul_zero,add_zero,Polynomial.map_one,eval_one] at hh
  exact zero_ne_one hh
 have bn:b≠0:=by intro he;rw[he,Polynomial.map_zero,eval_zero] at hb;contradiction
 exact le_antisymm (not_lt.mp (mt (kroot47 x bn).mp hb)) (kpos47 x b)
theorem kout47 {x:L₀} {k:TerminalSiteKind} (h:TerminalSiteAt D x k)
  (n:ordK x Ndom=0):k=.exterior:=by
 have no (i:I) (e:x=ι₀ (BinaryIRSProfile.domain i)):False:=by
  have m:0< ordK x Ndom:=by
   rw[kroot47 x nm47,e,eval_map,eval₂_at_apply,locator_root,map_zero]
  omega
 cases h<;>first | rfl | exact False.elim (no _ (by assumption))
end
section
local notation "L₀" => AlgebraicClosure K
def dj47 (f:Family47 S q) (y:K):=discr (f.a y) (f.H*f.b y) (f.c y)
def uj47 (f:Family47 S q) (y:K) (m:K[X]):=jM (f.a y) (f.H*f.b y) m
def wj47 (p:j.Pencil) (z:K) (m:K[X]):=Ndom*j.A*p.g*f.H*p.xh z*m*dj47 f z*omegaM m*uj47 f z m
structure Spec47 (z:K) (m:K[X]):Prop where
 good:p.Good z
 m2:m^2=(f.a z*(f.H*f.b z)).derivative
 mn:m≠0
 dn:dj47 f z≠0
 onz:omegaM m≠0
 jnz:uj47 f z m≠0
variable {p} {z y:K} {m n:K[X]}
theorem dj_square47 {u v w:K[X]} {s:KerD45Syzygy D} {wR:f.Rich} {R T:RatK}
  {A:NativeAlphaData s u v R T}
  (b:Reduced.Equiv.Agree wR y s) (h:NativeInputs A w) :
  dj47 f y=hM u v w ^2:=by
 unfold dj47 discr hM
 rw[b.a,b.b,b.c,←h.p2,←h.q2,←h.r2,add_pow_char _ _ 2,mul_pow]
theorem spec47 {u v w:K[X]} {s:KerD45Syzygy D} {wR:f.Rich} {R T:RatK}
  {A:NativeAlphaData s u v R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
  (b:Reduced.Equiv.Agree wR y s) (h:NativeInputs A w)
  (data:A.TerminalData B w) (g:p.Good y):p.Spec47 y v:=by
 obtain ⟨hn,on,jn⟩:=factors_ne data h.qn
 refine ⟨g,by rw[b.a,b.b,h.q2],h.qn,?_,on,?_⟩
 ·rw[dj_square47 b h]
  exact pow_ne_zero _ hn
 ·rw[uj47,b.a,b.b]
  exact jn
theorem Spec47.xhn (s:p.Spec47 z m):p.xh z≠0 :=
 mul_ne_zero (j.hn z s.good.mem) s.good.rn
theorem Spec47.wn (s:p.Spec47 z m):p.wj47 z m≠0 :=
 mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (mul_ne_zero (mul_ne_zero (mul_ne_zero nm47 j.an) p.gn) f.hn) s.xhn) s.mn) s.dn)
  s.onz) s.jnz
theorem Spec47.cap (s:p.Spec47 z m):(p.wj47 z m).natDegree≤40000000:=by
 have ha:=f.ad z s.good.mem
 have hb:=f.bd z s.good.mem
 have hc:=f.cd z s.good.mem
 have hh:=f.hd
 have dh:=f.hu
 have da:=j.ad
 have dg:=p.gd
 have dn47 (a:K[X]):a.derivative.natDegree≤ a.natDegree:=(natDegree_derivative_le _).trans (Nat.sub_le _ _)
 have dm:m.natDegree≤3000000:=by
  have d:=congrArg natDegree s.m2
  rw[natDegree_pow] at d
  have e:=natDegree_derivative_le (f.a z*(f.H*f.b z))
  have v:=natDegree_mul_le (p:=f.a z) (q:=f.H*f.b z)
  have w:=natDegree_mul_le (p:=f.H) (q:=f.b z)
  omega
 have s1:=p.xhd s.good
 have nd:=locator_degree
 have mm (a b:K[X]):(a*b).natDegree≤ a.natDegree+b.natDegree:=natDegree_mul_le
 have s2:=(dn47 (Ndom*m)).trans (mm Ndom m)
 have f1:=mm f.H (f.b z)
 have f2:=mm (f.a z) (f.H*f.b z)
 have s3:=(dn47 ((f.a z*(f.H*f.b z))*(Ndom*m))).trans
   ((mm _ _).trans (Nat.add_le_add (mm _ _) (mm _ _)))
 have d1:=(dn47 (f.a z*f.c z)).trans (mm _ _)
 have d2:=(dn47 (f.a z*(f.H*f.b z))).trans (mm _ _)
 have d3:=(dn47 (f.H*f.b z*f.c z)).trans (mm _ _)
 have d4:(dj47 f z).natDegree≤10000000:=by
  unfold dj47 discr
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·rw[natDegree_pow];omega
  ·exact (mm _ _).trans (by omega)
 unfold wj47
 have k:=mm Ndom j.A
 have k1:=mm (Ndom*j.A) p.g
 have k2:=mm (Ndom*j.A*p.g) f.H
 have k3:=mm (Ndom*j.A*p.g*f.H) (p.xh z)
 have k4:=mm (Ndom*j.A*p.g*f.H*p.xh z) m
 have k5:=mm (Ndom*j.A*p.g*f.H*p.xh z*m) (dj47 f z)
 have k6:=mm (Ndom*j.A*p.g*f.H*p.xh z*m*dj47 f z) (omegaM m)
 apply (mm _ _).trans
 simp only[uj47,omegaM,jM] at *
 omega
end
section
local notation "L₀" => AlgebraicClosure K
variable {p} {z y:K} {m n:K[X]}
theorem Spec47.local47 (s:p.Spec47 z m) (t:p.Spec47 y n)
  (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.wj47 z m))
  (α:L₀) (h:ordK α (p.r y)≠0) :
  ordK α Ndom=0 ∧
  ordK α (f.a y)=ordK α (j.h y) ∧
  ordK α (f.H*f.b y)=ordK α (f.a y)+2*ordK α (p.r y) ∧
  ordK α n=ordK α (f.a y)+ordK α (p.r y) ∧
  ordK α (dj47 f y)=4*ordK α (f.a y)+8*ordK α (p.r y) ∧
  ordK α (uj47 f y n)=3*(ordK α (f.a y)+ordK α (p.r y)) ∧
  ordK α (omegaM n)=ordK α (f.a y)+ordK α (p.r y):=by
 have cop {u:K[X]} (b:IsCoprime (p.r y) u):ordK α u=0:=kcop47 t.good.rn b h
 unfold wj47 at c
 have cj:=cop c.of_mul_right_right
 have c1:=c.of_mul_right_left
 have co:=cop c1.of_mul_right_right
 have c2:=c1.of_mul_right_left
 have cd:=cop c2.of_mul_right_right
 have c3:=c2.of_mul_right_left
 have cm:=cop c3.of_mul_right_right
 have c4:=c3.of_mul_right_left
 have cx:=cop c4.of_mul_right_right
 have c5:=c4.of_mul_right_left
 have ch:=cop c5.of_mul_right_right
 have c6:=c5.of_mul_right_left
 have cg:=cop c6.of_mul_right_right
 have c7:=c6.of_mul_right_left
 have ca:=cop c7.of_mul_right_right
 have cn:=cop c7.of_mul_right_left
 have a:ordK α (f.a y)=ordK α (j.h y):=by
  rw[j.ea _ t.good.mem,km α (j.hn _ t.good.mem) j.an,ca,add_zero]
 have eq:=p.move_q47 s.good.mem t.good.mem m n s.m2 t.m2
 have ea:ordK α (p.xh y)=ordK α (f.a y)+ordK α (p.r y):=by
  rw[xh,km α (j.hn _ t.good.mem) t.good.rn,a]
 refine ⟨cn,a,?_,?_,?_,?_,?_⟩
 ·rw[p.br _ t.good.mem,a,km α f.hn
    (mul_ne_zero (mul_ne_zero (j.hn _ t.good.mem) p.gn) (pow_ne_zero _ t.good.rn)),
    km α (mul_ne_zero (j.hn _ t.good.mem) p.gn) (pow_ne_zero _ t.good.rn),
    km α (j.hn _ t.good.mem) p.gn,kpw α t.good.rn,ch,cg]
  norm_num
 ·have e:=congrArg (ordK α) eq
  rw[km α s.xhn t.mn,km α t.xhn s.mn,cx,ea,cm,zero_add,add_zero] at e
  exact e
 ·have e:=congrArg (ordK α) (p.move_disc_transport47 z y s.good.mem t.good.mem)
  change ordK α (_*_*dj47 f y)=ordK α (_*_*dj47 f z) at e
  have zhn:=j.hn _ s.good.mem
  have yhn:=j.hn _ t.good.mem
  have zr:=s.good.rn
  have yr:=t.good.rn
  rw[km α (mul_ne_zero (pow_ne_zero _ zhn) (pow_ne_zero _ zr)) t.dn,
    km α (mul_ne_zero (pow_ne_zero _ yhn) (pow_ne_zero _ yr)) s.dn,
    km α (pow_ne_zero _ zhn) (pow_ne_zero _ zr),
    km α (pow_ne_zero _ yhn) (pow_ne_zero _ yr),
    kpw α zhn,kpw α yhn,kpw α zr,kpw α yr,cd] at e
  rw[xh,km α zhn zr] at cx
  have :=kpos47 α (j.h z)
  have :=kpos47 α (p.r z)
  omega
 ·have e:=congrArg (ordK α) (p.move_j47 s.good.mem t.good.mem flat s.xhn eq)
  change ordK α (_*uj47 f y n)=ordK α (_*uj47 f z m) at e
  rw[km α (pow_ne_zero _ s.xhn) t.jnz,km α (pow_ne_zero _ t.xhn) s.jnz,
   kpw α s.xhn,kpw α t.xhn,cx,ea,cj] at e
  simpa using e
 ·have e:=congrArg (ordK α) (p.move_omega47 flat s.xhn eq)
  rw[km α s.xhn t.onz,km α t.xhn s.onz,cx,ea,co,zero_add,add_zero] at e
  exact e
end
section
local notation "L₀" => AlgebraicClosure K
open B6430Wall1R
variable {p} {z y:K} {m n:K[X]}
theorem Spec47.atMotion {u v w:K[X]} {s:KerD45Syzygy D} {wR:f.Rich} {R T:RatK}
  {A:NativeAlphaData s u v R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
  (b:Reduced.Equiv.Agree wR y s) (h:NativeInputs A w)
  (data:A.TerminalData B w) (g:p.Good y)
  (a:p.Spec47 z m) (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.wj47 z m))
  {α:L₀} (d:ordK α (p.r y)≠0) :
  ordK α (D.gj 2)=ordK α (j.h y)∧MoveLoc D u v w α (ordK α (p.r y)):=by
 obtain ⟨nm,hl,b1,q1,d1,j1,o1⟩:=a.local47 (spec47 b h data g) flat c α d
 rw[b.a] at hl q1 o1
 rw[b.a,b.b] at b1
 rw[uj47,b.a,b.b] at j1
 rw[dj_square47 b h,kpw α (factors_ne data h.qn).1,b.a] at d1
 exact ⟨hl,nm,b1,q1,by omega,j1,o1⟩
theorem Spec47.support47 {u v w:K[X]} {s:KerD45Syzygy D} {wR:f.Rich} {R T:RatK}
  {A:NativeAlphaData s u v R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
  (b:Reduced.Equiv.Agree wR y s) (h:NativeInputs A w)
  (data:A.TerminalData B w) (g:p.Good y)
  (a:p.Spec47 z m) (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.wj47 z m))
  {T₀ U V:K[X]} (tn:T₀≠0) (cp:IsCoprime (p.r y) T₀)
  (hu:j.h y=U*V) (cv:IsCoprime (p.r y) V) (du:U∣p.r y^98000)
  (tp:∀ (x:L₀) (m:ℤ) (kind:TerminalSiteKind),TerminalSiteAt D x kind →
   TerminalPointRows kind (data.pointNumbers x m) → ordK x T₀≠0 →
   TMove51 0 (2*ordK x T₀) (ordK x T₀) kind (data.pointNumbers x m)) :
  TSupport51 data (p.r y) (T₀^2*U) T₀:=by
 intro α k kind site pr
 change TMove51 (ordK α (p.r y)) (ordK α (T₀^2*U)) (ordK α T₀) _ _
 have un:U*V≠0:=hu ▸ j.hn y g.mem
 have uu:=left_ne_zero_of_mul un
 have vn:=right_ne_zero_of_mul un
 rw[km α (pow_ne_zero _ tn) uu,kpw α tn]
 by_cases e:ordK α (p.r y)=0
 ·have u0:ordK α U=0:=by
   obtain ⟨l,hl⟩:=du
   have nv:U*l≠0:=hl ▸ pow_ne_zero 98000 g.rn
   have ee:=congrArg (ordK α) hl
   rw[kpw α g.rn,km α uu (right_ne_zero_of_mul nv),e,mul_zero] at ee
   have :=kpos47 α U
   have :=kpos47 α l
   omega
  rw[e,u0,add_zero]
  by_cases et:ordK α T₀=0
  ·rw[et]
   exact .inl ⟨rfl,mul_zero 2,rfl⟩
  exact tp α k kind site pr et
 obtain ⟨hl,loc⟩:=a.atMotion b h data g flat c e
 have x:=kout47 site loc.nm
 subst kind
 have raw:=loc.raw data h.qn pr
 rw[hu,km α uu vn,kcop47 g.rn cv e,add_zero] at hl
 rw[kcop47 g.rn cp e,mul_zero,zero_add,←hl]
 exact .inr (.inl ⟨rfl,rfl,raw⟩)
end
end Pencil
end LinearJet
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open B6407ExteriorNative
namespace Motion47
theorem det_cap (h:NativeInputs A r) (data:A.TerminalData B r) (ix sl:ℕ)
  (ha:(D.gj 2).natDegree+4*ix+sl+5242874≤ D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+sl+2+5242874≤2097152+D.W_F) :
  spatialDegree (nativeDeterminantValue p q r)+4*(ix:ℤ)+(sl:ℤ)+5≤2*((D.W_F:ℤ)-5242874):=by
 have en:=inh _ nm47
 have detn:=inh _ (factors_ne data h.qn).1
 have e:nativeDeterminantValue p q r=planeMap (hM p q r)/(planeMap Ndom)^2:=by
  simp only[nativeDeterminantValue,hM,map_add,map_pow,map_mul]
 rw[e,spatialDegree_div detn (pow_ne_zero _ en),spatialDegree_pow en,
  spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree]
 have deg (a b c:K[X]) (e:c^2=(a*b).derivative) :
   2*c.natDegree≤ a.natDegree+b.natDegree-1:=by
  have d:=natDegree_derivative_le (a*b)
  rw[←e,natDegree_pow] at d
  exact d.trans (Nat.sub_le_sub_right natDegree_mul_le _)
 have hc:=D.natDegree_gj_le 0
 change (D.gj 0).natDegree≤D.W_F+1-1048575 at hc
 have dp:=deg _ _ _ h.p2
 have dq:=deg _ _ _ h.q2
 have dr:=deg _ _ _ h.r2
 have bh:(hM p q r).natDegree ≤ max (2*p.natDegree) (q.natDegree+r.natDegree):=by
  refine (natDegree_add_le _ _).trans (max_le_max ?_ natDegree_mul_le)
  rw[natDegree_pow]
 push_cast
 omega
end Motion47
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
open AlphaTerminalLog6430 AlphaTerminalLog6430.Motion47
local notation "L₀" => AlgebraicClosure K
open B6430Wall1R
variable {p} {z y:K} {m n:K[X]}
theorem move_fit47 {s:KerD45Syzygy D} (h:GInput47 s) :
  ∃ (u v w:K[X]) (R T:RatK) (A:NativeAlphaData s u v R T)
   (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q),
   NativeInputs A w ∧
   1000*((D.W_F:ℤ)-5242874)+1308*(2*(D.n0:ℤ)+(D.n1:ℤ))≤313142000+1197*(D.n3:ℤ) ∧
   1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤315700000+1145*(D.n3:ℤ) ∧
   ¬CrossObjective6430 D∧A.secondPhi B=0∧
   StableGuard63 (terminalCoordinates A B w) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∧
   Fits60 (terminalCoordinates A B w) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∧Nonempty (A.TerminalData B w):=by
 obtain ⟨u,v,w,R,T,A,B,input,On,gate,short39,tight42,bad,zero,extra65,fit65⟩:=h
 exact ⟨u,v,w,R,T,A,B,input,short39,tight42,bad,zero,extra65,fit65,
  A.native_terminal_data B input.p0 input.bn w input.p2 input.q2 input.r2
   input.Tn zero input.norm input.width⟩
theorem move_reserve47 {s:KerD45Syzygy D} {wR:f.Rich}
  (b:Reduced.Equiv.Agree wR z s) (h:GInput47 s) (g:p.Good z) :
  ∃ m:K[X],p.Spec47 z m∧p.wj47 z m≠0∧(p.wj47 z m).natDegree≤40000000:=by
 obtain ⟨_,v,_,_,_,_,_,input,_,_,_,_,_,_,⟨data⟩⟩:=move_fit47 h
 have a:=spec47 b input data g
 exact ⟨v,a,a.wn,a.cap⟩
theorem move_core47 {T₀:K[X]} (f0: T₀^4∣D.gj 2) :
  (denominator (D.gj 2)).natDegree+4*T₀.natDegree≤(D.gj 2).natDegree:=by
 have f1:T₀^4∣(D.gj 2).derivative:=by
  obtain ⟨q0,eq⟩:=f0
  rw[eq,derivative_mul,derivative_fourth,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have n:Twin.core47 (D.gj 2)≠0:=by
  intro ht
  have d:=core_dvd (D.gj 2)
  rw[ht] at d
  exact D.g2_ne_zero (zero_dvd_iff.mp d)
 have d:=natDegree_le_of_dvd (core_factor f0 f1) n
 have e:=Twin.deggcd47 _ D.g2_ne_zero
 rw[natDegree_pow] at d
 omega
end Pencil
end LinearJet
end
end Family47
end
section
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open B6430Wall1R
open B6407Prefix
open B6407NativePlace.Fourth47.Family47
noncomputable def fitsProjective47 (D:KerD45Data) (P Q T:K[X]):Finset I :=
 Finset.univ.filter fun i=> T.eval (BinaryIRSProfile.domain i)≠0 ∧
  P.eval (BinaryIRSProfile.domain i)=D.y i*Q.eval (BinaryIRSProfile.domain i)
structure Projective47 (D:KerD45Data) (V:Finset K) (P S:K→ K[X]) (R T U:K[X]) (ix loss:ℕ):Prop where
 rn:R≠0
 tn:T≠0
 un:U≠0
 ur:U∣R^98000
 rt:IsCoprime R T
 rc:IsCoprime R Ndom
 clear:∀ i:I,2≤ D.k i→ T.eval (BinaryIRSProfile.domain i)≠0
 res:R^20*U^9∣D.ResY
 base:∀y∈V,S y≠0∧(S y).natDegree=R.natDegree ∧
  IsCoprime (S y) Ndom∧IsCoprime (S y) (D.gj 2)∧IsCoprime (S y) T∧IsCoprime (S y) R
 deg:∀y∈V,(P y).natDegree≤1048575+R.natDegree+T.natDegree+ix
 graph:∀y∈V,liftC D (P y) (S y*T)=0∧liftH D (P y) (S y*T)≠0 ∧
  ∃M:K[X],liftH D (P y) (S y*T)=R^4*U*M∧IsCoprime M R
 many:∀y∈V,1479061≤(fitsProjective47 D (P y) (S y*T) T).card+loss
 pair:∀y∈V,∀z∈V,y≠z→
  P y*S z+P z*S y≠0∧R∣P y*S z+P z*S y
noncomputable def HeightSlack47 (D:KerD45Data) (ix:ℕ) :=
 min ix (min (D.W_F-((D.gj 2).natDegree+4*ix+5242874))
  (2097152+D.W_F-((D.gj 1).natDegree+2*ix+2+5242874)))
structure ProjectiveBudget47 (D:KerD45Data) (db dt du ix loss:ℕ):Prop where
 size:db+dt+du+ix+loss≤5000
 ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F
 hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F
 ok:330408028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1214000000*(D.n1:ℤ)+
  1329750000*(D.n3:ℤ)+13500000*(B6407H16Total.nativeExceptional D:ℤ)+
  7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
  8000000000*(db:ℤ)+10000000000*(dt:ℤ)+8400000000*(ix:ℤ)+1100000000*((HeightSlack47 D ix:ℤ)+(du:ℤ))+
  8100000000*(loss:ℤ)≤5050000000000
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitGroupOfFourthCloseCost47
end Batch68GroupOfFourthCloseCost47
