import ProximityPrize.SubmissionBinaryLower.PackOfJEApply45
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.mul 4 (.add (.v 1) (.add (.sub (.k 0) (.k 0)) (.k 0)))) (.v 0)
private noncomputable def fr1:FQ.R:=.eq (.v 0) (.mul 4 (.add (.sub (.add (.v 1) (.v 2)) (.v 3)) (.v 4)))
private noncomputable def fr2:FQ.R:=.eq (.sub (.v 2) (.mul 2 (.v 5))) (.v 6)
private noncomputable def fr3:FQ.R:=.eq (.sub (.v 3) (.v 5)) (.v 6)
private noncomputable def fr4:FQ.R:=.eq (.add (.v 4) (.v 5)) (.k 0)
private noncomputable def fr5:FQ.R:=.lt (.v 0) (.mul 4 (.add (.v 1) (.add (.sub (.k 0) (.k 0)) (.k 0))))
private noncomputable def fr6:FQ.R:=.lt (.mul 4 (.add (.sub (.add (.v 1) (.sub (.v 2) (.mul 2 (.v 5)))) (.add (.sub (.v 3) (.mul 3 (.v 5))) (.v 6))) (.add (.sub (.v 4) (.v 5)) (.v 6)))) (.v 0)
private noncomputable def fr7:FQ.R:=.lt (.v 0) (.mul 4 (.add (.sub (.add (.v 1) (.sub (.v 2) (.mul 2 (.v 5)))) (.add (.sub (.v 3) (.mul 3 (.v 5))) (.v 6))) (.add (.sub (.v 4) (.v 5)) (.v 6))))
private noncomputable def fr8:FQ.R:=.lt (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 4))) (.v 0)
private noncomputable def fr9:FQ.R:=.eq (.v 1) (.k 0)
private noncomputable def fr10:FQ.R:=.lt (.v 0) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def fr11:FQ.R:=.lt (.sub (.v 1) (.v 2)) (.v 0)
private noncomputable def fr12:FQ.R:=.eq (.mulr (.v 3) 0) (.mul 4 (.add (.sub (.add (.k 0) (.v 0)) (.v 1)) (.v 2)))
private noncomputable def fr13:FQ.R:=.lt (.v 0) (.sub (.v 1) (.v 2))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4],[1,1,4,(-4),4]⟩,⟨[fr5,fr1,fr2,fr3,fr4],[1,(-1),(-4),4,(-4)]⟩,⟨[fr6,fr1],[1,1]⟩,⟨[fr7,fr1],[1,(-1)]⟩]
private theorem frk0:FQ.allOk 7 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr8,fr1,fr9],[1,1,4]⟩,⟨[fr10,fr1,fr9],[1,(-1),(-4)]⟩,⟨[fr8,fr9,fr1],[1,4,1]⟩,⟨[fr10,fr9,fr1],[1,(-4),(-1)]⟩]
private theorem frk1:FQ.allOk 5 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr11,fr12],[4,(-1)]⟩,⟨[fr13,fr12],[4,1]⟩]
private theorem frk2:FQ.allOk 4 frc2=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false
set_option Elab.async false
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
namespace Point39
variable {m b ν y z:ℤ}
private theorem psiInfoE45 (h:FifthJet.Trial.HigherE45 .psi m b ν y)
  (pole:m=0→0< z→min 0 b≤ y):Info psiSpecE45 m b ν y z:=by
 have x:=psiInfo h.1 pole
 exact ⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,
  fun a b=> (h.2.2.1 rfl a b).1,x.n4,x.m0,x.m1,x.m2,fun a=> (h.2.1 rfl a).2,x.m4,x.m5,
  fun a b=> ⟨(h.2.1 rfl a).1 b,rfl⟩,x.m7,x.pos,x.mn,fun a b=> (h.2.2.1 rfl a b).2⟩
private theorem auxInfoE45 (h:FifthJet.Trial.HigherE45 .aux m b ν y):
  Info auxSpecE45 m b ν y z:=by
 have x:=auxInfo (z:=z) h.1
 exact ⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,x.n2,x.n4,
  x.m0,x.m1,x.m2,x.m3,x.m4,x.m5,x.m6,x.m7,x.pos,x.mn,h.2.2.2 rfl⟩
end Point39
theorem MoveAt48.applyE48 {db dt:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (a48:MoveAt48 db dt kind n) (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (branch:FifthJet.Branch) (V:ℤ)
  (k:FifthJet.Trial) (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0≤ Q) (val:ValidE50 t (specE45 k) P Q)
  (plus:0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B) (bcz:kind=.zero→bc=0)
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
  (G=0→b = -1 → -1≤h) →
  FifthJet.Local branch (G/H) b 0 (Λ/H) V →
  (0<n.secondDenominator→0≤V) →
  FifthJet.Trial.HigherE45 k (G/H) b 0 S →
  (k=.psi→G/H=0→0< n.secondDenominator→min 0 b≤ S) →
  (0<G→0<n.leading+2*G-w-r→0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν→3≤h) ∧
    FifthJet.Local branch (G/H) b ν (Λ/H) V∧FifthJet.Trial.HigherE45 k (G/H) b ν S) →
  ∀ρ:ℤ,0≤ρ→8*(K-2*db-dt)-4*(w+db)-34-31*δ≤ρ →
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+
  boost51 (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt≤3*ρ →
  0≤P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r₀ w₀ δ v G K₀ e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp old pole fresh strong hnear ρ qn qh bo
 rcases a48 with ⟨rfl,rfl⟩|⟨rfl,raw⟩|⟨rfl,d,B,m,htd,raw⟩
 ·simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
  exact Point39.applyE45 pr j hj b Λ h c t bc branch V k S P pzero Q qp val range bc0 bci so hsp hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp old pole fresh strong hnear ρ qn ⟨qh,fun _ rise => by
   unfold boost51 at bo
   rw[if_pos (by omega)] at bo
   exact bo⟩
 ·let spec:=specE45 k
  let τ:=S
  have step (ν:ℤ) (_:FifthJet.Local branch (G/H) b ν (Λ/H) V)
    (w0:FifthJet.Trial.HigherE45 k (G/H) b ν S):Info spec (G/H) b ν τ n.secondDenominator:=by
   unfold spec τ
   cases k with
   | psi=> exact psiInfoE45 w0 (strong rfl)
   | aux=> exact auxInfoE45 w0
   | skip=> exact skipInfo w0.1
  have lp:=step 0 old fresh
  obtain ⟨dK,dr,dw,de⟩:=raw.paid pr
  change K₀-2*db=_ at dK
  change r₀-db=_ at dr
  change w₀+db=_ at dw
  change e=0 at de
  have d0:δ=0:=raw.low
  have v0:v=0:=raw.three
  have g0:G=0:=raw.noG
  have i0:bc=0:=by change bc≤δ at bci;omega
  have h0:=hh0 g0
  rw[g0] at lp hc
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
  have zz:=zeroCost (0-0+0) hH hzd hzdiv
   (by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f7 ProximityPrize.SubmissionBinaryLower.frk0 0 ⟨ζ,hb,dK,dr,dw,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f7 ProximityPrize.SubmissionBinaryLower.frk0 1 ⟨ζ,hb,dK,dr,dw,trivial⟩)) hL0 h0 (hp g0) lp
  have v:=val.zero (b:=0) q range (by decide) (by decide) (by decide)
   (by decide) hzd hsp (Int.emod_eq_zero_of_dvd h16) (by decide) (by decide)
   (by decide) (by decide) zz 0 (by decide) (by norm_num)
  simp only[Weight.score,Weight.localPrice,pzero,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
  linarith only[v,mul_nonneg qp qn]
 subst dt
 simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
 let r:=r₀-3*d+d%2
 let w:=w₀-d+d%2
 let K:=K₀-2*d
 let a:=n.leading-4*d+2*(d%2)
 have sh:=raw.normalize pr
 have v0:v=0:=raw.three
 have hb:H*b=4*(n.secondDenominator+K-r+w):=by
  unfold K r w
  exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f7 ProximityPrize.SubmissionBinaryLower.frk0 2 ⟨ζ,hb,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f7 ProximityPrize.SubmissionBinaryLower.frk0 3 ⟨ζ,hb,trivial⟩)
 obtain ⟨τρ,qn',qh',le⟩:=shiftPoint52 K r₀ w₀ δ d Q P.B P.C ρ
  (by have:=raw.pos;omega) plus.2.2 qn qh bo
 suffices hh:0≤P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)+Q*τρ by
  unfold Weight.score K r w at hh
  unfold Weight.score
  linarith only[le,hh]
 let spec:=specE45 k
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[pzero]
  ring
 rw[eq]
 have step (ν:ℤ) (_:FifthJet.Local branch (G/H) b ν (Λ/H) V)
   (w0:FifthJet.Trial.HigherE45 k (G/H) b ν S):Info spec (G/H) b ν τ n.secondDenominator:=by
  unfold spec τ
  cases k with
  | psi=> exact psiInfoE45 w0 (strong rfl)
  | aux=> exact auxInfoE45 w0
  | skip=> exact skipInfo w0.1
 have lp:=step 0 old fresh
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
  rw[h0] at q lp ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=zeroCost (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) (hp h0) lp
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  exact val.zero q range bc0 bci so' (sh.zero h0) hz hsp mod16 hw gap hn (fun h=> (v1 h).elim) zz τρ qn' qh'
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
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh hw ca py
   (farCost hH (by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f5 ProximityPrize.SubmissionBinaryLower.frk1 0 ⟨ζ,hb,zz,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f5 ProximityPrize.SubmissionBinaryLower.frk1 1 ⟨ζ,hb,zz,trivial⟩)) lp)
 by_cases hcG:n.secondNumerator≤n.crossPolynomial
 ·obtain ⟨h2g,hw⟩:=sh.atFar gp hcG
  exact add_nonneg (far hw (Or.inl h2g)) (mul_nonneg qp qn')
 have hLs:=(wall1_caseB_lt pr gp (lt_of_not_ge hcG)).2.2.2.1
 by_cases hLf:0<a+2*G-w-r
 ·have eq:n.leading+2*G-w₀-r₀=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at hnear
  obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,one,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f4 ProximityPrize.SubmissionBinaryLower.frk2 0 ⟨ζ,hb,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f4 ProximityPrize.SubmissionBinaryLower.frk2 1 ⟨ζ,hb,trivial⟩)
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
  have nw:=nearCost hH hGdiv hg (step ν one two) hb0 hν hwit hΛ hx hx4
  exact add_nonneg (val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h=> (v1 h).elim⟩ hhL hhX nw) (mul_nonneg qp qn')
 by_cases hw:w≤r
 ·exact add_nonneg (far hw (Or.inr (by clear * - hLf;omega))) (mul_nonneg qp qn')
 obtain ⟨hwr,h2r₀,h5⟩:=sh.atMain (hH.trans hgh) (lt_of_not_ge hcG) (le_of_not_gt hLf) (lt_of_not_ge hw)
 have h2r:w≤2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 ·have ht:H*b=4*(K-r+w):=by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f5 ProximityPrize.SubmissionBinaryLower.frk1 2 ⟨ζ,zz,hb,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f5 ProximityPrize.SubmissionBinaryLower.frk1 3 ⟨ζ,zz,hb,trivial⟩)
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0≤K-r+w:=by clear * - hw' hK hi;omega
  have tm:=costMainMult37 hH ht hL0 hh4
  have m2:2*H≤ G→spec.rest*H≤H*τ:=by
   intro mg
   have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH;omega:0< H)).mpr mg
   have bt:0≤b:=by by_contra! h';nlinarith only[ht,ht0,h',hH]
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
  exact val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _=> tm.1)
   (fun _=> tm.2.imp (fun le=> ⟨le,bucket15 hH ht le⟩) id)
   (fun hq=> mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) τρ qn' qh'.1
