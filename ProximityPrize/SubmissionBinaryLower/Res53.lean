import ProximityPrize.SubmissionBinaryLower.PayD53
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace ubf
section
structure Valid49 (t:ℤ) (d:Spec) (P:Weight) (Q:ℤ):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=0) -> 0<= z -> (t= -512 -> z=0) ->
  H%16=0 -> w<= r+i -> (e=1 -> w< r) -> (w<0 -> -w<= K) -> (v=1 -> e=0/\2<= r/\w<=0/\(w<0 -> 1-w<= K)) ->
  Zero45 H (K-r+w) L xT yT -> ∀ρ:ℤ,0<=ρ -> 8*K-4*w-34-31*i<=ρ -> 0<= P.localPrice K r w 0 e c L xT yT z v i b 0+Q*ρ
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=1) -> (v=1 -> e=1) -> 0<= z -> 16∣H -> H<= G -> (G=H\/2*H<= G) -> w<= r ->
  (2*G-i<= r\/2*G+a<= w+r) ->
  (4*(K-r+w)<= H\/(4*(K-r+w)=2*H/\0<= L)\/3*H<=4*(K-r+w)) ->
  Far45 H (K-r+w) yT ->
  0<= P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=1) -> 0<= z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<= G/\2*G<=3*c)) ->
  K=r-w -> 3*w<=2*r+3*i-4*v -> (16∣H/\(v=1 -> 2<= r/\e=1)) -> 0<= L -> -H<= xT ->
  Near d G H a r w i L xT yT -> 0<= P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=1) -> (v=1 -> e=1) -> 0<= z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<= G/\4*H<= c/\G-H<= c)) ->
  r< w -> w=2*G+a-r -> w<=2*r+i-4*v -> 5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<= G -> d.rest*H<= yT) ->
  (G=2*H -> 4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<= L)\/11*H<=4*(K-r+w)) ->
  (G=3*H -> (4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<= L /\ -H<= xT)\/17*H<=4*(K-r+w)) ->
  (G=H -> Main d H (K-r+w) L xT yT) ->
  (G=H -> 7*H<=4*(K-r+w) -> (4*(K-r+w)=7*H /\ -8*H<= yT)\/8*H<=4*(K-r+w)) ->
  ∀ρ:ℤ,0<=ρ -> 8*K-4*w-34-31*i<=ρ -> 0<= P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
theorem Valid45.fee49 {t:ℤ} {d:Spec} {P:Weight} (v:Valid45 t d P):Valid49 t d P 0:=by
 refine ⟨?_,v.far,v.near,?_⟩
 ·intro K r w e v0 i a H c L xT yT b z q rg b0 bi so src hz hsp mo hw gap hn h3 cost ρ _ _
  simpa using v.zero q rg b0 bi so src hz hsp mo hw gap hn h3 cost
 ·intro K r w G e v0 i a H c L xT yT b z q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5 y6 ρ _ _
  simpa using v.main q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5 y6
end
section
structure Reserve51 (K r w a v i u ρ:ℤ):Prop where
 pos:0<=ρ
 floor:8*K-4*w-34-31*i<=ρ
 bill:5*(8*K-4*w-34-31*i)-40*r<=3*ρ
 large:0<8*K-4*w-34-31*i -> 5*(8*K-4*w-34-31*i)-40*r+66<=3*ρ
 pole:u=0\/(u=1/\v=0/\3<=a/\1<=K+i/\2<=r+i)
structure Valid51 (t:ℤ) (d:Spec) (P:Weight) (Q:ℤ):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=0) -> 0<= z -> (t= -512 -> z=0) ->
  H%16=0 -> w<= r+i -> (e=1 -> w< r) -> (w<0 -> -w<= K) -> (v=1 -> e=0/\2<= r/\w<=0/\(w<0 -> 1-w<= K)) ->
  Zero45 H (K-r+w) L xT yT ->
  ∀u ρ:ℤ,Reserve51 K r w a v i u ρ -> (P.B-P.C-4*Q)*u<=P.localPrice K r w 0 e c L xT yT z v i b 0+Q*ρ
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=1) -> (v=1 -> e=1) -> 0<= z -> 16∣H -> H<= G -> (G=H\/2*H<= G) -> w<= r ->
  (2*G-i<= r\/2*G+a<= w+r) ->
  (4*(K-r+w)<= H\/(4*(K-r+w)=2*H/\0<= L)\/3*H<=4*(K-r+w)) ->
  Far45 H (K-r+w) yT ->
  ∀u ρ:ℤ,Reserve51 K r w a v i u ρ -> (P.B-P.C-4*Q)*u<=P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=1) -> 0<= z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<= G/\2*G<=3*c)) ->
  K=r-w -> 3*w<=2*r+3*i-4*v -> (16∣H/\(v=1 -> 2<= r/\e=1)) -> 0<= L -> -H<= xT ->
  Near d G H a r w i L xT yT -> ∀u ρ:ℤ,Reserve51 K r w a v i u ρ -> (P.B-P.C-4*Q)*u<=P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=1) -> (v=1 -> e=1) -> 0<= z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<= G/\4*H<= c/\G-H<= c)) ->
  r< w -> w=2*G+a-r -> w<=2*r+i-4*v -> 5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<= G -> d.rest*H<= yT) ->
  (G=2*H -> 4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<= L)\/11*H<=4*(K-r+w)) ->
  (G=3*H -> (4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<= L /\ -H<= xT)\/17*H<=4*(K-r+w)) ->
  (G=H -> Main d H (K-r+w) L xT yT) ->
  (G=H -> 7*H<=4*(K-r+w) -> (4*(K-r+w)=7*H /\ -8*H<= yT)\/8*H<=4*(K-r+w)) ->
  ∀u ρ:ℤ,Reserve51 K r w a v i u ρ -> (P.B-P.C-4*Q)*u<=P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
end
end ubf
end ProximityPrize.SubmissionBinaryLower.ube
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
private theorem threeSource {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hx:kind.threeCredit=1):
  n.finalSource=(if 0< n.secondNumerator then 1 else 0):=by
 apply pr.originY1
 cases kind<;>simp[TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hx ⊢
private theorem upl {H G c:ℤ} (hH:16<=H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:4*H<=G):4*H<=c:=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4<=m:=by by_contra! h;nlinarith only[h,hg,hH]
 have mm:4<=m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem upj {H b t:ℤ} (hH:16<=H) (ht:H*b=4*t)
  (le:4*t<=15*H):4*t<=14*H\/4*t=15*H:=by
 by_cases hb:b<=14
 ·left;nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
private theorem uzl {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hg:n.secondNumerator=0) (he:n.finalSource=1):
  n.secondNumerator-n.firstDirection<2*n.terminalDenominator+n.finalSource:=by
 obtain ⟨wf,hr,src,hw,_,_⟩:=ul6 pr hg
 have ha:=pr.first_numerator_nonneg
 have hc:=pr.cross_polynomial_nonneg
 have hv:=pr.wronskian
 have hD:=pr.D_eq
 have hF:=pr.second_factor
 have hE:=pr.umD
 have hi:kind.lowAllowance=0:=by
  have hh:kind.lowAllowance=0\/kind.lowAllowance=1:=by cases kind<;>decide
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
theorem ubf.uBTq {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4<=j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0<= Q) (val:Valid51 t ubL P Q)
  (range:ufo t ((2^j:ℕ):ℤ)) (bc0:0<=bc) (bci:bc<=kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (hsp:t= -512->n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b->b % 4=1->0<=h) ->
  FifthJet.Trial.un2 (G/H) (n.secondDenominator/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    FifthJet.Trial.un2 (G/H) (n.secondDenominator/H) b ν S) ->
  ∀ρ:ℤ,Reserve51 K r w n.leading v δ 0 ρ ->
  (P.B-P.C-4*Q)*0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear ρ paid
 let spec:=ubL
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[pzero]
  ring
 rw[eq]
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 obtain ⟨hc0,hGcase,hG2⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=uod pr
 have he:e=0\/e=1:=pr.second_source_simple
 have hi':0<=δ:=by clear * - hi;omega
 have hz:0<=n.secondDenominator:=pr.second_denominator_nonneg
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have hr0:0<=r:=by
  by_cases h:n.secondNumerator=0
  ·exact (ul6 pr h).2.1
  have hgp:0<n.secondNumerator:=by have:=pr.second_numerator_nonneg;clear * - this h;omega
  by_cases hd:n.secondNumerator<=n.crossPolynomial
  ·have:=(unb pr hgp hd).2.1
   clear * - this hgp hi;omega
  exact (ukb pr hgp (lt_of_not_ge hd)).2.2.1
 have hv':v+δ<=1:=by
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
 have so':4*v-3*δ+bc<=2*K-w:=by
  unfold v δ K w
  linarith only[so,pr.S_eq,pr.det_eq]
 rcases hGcase with h0|hg
 ·obtain ⟨_,_,src0,hw,hn,hv3⟩:=ul6 pr h0
  rw[h0] at q fresh ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=zero45 (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) fresh
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  have src3:v=1->e=0:=by
   intro hx
   have hY:=threeSource pr hx
   change n.secondNumerator=0 at h0
   rw[h0] at hY
   simpa [e] using hY
  exact val.zero q range bc0 bci so' src0 hz hsp mod16 hw (uzl pr h0) hn (fun h=> ⟨src3 h,hv3 h⟩) zz 0 ρ paid
 have gp:0<G:=by clear * - hH hg;omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear * - h gp<;>omega
 have hgh:H<=G:=by clear * - hH hg;omega
 have mg:1<= G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact hgh)
 have hm:=upk hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=src gp
 have ve44:v=1->e=1:=by
  intro hx
  have hY:=threeSource pr hx
  change 0< n.secondNumerator at gp
  rw[ite_eq_left gp] at hY
  exact hY
 have far:w<= r->(2*G-δ<= r\/2*G+n.leading<= w+r) ->
   (P.B-P.C-4*Q)*0<=P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e+Q*ρ:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh (by clear * - hH hm;omega) hw ca py
   (far45 hH (by linarith only[hb,zz]) mg fresh) 0 ρ paid
 by_cases hcG:n.secondNumerator<=n.crossPolynomial
 ·obtain ⟨_,h2g,hw⟩:=unb pr gp hcG
  exact far hw (Or.inl h2g)
 obtain ⟨_,hθ,_,hLs,hv3⟩:=ukb pr gp (lt_of_not_ge hcG)
 by_cases hLf:0<n.leading+2*G-w-r
 ·obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have h3w:3*w<=2*r+3*δ-4*v:=by
   rcases hv with h|h
   ·by_cases hgt:2*w>r+2*δ
    ·linarith only[hshift hgt,hθ,hkw,h]
    linarith only[hgt,hkw,hK,hi',h]
   have:=(hv1 h).2.2.1
   linarith only[this,h,hkw,hi']
  have hwit:4*(n.leading+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=pr.uiX
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[pr.uiX,pr.first_denominator_nonneg,hr,hMin]
  have hhL:0<=Λ:=hL0 (by rw[hb0];decide)
  have hhX: -H<=H*h:=by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H\/(G=2*H/\c=G)\/(3*H<= G/\2*G<=3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear * - hs' hH;omega,by clear * - hs' hH;omega⟩)
  have nw:=nearCost hH hGdiv hg (uys mg (by omega) hν.le two) hb0 hν hwit hΛ hx hx4
  have src3:v=1->e=1:=by
   intro hx
   have hY:=threeSource pr hx
   change 0< n.secondNumerator at gp
   rw[ite_eq_left gp] at hY
   exact hY
  exact val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h=> ⟨hv3 h,src3 h⟩⟩ hhL hhX nw 0 ρ paid
 by_cases hw:w<=r
 ·exact far hw (Or.inr (by clear * - hLf;omega))
 obtain ⟨_,_,_,_,hcase⟩:=uwK pr (by clear * - hH hgh;omega) (lt_of_not_ge hw)
 rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0<=K-r+w:=by clear * - hw' hK hi;omega
  have tm:=uve hH ht hL0 hh4
  have bt:0<=b:=by by_contra! h';nlinarith only[ht,ht0,h',hH]
  have lp:=uys mg bt (by omega) fresh
  rw[min_eq_left bt] at lp
  have m2:2*H<= G->spec.rest*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear * - hH;omega
   nlinarith only[hc,hH,m0]
  have hm':G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<= G/\4*H<= c/\G-H<= c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,upl hH hGdiv hc hs'.1,ch⟩))
  refine val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _=> tm.1)
   (fun _=> tm.2.imp (fun le=> ⟨le,upj hH ht le⟩) id)
   (fun hq=> mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ?_ 0 ρ paid
  intro hq seven
  have bg:7<= b:=by by_contra! h';nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(fresh.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
   exact .inl ⟨by rw[<-b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8<= b by omega])
 exact False.elim (hLf bad.2.2.2.2.2.1)
end
section
def u9f (db dt d:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers):Prop:= ∀
  (j:ℕ) (hj:4<=j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0<= Q) (val:Valid51 t ubL P Q) (plus:0<= P.A/\0<= P.B/\P.C+4*Q<= P.B)
  (range:ufo t ((2^j:ℕ):ℤ)) (bc0:0<=bc) (bci:bc<=kind.lowAllowance) (bcz:kind=.zero->bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (hsp:t= -512->n.secondDenominator=0),
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b->b % 4=1->0<=h) ->
  FifthJet.Trial.un2 (G/H) (n.secondDenominator/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    FifthJet.Trial.un2 (G/H) (n.secondDenominator/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-dt)-4*(w+db)-34-31*δ<=ρ ->
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+urP (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt <=3*ρ ->
  0<=P.score (K-2*db-dt) (r-db-dt-d) (w+db-d) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*(ρ+4*d+8*dt)
theorem u9f.free {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n):u9f 0 0 0 kind n:=by
 intro j hj b Λ h c t bc V S P pzero Q qp val plus range bc0 bci bcz so hsp
 intro H r w δ v G K e g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ pos floor more
 simp only[mul_zero,sub_zero,add_zero] at floor more ⊢
 have aux:Reserve51 K r w n.leading v δ 0 ρ:=by
  refine ⟨pos,floor,?_,?_,Or.inl rfl⟩
  ·unfold urP at more;split_ifs at more<;>omega
  intro h
  unfold urP at more;split_ifs at more<;>omega
 have z:=ubf.uBTq pr j hj b Λ h c t bc V S P pzero Q qp val range bc0 bci so hsp
  g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ aux
 simpa only [mul_zero] using z
theorem ubf.uCX0 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (db:ℤ) (raw:MoveRaw47 db kind n)
  (j:ℕ) (hj:4<=j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0<= Q) (val:Valid51 t ubL P Q) (plus:0<= P.A/\0<= P.B)
  (range:ufo t ((2^j:ℕ):ℤ)) (bc0:0<=bc) (bci:bc<=kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (hsp:t= -512->n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b->b % 4=1->0<=h) ->
  FifthJet.Trial.un2 (G/H) (n.secondDenominator/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    FifthJet.Trial.un2 (G/H) (n.secondDenominator/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-n.leading)-4*(w+db)-34-31*δ<=ρ ->
  0<=P.score (K-2*db-n.leading) (r-db-n.leading) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear ρ n0 n1
 obtain ⟨dK,dr,dw,de⟩:=raw.paid pr
 change K-2*db=_ at dK
 change r-db=_ at dr
 change w+db=_ at dw
 change e=0 at de
 have d0:δ=0:=raw.low
 have v0:v=0:=raw.three
 have g0:G=0:=raw.noG
 have i0:bc=0:=by change bc<=δ at bci;omega
 have h0:=hh0 g0
 rw[g0] at fresh hc
 rw[dK,dr,dw,g0,de,d0,v0,i0]
 have hzd:=pr.second_denominator_nonneg
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 change 16<= H at hH
 change 16∣H at h16
 have c0:c=0:=by simpa using hc
 have hX: -2*H<= H*h:=by nlinarith only[hH,hh]
 have q:Point6435 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
  ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   by decide,by decide,by decide⟩
 have zz:=zero45 (0-0+0) hH hzd hzdiv
  (by linarith only[hb,dK,dr,dw]) hL0 h0 fresh
 have v:=val.zero (b:=0) q range (by decide) (by decide) (by decide)
  (by decide) hzd hsp (Int.emod_eq_zero_of_dvd h16) (by decide) (by decide)
  (by decide) (by decide) zz 0 ρ ⟨n0,by omega,by omega,by omega,Or.inl rfl⟩
 simp only[Weight.score,Weight.localPrice,pzero,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
 linarith only[v]
theorem MoveRaw47.uBb4 {db:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (raw:MoveRaw47 db kind n) (pr:TerminalPointRows kind n):u9f db n.leading 0 kind n:=by
 intro j hj b Λ h c t bc V S P pzero Q qp val plus range bc0 bci bcz so hsp
 intro H r w δ v G K e g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ pos floor _
 have z:=ubf.uCX0 pr db raw j hj b Λ h c t bc V S P pzero Q qp val
  ⟨plus.1,plus.2.1⟩ range bc0 bci so hsp g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ pos floor
 simp only[sub_zero,mul_zero,add_zero]
 exact z.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
  (le_add_of_nonneg_right (mul_nonneg (by decide) pr.leading_nonneg)) qp))
end
end ProximityPrize.SubmissionBinaryLower.ube
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
open scoped BigOperators
attribute [local irreducible] Ndom
noncomputable section
namespace uct
section
open udk ubY.ubh
local notation "∂" => rationalDerivative
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem nz {u:K[X]} (un:u≠0):planeMap u≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr un
theorem nzL {u:K[X]} (un:u≠0):ext (planeMap u)≠0:=(_root_.map_ne_zero ext).mpr (nz un)
theorem wr (i j:Fin 3) {z:K[X]} (e:z^2=(D.gj i*D.gj j).derivative) :
 ∂ (ext (planeMap (D.gj i))*ext (planeMap (D.gj j)))=ext (planeMap z)^2:=by
 rw[<-map_mul,<-map_mul,uh8,ufU,
  <-e,map_pow,map_pow]
theorem derivV (s:ubh D):∂ (planeValue s)=planeDerivative s:=by
 let δ:=s.p.comp (Polynomial.X^2)
 have dn:δ≠0:=fun z=> s.hp ((uhb _).mp z)
 have non:=nz dn
 change ∂ (planeMap s.R/planeMap δ)=planeMap s.R.derivative/planeMap δ
 rw[uv7 _ _ non,ufU,
  ufU,show δ.derivative=0 from uif s.p,
  map_zero,mul_zero,add_zero]
 field_simp
theorem hform (s:ubh D) (P:EL):
 form D.f1 P=ext (planeMap (D.gj 2))*P^4+ext (planeMap (D.gj 1))*P^2+ext (planeMap (D.gj 0)):=by
 rw[form,(unF s).1]
 simp only[quartic,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
  Polynomial.map_X,eval_add,eval_mul,eval_C,eval_pow,eval_X]
theorem hfV (s:ubh D):form D.f1 (ext (planeValue s))=
  ext ((D.f1.map planeMap).eval (planeValue s)):=by
 rw[hform s,(unF s).1]
 simp only[quartic,eval_add,eval_mul,eval_C,eval_pow,eval_X,map_add,map_mul,map_pow]
theorem fform (s:ubh D) (P:EL):
 form D.f0 P=(P+ext (planeValue s))*∂ (form D.f1 P)+∂ (ext (planeValue s))*form D.f1 P:=by
 have t:∂ (P^4)=0:=by rw[show P^4=(P^2)^2 by ring,uhJ]
 rw[form,(unF s).2,hform s]
 simp only[quartic,(unF s).1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
  Polynomial.map_pow,Polynomial.map_X,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 simp only[ufR,ugO,t,uhJ,
  uh8,ufU,derivV,mul_zero,add_zero]
theorem dform (s:ubh D) (P:EL):
 quad D P=∂ (ext (planeMap (D.gj 1))*(ext (planeValue s)+P)):=by
 have ph:D.f0.coeff 2=(D.Pj 1).comp (Polynomial.X^2):=D.uvp 1
 rw[quad,mul_add,ufR,<-map_mul,uh8,
  us8 s,ph]
theorem onform (s:ubh D) {P:EL} (e:form D.f0 P=form D.f1 P*∂ P):
 (ext (planeValue s)+P)*∂ (form D.f1 P)=form D.f1 P*∂ (ext (planeValue s)+P):=by
 rw[fform s P,add_comm P] at e
 rw[ufR]
 linear_combination e-form D.f1 P*(CharTwo.add_self_eq_zero (∂ (ext (planeValue s))))
theorem dorder (data:A.TerminalData B r) (qn:q≠0) (x:L) :
 let v:=∂ (ext (planeMap (D.gj 1))*(ext (planeValue s)+ext (planeMap p)/ext (planeMap q)))
 v≠0/\ord x v=2*(ord x (ext (planeMap Ndom))+ord x (ext R)-
  ord x (ext (planeMap A.G))+ord x (ext A.P)):=by
 have ge:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 have gn:planeMap A.G≠0:=fun z=> nz qn (by rw[ge,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have en (u:E) (hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn
 have g:=en _ gn
 have sn:=nzL (C_ne_zero.mpr A.gamma_ne)
 have mn:=nzL (show Ndom≠0 by
  intro z
  have h:=udu
  rw[z,natDegree_zero] at h
  omega)
 have pn:ext A.P≠0:=by
  apply en
  intro z
  have e:=A.cross_eq B
  rw[z] at e
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz data.cross_ne)) e.symm
 have rn:=en _ data.R_ne
 have d:∂ (planeMap (D.gj 1)*(planeValue s+planeMap p/planeMap q))=
   (planeMap (C A.gamma)*planeMap Ndom*R/planeMap A.G*A.P)^2:=by
  rw[mul_add,ufR,rationalDerivative,rationalDerivative,(A.uAHD qn).1,
   add_pow_char _ _ 2,add_comm,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have z:=congrArg ext d
 rw[<-uh8,map_mul,map_add,map_div₀ ext (planeMap p) (planeMap q),map_pow,
  map_mul ext _ A.P,map_div₀ ext _ (planeMap A.G),map_mul ext _ R,map_mul ext _ (planeMap Ndom)] at z
 dsimp only
 rw[z]
 have u:=mul_ne_zero sn mn
 have w:=mul_ne_zero u rn
 have i:=div_ne_zero w g
 have l:=mul_ne_zero i pn
 refine ⟨pow_ne_zero 2 l,?_⟩
 rw[ord_pow x l,ord_mul x i pn,ord_div x w g,ord_mul x u rn,ord_mul x sn mn,uiZ]
 simp only[zero_add,Nat.cast_ofNat]
def Limits (n:TerminalPointNumbers) (N O:ℤ):Prop:=
 let a:=n.leading
 let w:=n.secondNumerator-n.firstDirection
 let e:=n.finalSource
 let r:=2*n.terminalDenominator+e
 let q:=n.wronskianOrder
 let h:=a+3*N+e-4*w
 let d:=2*(N+n.secondNumerator-w+r)-e-q
 0<=O/\(h<=O\/h+(n.middle+N)<=2*O)/\d<O /\
 4*q-2*a+h-(n.middle+N)+4*d+3<=6*O/\8*q-5*a+h+8*d+5<=12*O
theorem valid (data:A.TerminalData B r) (bn:D.gj 1≠0) (qn:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
 {x:L} {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
 {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
 {O:ℕ} (mini:3*kind.isNode+kind.threeCredit-2*kind.lowAllowance<=max 1 (O:ℤ))
 (h:Limits (data.pointNumbers x m) kind.isNode O):Valid D x O:=by
 let n:=data.pointNumbers x m
 obtain ⟨me,ai,av'⟩:=atSite.site_values
 have av:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 have bv:ord x (ext (planeMap (D.gj 1)))=n.middle+kind.isNode:=by
  rw[<-me];exact (sub_add_cancel _ _).symm
 have qv:ord x (ext (planeMap q))=n.wronskianOrder:=rfl
 have sv:=data.uAB7 x
 dsimp only at sv
 rw[<-hfV s,me] at sv
 let hv:=n.leading+3*kind.isNode+n.finalSource-4*(n.secondNumerator-n.firstDirection)
 have hvv:ord x (form D.f1 (ext (planeValue s)))=hv:=by
  rw[sv.2]
  change n.leading+3*kind.isNode+n.finalSource+4*(n.firstDirection-n.secondNumerator)=_
  dsimp[hv];ring
 obtain ⟨dn,de⟩:=dorder data qn x
 rw[me] at de
 have dval:2*(kind.isNode+n.firstDirection-n.firstNumerator+n.crossOrder)=
   2*(kind.isNode+n.secondNumerator-(n.secondNumerator-n.firstDirection)+
   (2*n.terminalDenominator+n.finalSource))-n.finalSource-n.wronskianOrder:=by
  have w:n.wronskianOrder=n.firstCoefficient+2*n.firstNumerator:=pr.wronskian
  have z:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=pr.second_factor
  have t:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=pr.D_eq
  have c:n.crossOrder=n.secondCoefficient+2*n.crossPolynomial:=pr.umD
  clear * - w z t c
  omega
 have val:=de.trans dval
 obtain ⟨oc,hc,dc,rb,ra⟩:=h
 constructor
 ·rw[ucj] at me
  unfold uw5
  rw[me,av',ai];omega
 refine ⟨bn,?_⟩
 intro P hn e
 have eq:=onform s e
 have vn:=sv.1
 rw[hform s] at eq hn vn hvv ⊢
 rw[dform s]
 apply bound x (nzL D.ucc) (nzL bn) (nzL qn) (wr 2 1 q2) (wr 2 0 p2) eq hn vn dn
 ·rw[hvv,bv];exact hc
 ·rw[val];exact dc
 ·rw[hvv,av,bv,qv,val];exact rb
 ·rw[hvv,av,qv,val];exact ra
end
section
open ube
def Meter (kind:TerminalSiteKind) (n:TerminalPointNumbers) (ρ:ℤ):Prop:=
 let a:=n.leading
 let w:=n.secondNumerator-n.firstDirection
 let j:=kind.lowAllowance
 let R:=8*n.determinantRoot-4*w+a+n.finalSource
 ∀ O:ℤ,Limits n kind.isNode O ->
 3*kind.isNode+kind.threeCredit-2*j<=max 1 O ->
 5*R+15*kind.isNode-42*j-31-15*min a (max 1 (n.middle+kind.isNode))-20*O+(if a≠1 /\ (0<O \/ kind.isNode=n.finalSource \/ 1<a) then 10 else 0)<=2*ρ /\
 (O=0 -> 5*R+35*kind.isNode-25-21*j<=ρ)
theorem income {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
 {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
 (data:A.TerminalData B r) (bn:D.gj 1≠0) (qn:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
 (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (cut pole:K[X]) {x:L} {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
 {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
 (c:rootMultiplicity x (cut.map jK)=0) (t:rootMultiplicity x (pole.map jK)=0):
 Meter kind (data.pointNumbers x m) (uhB D cut pole x):=by
 let n:=data.pointNumbers x m
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 have av:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 obtain ⟨me,al,_⟩:=atSite.site_values
 rw[me,ucj] at ro
 rw[ucj] at me av
 have rr:((D.ResY.map jK).rootMultiplicity x:ℤ)=11*kind.isNode+
  (8*n.determinantRoot-4*(n.secondNumerator-n.firstDirection)+n.leading+n.finalSource):=by
  have det:n.determinant=2*n.determinantRoot:=pr.det_eq
  have sv:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=pr.S_eq
  rw[ro,sv,det]
  ring
 have jp:0<=kind.lowAllowance:=by cases kind<;>decide
 have ne:0<=kind.isNode:=by cases kind<;>decide
 unfold Meter
 intro a w i v O lim mini
 have nn:0<=O:=by have z:=lim.1;omega
 have sp:Limits n kind.isNode (O.toNat:ℤ):=by rw[Int.toNat_of_nonneg nn];exact lim
 have h:=valid data bn qn p2 q2 atSite pr (by rw[Int.toNat_of_nonneg nn];exact mini) sp
 let due:=25+20*(Ndom.map jK).rootMultiplicity x+21*kind.lowAllowance.toNat
 have dueEq:(due:ℤ)=25+20*kind.isNode+21*kind.lowAllowance:=by
  unfold due
  push_cast
  rw[me,Int.toNat_of_nonneg jp]
 have rs:((D.ResY.map jK).rootMultiplicity x:ℤ)=11*kind.isNode+v:=rr
 have le:((cash D x ((D.ResY.map jK).rootMultiplicity x) due):ℤ)<=(uhB D cut pole x:ℤ):=by
  apply Int.ofNat_le.mpr
  unfold uhB
  rw[c,t,al,ite_eq_left (show (0:ℕ)=0/\(0:ℕ)=0 from ⟨rfl,rfl⟩)]
  exact le_trans (le_max_right _ _) (le_max_right _ _)
 constructor
 ·by_cases ok:0<O.toNat\/((D.ResY.map jK).rootMultiplicity x)≠5\/0<((D.gj 2).map jK).rootMultiplicity x\/27<=due
  case neg =>
   have ne:0<=kind.isNode:=by cases kind<;>decide
   have z:O=0:=by omega
   have ez:kind.isNode≠n.finalSource:=by
    intro eq
    have vv:=rs
    unfold v at vv
    omega
   have ll:=pr.leading_nonneg
   split_ifs <;> omega
  have bv:ord x (ext (planeMap (D.gj 1)))=n.middle+kind.isNode:=by
   have val:=atSite.site_values.1
   rw[<-val]
   exact (sub_add_cancel _ _).symm
  rw[ucj] at bv
  have l:=uBX9 (R:=((D.ResY.map jK).rootMultiplicity x)) (due:=due) h (by unfold due;omega) ok
  rw[av,bv,dueEq,rs,Int.toNat_of_nonneg nn] at l
  change 5*v+15*kind.isNode-42*kind.lowAllowance-31-15*min n.leading (max 1 (n.middle+kind.isNode))-20*O+(if n.leading≠1 /\ (0<O \/ kind.isNode=n.finalSource \/ 1<n.leading) then 10 else 0)<=_
  split_ifs at l ⊢<;>omega
 intro z
 rw[z,Int.toNat_zero] at h
 have l:=cash_zero (R:=((D.ResY.map jK).rootMultiplicity x)) (due:=due) h
 rw[dueEq,rs] at l
 change 5*v+35*kind.isNode-25-21*kind.lowAllowance<=_
 linarith only[l,le]
def Cost (k r w a e i ρ N O:ℤ):Prop:=
 5*(8*k-4*w+a+e)+15*N-42*i-31-15*a-20*O<=2*ρ
def ZeroLimit (a w r i v:ℤ):ℤ:=
 max (max (3+v-2*i) (a+3-4*w)) (max (3*r-2*a+3) (max ((7*a-12*w-4*r+3)/2) (3*a-5*w-2*r+1)))
def HighLimit (a w r e i v:ℤ):ℤ:=max (2*r-w+1+e-a) (3*e+v-2*i)
def SZ (k r w a e i v ρ:ℤ):Prop:=
 k<=a-2*w\/0<=2*a-2*w-r/\(e=1->a<=2*r)/\Cost k r w a e i ρ 1 (ZeroLimit a w r i v)
def SH (k r w a e i v ρ:ℤ):Prop:=
 5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*HighLimit a w r e i v+(if a≠1 then 10 else 0)<=2*ρ /\
 (2*r-w+e-a<0->3*e+v-2*i<=1->5*(8*k-4*w+a+e)+35*e-25-21*i<=ρ) /\
 (e=1 -> i=0 -> 1<a -> 2*r-w<a -> 80*k+5*w+40*a<=4*ρ+90*r+152)
theorem zero {kind:TerminalSiteKind} {n:TerminalPointNumbers} {ρ:ℤ}
 (pr:TerminalPointRows kind n) (pay:Meter kind n ρ)
 (ext0:kind.isNode=0 -> 0<n.firstNumerator -> n.initialSource=0)
 (hz:n.secondNumerator=0):
 let w:=n.secondNumerator-n.firstDirection
 let r:=2*n.terminalDenominator+n.finalSource
 SZ n.determinantRoot r w n.leading n.finalSource kind.lowAllowance kind.threeCredit ρ:=by
 intro w r
 by_cases k:n.determinantRoot<=n.leading-2*w
 ·exact .inl k
 right
 have wh:n.wronskianOrder=2*n.leading-2*w-r:=by
  have p:=pr.polar_eq
  have u:=pr.polar_triangle
  have v:=pr.shift_triangle
  have a:=pr.phi_eq
  have b:=pr.w_eq
  have d:=pr.D_eq
  have f:=pr.second_factor
  have e:=pr.wronskian
  dsimp[w,r] at *
  clear * - k hz p u v a b d f e
  omega
 have ne:kind.isNode<=1:=by cases kind<;>decide
 have l0:0<=kind.isNode:=by cases kind<;>decide
 have jp:kind.lowAllowance<=kind.isNode:=by cases kind<;>decide
 have h:=pr.middle_lower
 have l:=pr.leading_nonneg
 have z:=pr.second_source_simple
 have qe:0<=n.wronskianOrder:=by have:=pr.effective_pole_nonneg;have:=pr.effective_pole_cap;omega
 refine ⟨by omega,?_,?_⟩
 ·intro he
  have away:kind.isNode=0:=by
   by_contra bad
   have either:kind.isNode=0\/kind.isNode=1:=by cases kind<;>decide
   have node:kind.isNode=1:=either.resolve_left bad
   have eq:=pr.originY1 node
   rw[hz,ite_eq_right (by decide)] at eq
   omega
  have hw:w<r:=((uABY pr).atZero hz).2.1 he
  have hw0:=pr.wronskian
  have hs:=pr.second_factor
  have cd:=pr.D_eq
  have non:=pr.cross_polynomial_nonneg
  have fac:=pr.first_factor
  have head:=pr.first_source_simple
  have source:=ext0 away
  clear * - r w wh hw hw0 hs cd non fac head h jp l0 away source
  unfold r at *
  omega
 have ie:n.finalSource+kind.lowAllowance<=1:=by
  by_cases j:kind.isNode=1
  ·have o:=pr.originY1 j
   rw[hz,ite_eq_right (by decide)] at o
   omega
  omega
 let O:=ZeroLimit n.leading w r kind.lowAllowance kind.threeCredit
 have lo:3+kind.threeCredit-2*kind.lowAllowance<=O/\n.leading+3-4*w<=O/\3*r-2*n.leading+3<=O /\
  7*n.leading-12*w-4*r+2<=2*O/\3*n.leading-5*w-2*r+1<=O:=by
  unfold O ZeroLimit
  omega
 have vn:0<=kind.threeCredit:=by cases kind<;>decide
 have li:Limits n kind.isNode (O-1+kind.isNode):=by
  unfold Limits
  rw[wh]
  have en:n.finalSource+kind.isNode<=1:=by
   by_cases j:kind.isNode=1
   ·have o:=pr.originY1 j
    rw[hz,ite_eq_right (by decide)] at o
    omega
   omega
  clear * - lo l0 ne jp h l z hz ie en vn
  dsimp only[w,r] at *
  constructor<;>omega
 have bill:=(pay _ li (by omega)).1
 change 5*(8*n.determinantRoot-4*w+n.leading+n.finalSource)+15*1-42*kind.lowAllowance-31-15*n.leading-20*O<=_
 dsimp[w] at *
 split_ifs at bill<;>omega
def cap67 (a w r e i v:ℤ):ℤ:=
 let N:=1-e
 max (3*N+v-2*i) (max (min (a+3*N+e-4*w) (2*N+r+1-2*w))
   (max (3*r-2*a+2*N-e+1)
    (max ((-a-12*w+8*r+10*N-3*e+i+8)/6) ((-4*a-20*w+16*r+19*N-7*e+16)/12))))
def SZ67 (k r w a e i v ρ:ℤ):Prop:=
 k<=a-2*w \/ 5*(8*k-4*w+a+e)+15*(1-e)-42*i-31-15*a-20*cap67 a w r e i v+
 (if a≠1 then 10 else 0)<=2*ρ
private theorem safe67 (a w r e i v N b:ℤ)
 (ee:0<=e/\e<=1) (nn:0<=N) (en:N+e<=1) (ni:i<=N) (vn:0<=v)
 (bl:-i<=b) (bh:b<=2*r+1-a):
 let O:=cap67 a w r e i v+N+e-1
 let h:=a+3*N+e-4*w
 let q:=2*a-2*w-r
 let d:=2*(N-w+r)-e-q
 (3*N+v-2*i<=O) /\ 0<=O /\ (h<=O\/h+(b+N)<=2*O)/\d<O /\
 4*q-2*a+h-(b+N)+4*d+3<=6*O/\8*q-5*a+h+8*d+5<=12*O:=by
 let F:=cap67 a w r e i v
 let M:=1-e
 have lo:3*M+v-2*i<=F /\ min (a+3*M+e-4*w) (2*M+r+1-2*w)<=F /\
     3*r-2*a+2*M-e+1<=F /\
     -a-12*w+8*r+10*M-3*e+i+3<=6*F /\ -4*a-20*w+16*r+19*M-7*e+5<=12*F:=by
  unfold F M cap67
  dsimp only
  omega
 dsimp only
 unfold F M at lo
 omega
theorem uCSW {kind:TerminalSiteKind} {n:TerminalPointNumbers} {ρ:ℤ}
 (pr:TerminalPointRows kind n) (pay:Meter kind n ρ)
 (ext0:kind.isNode=0 -> 0<n.firstNumerator -> n.initialSource=0)
 (hz:n.secondNumerator=0):
 let w:=n.secondNumerator-n.firstDirection
 let r:=2*n.terminalDenominator+n.finalSource
 SZ67 n.determinantRoot r w n.leading n.finalSource kind.lowAllowance kind.threeCredit ρ:=by
 intro w r
 by_cases k:n.determinantRoot<=n.leading-2*w
 ·exact .inl k
 right
 have wh:n.wronskianOrder=2*n.leading-2*w-r:=by
  have p:=pr.polar_eq
  have u:=pr.polar_triangle
  have v:=pr.shift_triangle
  have a:=pr.phi_eq
  have b:=pr.w_eq
  have d:=pr.D_eq
  have f:=pr.second_factor
  have e:=pr.wronskian
  dsimp[w,r] at *
  clear * - k hz p u v a b d f e
  omega
 have ne:kind.isNode<=1:=by cases kind<;>decide
 have l0:0<=kind.isNode:=by cases kind<;>decide
 have jp:kind.lowAllowance<=kind.isNode:=by cases kind<;>decide
 have h:=pr.middle_lower
 have l:=pr.leading_nonneg
 have z:=pr.second_source_simple
 have qe:0<=n.wronskianOrder:=by have:=pr.effective_pole_nonneg;have:=pr.effective_pole_cap;omega
 have en:n.finalSource+kind.isNode<=1:=by
  by_cases j:kind.isNode=1
  ·have o:=pr.originY1 j
   rw[hz,ite_eq_right (by decide)] at o
   omega
  omega
 have vn:0<=kind.threeCredit:=by cases kind<;>decide
 have bh:n.middle<=2*r+1-n.leading:=by
  have h0:=pr.first_factor
  have h1:=pr.second_factor
  have h2:=pr.D_eq
  have h3:=pr.cross_polynomial_nonneg
  have h4:=pr.first_source_simple
  clear * - r h0 h1 h2 h3 h4
  unfold r
  omega
 have sm:=safe67 n.leading w r n.finalSource kind.lowAllowance kind.threeCredit kind.isNode
    n.middle (by omega) l0 (by omega) jp vn h bh
 let O:=cap67 n.leading w r n.finalSource kind.lowAllowance kind.threeCredit
 have li:Limits n kind.isNode (O+kind.isNode+n.finalSource-1):=by
  unfold Limits
  dsimp only
  rw[wh]
  simpa only [O,w,r,hz,add_zero] using sm.2
 have bill:=(pay _ li (by have:=sm.1;unfold O;omega)).1
 have dd:n.finalSource<=r:=by
  have:=pr.D_eq
  have:=pr.cross_polynomial_nonneg
  have:=pr.second_factor
  have:=pr.uiX
  unfold r
  omega
 have keep:n.leading=0 -> 0<O+kind.isNode+n.finalSource-1 :=by
  intro hl
  have ee:=pr.second_source_simple
  unfold O cap67;dsimp only
  omega
 split_ifs at bill ⊢ <;> (dsimp only [O,w,r] at *;omega)
theorem high {kind:TerminalSiteKind} {n:TerminalPointNumbers} {ρ:ℤ}
 (pr:TerminalPointRows kind n) (pay:Meter kind n ρ)
 (pos:0<n.secondNumerator):
 let w:=n.secondNumerator-n.firstDirection
 let r:=2*n.terminalDenominator+n.finalSource
 r<w -> w=2*n.secondNumerator+n.leading-r ->
 SH n.determinantRoot r w n.leading n.finalSource kind.lowAllowance kind.threeCredit ρ:=by
 intro w r hw he
 have sh:=uABY pr
 have qr:n.wronskianOrder=r:=by
  have cp:n.crossPolynomial<n.secondNumerator:=lt_of_not_ge fun h=>not_le.mpr hw (sh.atFar pos h).2
  rw[pr.wronskian,(sh.cross pos).1 cp]
  exact sh.pay.symm
 have ne:kind.isNode=n.finalSource:=by
  have o:kind.isNode=0\/kind.isNode=1:=by cases kind<;>decide
  rcases o with o|o
  ·exact o.trans (pr.exteriorY1 o pos).symm
  rw[o,pr.originY1 o,if_pos pos]
 have l0:0<=kind.isNode/\kind.isNode<=1:=by cases kind<;>decide
 have jp:kind.lowAllowance<=kind.isNode:=by cases kind<;>decide
 have h:=pr.middle_lower
 have l:=pr.leading_nonneg
 have vn:0<=kind.threeCredit:=by cases kind<;>decide
 have eligible (O:ℤ) (nn:0<=O) (en:2*r-w+1+n.finalSource-n.leading<=O):Limits n kind.isNode O:=by
  unfold Limits
  rw[qr]
  clear * - l0 ne jp h l hw he pos nn en
  dsimp only[w,r] at *
  constructor<;>omega
 constructor
 ·let O:=HighLimit n.leading w r n.finalSource kind.lowAllowance kind.threeCredit
  have lo:2*r-w+1+n.finalSource-n.leading<=O/\3*n.finalSource+kind.threeCredit-2*kind.lowAllowance<=O:=by
   unfold O HighLimit
   omega
  have bill:=(pay _ (eligible O (by omega) lo.1) (by omega)).1
  rw[ne] at bill
  simp only [eq_self,or_true,true_or,and_true] at bill
  unfold O at bill
  unfold w r at *
  split_ifs at bill ⊢ <;> omega
 constructor
 ·intro x y
  have bill:=(pay _ (eligible 0 (by decide) (by omega)) (by omega)).2 rfl
  rw[ne] at bill
  exact bill
 intro fe il al hot
 have vc:kind.threeCredit=0:=by
  have z:kind≠.three:=fun eq=>by have:=pr.three_leading eq;omega
  clear * - z
  cases kind <;> first | rfl | contradiction
 have hmid:2*n.middle<=4*n.secondNumerator+4*r-5*w:=by
  have cp:n.crossPolynomial<n.secondNumerator:=lt_of_not_ge fun u=>not_le.mpr hw (sh.atFar pos u).2
  have gg:=(sh.cross pos).1 cp
  have ur:=sh.pay
  have shift:=sh.shift
  have mp:=sh.midpay
  have wr:=sh.wr
  have pa:=sh.parity
  have em:=pr.effective_pole_nonneg
  clear * - gg ur shift mp wr pa hot he il h fe hw em
  unfold r w at *
  omega
 have bill:=(pay 3 (eligible 3 (by decide) (by omega)) (by omega)).1
 rw[if_pos (show n.leading≠1 /\ ((0:ℤ)<3 \/ kind.isNode=n.finalSource \/ 1<n.leading) by omega)] at bill
 clear * - bill hmid h he il ne fe
 unfold r w at *
 omega
end
end uct
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
set_option maxHeartbeats 5500000
set_option maxRecDepth 3600
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section
open ucP
local notation "E" => FractionRing K[X]
local notation "ext" => (extend jK)
open ube ucD.Jet49
structure Reserve53 (k r w e v i a G ρ T u:ℤ):Prop where
 pos:0<=ρ
 pole:0<=T/\T%2=0/\(T>0 -> v=0)/\(u=0\/(u=1/\3<=a/\1<=k+i/\2<=r+i)) /\
  (u=1 -> T%4=2)/\(u=0 -> T%4=0)
 floor:8*k-4*w-34-31*i+a+e<=ρ
 large:0<8*k-4*w-34-31*i -> 5*(8*k-4*w-34-31*i)-40*r+66<=3*(ρ+8*T+4*u)
 fixed:0<T -> 5*(8*k-4*w+a+e)-18*T+10*u<=ρ
 fixed67:0<T -> 5*(8*k-4*w+a+e)-4*T+10*u+48*i-28<=ρ
 tight:G=0 -> 2*w-2*i<=a/\a<=2*r+1+i
 zero:G=0 -> T=0 -> 0<=8*k-4*w-34-31*i+a+e ->
  5*(8*k-4*w+a+e)-40*r+10*a-2<=3*(ρ+34+31*i)
 mid:0<G -> r+i<w -> r-e<2*(w-G-i) -> 0<=8*k-4*w-34-31*i+a+e ->
  5*(8*k-4*w-34-31*i)-20*r+10*w-5*a+66<=3*(ρ+8*T)
 direct:0<G -> r+i<w -> T=0 -> e=0 -> 34<=8*k-4*w+a+e ->
  5*(8*k-4*w+a+e)-104-20*(2*r-w)-10*a<=3*ρ
 litZ:G=0 -> T=0 -> uct.SZ k r w a e i v ρ
 litZ67:G=0 -> T=0 -> uct.SZ67 k r w a e i v ρ
 litH:0<G -> r<w -> w=2*G+a-r -> T=0 -> uct.SH k r w a e i v ρ
theorem Reserve53.raw {ρ:ℤ} (pos:0<=ρ): Reserve53 0 0 0 0 0 0 0 0 ρ 0 0:=by
 constructor<;>intros<;>(first | omega | left;omega)
theorem uDis {i a h u y g G e p m k w r:ℤ} (s:uuC i a h u y g G e p m k w r)
  (z:G=0):2*w-2*i<=a/\a<=2*r+1+i:=by
 have wk:=(s.atZero z).1
 have low:=s.low
 have pol:=s.poly
 have fac:=s.factor
 have pay:=s.pay
 have num:=s.num
 have mid:=s.mid
 have tr:=s.triP
 have org:=s.org
 have bk:=(s.basic z.ge).2.1
 clear * - z wk low pol fac pay num mid tr org bk
 omega
private theorem uCNH {A B R due P:ℕ} {ρ:ℤ}
  (paid:((min ((R-due)+(if due<=R then uiW R A B else 0))
      ((R-due)+4*(R-due+34-9*P)):ℕ):ℤ)<=ρ) :
  (R:ℤ)-due<=ρ/\(due<=R ->
  5*((R:ℤ)-due)+2*due+18-20*B-10*A<=3*ρ\/15*((R:ℤ)-due)+408-108*P<=3*ρ):=by
 refine ⟨by omega,fun ok=>?_⟩
 rw[ite_eq_left ok] at paid
 unfold uiW at paid
 omega
private theorem uCNG {A B R N P:ℕ} {a h k r w e i d G ρ:ℤ}
  (low:i=0\/i=1) (rn:0<=r) (lead:0<=a) (src:e=0\/e=1)
  (add:a+h<=2*r+1) (hm: -i<=h) (dn:0<=d) (pole:(P:ℤ)=2*d)
  (aa:(A:ℤ)=a+4*d-2*(d%2)) (bb:(B:ℤ)=h+2*d+N)
  (ro:(R:ℤ)=11*N+8*k-4*w+a+e+16*d+2*(d%2))
  (pm:0<G -> r+i<w -> r-e<2*(w-G-i) -> 2*h+w<=2*r/\w<=2*r+i)
  (paid:let due:=34+11*N+31*i.toNat+8*P
     ((min ((R-due)+(if due<=R then uiW R A B else 0))
      ((R-due)+4*(R-due+34-9*P)):ℕ):ℤ)<=ρ) :
  8*k-4*w-34-31*i+a+e<=ρ /\
  (0<8*k-4*w-34-31*i -> 5*(8*k-4*w-34-31*i)-40*r+66<=3*(ρ+8*P+4*(d%2))) /\
  (P=0 -> 0<=8*k-4*w-34-31*i+a+e ->
   5*(8*k-4*w+a+e)-40*r+10*a-2<=3*(ρ+34+31*i)) /\
  (0<G -> r+i<w -> r-e<2*(w-G-i) -> 0<=8*k-4*w-34-31*i+a+e ->
   5*(8*k-4*w-34-31*i)-20*r+10*w-5*a+66<=3*(ρ+8*P)):=by
 let due:=34+11*N+31*i.toNat+8*P
 have hd:(due:ℤ)=34+11*N+31*i+8*P:=by unfold due;omega
 have paid':((min ((R-due)+(if due<=R then uiW R A B else 0))
      ((R-due)+4*(R-due+34-9*P)):ℕ):ℤ)<=ρ:=paid
 clear paid
 obtain ⟨base,more⟩:=uCNH paid'
 have da:0<=d%2:=by omega
 have ee:0<=e:=by omega
 have ia:0<= i:=by omega
 have iu:i<=1:=by omega
 have sn:0<=(N:ℤ):=by omega
 have pn:0<=(P:ℤ):=by omega
 have a0:a<=2*r+1+i:=by
  have h0: -i<=h:=hm
  omega
 clear paid' low src dn hm
 have floor:8*k-4*w-34-31*i+a+e<=ρ:=by linarith only[hd,base,ro,pole,da]
 refine ⟨floor,?_,?_,?_⟩
 ·intro pos
  have ok:due<=R:=by omega
  rcases more ok with cash|cap
  ·linarith only[cash,ro,hd,pole,da,lead,ee,add,aa,bb,ia,sn]
  ·linarith only[cap,floor,ro,hd,pole,da,lead,ee,pos,rn]
 ·intro z hi
  have ok:due<=R:=by omega
  have zz:(P:ℤ)=0:=by omega
  rcases more ok with cash|cap
  ·linarith only[cash,ro,hd,pole,da,add,aa,bb,sn,zz]
  ·linarith only[cap,ro,hd,pole,da,zz,a0,rn,iu,hi]
 intro gp up bill hi
 obtain ⟨mh,wc⟩:=pm gp up bill
 have ok:due<=R:=by omega
 rcases more ok with cash|cap
 ·linarith only[cash,ro,hd,pole,da,ee,mh,aa,bb,ia,sn]
 ·linarith only[cap,floor,ro,hd,pole,da,ee,wc,iu,lead,hi]
def up7 (kind:TerminalSiteKind) (n:TerminalPointNumbers) (c p ρ:ℤ):Prop :=
  ∀d m:ℤ,c=0 -> p=2*d -> 0<=d -> (0<d -> kind.threeCredit=0) ->
   (d%2=1 -> 4*d+d%2<=n.leading/\2*d+d%2<=n.middle+kind.lowAllowance /\
    2*d+d%2<=n.determinantRoot+kind.lowAllowance) ->
   uuC kind.lowAllowance (n.leading-4*d+2*(d%2)) (n.middle-2*d)
    (n.firstCoefficient-3*d+d%2) n.initialSource n.firstNumerator n.secondNumerator n.finalSource
    n.crossPolynomial m (n.determinantRoot-2*d)
    (n.secondNumerator-n.firstDirection-d+d%2) (2*n.terminalDenominator+n.finalSource-3*d+d%2) ->
   Reserve53 (n.determinantRoot-2*d) (2*n.terminalDenominator+n.finalSource-3*d+d%2)
    (n.secondNumerator-n.firstDirection-d+d%2) n.finalSource kind.threeCredit kind.lowAllowance
    (n.leading-4*d+2*(d%2)) n.secondNumerator ρ (2*d) (d%2)
theorem up7.free {kind:TerminalSiteKind} {n:TerminalPointNumbers} {ρ:ℤ}
  (pr:TerminalPointRows kind n) (d:up7 kind n 0 0 ρ):
  Reserve53 n.determinantRoot (2*n.terminalDenominator+n.finalSource) (n.secondNumerator-n.firstDirection)
   n.finalSource kind.threeCredit kind.lowAllowance n.leading n.secondNumerator ρ 0 0:=by
 have sh:=uABY pr
 specialize d 0 n.effectivePole rfl rfl (by decide) (by intro h;omega) (by intro h;omega)
 simpa using d (by simpa using sh)
theorem up7.fixed {kind:TerminalSiteKind} {n:TerminalPointNumbers} {ρ d B m:ℤ}
  (pr:TerminalPointRows kind n) (raw:uuB d kind n B m) (pay:up7 kind n 0 (2*d) ρ):
  Reserve53 (n.determinantRoot-2*d) (2*n.terminalDenominator+n.finalSource-3*d+d%2)
   (n.secondNumerator-n.firstDirection-d+d%2) n.finalSource kind.threeCredit kind.lowAllowance
   (n.leading-4*d+2*(d%2)) n.secondNumerator ρ (2*d) (d%2):=
 pay d _ rfl rfl (le_trans (by decide) raw.pos) (fun _=>raw.three)
  (fun _=>⟨raw.a,raw.b,raw.det⟩) (raw.normalize pr)
private theorem uDiq {n:TerminalPointNumbers} {kind:TerminalSiteKind}
  {x:L} {A B:Polynomial L} {R c p N ρ:ℕ} (bn:B≠0)
  (pr:TerminalPointRows kind n)
  (aa:(A.rootMultiplicity x:ℤ)=n.leading) (bb:(B.rootMultiplicity x:ℤ)=n.middle+N)
  (ro:(R:ℤ)=11*(N:ℤ)+n.leading+n.finalSource+4*n.resultantDirection)
  (ni:kind.lowAllowance<=N)
  (guard:uqw x A B R (34+11*N+31*kind.lowAllowance.toNat+20*c+8*p) (9*p)<=ρ)
  (pole:p≠0 -> u02 R c p kind.lowAllowance.toNat<=ρ)
  (meter:c=0->p=0->uct.Meter kind n ρ)
  (direct:uAYh kind n c p ρ)
  (ext0:kind.isNode=0 -> 0<n.firstNumerator -> n.initialSource=0):up7 kind n c p ρ:=by
 intro d m c0 p2 dn v0 odd sh
 have cp:c=0:=Int.ofNat_eq_zero.mp c0
 have de:=pr.det_eq
 have sr:=pr.S_eq
 have rn:=(sh.basic pr.second_numerator_nonneg).1
 have add: n.leading-4*d+2*(d%2)+(n.middle-2*d)<=
   2*(2*n.terminalDenominator+n.finalSource-3*d+d%2)+1:=by
  have eq:=sh.factor
  have ur:=sh.pay
  have poly:=sh.poly
  have org:=sh.org
  clear * - eq ur poly org
  omega
 simp only[uqw,cash51,upW,ite_eq_right bn,cp,mul_zero,add_zero] at guard
 have po:=uCNG (A:=A.rootMultiplicity x) (B:=B.rootMultiplicity x) (R:=R) (N:=N)
  (ρ:=(ρ:ℤ)) (k:=n.determinantRoot-2*d) (i:=kind.lowAllowance) (d:=d)
  sh.low rn sh.lead sh.src add sh.mid dn p2 (by clear * - aa;omega) (by clear * - bb;omega)
  (by clear * - ro sr de;omega) (uA80 sh) (Int.ofNat_le.mpr guard)
 obtain ⟨floor,large,z,mid⟩:=po
 rw[p2] at large mid
 refine ⟨by omega,?_,floor,large,?_,?_,uDis sh,fun _ h=>z (by omega),mid,?_,?_,?_,?_⟩
 ·have lo:=sh.low
  clear * - add odd v0 dn lo
  refine ⟨by omega,by omega,fun h=>v0 (by omega),?_,by omega,by omega⟩
  by_cases h:d%2=1
  ·have:=odd h
   right
   omega
  left
  omega
 ·intro hp
  have hn:p≠0:=by omega
  have h:=pole hn
  rw[u02,ite_eq_right hn,cp] at h
  clear * - ro sr de p2 h ni
  omega
 ·intro hp
  have hn:p≠0:=by omega
  have h:=pole hn
  rw[u02,ite_eq_right hn,cp] at h
  clear * - ro sr de p2 h ni
  omega
 ·intro gp up zz fe hi
  have dz:d=0:=by omega
  subst d
  simp only[Int.zero_emod,mul_zero,sub_zero,add_zero] at up hi ⊢
  exact direct c0 (by omega) gp up fe hi
 ·intro z t
  have dz:d=0:=by omega
  have l:=uct.zero pr (meter cp (by omega)) ext0 z
  subst d
  simpa only [Int.zero_emod,mul_zero,sub_zero,add_zero] using l
 ·intro z t
  have dz:d=0:=by omega
  have l:=uct.uCSW pr (meter cp (by omega)) ext0 z
  subst d
  simpa only [Int.zero_emod,mul_zero,sub_zero,add_zero] using l
 ·intro gp hw he ht
  have dz:d=0:=by omega
  subst d
  simp only[Int.zero_emod,mul_zero,sub_zero,add_zero] at hw he ⊢
  exact uct.high pr (meter cp (by omega)) gp hw he
theorem NativeAlphaData.TerminalData.utH {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cut pole:K[X]) (x:L) {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
  {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
  (bn:D.gj 1≠0) (qn:q≠0)
  (direct:uAYh kind (data.pointNumbers x m) (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole)))
   (uhB D cut pole x))
  : up7 kind (data.pointNumbers x m) (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole)))
   (uhB D cut pole x):=by
 let n:=data.pointNumbers x m
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 have aa:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 have bb:ord x (ext (planeMap (D.gj 1)))=n.middle+ord x (ext (planeMap Ndom)):=by
  change _=_-_+_
  exact (sub_add_cancel _ _).symm
 obtain ⟨node,low,_⟩:=atSite.site_values
 rw[ucj] at aa
 rw[ucj,ucj] at bb ro
 rw[ucj,ucj] at direct ⊢
 have nb:(D.gj 1).map jK≠0:=fun h=>bn ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 rw[ucj] at node
 have ni:kind.lowAllowance<=kind.isNode:=by cases kind<;>decide
 have ext0:kind.isNode=0 -> 0<(data.pointNumbers x m).firstNumerator -> (data.pointNumbers x m).initialSource=0:=by
  intro away ha
  have loc:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
  have cp:IsCoprime A.G A.layer.den:=by
   obtain ⟨u,v,h⟩:=A.layer.coprime
   let iv:=C A.gamma⁻¹
   have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
   refine ⟨u*iv,v-u*iv*A.nu,?_⟩
   unfold NativeAlphaData.G alphaG
   calc
    _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
    _=_:=by rw[unit,mul_one,h]
  have mn:Ndom≠0:=by
   intro z
   have h:=udu
   rw[z,natDegree_zero] at h
   omega
  have O:ord x (ext (planeMap Ndom))=0:=atSite.site_values.1.trans away
  change 0<ord x (ext (planeMap A.G)) at ha
  change ord x (ext (planeMap A.Y))=0
  rw[ucj] at ha O ⊢
  have gm:(A.G.map jK).eval x=0:=by
   by_contra nx
   rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
   exact lt_irrefl _ ha
  have dm:(A.layer.den.map jK).eval x≠0:=by
   intro en
   obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
   have H:=congrArg (eval x) h
   change (u*A.G.map jK+v*A.layer.den.map jK).eval x=(1:L[X]).eval x at H
   simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
   exact zero_ne_one H
  have mm:(Ndom.map jK).eval x≠0:=by
   intro z
   have u:=(rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr mn)).mpr z
   omega
  have ym:(A.Y.map jK).eval x≠0:=by
   intro z
   have H:=congrArg (fun p:K[X]=> (p.map jK).eval x) loc
   simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,eval_mul,eval_pow,eval_add,
    z,gm,mul_zero,zero_pow (by decide:(4:ℕ)≠0),add_zero] at H
   exact mul_ne_zero mm (pow_ne_zero 4 dm) H
  rw[rootMultiplicity_eq_zero ym,Nat.cast_zero]
 apply uDiq nb pr aa bb ro (ni.trans node.ge) _ _ (uct.income data bn qn p2 q2 r2 cut pole atSite pr) direct ext0
 ·unfold uhB
  rw[low]
  exact le_max_left _ _
 intro pn
 unfold uhB
 rw[low,ite_eq_right (by simp[pn])]
 exact le_trans (le_max_left _ _) (le_max_right _ _)
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
