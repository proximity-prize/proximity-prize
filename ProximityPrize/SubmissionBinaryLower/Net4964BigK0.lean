import ProximityPrize.SubmissionBinaryLower.PayD53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace ubf
section
structure Valid49 (t:ℤ)(d:Spec)(P:Weight)(Q:ℤ):Prop where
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
lemma Valid45.fee49 {t:ℤ} {d:Spec} {P:Weight}(v:Valid45 t d P):Valid49 t d P 0:=by
 refine ⟨?_,v.far,v.near,?_⟩
 .intro K r w e v0 i a H c L xT yT b z q rg b0 bi so src hz hsp mo hw gap hn h3 cost ρ _ _
  simpa using v.zero q rg b0 bi so src hz hsp mo hw gap hn h3 cost
 .intro K r w G e v0 i a H c L xT yT b z q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5 y6 ρ _ _
  simpa using v.main q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5 y6
end
section
structure Reserve51 (K r w a v i u ρ:ℤ):Prop where
 pos:0<=ρ
 floor:8*K-4*w-34-31*i<=ρ
 bill:5*(8*K-4*w-34-31*i)-40*r<=3*ρ
 large:0<8*K-4*w-34-31*i -> 5*(8*K-4*w-34-31*i)-40*r+66<=3*ρ
 pole:u=0\/(u=1/\v=0/\3<=a/\1<=K+i/\2<=r+i)
structure Valid51 (t:ℤ)(d:Spec)(P:Weight)(Q:ℤ):Prop where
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
private lemma threeSource {a:TerminalSiteKind} {n:TerminalPointNumbers}(c:TerminalPointRows a n)(b:a.threeCredit=1):
  n.finalSource=(if 0< n.secondNumerator then 1 else 0):=by
 apply c.originY1
 cases a<;>simp[TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at b ⊢
private lemma upl {H G c:ℤ}(a:16<=H)(d:H∣G)(b:c=G-H*((G/H)%2))(e:4*H<=G):4*H<=c:=by
 obtain ⟨m,rfl⟩:=d;rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at b
 have g:4<=m:=by by_contra! h;nlinarith only[h,e,a]
 have f:4<=m-m%2:=by omega
 nlinarith only[f,a,b]
private lemma upj {H b t:ℤ}(a:16<=H)(d:H*b=4*t)(e:4*t<=15*H):4*t<=14*H\/4*t=15*H:=by
 by_cases c:b<=14
 .left;nlinarith only[c,a,d]
 right
 nlinarith only[e,d,a,c]
private lemma uzl {b:TerminalSiteKind} {n:TerminalPointNumbers}(a:TerminalPointRows b n)(c:n.secondNumerator=0)(o:n.finalSource=1):
  n.secondNumerator-n.firstDirection<2*n.terminalDenominator+n.finalSource:=by
 obtain ⟨wf,hr,src,hw,_,_⟩:=ul6 a c;have l:=a.first_numerator_nonneg;have m:=a.cross_polynomial_nonneg;have r:=a.wronskian;have i:=a.D_eq;have k:=a.second_factor;have j:=a.umD
 have p:b.lowAllowance=0:=by
  have d:b.lowAllowance=0\/b.lowAllowance=1:=by cases b<;>decide
  rcases d with h|h
  .exact h
  exact (by have:=src h;omega)
 have g:=a.phi_eq;have q:=a.loss;have f:=a.shift_cap;have e:=a.middle_plane;have low:=a.middle_lower;have en:=a.effective_pole_nonneg;unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at e;omega
lemma ubf.uBTq {i:TerminalSiteKind} {n:TerminalPointNumbers}(a:TerminalPointRows i n)(j:ℕ)(hj:4<=j)(b Λ h c:ℤ)(t:ℤ)(d:ℤ)(V:ℤ)(S:ℤ)(P:Weight)(al:P.V=0)(Q:ℤ)(qp:0<= Q)(y:Valid51 t ubL P Q)(l:ufo t ((2^j:ℕ):ℤ))(m:0<=d)(o:d<=i.lowAllowance)(so:4*i.threeCredit-3*i.lowAllowance+d<=n.resultantDirection)(av:t= -512→n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ);let r:=2*n.terminalDenominator+n.finalSource;let w:=n.secondNumerator-n.firstDirection;let δ:=i.lowAllowance;let v:=i.threeCredit;let G:=n.secondNumerator;let K:=n.determinantRoot;let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b→b % 4=1->0<=h) ->
  FifthJet.Trial.un2 (G/H) (n.secondDenominator/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    FifthJet.Trial.un2 (G/H) (n.secondDenominator/H) b ν S) ->
  ∀ρ:ℤ,Reserve51 K r w n.leading v δ 0 ρ ->
  (P.B-P.C-4*Q)*0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ d (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear ρ paid;let an:=ubL;let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ d
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ d (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ;rw[al];ring
 rw[eq];obtain ⟨hH,h16,_,_⟩:=H_properties j hj;obtain ⟨hc0,hGcase,hG2⟩:=unj H G c hH a.second_numerator_nonneg hGdiv hc;obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=uod a;have he:e=0\/e=1:=a.second_source_simple;have ad:0<=δ:=by clear*-hi;omega
 have hz:0<=n.secondDenominator:=a.second_denominator_nonneg;have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have ah:0<=r:=by
  by_cases h:n.secondNumerator=0
  .exact (ul6 a h).2.1
  have ac:0<n.secondNumerator:=by have:=a.second_numerator_nonneg;clear*-this h;omega
  by_cases hd:n.secondNumerator<=n.crossPolynomial
  .have:=(unb a ac hd).2.1
   clear*-this ac hi;omega
  exact (ukb a ac (lt_of_not_ge hd)).2.2.1
 have aw:v+δ<=1:=by
  by_cases h:v=1
  .have:=(hv1 h).1;clear*-this h;omega
  clear*-h hv hi;omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,ad,by clear*-hv aw;omega,ah,a.leading_nonneg,hK,hs,
   fun h=> ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h=> by
    rcases he with h'|h'
    .rw[h'];exact ah
    rw[h'];exact he1 h h',
   by unfold r e;clear*-hj;omega⟩
 have x:4*v-3*δ+d<=2*K-w:=by
  unfold v δ K w;linarith only[so,a.S_eq,a.det_eq]
 rcases hGcase with h0|hg
 .obtain ⟨_,_,src0,hw,hn,hv3⟩:=ul6 a h0
  rw[h0] at q fresh ⊢;rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=zero45 (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) fresh
  have ak:H%16=0:=Int.emod_eq_zero_of_dvd h16
  have z:v=1→e=0:=by
   intro g;have f:=threeSource a g;change n.secondNumerator=0 at h0;rw[h0] at f;simpa [e] using f
  exact y.zero q l m o x src0 hz av ak hw (uzl a h0) hn (fun h=> ⟨z h,hv3 h⟩) zz 0 ρ paid
 have gp:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases a.coprime_second with h|h<;>clear*-h gp<;>omega
 have p:H<=G:=by clear*-hH hg;omega
 have k:1<= G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact p)
 have hm:=upk hH hGdiv hc p;rw[ite_eq_left gp];have ab:=src gp
 have ae:v=1→e=1:=by
  intro g;have f:=threeSource a g;change 0< n.secondNumerator at gp;rw[ite_eq_left gp] at f;exact f
 have far:w<= r->(2*G-δ<= r\/2*G+n.leading<= w+r) ->
   (P.B-P.C-4*Q)*0<=P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ d e+Q*ρ:=by
  intro hw ca;have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact y.far q l m o x ab ae hz h16 p (by clear*-hH hm;omega) hw ca py
   (far45 hH (by linarith only[hb,zz]) k fresh) 0 ρ paid
 by_cases af:n.secondNumerator<=n.crossPolynomial
 .obtain ⟨_,h2g,hw⟩:=unb a gp af
  exact far hw (Or.inl h2g)
 obtain ⟨_,hθ,_,hLs,hv3⟩:=ukb a gp (lt_of_not_ge af)
 by_cases aa:0<n.leading+2*G-w-r
 .obtain ⟨hb0,ν,hν,hMin,hΛ,g,hx4,two⟩:=hnear gp aa hLs
  have s:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have ao:3*w<=2*r+3*δ-4*v:=by
   rcases hv with h|h
   .by_cases ag:2*w>r+2*δ
    .linarith only[hshift ag,hθ,s,h]
    linarith only[ag,s,hK,ad,h]
   have:=(hv1 h).2.2.1;linarith only[this,h,s,ad]
  have am:4*(n.leading+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=a.first_denominator_nonneg;have:=a.uiX;rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   .rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[a.uiX,a.first_denominator_nonneg,hr,hMin]
  have aq:0<=Λ:=hL0 (by rw[hb0];decide)
  have ar: -H<=H*h:=by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]
  have ap:G=H\/(G=2*H/\c=G)\/(3*H<= G/\2*G<=3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   .exact .inl hs'
   .exact .inr (.inl hs')
   .exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   .exact .inr (.inr ⟨by clear*-hs' hH;omega,by clear*-hs' hH;omega⟩)
  have nw:=nearCost hH hGdiv hg (uys k (by omega) hν.le two) hb0 hν am hΛ g hx4
  have z:v=1→e=1:=by
   intro g;have f:=threeSource a g;change 0< n.secondNumerator at gp;rw[ite_eq_left gp] at f;exact f
  exact y.near q l m o x ab hz ap s ao ⟨h16,fun h=> ⟨hv3 h,z h⟩⟩ aq ar nw 0 ρ paid
 by_cases hw:w<=r
 .exact far hw (Or.inr (by clear*-aa;omega))
 obtain ⟨_,_,_,_,hcase⟩:=uwK a (by clear*-hH p;omega) (lt_of_not_ge hw)
 rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
 .have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have aj:r<w:=lt_of_not_ge hw;have ai:0<=K-r+w:=by clear*-aj hK hi;omega
  have tm:=uve hH ht hL0 hh4;have bt:0<=b:=by by_contra! h';nlinarith only[ht,ai,h',hH]
  have lp:=uys k bt (by omega) fresh
  rw[min_eq_left bt] at lp
  have m2:2*H<= G->an.rest*H<=H*τ:=by
   intro k;have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear*-hH;omega:0< H)).mpr k
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear*-hH;omega
   nlinarith only[hc,hH,m0]
  have au:G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<= G/\4*H<= c/\G-H<= c):=by
   rcases hm with hs'|hs'|hs'|hs'
   .exact .inl hs'
   .exact .inr (.inl hs')
   .exact .inr (.inr (.inl hs'))
   .exact .inr (.inr (.inr ⟨hs'.1,upl hH hGdiv hc hs'.1,ch⟩))
  refine y.main q l m o x ab ae hz au aj hwr h2r h5 m2 (fun _=> tm.1)
   (fun _=> tm.2.imp (fun le=> ⟨le,upj hH ht le⟩) id)
   (fun hq=> mainCost hH ht ai hL0 hh4 (hh1 hq) lp hq) ?_ 0 ρ paid
  intro hq seven;have bg:7<= b:=by by_contra! h';nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  .have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(fresh.2.2.1 hp).2.2.2.2.2.2.1 b7.symm;exact .inl ⟨by rw[<-b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8<= b by omega])
 exact False.elim (aa bad.2.2.2.2.2.1)
end
section
def u9f (db dt d:ℤ)(a:TerminalSiteKind)(n:TerminalPointNumbers):Prop:=∀
  (j:ℕ) (hj:4<=j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0<= Q) (val:Valid51 t ubL P Q) (plus:0<= P.A/\0<= P.B/\P.C+4*Q<= P.B)
  (range:ufo t ((2^j:ℕ):ℤ)) (bc0:0<=bc) (bci:bc<=a.lowAllowance) (bcz:a=.zero->bc=0)
  (so:4*a.threeCredit-3*a.lowAllowance+bc<=n.resultantDirection)
  (hsp:t= -512→n.secondDenominator=0),
  let H:ℤ:=((2^j:ℕ):ℤ);let r:=2*n.terminalDenominator+n.finalSource;let w:=n.secondNumerator-n.firstDirection;let δ:=a.lowAllowance;let v:=a.threeCredit;let G:=n.secondNumerator;let K:=n.determinantRoot;let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b→b % 4=1->0<=h) ->
  FifthJet.Trial.un2 (G/H) (n.secondDenominator/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    FifthJet.Trial.un2 (G/H) (n.secondDenominator/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-dt)-4*(w+db)-34-31*δ<=ρ ->
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+urP (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt <=3*ρ ->
  0<=P.score (K-2*db-dt) (r-db-dt-d) (w+db-d) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*(ρ+4*d+8*dt)
lemma u9f.free {a:TerminalSiteKind} {n:TerminalPointNumbers}(f:TerminalPointRows a n):u9f 0 0 0 a n:=by
 intro j hj b Λ h c t bc V S P pzero Q qp val plus range bc0 bci bcz so hsp;intro H r w δ v G K e g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ pos floor more;simp only[mul_zero,sub_zero,add_zero] at floor more ⊢
 have d:Reserve51 K r w n.leading v δ 0 ρ:=by
  refine ⟨pos,floor,?_,?_,Or.inl rfl⟩
  .unfold urP at more;split_ifs at more<;>omega
  intro h;unfold urP at more;split_ifs at more<;>omega
 have z:=ubf.uBTq f j hj b Λ h c t bc V S P pzero Q qp val range bc0 bci so hsp
  g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ d
 simpa only [mul_zero] using z
lemma ubf.uCX0 {a:TerminalSiteKind} {n:TerminalPointNumbers}(g:TerminalPointRows a n)(db:ℤ)(raw:MoveRaw47 db a n)(j:ℕ)(x:4<=j)(b Λ h c:ℤ)(t:ℤ)(d:ℤ)(V:ℤ)(S:ℤ)(P:Weight)(i:P.V=0)(Q:ℤ)(qp:0<= Q)(o:Valid51 t ubL P Q)(aa:0<= P.A/\0<= P.B)(k:ufo t ((2^j:ℕ):ℤ))(ab:0<=d)(l:d<=a.lowAllowance)(so:4*a.threeCredit-3*a.lowAllowance+d<=n.resultantDirection)(m:t= -512→n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ);let r:=2*n.terminalDenominator+n.finalSource;let w:=n.secondNumerator-n.firstDirection;let δ:=a.lowAllowance;let v:=a.threeCredit;let G:=n.secondNumerator;let K:=n.determinantRoot;let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b→b % 4=1->0<=h) ->
  FifthJet.Trial.un2 (G/H) (n.secondDenominator/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    FifthJet.Trial.un2 (G/H) (n.secondDenominator/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-n.leading)-4*(w+db)-34-31*δ<=ρ ->
  0<=P.score (K-2*db-n.leading) (r-db-n.leading) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ d (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear ρ n0 n1;obtain ⟨dK,dr,dw,de⟩:=raw.paid g;change K-2*db=_ at dK;change r-db=_ at dr;change w+db=_ at dw;change e=0 at de;have p:δ=0:=raw.low;have z:v=0:=raw.three;have f:G=0:=raw.noG;have y:d=0:=by change d<=δ at l;omega
 have h0:=hh0 f;rw[f] at fresh hc;rw[dK,dr,dw,f,de,p,z,y];have hzd:=g.second_denominator_nonneg;obtain ⟨hH,h16,_,_⟩:=H_properties j x;change 16<= H at hH;change 16∣H at h16;have c0:c=0:=by simpa using hc
 have s: -2*H<= H*h:=by nlinarith only[hH,hh]
 have q:Point6435 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
  ⟨hH,c0.ge,hL,s,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   by decide,by decide,by decide⟩
 have zz:=zero45 (0-0+0) hH hzd hzdiv
  (by linarith only[hb,dK,dr,dw]) hL0 h0 fresh
 have v:=o.zero (b:=0) q k (by decide) (by decide) (by decide)
  (by decide) hzd m (Int.emod_eq_zero_of_dvd h16) (by decide) (by decide)
  (by decide) (by decide) zz 0 ρ ⟨n0,by omega,by omega,by omega,Or.inl rfl⟩
 simp only[Weight.score,Weight.localPrice,i,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢;linarith only[v]
lemma MoveRaw47.uBb4 {db:ℤ} {a:TerminalSiteKind} {n:TerminalPointNumbers}(raw:MoveRaw47 db a n)(d:TerminalPointRows a n):u9f db n.leading 0 a n:=by
 intro j hj b Λ h c t bc V S P pzero Q qp val plus range bc0 bci bcz so hsp;intro H r w δ v G K e g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ pos floor _
 have z:=ubf.uCX0 d db raw j hj b Λ h c t bc V S P pzero Q qp val
  ⟨plus.1,plus.2.1⟩ range bc0 bci so hsp g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ pos floor
 simp only[sub_zero,mul_zero,add_zero]
 exact z.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
  (le_add_of_nonneg_right (mul_nonneg (by decide) d.leading_nonneg)) qp))
end
end ProximityPrize.SubmissionBinaryLower.ube
