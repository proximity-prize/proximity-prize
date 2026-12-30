import ProximityPrize.SubmissionBinaryLower.PayD53
import ProximityPrize.SubmissionBinaryLower.GroupOfP45256Two
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ube
section
open ubQ
lemma uAlp (K r w i d Q B C ρ:ℤ)(c:0<=d-d%2)(e:C+4*Q<=B)(g:0<=ρ)(f:8*K-4*w-34-31*i<=ρ)(b:5*(8*K-4*w-34-31*i)-40*(r-2*d)+urP (8*K-4*w-34-31*i) (2*d)<=3*ρ) :
  ∃ σ:ℤ,0<=σ /\
   (8*K-4*(w-d+d%2)-34-31*i<=σ /\
    (C+20*Q<=B -> 0<8*K-4*(w-d+d%2)-34-31*i ->
     5*(8*K-4*(w-d+d%2)-34-31*i)-40*(r-3*d+d%2)+66<=3*σ)) /\
   Q*σ+C*(d-d%2)<=Q*ρ+B*(d-d%2):=by
 by_cases a:C+20*Q<=B
 .refine ⟨ρ+20*(d-d%2),by omega,⟨by omega,?_⟩,?_⟩
  .intro _ rise
   unfold urP at b;rw[if_pos (by omega)] at b
   omega
  .linarith only[mul_le_mul_of_nonneg_right a c]
 .refine ⟨ρ+4*(d-d%2),by omega,⟨by omega,fun h=>(a h).elim⟩,?_⟩
  linarith only[mul_le_mul_of_nonneg_right e c]
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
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
lemma uwW.uBTw {db dt:ℤ} {k:TerminalSiteKind} {n:TerminalPointNumbers}(ap:uwW db dt k n)(f:TerminalPointRows k n)(j:ℕ)(hj:4<=j)(b Λ h c:ℤ)(t:ℤ)(g:ℤ)(V:ℤ)(S:ℤ)(P:Weight)(ad:P.V=0)(Q:ℤ)(z:0<= Q)(s:ValidP50 t ubM P Q)(an:0<= P.A/\0<= P.B/\P.C+4*Q<= P.B)(aq:k=.zero->g=0)(p:ufo t ((2^j:ℕ):ℤ))(x:0<=g)(l:g<=k.lowAllowance)(so:4*k.threeCredit-3*k.lowAllowance+g<=n.resultantDirection)(ag:t= -512→n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ);let r:=2*n.terminalDenominator+n.finalSource;let w:=n.secondNumerator-n.firstDirection;let δ:=k.lowAllowance;let v:=k.threeCredit;let G:=n.secondNumerator;let K:=n.determinantRoot;let e:=n.finalSource
  (0< G->K-r+w<0→n.leading+2*G<= K+2*w\/G+n.firstDenominator-n.crossPolynomial<= K-r+w) ->
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b→b % 4=1->0<=h) ->
  FifthJet.Trial.utW (G/H) (n.secondDenominator/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    FifthJet.Trial.utW (G/H) (n.secondDenominator/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-dt)-4*(w+db)-34-31*δ<=ρ ->
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+
  urP (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt<=3*ρ ->
  0<=P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ g (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r₀ w₀ δ v G K₀ e hfar hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear ρ qn qh bo;rcases ap with ⟨rfl,rfl⟩|⟨rfl,raw⟩|⟨rfl,d,B,m,htd,raw⟩
 .simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
  have o:0< G->K₀-r₀+w₀<0→n.leading+2*G<= K₀+2*w₀\/2*G+r₀-δ<=2*K₀+2*w₀:=by
   intro i o;rcases hfar i o with h|h
   .exact Or.inl h
   right
   have low:2*n.crossPolynomial<=r₀+δ:=by
    unfold r₀ δ;linarith only[f.D_eq,f.uiX,f.second_factor]
   linarith only[low,h,f.first_denominator_nonneg]
  exact ubf.uBTv f j hj b Λ h c t g V S P ad Q z s p x l so ag o hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear ρ qn ⟨qh,fun _ rise=>by
   unfold urP at bo;rw[if_pos (by omega)] at bo
   exact bo⟩
 .obtain ⟨dK,dr,dw,de⟩:=raw.paid f
  change K₀-2*db=_ at dK;change r₀-db=_ at dr;change w₀+db=_ at dw;change e=0 at de;have d0:δ=0:=raw.low;have v0:v=0:=raw.three;have g0:G=0:=raw.noG;have i0:g=0:=by change g<=δ at l;omega
  have h0:=hh0 g0;rw[g0] at fresh hc;rw[dK,dr,dw,g0,de,d0,v0,i0];have hzd:=f.second_denominator_nonneg;obtain ⟨hH,h16,_,_⟩:=H_properties j hj;change 16<= H at hH;change 16∣H at h16;have c0:c=0:=by simpa using hc
  have hX: -2*H<= H*h:=by nlinarith only[hH,hh]
  have q:Point6435 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
   ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide⟩
  have zz:=uAYA (0-0+0) hH hzd hzdiv
   (by linarith only[hb,dK,dr,dw]) hL0 h0 fresh
  have v:=s.zero (b:=0) q p (by decide) (by decide) (by decide)
   (by decide) hzd ag (Int.emod_eq_zero_of_dvd h16) (by decide) (by decide)
   (by decide) (by decide) zz 0 (by decide) (by norm_num)
  simp only[Weight.score,Weight.localPrice,ad,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢;linarith only[v,mul_nonneg z qn]
 subst dt;simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢;let r:=r₀-3*d+d%2;let w:=w₀-d+d%2;let K:=K₀-2*d;let a:=n.leading-4*d+2*(d%2);have sh:=raw.normalize f;have v0:v=0:=raw.three
 have hb:H*b=4*(n.secondDenominator+K-r+w):=by
  unfold K r w;linarith only[hb]
 obtain ⟨τρ,qn',qh',le⟩:=uAlp K r₀ w₀ δ d Q P.B P.C ρ
  (by have:=raw.pos;omega) an.2.2 qn qh bo
 suffices hh:0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ g
   (if 0< G then e else 0) (H*S)+Q*τρ by
  unfold Weight.score K r w at hh;unfold Weight.score;linarith only[le,hh]
 let ao:=ubM;let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ g
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ g (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ;rw[ad];ring
 rw[eq];obtain ⟨hH,h16,_,_⟩:=H_properties j hj;obtain ⟨hc0,hGcase,hG2⟩:=unj H G c hH f.second_numerator_nonneg hGdiv hc;have ⟨hr0,hK,hs⟩:=sh.basic f.second_numerator_nonneg;have he:e=0\/e=1:=f.second_source_simple;have hi:δ=0\/δ=1:=sh.low;have ay:0<=δ:=by omega
 have hz:0<=n.secondDenominator:=f.second_denominator_nonneg;have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have v1:v=1->False:=by omega
 have q:Point6435 K r w e v δ a H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,ay,by clear*-v0 hi;omega,hr0,sh.lead,hK,hs,
   fun h=> (v1 h).elim,fun _=> by have aA:=sh.parity;clear*-aA he hr0;omega,sh.parity⟩
 have ac:4*v-3*δ+g<=2*K-w:=raw.so f g l aq;rcases hGcase with h0|hg
 .obtain ⟨hw,gap,hn⟩:=sh.atZero h0
  rw[h0] at q fresh ⊢;rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=uAYA (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) fresh
  have al:H%16=0:=Int.emod_eq_zero_of_dvd h16;exact s.zero q p x l ac (sh.zero h0) hz ag al hw gap hn (fun h=> (v1 h).elim) zz τρ qn' qh'
 have i:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases f.coprime_second with h|h<;>clear*-h i<;>omega
 have ab:H<=G:=by clear*-hH hg;omega
 have y:1<= G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact ab)
 have hm:=upk hH hGdiv hc ab;rw[ite_eq_left i];have af:=sh.pos i;have ah:v=1→e=1:=fun h=> (v1 h).elim
 have far:w<= r->(2*G-δ<= r\/2*G+a<= w+r) ->
   0<=P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ g e:=by
  intro hw ca;have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  have o:K-r+w<0→a+2*G<= K+2*w\/2*G+r-δ<=2*K+2*w:=by
   intro o;have eq:K-r+w=K₀-r₀+w₀:=by unfold K r w;ring
   rcases hfar i (eq ▸ o) with h|h
   .left;unfold a K w;linarith only[h]
   right
   linarith only[h,eq,sh.pay,sh.first,f.first_denominator_nonneg]
  exact s.far q p x l ac af ah hz h16 ab hw ca py o
   (farP45 hH (by linarith only[hb,zz]) y fresh)
 by_cases aa:n.secondNumerator<=n.crossPolynomial
 .obtain ⟨h2g,hw⟩:=sh.atFar i aa
  exact add_nonneg (far hw (Or.inl h2g)) (mul_nonneg z qn')
 have au:=(ukb f i (lt_of_not_ge aa)).2.2.2.1
 by_cases ae:0<a+2*G-w-r
 .have eq:n.leading+2*G-w₀-r₀=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at hnear;obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=hnear i ae au;have ai:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have ar:3*w<=2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero];exact sh.atNear i (lt_of_not_ge aa) ai
  have am:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=f.first_denominator_nonneg;have:=sh.first;rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   .rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[sh.first,f.first_denominator_nonneg,sh.pay,hMin]
  have aw:0<=Λ:=hL0 (by rw[hb0];decide)
  have ax: -H<=H*h:=by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]
  have av:G=H\/(G=2*H/\c=G)\/(3*H<= G/\2*G<=3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   .exact .inl hs'
   .exact .inr (.inl hs')
   .exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   .exact .inr (.inr ⟨by clear*-hs' hH;omega,by clear*-hs' hH;omega⟩)
  have nw:=nearCost hH hGdiv hg (uAG0 y (by omega) hν.le two) hb0 hν am hΛ hx hx4
  exact add_nonneg (s.near q p x l ac af hz av ai ar ⟨h16,fun h=> (v1 h).elim⟩ aw ax nw) (mul_nonneg z qn')
 by_cases hw:w<=r
 .exact add_nonneg (far hw (Or.inr (by clear*-ae;omega))) (mul_nonneg z qn')
 obtain ⟨hwr,h2r₀,h5⟩:=sh.atMain (hH.trans ab) (lt_of_not_ge aa) (le_of_not_gt ae) (lt_of_not_ge hw);have h2r:w<=2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 .have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have ak:r<w:=lt_of_not_ge hw;have aj:0<=K-r+w:=by clear*-ak hK hi;omega
  have tm:=uve hH ht hL0 hh4;have bt:0<=b:=by by_contra! h';nlinarith only[ht,aj,h',hH]
  have lp:=uAG0 y bt (by omega) fresh
  rw[min_eq_left bt] at lp
  have m2:2*H<= G->ao.rest*H<=H*τ:=by
   intro y;have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear*-hH;omega:0< H)).mpr y
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear*-hH;omega
   nlinarith only[hc,hH,m0]
  have az:G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<= G/\4*H<= c/\G-H<= c):=by
   rcases hm with hs'|hs'|hs'|hs'
   .exact .inl hs'
   .exact .inr (.inl hs')
   .exact .inr (.inr (.inl hs'))
   .exact .inr (.inr (.inr ⟨hs'.1,upl hH hGdiv hc hs'.1,ch⟩))
  refine s.main q p x l ac af ah hz az ak hwr h2r h5 m2 (fun _=> tm.1)
   (fun _=> tm.2.imp (fun le=> ⟨le,upj hH ht le⟩) id)
   (fun hq=> mainCost hH ht aj hL0 hh4 (hh1 hq) lp hq) ?_ τρ qn' qh'.1
  intro hq seven;have bg:7<= b:=by by_contra! h';nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  .have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(fresh.2.2.1 hp).2.2.2.2.2.2.2.2.1 b7.symm;exact .inl ⟨by rw[<-b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8<= b by omega])
