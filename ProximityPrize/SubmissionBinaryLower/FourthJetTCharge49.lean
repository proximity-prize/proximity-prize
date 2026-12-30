import ProximityPrize.SubmissionBinaryLower.FourthJetCharge49
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private lemma upl {H G c:ℤ}(a:16<=H)(d:H∣G)(b:c=G-H*((G/H)%2))(e:4*H<=G):4*H<=c:=by
 obtain ⟨m,rfl⟩:=d;rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at b
 have f:4<=m:=by by_contra! h;nlinarith only[h,e,a]
 have mm:4<=m-m%2:=by omega
 nlinarith only[mm,a,b]
private lemma upj {H b t:ℤ}(a:16<=H)(d:H*b=4*t)(e:4*t<=15*H):4*t<=14*H\/4*t=15*H:=by by_cases c:b<=14;{left;nlinarith only[c,a,d]};right;nlinarith only[e,d,a,c]
lemma uuB.uC8y {s:TerminalSiteKind} {n:TerminalPointNumbers} {d B m:ℤ}(raw:uuB d s n B m)(f:TerminalPointRows s n):u9e 0 (2*d) s n:=by
 intro j hj b Λ h c t bc V S P pzero Q qp val plus range bc0 bci bcz so hsp;intro H r₀ w₀ δ v G K₀ e hGdiv hzdiv hc hb₀ hL hL0 hh hh0 hh4 hh1 fresh hnear cash cn cn1;let r:=r₀-3*d+d%2;let w:=w₀-d+d%2;let K:=K₀-2*d;let a:=n.leading-4*d+2*(d%2);have sh:=raw.normalize f;have v0:v=0:=raw.three
 have hb:H*b=4*(n.secondDenominator+K-r+w):=by
  unfold K r w;linarith only[hb₀]
 let ρ:=cash+4*(d-d%2);have n0:0<=ρ:=by have:=raw.pos;unfold ρ;omega
 have n1:8*K-4*w-34-31*δ<=ρ:=by
  unfold ρ K w;omega
 suffices hh:0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)+Q*ρ by
  have le:=mul_nonneg (sub_nonneg.mpr plus.2.2)
   (show 0<= d-d%2 by have:=raw.pos;omega)
  unfold Weight.score K r w ρ at hh;unfold Weight.score;linarith only[le,hh]
 let ag:=ubL;let τ:=S
 have z:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ;rw[pzero];ring
 rw[z];obtain ⟨hH,h16,_,_⟩:=H_properties j hj;obtain ⟨hc0,hGcase,hG2⟩:=unj H G c hH f.second_numerator_nonneg hGdiv hc;have ⟨hr0,hK,hs⟩:=sh.basic f.second_numerator_nonneg;have he:e=0\/e=1:=f.second_source_simple;have hi:δ=0\/δ=1:=sh.low;have am:0<=δ:=by omega
 have hz:0<=n.secondDenominator:=f.second_denominator_nonneg;have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have p:v=1->False:=by omega
 have q:Point6435 K r w e v δ a H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,am,by clear*-v0 hi;omega,hr0,sh.lead,hK,hs,
   fun h=> (p h).elim,fun _=> by have ao:=sh.parity;clear*-ao he hr0;omega,sh.parity⟩
 have o:4*v-3*δ+bc<=2*K-w:=raw.so f bc bci bcz;rcases hGcase with h0|hg
 .obtain ⟨hw,gap,hn⟩:=sh.atZero h0
  rw[h0] at q fresh ⊢;rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=zero45 (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) fresh
  have ae:H%16=0:=Int.emod_eq_zero_of_dvd h16;exact val.zero q range bc0 bci o (sh.zero h0) hz hsp ae hw gap hn (fun h=> (p h).elim) zz ρ n0 n1
 have g:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases f.coprime_second with h|h<;>clear*-h g<;>omega
 have l:H<=G:=by clear*-hH hg;omega
 have i:1<= G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact l)
 have hm:=upk hH hGdiv hc l;rw[ite_eq_left g];have y:=sh.pos g;have aa:v=1→e=1:=fun h=> (p h).elim
 have far:w<= r->(2*G-δ<= r\/2*G+a<= w+r) ->
   0<=P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca;have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.far q range bc0 bci o y aa hz h16 l (by clear*-hH hm;omega) hw ca py
   (far45 hH (by linarith only[hb,zz]) i fresh)
 by_cases k:n.secondNumerator<=n.crossPolynomial
 .obtain ⟨h2g,hw⟩:=sh.atFar g k
  exact add_nonneg (far hw (Or.inl h2g)) (mul_nonneg qp n0)
 have ai:=(ukb f g (lt_of_not_ge k)).2.2.2.1
 by_cases x:0<a+2*G-w-r
 .have z:n.leading+2*G-w₀-r₀=a+2*G-w-r:=by unfold a w r;ring
  rw[z] at hnear;obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=hnear g x ai;have ab:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have ah:3*w<=2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero];exact sh.atNear g (lt_of_not_ge k) ab
  have af:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=f.first_denominator_nonneg;have:=sh.first;rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   .rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[sh.first,f.first_denominator_nonneg,sh.pay,hMin]
  have ak:0<=Λ:=hL0 (by rw[hb0];decide)
  have al: -H<=H*h:=by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]
  have aj:G=H\/(G=2*H/\c=G)\/(3*H<= G/\2*G<=3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   .exact .inl hs'
   .exact .inr (.inl hs')
   .exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   .exact .inr (.inr ⟨by clear*-hs' hH;omega,by clear*-hs' hH;omega⟩)
  have nw:=nearCost hH hGdiv hg (uys i (by omega) hν.le two) hb0 hν af hΛ hx hx4
  exact add_nonneg (val.near q range bc0 bci o y hz aj ab ah ⟨h16,fun h=> (p h).elim⟩ ak al nw) (mul_nonneg qp n0)
 by_cases hw:w<=r
 .exact add_nonneg (far hw (Or.inr (by clear*-x;omega))) (mul_nonneg qp n0)
 obtain ⟨hwr,h2r₀,h5⟩:=sh.atMain (hH.trans l) (lt_of_not_ge k) (le_of_not_gt x) (lt_of_not_ge hw);have h2r:w<=2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 .have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have ad:r<w:=lt_of_not_ge hw;have ac:0<=K-r+w:=by clear*-ad hK hi;omega
  have tm:=uve hH ht hL0 hh4;have bt:0<=b:=by by_contra! h';nlinarith only[ht,ac,h',hH]
  have lp:=uys i bt (by omega) fresh
  rw[min_eq_left bt] at lp
  have m2:2*H<= G->ag.rest*H<=H*τ:=by
   intro i;have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear*-hH;omega:0< H)).mpr i
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear*-hH;omega
   nlinarith only[hc,hH,m0]
  have an:G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<= G/\4*H<= c/\G-H<= c):=by
   rcases hm with hs'|hs'|hs'|hs'
   .exact .inl hs'
   .exact .inr (.inl hs')
   .exact .inr (.inr (.inl hs'))
   .exact .inr (.inr (.inr ⟨hs'.1,upl hH hGdiv hc hs'.1,ch⟩))
  refine val.main q range bc0 bci o y aa hz an ad hwr h2r h5 m2 (fun _=> tm.1)
   (fun _=> tm.2.imp (fun le=> ⟨le,upj hH ht le⟩) id)
   (fun hq=> mainCost hH ht ac hL0 hh4 (hh1 hq) lp hq) ?_ ρ n0 n1
  intro hq seven;have bg:7<= b:=by by_contra! h';nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  .have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(fresh.2.2.1 hp).2.2.2.2.2.2.1 b7.symm;exact .inl ⟨by rw[<-b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8<= b by omega])
lemma uwW.u99 {db dt:ℤ} {b:TerminalSiteKind} {n:TerminalPointNumbers}(a:uwW db dt b n)(c:TerminalPointRows b n):u9e db dt b n:=by rcases a with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,d,B,m,rfl,h⟩;{exact u9e.free c};{exact h.u99 c};{exact h.uC8y c}
