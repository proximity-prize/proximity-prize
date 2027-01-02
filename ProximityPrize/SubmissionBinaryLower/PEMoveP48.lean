import ProximityPrize.SubmissionBinaryLower.PayD53
import ProximityPrize.SubmissionBinaryLower.GroupOfP45256Two
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.jZ
section
open ubQ
lemma fvM(K r w i d Q B C ρ:ℤ)
  (e:0<=d-d%2)(b:C+4*Q<=B)(j:0<=ρ)
  (g:8*K-4*w-34-31*i<=ρ)
  (c:5*(8*K-4*w-34-31*i)-40*(r-2*d)+urP (8*K-4*w-34-31*i) (2*d)<=3*ρ):
  ∃ σ:ℤ,0<=σ /\
   (8*K-4*(w-d+d%2)-34-31*i<=σ /\
    (C+20*Q<=B->0<8*K-4*(w-d+d%2)-34-31*i ->
     5*(8*K-4*(w-d+d%2)-34-31*i)-40*(r-3*d+d%2)+66<=3*σ)) /\
   Q*σ+C*(d-d%2)<=Q*ρ+B*(d-d%2):=by
 by_cases a:C+20*Q<=B
 ·refine⟨ρ+20*(d-d%2),by omega,⟨by omega,?_⟩,?_⟩
  ·intro _ f
   unfold urP at c
   rw[if_pos (by omega)] at c
   omega
  ·linarith only[mul_le_mul_of_nonneg_right a e]
 ·refine⟨ρ+4*(d-d%2),by omega,⟨by omega,fun h=>(a h).elim⟩,?_⟩
  linarith only[mul_le_mul_of_nonneg_right b e]
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open jY
open ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private lemma upl{H G c:ℤ}(a:16<=H)(d:H∣G)
  (b:c=G-H*((G/H)%2))(e:4*H<=G):4*H<=c:=by
 obtain⟨m,rfl⟩:=d
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at b
 have g:4<=m:=by by_contra! h;nlinarith only[h,e,a]
 have f:4<=m-m%2:=by omega
 nlinarith only[f,a,b]
private lemma upj{H b t:ℤ}(a:16<=H)(d:H*b=4*t)
  (e:4*t<=15*H):4*t<=14*H\/4*t=15*H:=by
 by_cases c:b<=14
 ·left;nlinarith only[c,a,d]
 right
 nlinarith only[e,d,a,c]
lemma uwW.lhS{db dt:ℤ}{o:oY}{n:TerminalPointNumbers}
  (wr:uwW db dt o n)(y:aaH o n)
  (j:ℕ)(hj:4<=j)
  (b Λ h c:ℤ)(t:ℤ)(N:ℤ)(V:ℤ)
  (S:ℤ)(P:Weight)(M:P.V=0)(Q:ℤ)(qp:0<=Q)(O:cRc t ubM P Q)
  (wp:0<=P.A/\0<=P.B/\P.C+4*Q<=P.B)(ws:o=.zero->N=0)
  (l:ufo t ((2^j:ℕ):ℤ))(R:0<=N)(D:N<=o.qW)
  (so:4*o.RO-3*o.qW+N<=n.resultantDirection)
  (wg:t= -512->n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=o.qW
  let v:=o.RO
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  (0< G->K-r+w<0->n.leading+2*G<=K+2*w\/G+n.firstDenominator-n.crossPolynomial<=K-r+w) ->
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b->b % 4=1->0<=h) ->
  Gj.KO.utW (G/H) (n.secondDenominator/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    Gj.KO.utW (G/H) (n.secondDenominator/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-dt)-4*(w+db)-34-31*δ<=ρ ->
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+
  urP (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt<=3*ρ ->
  0<=P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ N (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H k p δ v G u e wb s J hc U hL E hh wf F wj g I ρ qn qh bo
 rcases wr with ⟨rfl,rfl⟩|⟨rfl,x⟩|⟨rfl,d,B,m,wD,x⟩
 ·simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
  have L:0< G->u-k+p<0->n.leading+2*G<=u+2*p\/2*G+k-δ<=2*u+2*p:=by
   intro T L
   rcases wb T L with h|h
   ·exact Or.inl h
   right
   have low:2*n.crossPolynomial<=k+δ:=by
    unfold k δ
    linarith only[y.D_eq,y.uiX,y.second_factor]
   linarith only[low,h,y.first_denominator_nonneg]
  exact jY.lhR y j hj b Λ h c t N V S P M Q qp O l R D so wg L s J hc U hL E hh wf F wj g I ρ qn ⟨qh,fun _ wC=>by
   unfold urP at bo
   rw[if_pos (by omega)] at bo
   exact bo⟩
 ·obtain⟨dK,dr,dw,de⟩:=x.paid y
  change u-2*db=_ at dK
  change k-db=_ at dr
  change p+db=_ at dw
  change e=0 at de
  have d0:δ=0:=x.low
  have v0:v=0:=x.three
  have g0:G=0:=x.noG
  have i0:N=0:=by change N<=δ at D;omega
  have h0:=wf g0
  rw[g0] at g hc
  rw[dK,dr,dw,g0,de,d0,v0,i0]
  have wo:=y.second_denominator_nonneg
  obtain⟨hH,Cl,_,_⟩:=ayb j hj
  change 16<=H at hH
  change 16∣H at Cl
  have c0:c=0:=by simpa using hc
  have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
  have q:ahX 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
   ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide⟩
  have zz:=eiu (0-0+0) hH wo J
   (by linarith only[U,dK,dr,dw]) E h0 g
  have v:=O.zero (b:=0) q l (by decide) (by decide) (by decide)
   (by decide) wo wg (Int.emod_eq_zero_of_dvd Cl) (by decide) (by decide)
   (by decide) (by decide) zz 0 (by decide) (by norm_num)
  simp only[Weight.score,Weight.afy,M,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
  linarith only[v,mul_nonneg qp qn]
 subst dt
 simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
 let r:=k-3*d+d%2
 let w:=p-d+d%2
 let K:=u-2*d
 let a:=n.leading-4*d+2*(d%2)
 have z:=x.normalize y
 have v0:v=0:=x.three
 have U:H*b=4*(n.secondDenominator+K-r+w):=by
  unfold K r w
  linarith only[U]
 obtain⟨τρ,qn',qh',le⟩:=fvM K k p δ d Q P.B P.C ρ
  (by have:=x.pos;omega) wp.2.2 qn qh bo
 suffices hh:0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ N
   (if 0< G then e else 0) (H*S)+Q*τρ by
  unfold Weight.score K r w at hh
  unfold Weight.score
  linarith only[le,hh]
 let wq:=ubM
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ N
   (if 0< G then e else 0) (H*S)=P.afy K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ N (if 0< G then e else 0):=by
  unfold Weight.score Weight.afy τ
  rw[M]
  ring
 rw[eq]
 obtain⟨hH,Cl,_,_⟩:=ayb j hj
 obtain⟨hc0,hGcase,hG2⟩:=unj H G c hH y.second_numerator_nonneg s hc
 have⟨hr0,hK,hs⟩:=z.basic y.second_numerator_nonneg
 have he:e=0\/e=1:=y.second_source_simple
 have hi:δ=0\/δ=1:=z.low
 have wz:0<=δ:=by omega
 have hz:0<=n.secondDenominator:=y.second_denominator_nonneg
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have v1:v=1->False:=by omega
 have q:ahX K r w e v δ a H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,wz,by clear*-v0 hi;omega,hr0,z.alW,hK,hs,
   fun h=>(v1 h).elim,fun _=>by have wB:=z.agX;clear*-wB he hr0;omega,z.agX⟩
 have wa:4*v-3*δ+N<=2*K-w:=x.so y N D ws
 rcases hGcase with h0|hg
 ·obtain⟨hw,gap,hn⟩:=z.aW6 h0
  rw[h0] at q g ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=eiu (K-r+w) hH hz J
   (by linarith only[U]) E (wf h0) g
  have wh:H%16=0:=Int.emod_eq_zero_of_dvd Cl
  exact O.zero q l R D wa (z.zero h0) hz wg wh hw gap hn (fun h=>(v1 h).elim) zz τρ qn' qh'
 have T:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases y.coprime_second with h|h<;>clear*-h T<;>omega
 have i:H<=G:=by clear*-hH hg;omega
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact i)
 have hm:=upk hH s hc i
 rw[ite_eq_left T]
 have we:=z.pos T
 have wc:v=1->e=1:=fun h=>(v1 h).elim
 have HZ:w<=r->(2*G-δ<=r\/2*G+a<=w+r) ->
   0<=P.afy K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ N e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[U,zz]) E
  have L:K-r+w<0->a+2*G<=K+2*w\/2*G+r-δ<=2*K+2*w:=by
   intro L
   have eq:K-r+w=u-k+p:=by unfold K r w;ring
   rcases wb T (eq ▸ L) with h|h
   ·left;unfold a K w;linarith only[h]
   right
   linarith only[h,eq,z.pay,z.first,y.first_denominator_nonneg]
  exact O.HZ q l R D wa we wc hz Cl i hw ca py L
   (eBA hH (by linarith only[U,zz]) mg g)
 by_cases W:n.secondNumerator<=n.crossPolynomial
 ·obtain⟨h2g,hw⟩:=z.bab T W
  exact add_nonneg (HZ hw (Or.inl h2g)) (mul_nonneg qp qn')
 have wv:=(ukb y T (lt_of_not_ge W)).2.2.2.1
 by_cases wd:0<a+2*G-w-r
 ·have eq:n.leading+2*G-p-k=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at I
  obtain⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=I T wd wv
  have wk:K=r-w:=by rw[hb0,zz] at U;linarith only[U]
  have wu:3*w<=2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero]
   exact z.bAx T (lt_of_not_ge W) wk
  have wn:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=y.first_denominator_nonneg
   have:=z.first
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[z.first,y.first_denominator_nonneg,z.pay,hMin]
  have wx:0<=Λ:=E (by rw[hb0];decide)
  have wy: -H<=H*h:=by nlinarith only[hH,F (by rw[hb0];exact dvd_zero 4)]
  have ww:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with f|f|f|f
   ·exact .inl f
   ·exact .inr (.inl f)
   ·exact .inr (.inr ⟨le_of_eq f.1.symm,f.2⟩)
   ·exact .inr (.inr ⟨by clear*-f hH;omega,by clear*-f hH;omega⟩)
  have nw:=aNd hH s hg (diQ mg (by omega) hν.le two) hb0 hν wn hΛ hx hx4
  exact add_nonneg (O.KI q l R D wa we hz ww wk wu ⟨Cl,fun h=>(v1 h).elim⟩ wx wy nw) (mul_nonneg qp qn')
 by_cases hw:w<=r
 ·exact add_nonneg (HZ hw (Or.inr (by clear*-wd;omega))) (mul_nonneg qp qn')
 obtain⟨hwr,h2r₀,h5⟩:=z.bQo (hH.trans i) (lt_of_not_ge W) (le_of_not_gt wd) (lt_of_not_ge hw)
 have wt:w<=2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,U]
  have wm:r<w:=lt_of_not_ge hw
  have wl:0<=K-r+w:=by clear*-wm hK hi;omega
  have tm:=uve hH ht E F
  have bt:0<=b:=by by_contra! h';nlinarith only[ht,wl,h',hH]
  have lp:=diQ mg bt (by omega) g
  rw[min_eq_left bt] at lp
  have m2:2*H<=G->wq.Tj*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear*-hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear*-hH;omega
   nlinarith only[hc,hH,m0]
  have wA:G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c):=by
   rcases hm with f|f|f|f
   ·exact .inl f
   ·exact .inr (.inl f)
   ·exact .inr (.inr (.inl f))
   ·exact .inr (.inr (.inr ⟨f.1,upl hH s hc f.1,ch⟩))
  refine O.main q l R D wa we wc hz wA wm hwr wt h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,upj hH ht le⟩) id)
   (fun hq=>a2j hH ht wl E F (wj hq) lp hq) ?_ τρ qn' qh'.1
  intro hq wi
  have bg:7<=b:=by by_contra! h';nlinarith only[ht,h',hH,wi]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(g.2.2.1 hp).2.2.2.2.2.2.2.2.1 b7.symm
   exact .inl ⟨by rw[<-b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8<=b by omega])
