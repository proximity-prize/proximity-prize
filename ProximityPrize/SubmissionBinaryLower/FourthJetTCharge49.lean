import ProximityPrize.SubmissionBinaryLower.FourthJetCharge49
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.jZ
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
lemma uuB.lKU{x:oY}{n:TerminalPointNumbers}{d B m:ℤ}
  (raw:uuB d x n B m)(y:aaH x n):u9e 0 (2*d) x n:=by
 intro j hj b Λ h c t bc V S P wa Q qp I wi l z p wk so wv
 intro H J M δ v G wc e k i hc R hL s hh wp U wq g u wd cn wx
 let r:=J-3*d+d%2
 let w:=M-d+d%2
 let K:=wc-2*d
 let a:=n.leading-4*d+2*(d%2)
 have o:=raw.normalize y
 have v0:v=0:=raw.three
 have hb:H*b=4*(n.secondDenominator+K-r+w):=by
  unfold K r w
  linarith only[R]
 let ρ:=wd+4*(d-d%2)
 have n0:0<=ρ:=by have:=raw.pos;unfold ρ;omega
 have n1:8*K-4*w-34-31*δ<=ρ:=by
  unfold ρ K w
  omega
 suffices hh:0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)+Q*ρ by
  have le:=mul_nonneg (sub_nonneg.mpr wi.2.2)
   (show 0<=d-d%2 by have:=raw.pos;omega)
  unfold Weight.score K r w ρ at hh
  unfold Weight.score
  linarith only[le,hh]
 let wj:=ubL
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.afy K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.afy τ
  rw[wa]
  ring
 rw[eq]
 obtain⟨hH,Cl,_,_⟩:=ayb j hj
 obtain⟨hc0,hGcase,hG2⟩:=unj H G c hH y.second_numerator_nonneg k hc
 have⟨hr0,hK,hs⟩:=o.basic y.second_numerator_nonneg
 have he:e=0\/e=1:=y.second_source_simple
 have hi:δ=0\/δ=1:=o.low
 have wt:0<=δ:=by omega
 have hz:0<=n.secondDenominator:=y.second_denominator_nonneg
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have v1:v=1->False:=by omega
 have q:ahX K r w e v δ a H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,wt,by clear*-v0 hi;omega,hr0,o.alW,hK,hs,
   fun h=>(v1 h).elim,fun _=>by have ww:=o.agX;clear*-ww he hr0;omega,o.agX⟩
 have E:4*v-3*δ+bc<=2*K-w:=raw.so y bc p wk
 rcases hGcase with h0|hg
 ·obtain⟨D,gap,hn⟩:=o.aW6 h0
  rw[h0] at q g ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=cfi (K-r+w) hH hz i
   (by linarith only[hb]) s (wp h0) g
  have F:H%16=0:=Int.emod_eq_zero_of_dvd Cl
  exact I.zero q l z p E (o.zero h0) hz wv F D gap hn (fun h=>(v1 h).elim) zz ρ n0 n1
 have N:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases y.coprime_second with h|h<;>clear*-h N<;>omega
 have C:H<=G:=by clear*-hH hg;omega
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact C)
 have hm:=upk hH k hc C
 rw[ite_eq_left N]
 have T:=o.pos N
 have L:v=1->e=1:=fun h=>(v1 h).elim
 have HZ:w<=r->(2*G-δ<=r\/2*G+a<=w+r) ->
   0<=P.afy K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro D ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) s
  exact I.HZ q l z p E T L hz Cl C (by clear*-hH hm;omega) D ca py
   (cYY hH (by linarith only[hb,zz]) mg g)
 by_cases A:n.secondNumerator<=n.crossPolynomial
 ·obtain⟨h2g,D⟩:=o.bab N A
  exact add_nonneg (HZ D (Or.inl h2g)) (mul_nonneg qp n0)
 have wn:=(ukb y N (lt_of_not_ge A)).2.2.2.1
 by_cases O:0<a+2*G-w-r
 ·have eq:n.leading+2*G-M-J=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at u
  obtain⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=u N O wn
  have we:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have wm:3*w<=2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero]
   exact o.bAx N (lt_of_not_ge A) we
  have wh:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=y.first_denominator_nonneg
   have:=o.first
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[o.first,y.first_denominator_nonneg,o.pay,hMin]
  have wr:0<=Λ:=s (by rw[hb0];decide)
  have ws: -H<=H*h:=by nlinarith only[hH,U (by rw[hb0];exact dvd_zero 4)]
  have wo:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with f|f|f|f
   ·exact .inl f
   ·exact .inr (.inl f)
   ·exact .inr (.inr ⟨le_of_eq f.1.symm,f.2⟩)
   ·exact .inr (.inr ⟨by clear*-f hH;omega,by clear*-f hH;omega⟩)
  have nw:=aNd hH k hg (uys mg (by omega) hν.le two) hb0 hν wh hΛ hx hx4
  exact add_nonneg (I.KI q l z p E T hz wo we wm ⟨Cl,fun h=>(v1 h).elim⟩ wr ws nw) (mul_nonneg qp n0)
 by_cases D:w<=r
 ·exact add_nonneg (HZ D (Or.inr (by clear*-O;omega))) (mul_nonneg qp n0)
 obtain⟨hwr,h2r₀,h5⟩:=o.bQo (hH.trans C) (lt_of_not_ge A) (le_of_not_gt O) (lt_of_not_ge D)
 have wl:w<=2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 ·have W:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have wg:r<w:=lt_of_not_ge D
  have wf:0<=K-r+w:=by clear*-wg hK hi;omega
  have tm:=uve hH W s U
  have bt:0<=b:=by by_contra! h';nlinarith only[W,wf,h',hH]
  have lp:=uys mg bt (by omega) g
  rw[min_eq_left bt] at lp
  have m2:2*H<=G->wj.Tj*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear*-hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear*-hH;omega
   nlinarith only[hc,hH,m0]
  have wu:G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c):=by
   rcases hm with f|f|f|f
   ·exact .inl f
   ·exact .inr (.inl f)
   ·exact .inr (.inr (.inl f))
   ·exact .inr (.inr (.inr ⟨f.1,upl hH k hc f.1,ch⟩))
  refine I.main q l z p E T L hz wu wg hwr wl h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,upj hH W le⟩) id)
   (fun hq=>a2j hH W wf s U (wq hq) lp hq) ?_ ρ n0 n1
  intro hq wb
  have bg:7<=b:=by by_contra! h';nlinarith only[W,h',hH,wb]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(g.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
   exact .inl ⟨by rw[<-b7] at W;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[W,hH,show 8<=b by omega])
lemma uwW.u99{db dt:ℤ}{b:oY}{n:TerminalPointNumbers}
  (a:uwW db dt b n)(c:aaH b n):u9e db dt b n:=by
 rcases a with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,d,B,m,rfl,h⟩
 ·exact u9e.free c
 ·exact h.u99 c
 ·exact h.lKU c
