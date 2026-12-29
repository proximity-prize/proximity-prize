import ProximityPrize.SubmissionBinaryLower.FourthJetCharge49
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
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
theorem uuB.uC8y {kind:TerminalSiteKind} {n:TerminalPointNumbers} {d B m:ℤ}
  (raw:uuB d kind n B m) (pr:TerminalPointRows kind n):u9e 0 (2*d) kind n:=by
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
  linarith only[hb₀]
 let ρ:=cash+4*(d-d%2)
 have n0:0<=ρ:=by have:=raw.pos;unfold ρ;omega
 have n1:8*K-4*w-34-31*δ<=ρ:=by
  unfold ρ K w
  omega
 suffices hh:0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)+Q*ρ by
  have le:=mul_nonneg (sub_nonneg.mpr plus.2.2)
   (show 0<= d-d%2 by have:=raw.pos;omega)
  unfold Weight.score K r w ρ at hh
  unfold Weight.score
  linarith only[le,hh]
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
 have ⟨hr0,hK,hs⟩:=sh.basic pr.second_numerator_nonneg
 have he:e=0\/e=1:=pr.second_source_simple
 have hi:δ=0\/δ=1:=sh.low
 have hi':0<=δ:=by omega
 have hz:0<=n.secondDenominator:=pr.second_denominator_nonneg
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have v1:v=1->False:=by omega
 have q:Point6435 K r w e v δ a H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear * - he;omega,hi',by clear * - v0 hi;omega,hr0,sh.lead,hK,hs,
   fun h=> (v1 h).elim,fun _=> by have par:=sh.parity;clear * - par he hr0;omega,sh.parity⟩
 have so':4*v-3*δ+bc<=2*K-w:=raw.so pr bc bci bcz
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
 have hgh:H<=G:=by clear * - hH hg;omega
 have mg:1<= G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact hgh)
 have hm:=upk hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=sh.pos gp
 have ve44:v=1->e=1:=fun h=> (v1 h).elim
 have far:w<= r->(2*G-δ<= r\/2*G+a<= w+r) ->
   0<=P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh (by clear * - hH hm;omega) hw ca py
   (far45 hH (by linarith only[hb,zz]) mg fresh)
 by_cases hcG:n.secondNumerator<=n.crossPolynomial
 ·obtain ⟨h2g,hw⟩:=sh.atFar gp hcG
  exact add_nonneg (far hw (Or.inl h2g)) (mul_nonneg qp n0)
 have hLs:=(ukb pr gp (lt_of_not_ge hcG)).2.2.2.1
 by_cases hLf:0<a+2*G-w-r
 ·have eq:n.leading+2*G-w₀-r₀=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at hnear
  obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have h3w:3*w<=2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero]
   exact sh.atNear gp (lt_of_not_ge hcG) hkw
  have hwit:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=sh.first
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[sh.first,pr.first_denominator_nonneg,sh.pay,hMin]
  have hhL:0<=Λ:=hL0 (by rw[hb0];decide)
  have hhX: -H<=H*h:=by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H\/(G=2*H/\c=G)\/(3*H<= G/\2*G<=3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear * - hs' hH;omega,by clear * - hs' hH;omega⟩)
  have nw:=nearCost hH hGdiv hg (uys mg (by omega) hν.le two) hb0 hν hwit hΛ hx hx4
  exact add_nonneg (val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h=> (v1 h).elim⟩ hhL hhX nw) (mul_nonneg qp n0)
 by_cases hw:w<=r
 ·exact add_nonneg (far hw (Or.inr (by clear * - hLf;omega))) (mul_nonneg qp n0)
 obtain ⟨hwr,h2r₀,h5⟩:=sh.atMain (hH.trans hgh) (lt_of_not_ge hcG) (le_of_not_gt hLf) (lt_of_not_ge hw)
 have h2r:w<=2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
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
   (fun hq=> mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ?_ ρ n0 n1
  intro hq seven
  have bg:7<= b:=by by_contra! h';nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(fresh.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
   exact .inl ⟨by rw[<-b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8<= b by omega])
theorem uwW.u99 {db dt:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (a:uwW db dt kind n) (pr:TerminalPointRows kind n):u9e db dt kind n:=by
 rcases a with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,d,B,m,rfl,h⟩
 ·exact u9e.free pr
 ·exact h.u99 pr
 ·exact h.uC8y pr
end ProximityPrize.SubmissionBinaryLower.ube
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ubQ
set_option maxHeartbeats 3000000
set_option autoImplicit false
theorem apB {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w)(gap:3*w<=2*r+3*i-4*v)(vv:v=1 -> 2<=r):3*w+(-2)*r+(-3)*i+4*v<=0:=by have h_3:=h.q.hv;have h_4:=h.q.hr;have h_5:=h.q.hi;clear * - gap eq vv h_3 h_4 h_5;omega
theorem apC {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(hw:w<=r)(edge:2*G-i<=r\/2*G+a<=w+r):(-2)*r+2*G+(-1)*i<=0:=by have h_2:=h.q.hr;have h_3:=h.q.ha;have h_4:=h.q.hi;clear * - edge hw h_2 h_3 h_4;omega
theorem apD {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT):(-34)+8*k+(-4)*w+(-31)*i+a+e+(-1)*p<=0:=by have h_0:=h.pay.floor;clear * - h_0;omega
theorem apE {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w)(gap:3*w<=2*r+3*i-4*v)(vv:v=1 -> 2<=r):(-3)*k+r+(-3)*i+4*v<=0:=by have h_3:=h.q.hv;have h_4:=h.q.hr;have h_5:=h.q.hi;clear * - gap eq vv h_3 h_4 h_5;omega
theorem apG {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(vv:v=1 -> 2<=r):(-1)*r+2*v<=0:=by have h_1:=h.q.hv;have h_2:=h.q.hr;have h_3:=h.q.hi;clear * - vv h_1 h_2 h_3;omega
theorem apH (a:ℤ):let a2:=a/2;(-1)+a+(-2)*a2<=0:=by clear * - ;omega
theorem apI (r e w a:ℤ):let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);((a+(-2)*w+(-1)*r<=0/\((-3)+aux4+(-1)*a+2*e+4*w<=0/\3+(-1)*aux4+a+(-2)*e+(-4)*w<=0))\/(1+(-1)*a+2*w+r<=0/\((-3)+aux4+2*e+(-1)*r+2*w<=0/\3+(-1)*aux4+(-2)*e+r+(-2)*w<=0))):=by clear * - ;omega
theorem apK (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux5:=max q6 q12;let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5;(((-3)+(-3)*r+2*a+3*e+aux5<=0/\((-3)+aux6+(-3)*r+2*a+3*e<=0/\3+(-1)*aux6+3*r+(-2)*a+(-3)*e<=0))\/(4+3*r+(-2)*a+(-3)*e+(-1)*aux5<=0/\(aux6+(-1)*aux5<=0/\(-1)*aux6+aux5<=0))):=by clear * - ;omega
theorem apL (k r e w a H G b v i:ℤ)(hi:High53 k r e w a H G b v i):(-2)+5*w+(-4)*G+(-4)*r+2*e+(-5)*i<=0:=by have src:=hi.src;have hw:=hi.hw;have hw1:=hi.eq;have hw2:=hi.w2;have hw5:=hi.w5;clear * - hw hw1 hw2 hw5 src;omega
theorem apM (a:ℤ):let a2:=a/2;(1+a2<=0\/(-1)*a2<=0):=by clear * - ;omega
theorem apN {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT):(T<=0\/(-28)+40*k+(-20)*w+5*a+5*e+(-4)*T+10*u+48*i+(-1)*p<=0):=by have h_0:=h.pay.fixed67;clear * - h_0;omega
theorem apO (r w a G i:ℤ)(edge:2*G-i<=r\/2*G+a<=w+r):(2*G+(-1)*i+(-1)*r<=0\/2*G+a+(-1)*w+(-1)*r<=0):=by clear * - edge;omega
theorem apP {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):((1+(-1)*T<=0\/(1+T<=0\/k+(-1)*a+2*w<=0))\/(((-2)*a+2*w+r<=0/\2+(-1)*e<=0)\/(((-2)*a+2*w+r<=0/\e<=0)\/((-2)*a+2*w+r<=0/\a+(-2)*r<=0)))):=by have h_0:=h.pay.litZ;clear * - h_0;unfold uct.SZ uct.Cost uct.ZeroLimit at h_0;omega
theorem apQ (r e w a v i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);let aux5:=max q6 q12;let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5;let aux7:=max aux4 aux6;let aux8:=max (3*(1-e)+v-2*i) aux7;(((-3)+3*e+(-1)*v+2*i+aux7<=0/\(-3)+aux8+3*e+(-1)*v+2*i<=0)\/(4+(-3)*e+v+(-2)*i+(-1)*aux7<=0/\aux8+(-1)*aux7<=0)):=by clear * - ;omega
theorem apR (r e w a v i:ℤ):let aux0:=max (2*r-w+1+e-a) (3*e+v-2*i);(((-1)+(-2)*r+w+2*e+a+v+(-2)*i<=0/\((-1)+aux0+(-2)*r+w+(-1)*e+a<=0/\1+(-1)*aux0+2*r+(-1)*w+e+(-1)*a<=0))\/(2+2*r+(-1)*w+(-2)*e+(-1)*a+(-1)*v+2*i<=0/\aux0+(-3)*e+(-1)*v+2*i<=0)):=by clear * - ;omega
theorem apS (k r e w v i:ℤ)(hz:Zero53 k r e w v i):((2+(-1)*v<=0\/v<=0)\/(((e<=0/\2+(-1)*r<=0)/\(w<=0/\(-1)*w<=0))\/((e<=0/\2+(-1)*r<=0)/\(w<=0/\1+(-1)*w+(-1)*k<=0)))):=by have h_0:=hz.hv;clear * - h_0;omega
theorem apT (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);let aux5:=max q6 q12;let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5;let aux7:=max aux4 aux6;(((-1)*aux4+aux6<=0/\(aux7+(-1)*aux4<=0/\(-1)*aux7+aux4<=0))\/(1+aux4+(-1)*aux6<=0/\(aux7+(-1)*aux6<=0/\(-1)*aux7+aux6<=0))):=by clear * - ;omega
theorem apU {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):(T<=0\/(-28)+40*k+(-20)*w+5*a+5*e+(-4)*T+10*u+48*i+(-1)*p<=0):=by have h_0:=h.pay.fixed67;clear * - h_0;omega
theorem apV {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):(1+(-1)*(0:ℤ)<=0\/(1+(0:ℤ)<=0\/2*w+(-2)*i+(-1)*a<=0)):=by have h_0:=h.pay.tight;clear * - h_0;omega
theorem apW (k r e w a H G b v i:ℤ)(hi:High53 k r e w a H G b v i):(-1)*w+2*G+a+(-1)*r<=0:=by have src:=hi.src;have hw:=hi.hw;have hw1:=hi.eq;have hw2:=hi.w2;have hw5:=hi.w5;clear * - hw hw1 hw2 hw5 src;omega
theorem apX (k r e w a H G b v i:ℤ)(hi:High53 k r e w a H G b v i):w+(-2)*r+(-1)*i+4*v<=0:=by have src:=hi.src;have hw:=hi.hw;have hw1:=hi.eq;have hw2:=hi.w2;have hw5:=hi.w5;clear * - hw hw1 hw2 hw5 src;omega
theorem apY (e v i:ℤ)(src:i+v<=e):i+v+(-1)*e<=0:=by clear * - src;omega
theorem apa :(0:ℤ)<=0:=by clear * - ;omega
theorem apd {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):(-34)+8*k+(-4)*w+(-31)*i+a+e+(-1)*p<=0:=by have h_0:=h.pay.floor;clear * - h_0;omega
theorem ape (k r e w a H G b v i:ℤ)(hi:High53 k r e w a H G b v i):w+(-2)*G+(-1)*a+r<=0:=by have src:=hi.src;have hw:=hi.hw;have hw1:=hi.eq;have hw2:=hi.w2;have hw5:=hi.w5;clear * - hw hw1 hw2 hw5 src;omega
theorem apg (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;13+(-1)*a+(-12)*w+8*r+(-13)*e+i+(-6)*q6<=0:=by clear * - ;omega
theorem aph (k r e w a H G b v i:ℤ)(hi:High53 k r e w a H G b v i):1+r+(-1)*w<=0:=by have src:=hi.src;have hw:=hi.hw;have hw1:=hi.eq;have hw2:=hi.w2;have hw5:=hi.w5;clear * - hw hw1 hw2 hw5 src;omega
theorem api (a:ℤ):let a2:=a/2;(-1)*a+2*a2<=0:=by clear * - ;omega
theorem apj (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;(-18)+6*q6+a+12*w+(-8)*r+13*e+(-1)*i<=0:=by clear * - ;omega
theorem apk (r e w a v i:ℤ):let aux0:=max (2*r-w+1+e-a) (3*e+v-2*i);(((-1)+(-2)*r+w+2*e+a+v+(-2)*i<=0/\(-1)+aux0+(-2)*r+w+(-1)*e+a<=0)\/(2+2*r+(-1)*w+(-2)*e+(-1)*a+(-1)*v+2*i<=0/\aux0+(-3)*e+(-1)*v+2*i<=0)):=by clear * - ;omega
theorem apl (r w:ℤ)(hw:w<=r):w+(-1)*r<=0:=by clear * - hw;omega
theorem apm (r e w a:ℤ):let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;(-17)+6*q12+2*a+10*w+(-8)*r+13*e<=0:=by clear * - ;omega
theorem apn (k r w:ℤ)(eq:k=r-w):(-1)*k+r+(-1)*w<=0:=by clear * - eq;omega
theorem apo (k r w:ℤ)(eq:k=r-w):k+(-1)*r+w<=0:=by clear * - eq;omega
theorem app {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w)(gap:3*w<=2*r+3*i-4*v)(vv:v=1 -> 2<=r):(-1)*r+(-1)*i+w<=0:=by have h_3:=h.q.hv;have h_4:=h.q.hr;have h_5:=h.q.hi;clear * - gap eq vv h_3 h_4 h_5;omega
theorem apq (r e w a:ℤ):let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;12+(-2)*a+(-10)*w+8*r+(-13)*e+(-6)*q12<=0:=by clear * - ;omega
theorem apr (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux5:=max q6 q12;(((-1)*q6+q12<=0/\(aux5+(-1)*q6<=0/\(-1)*aux5+q6<=0))\/(1+q6+(-1)*q12<=0/\aux5+(-1)*q12<=0)):=by clear * - ;omega
theorem aps (k r e w a H G b v i:ℤ)(hi:High53 k r e w a H G b v i):i+v+(-1)*e<=0:=by have src:=hi.src;clear * - src;omega
theorem apu :(-1)*(0:ℤ)<=0:=by clear * - ;omega
theorem apz {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT):((-34)+8*k+(-4)*w+(-31)*i<=0\/(-104)+40*k+(-20)*w+(-155)*i+(-40)*r+(-3)*p+(-24)*T+(-12)*u<=0):=by have h_0:=h.pay.large;clear * - h_0;omega
theorem ap0 (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux5:=max q6 q12;((aux5+(-1)*q6<=0/\(-1)*aux5+q6<=0)\/(1+q6+(-1)*q12<=0/\aux5+(-1)*q12<=0)):=by clear * - ;omega
theorem ap1 (L:ℤ)(hl:0<=L):(-1)*L<=0:=by clear * - hl;omega
theorem ap2 (k r w:ℤ):let aux0:=min 0 (4*(k-r+w));(((-1)*k+r+(-1)*w<=0/\(-1)*aux0<=0)\/(1+k+(-1)*r+w<=0/\(-1)*aux0+4*k+(-4)*r+4*w<=0)):=by clear * - ;omega
theorem ap3 (k:ℤ):(1+k<=0\/(-1)*k<=0):=by clear * - ;omega
theorem ap4 (k r w:ℤ):let aux0:=min 0 (4*(k-r+w));((-1)*aux0<=0\/(1+k+(-1)*r+w<=0/\(-1)*aux0+4*k+(-4)*r+4*w<=0)):=by clear * - ;omega
theorem apAB {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):((1+(-1)*T<=0\/(1+T<=0\/k+(-1)*a+2*w<=0))\/(((-2)*a+2*w+r<=0/\2+(-1)*e<=0)\/((-2)*a+2*w+r<=0\/((-2)*a+2*w+r<=0/\a+(-2)*r<=0)))):=by have h_0:=h.pay.litZ;clear * - h_0;unfold uct.SZ uct.Cost uct.ZeroLimit at h_0;omega
theorem apAE {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT):(T<=0\/40*k+(-20)*w+5*a+5*e+(-18)*T+10*u+(-1)*p<=0):=by have h_0:=h.pay.fixed;clear * - h_0;omega
theorem apAK (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux5:=max q6 q12;let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5;(((-3)+(-3)*r+2*a+3*e+aux5<=0/\((-3)+aux6+(-3)*r+2*a+3*e<=0/\3+(-1)*aux6+3*r+(-2)*a+(-3)*e<=0))\/(4+3*r+(-2)*a+(-3)*e+(-1)*aux5<=0/\aux6+(-1)*aux5<=0)):=by clear * - ;omega
theorem apAS (T:ℤ):let aux0:=max (T-2) 0;((2+(-1)*T<=0/\(-2)+(-1)*aux0+T<=0)\/((-1)+T<=0/\(-1)*aux0<=0)):=by clear * - ;omega
theorem apAT (T:ℤ):let aux2:=max (T-2) 0;((2+(-1)*T<=0/\(-2)+(-1)*aux2+T<=0)\/((-1)+T<=0/\(-1)*aux2<=0)):=by clear * - ;omega
theorem apAX (T:ℤ):let aux10:=max (T-2) 0;((2+(-1)*T<=0/\(-2)+(-1)*aux10+T<=0)\/((-1)+T<=0/\(-1)*aux10<=0)):=by clear * - ;omega
theorem apAb (T:ℤ):let aux1:=max (T-2) 0;((2+(-1)*T<=0/\(-2)+(-1)*aux1+T<=0)\/((-1)+T<=0/\(-1)*aux1<=0)):=by clear * - ;omega
theorem apAn {k r e w a H G c b v i p T u:ℤ}(h:uba k r e w a H G c b v i p T u 0 0 0):(-34)+8*k+(-4)*w+(-31)*i+a+e+(-1)*p<=0:=by have h_0:=h.pay.floor;clear * - h_0;omega
theorem apBE (k r e w a H G b v i T:ℤ)(hi:EvenHigh66 k r e w a H G b v i T):(-2)+5*w+(-4)*G+(-4)*r+2*e+(-5)*i<=0:=by have src:=hi.src;have hw:=hi.hw;have hw1:=hi.eq;have hw2:=hi.w2;have hw5:=hi.w5;clear * - hw hw1 hw2 hw5 src;omega
theorem apBI (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/32;(-1)*k+r+(-1)*w+8*q_div<=0:=by clear * - hb;omega
theorem apBQ (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/128;(-1)*k+r+(-1)*w+32*q_div<=0:=by clear * - hb;omega
theorem apBU (r w v i u:ℤ):let aux1:=max (2*r-w+2*i-4*v-u) 0;((-1)*aux1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0\/1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0):=by clear * - ;omega
theorem apBh {k r e w a H c b v i p T u:ℤ}(h:uba k r e w a H 0 c b v i p T u 0 0 0):(1+(-1)*(0:ℤ)<=0\/(1+(0:ℤ)<=0\/2*w+(-2)*i+(-1)*a<=0)):=by have h_0:=h.pay.tight;clear * - h_0;omega
theorem apBj {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):v+(-1)*a<=0:=by have h_0:=h.q.hv.1;have h_1:=h.q.hv.2;have h_2:=h.q.hi;have h_3:=h.q.hv1;have h_4:=h.q.ha;have h_5:=h.q.hr;clear * - h_0 h_1 h_2 h_3 h_4 h_5 eq;omega
theorem apBq (r w v i u:ℤ):let aux2:=max (2*r-w+2*i-4*v-u) 0;(((-2)*r+u+w+(-2)*i+4*v<=0/\(aux2+(-2)*r+u+w+(-2)*i+4*v<=0/\(-1)*aux2+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0))\/1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0):=by clear * - ;omega
theorem apBv (k r e w a H G b v i T:ℤ)(hi:EvenHigh66 k r e w a H G b v i T):(-1)*w+2*G+a+(-1)*r<=0:=by have src:=hi.src;have hw:=hi.hw;have hw1:=hi.eq;have hw2:=hi.w2;have hw5:=hi.w5;clear * - hw hw1 hw2 hw5 src;omega
theorem apBw (k r e w a H G b v i T:ℤ)(hi:EvenHigh66 k r e w a H G b v i T):w+(-2)*r+(-1)*i+4*v<=0:=by have src:=hi.src;have hw:=hi.hw;have hw1:=hi.eq;have hw2:=hi.w2;have hw5:=hi.w5;clear * - hw hw1 hw2 hw5 src;omega
theorem apB0 (r w a:ℤ):let q_sz:=(7*a-12*w-4*r+3)/2;2+7*a+(-12)*w+(-4)*r+(-2)*q_sz<=0:=by clear * - ;omega
theorem apB3 (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/64;(-1)*k+r+(-1)*w+16*q_div<=0:=by clear * - hb;omega
theorem apB5 (r w a:ℤ):let q_sz:=(7*a-12*w-4*r+3)/2;(-3)+2*q_sz+(-7)*a+12*w+4*r<=0:=by clear * - ;omega
theorem apB6 {k r e w a H G c b v i p T u:ℤ}(h:uba k r e w a H G c b v i p T u 0 0 0):(T<=0\/(-28)+40*k+(-20)*w+5*a+5*e+(-4)*T+10*u+48*i+(-1)*p<=0):=by have h_0:=h.pay.fixed67;clear * - h_0;omega
theorem apB7 {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):(T<=0\/40*k+(-20)*w+5*a+5*e+(-18)*T+10*u+(-1)*p<=0):=by have h_0:=h.pay.fixed;clear * - h_0;omega
theorem apCA (k r e w a H G b v i T:ℤ)(hi:EvenHigh66 k r e w a H G b v i T):w+(-2)*G+(-1)*a+r<=0:=by have src:=hi.src;have hw:=hi.hw;have hw1:=hi.eq;have hw2:=hi.w2;have hw5:=hi.w5;clear * - hw hw1 hw2 hw5 src;omega
theorem apCK (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);let aux5:=max q6 q12;let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5;let aux7:=max aux4 aux6;(((-1)*aux4+aux6<=0/\aux7+(-1)*aux4<=0)\/(1+aux4+(-1)*aux6<=0/\(aux7+(-1)*aux6<=0/\(-1)*aux7+aux6<=0))):=by clear * - ;omega
theorem apC0 (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/16;(-1)*k+r+(-1)*w+4*q_div<=0:=by clear * - hb;omega
theorem apD6 (r w v i u:ℤ):let aux0:=max (2*r-w+2*i-4*v-u) 0;(((-2)*r+u+w+(-2)*i+4*v<=0/\(-1)*aux0+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0)\/1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0):=by clear * - ;omega
theorem apEE (k r e w v i:ℤ)(hz:Zero53 k r e w v i):((2+(-1)*v<=0\/v<=0)\/((e<=0/\(2+(-1)*r<=0/\w<=0))\/(e<=0/\(2+(-1)*r<=0/\w<=0)))):=by have h_0:=hz.hv;clear * - h_0;omega
theorem apEH (k r e w H G v i:ℤ)(hb:H∣2*(k-r+w))(hg:H<=G)(src:i+v<=e)(hw:w<=r+i):(-1)*r+(-1)*i+w<=0:=by clear * - hb hw hg src;omega
theorem apEP (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux5:=max q6 q12;(aux5+(-1)*q6<=0\/(1+q6+(-1)*q12<=0/\aux5+(-1)*q12<=0)):=by clear * - ;omega
theorem apEU {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):((1+(-1)*(0:ℤ)<=0\/(1+(0:ℤ)<=0\/1+(-1)*T<=0))\/(1+T<=0\/((-33)+8*k+(-4)*w+(-31)*i+a+e<=0\/(-104)+40*k+(-20)*w+15*a+5*e+(-40)*r+(-3)*p+(-93)*i<=0))):=by have h_0:=h.pay.zero;clear * - h_0;omega
theorem apEa (r e w a v i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);let aux5:=max q6 q12;let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5;let aux7:=max aux4 aux6;let aux8:=max (3*(1-e)+v-2*i) aux7;((-3)+aux8+3*e+(-1)*v+2*i<=0\/(4+(-3)*e+v+(-2)*i+(-1)*aux7<=0/\aux8+(-1)*aux7<=0)):=by clear * - ;omega
theorem apEf (T:ℤ):let aux10:=max (T-2) 0;(1+aux10<=0\/(-1)*aux10<=0):=by clear * - ;omega
theorem apEp (a:ℤ):let a2:=a/2;((-1)*a2<=0\/1+a2<=0):=by clear * - ;omega
theorem apEs (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux5:=max q6 q12;let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5;((-3)+aux6+(-3)*r+2*a+3*e<=0\/(4+3*r+(-2)*a+(-3)*e+(-1)*aux5<=0/\aux6+(-1)*aux5<=0)):=by clear * - ;omega
theorem apEv (k r e w v i:ℤ)(hz:Zero53 k r e w v i):(2+(-1)*e<=0\/(e<=0\/1+w+(-1)*r<=0)):=by have h_0:=hz.gap;clear * - h_0;omega
theorem apFD (w:ℤ):(1+w<=0\/(-1)*w<=0):=by clear * - ;omega
theorem apFM (k r e w v i:ℤ)(hz:Zero53 k r e w v i):(2+(-1)*i<=0\/(i<=0\/e<=0)):=by have h_0:=hz.src;clear * - h_0;omega
theorem apFP (r e w a:ℤ):let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;(1+q12<=0\/(-1)*q12<=0):=by clear * - ;omega
theorem apFU {k r e w a H c b v i p T u:ℤ}(h:uba k r e w a H 0 c b v i p T u 0 0 0):(-34)+8*k+(-4)*w+(-31)*i+a+e+(-1)*p<=0:=by have h_0:=h.pay.floor;clear * - h_0;omega
theorem apFc (k r e w v i:ℤ)(hz:Zero53 k r e w v i):((-1)*w<=0\/(-1)*w+(-1)*k<=0):=by have h_0:=hz.neg;clear * - h_0;omega
theorem apFd {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):((-34)+8*k+(-4)*w+(-31)*i<=0\/(-104)+40*k+(-20)*w+(-155)*i+(-40)*r+(-3)*p+(-24)*T+(-12)*u<=0):=by have h_0:=h.pay.large;clear * - h_0;omega
theorem apFi (k r w H:ℤ)(hb:H∣2*(k-r+w)):let q_div:=2*(k-r+w)/256;(-1)*k+r+(-1)*w+128*q_div<=0:=by clear * - hb;omega
theorem apFj (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/256;(-1)*k+r+(-1)*w+64*q_div<=0:=by clear * - hb;omega
theorem apGK (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);let aux5:=max q6 q12;let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5;let aux7:=max aux4 aux6;(aux7+(-1)*aux4<=0\/(1+aux4+(-1)*aux6<=0/\aux7+(-1)*aux6<=0)):=by clear * - ;omega
theorem apGM (k r e w a H G b v i T:ℤ)(hi:EvenHigh66 k r e w a H G b v i T):i+v+(-1)*e<=0:=by have src:=hi.src;clear * - src;omega
theorem apGN {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):4*v+(-3)*i+b+(-2)*r+3*w<=0:=by have h_0:=h.so;clear * - h_0 eq;omega
theorem apGU (k r e w v i:ℤ)(hz:Zero53 k r e w v i):((2+(-1)*v<=0\/v<=0)\/((e<=0/\(2+(-1)*r<=0/\(-1)*w<=0))\/(e<=0/\2+(-1)*r<=0))):=by have h_0:=hz.hv;clear * - h_0;omega
theorem apGV (r e w a:ℤ):let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);((a+(-2)*w+(-1)*r<=0/\((-3)+aux4+(-1)*a+2*e+4*w<=0/\3+(-1)*aux4+a+(-2)*e+(-4)*w<=0))\/(1+(-1)*a+2*w+r<=0/\(-3)+aux4+2*e+(-1)*r+2*w<=0)):=by clear * - ;omega
theorem apGu (r w v i u:ℤ):let aux0:=max (2*r-w+2*i-4*v-u) 0;((-1)*aux0+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0\/(1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0/\(-1)*aux0<=0)):=by clear * - ;omega
theorem apHI (r e:ℤ):let r_half:=(r-e)/2;(1+r_half<=0\/(-1)*r_half<=0):=by clear * - ;omega
theorem apHJ {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):(-1)*i<=0:=by have h_0:=h.q.hi;clear * - h_0 eq;omega
theorem apH9 {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):(-1)*v<=0:=by have h_0:=h.q.hv.1;clear * - h_0 eq;omega
theorem apIB (r e G:ℤ):let r_half:=(r-e)/2;let mG:=G/16;(2+(-1)*r_half+(-1)*e+5*mG<=0\/(-1)+r_half+e+(-5)*mG<=0):=by clear * - ;omega
theorem apIC (r e G:ℤ):let r_half:=(r-e)/2;let mG:=G/16;((-2)+(-1)*r+9*mG+r_half<=0\/3+r+(-9)*mG+(-1)*r_half<=0):=by clear * - ;omega
theorem apIL (r w v i u:ℤ):let aux0:=max (2*r-w+2*i-4*v-u) 0;((-1)*aux0+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0\/1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v<=0):=by clear * - ;omega
theorem apIM (a u:ℤ):(1+u+(-1)*a<=0\/(-1)*u+a<=0):=by clear * - ;omega
theorem apIN (r e w a:ℤ):let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);((a+(-2)*w+(-1)*r<=0/\(-3)+aux4+(-1)*a+2*e+4*w<=0)\/(1+(-1)*a+2*w+r<=0/\(-3)+aux4+2*e+(-1)*r+2*w<=0)):=by clear * - ;omega
theorem apIO (k r w H:ℤ)(hb:H∣2*(k-r+w)):let q_div:=2*(k-r+w)/128;(-1)*k+r+(-1)*w+64*q_div<=0:=by clear * - hb;omega
theorem apIS (G:ℤ):let mG:=G/128;let mG2:=mG/2;(1+(-1)*mG2<=0\/mG2<=0):=by clear * - ;omega
theorem apIW {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):(-34)+8*r+(-12)*w+(-31)*i+a+e+(-1)*p<=0:=by have h_0:=h.pay.floor;clear * - h_0 eq;omega
theorem apIa (a:ℤ):let a2:=a/2;(1+(-1)*a+a2<=0\/a+(-1)*a2<=0):=by clear * - ;omega
theorem apIe (T u:ℤ):let qT:=T/4;(1+(-1)*u+(-1)*qT<=0\/u+qT<=0):=by clear * - ;omega
theorem apIx (r e w a:ℤ):let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);((a+(-2)*w+(-1)*r<=0/\(-3)+aux4+(-1)*a+2*e+4*w<=0)\/(1+(-1)*a+2*w+r<=0/\((-3)+aux4+2*e+(-1)*r+2*w<=0/\3+(-1)*aux4+(-2)*e+r+(-2)*w<=0))):=by clear * - ;omega
theorem apI1 (r e G:ℤ):let r_half:=(r-e)/2;let mG:=G/16;((-1)+(-1)*r+9*mG+r_half<=0\/2+r+(-9)*mG+(-1)*r_half<=0):=by clear * - ;omega
theorem apI5 (G:ℤ):let mG:=G/16;let mG2:=mG/2;(1+(-1)*mG2<=0\/mG2<=0):=by clear * - ;omega
theorem apJA {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):(-1)+i+v<=0:=by have h_0:=h.q.hv.2;clear * - h_0 eq;omega
theorem apJB {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):(-1)*p<=0:=by have h_0:=h.pay.pos;clear * - h_0 eq;omega
theorem apJF {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):(-1)+e<=0:=by have h_0:=h.q.he.2;clear * - h_0 eq;omega
theorem apJH (k r w H:ℤ)(hb:H∣2*(k-r+w)):let q_div:=2*(k-r+w)/512;(-1)*k+r+(-1)*w+256*q_div<=0:=by clear * - hb;omega
theorem apJJ (a u:ℤ):let a2:=a/2;((-1)*a2+u<=0\/1+a2+(-1)*u<=0):=by clear * - ;omega
theorem apJL (k r w H:ℤ)(hb:H∣2*(k-r+w)):let q_div:=2*(k-r+w)/64;(-1)*k+r+(-1)*w+32*q_div<=0:=by clear * - hb;omega
theorem apJN (k r w H:ℤ)(hb:H∣2*(k-r+w)):let q_div:=2*(k-r+w)/32;(-1)*k+r+(-1)*w+16*q_div<=0:=by clear * - hb;omega
theorem apJZ (r e w a:ℤ):let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);(2+aux4<=0\/(-1)+(-1)*aux4<=0):=by clear * - ;omega
theorem apJe (r e:ℤ):let r_half:=(r-e)/2;(1+(-1)*r_half+(-1)*e<=0\/r_half+e<=0):=by clear * - ;omega
theorem apJk (r w a:ℤ):let q_sz:=(7*a-12*w-4*r+3)/2;(1+q_sz<=0\/(-1)*q_sz<=0):=by clear * - ;omega
theorem apJl (T:ℤ):let qT:=T/4;(1+(-1)*qT<=0\/qT<=0):=by clear * - ;omega
theorem apJm (T:ℤ):let qT:=T/4;(1+qT<=0\/(-1)*qT<=0):=by clear * - ;omega
theorem apJn (T:ℤ):let qT:=T/4;((-1)*qT<=0\/1+qT<=0):=by clear * - ;omega
theorem apJt (r G:ℤ):let mG:=G/16;(1+(-1)*r+11*mG<=0\/r+(-11)*mG<=0):=by clear * - ;omega
theorem apJv (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/512;(-1)*k+r+(-1)*w+128*q_div<=0:=by clear * - hb;omega
theorem apJz (k r e w a G b v i:ℤ):let r_half:=(r-e)/2;(2*v+r+(-1)*r_half+b+(-2)*i+(-1)*k+w+(-1)*G+(-1)*a<=0\/1+(-2)*v+(-1)*r+r_half+(-1)*b+2*i+k+(-1)*w+G+a<=0):=by clear * - ;omega
theorem apJ3 {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):b+(-1)*i<=0:=by have h_0:=h.bi;clear * - h_0 eq;omega
theorem apJ7 (w a:ℤ):(1+(-1)*a+w<=0\/a+(-1)*w<=0):=by clear * - ;omega
theorem apKB (r e:ℤ):let r_half:=(r-e)/2;(12+(-1)*r_half+(-1)*e<=0\/(-11)+r_half+e<=0):=by clear * - ;omega
theorem apKD (r e w a:ℤ):let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);(3+aux4<=0\/(-2)+(-1)*aux4<=0):=by clear * - ;omega
theorem apKK (k r w:ℤ):let q_div:=2*(k-r+w)/128;(1+q_div<=0\/(-1)*q_div<=0):=by clear * - ;omega
theorem apKL (k r w:ℤ):let q_div:=2*(k-r+w)/512;(1+q_div<=0\/(-1)*q_div<=0):=by clear * - ;omega
theorem apKO (k r w:ℤ):let q_div:=2*(k-r+w)/32;(1+q_div<=0\/(-1)*q_div<=0):=by clear * - ;omega
theorem apKQ (k r w:ℤ):let q_div:=2*(k-r+w)/256;(1+q_div<=0\/(-1)*q_div<=0):=by clear * - ;omega
theorem apKU (r e w a:ℤ):let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;(2+q12<=0\/(-1)+(-1)*q12<=0):=by clear * - ;omega
theorem apLW (k r e w v i:ℤ)(src:i+v<=e)(eq:k=r-w):i+v+(-1)*e<=0:=by clear * - src eq;omega
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
section UnitPriceSiteF128y60
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf.uba
section
open ubQ
set_option maxHeartbeats 2000000
variable {k r e w a H G c b v i p T u z L xT:ℤ}
theorem zero66 (h:uba k r e w a H 0 c b v i p T u z L xT):
 2<=T \/ k<=a-2*w \/ e<=0 \/ a<=2*r:=by
 rcases h.fix with t|⟨t,_,_⟩
 ·right
  by_cases sz:k<=a-2*w
  ·exact .inl sz
  right
  have eq:=(h.pay.litZ rfl (le_antisymm t h.pay.pole.1)).resolve_left sz
  have s:=eq.2.1
  have u0:=h.q.he.2
  omega
 exact .inl t
theorem ucJ (h:uba k r e w a H 0 c b v i p T u z L xT):
 (2<=T/\5*(8*k-4*w+a+e)-18*T+10*u<=p) \/
 (T<=0/\k<=a-2*w) \/
 (T<=0/\a-2*w+1<=k/\r+2*w<=2*a/\5*(8*k-4*w+a+e)-42*i-16-15*a-20*(3+v-2*i)<=2*p) \/
 (T<=0/\a-2*w+1<=k/\r+2*w<=2*a/\5*(8*k-4*w+a+e)-42*i-16-15*a-20*(a+3-4*w)<=2*p) \/
 (T<=0/\a-2*w+1<=k/\r+2*w<=2*a/\5*(8*k-4*w+a+e)-42*i-16-15*a-20*(3*r-2*a+3)<=2*p) \/
 (T<=0/\a-2*w+1<=k/\r+2*w<=2*a/\5*(8*k-4*w+a+e)-42*i-16-15*a-10*(7*a-12*w-4*r+3)<=2*p) \/
 (T<=0/\a-2*w+1<=k/\r+2*w<=2*a/\5*(8*k-4*w+a+e)-42*i-16-15*a-20*(3*a-5*w-2*r+1)<=2*p):=by
 rcases h.fix with t|⟨t,_,g⟩
 ·right
  by_cases sz:k<=a-2*w
  ·exact .inl ⟨t,sz⟩
  right
  have l:=h.pay.litZ rfl (le_antisymm t h.pay.pole.1)
  obtain ⟨d,_,hc⟩:=l.resolve_left sz
  unfold uct.Cost uct.ZeroLimit at hc
  simp only[max_def] at hc
  split_ifs at hc<;>omega
 exact .inl ⟨t,g⟩
theorem ubv (h:uba k r e w a H G c b v i p T u z L xT) (q:High53 k r e w a H G b v i):
 (2<=T/\5*(8*k-4*w+a+e)-18*T+10*u<=p) \/
 (T<=0/\0<=2*r-w+e-a/\3*e+v-2*i<=2*r-w+1+e-a/\
  5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*(2*r-w+1+e-a)<=2*p) \/
 (T<=0/\2<=3*e+v-2*i/\2*r-w+1+e-a<=3*e+v-2*i/\
  5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*(3*e+v-2*i)<=2*p) \/
 (T<=0/\2*r-w+1+e-a<=0/\3*e+v-2*i<=1/\5*(8*k-4*w+a+e)+35*e-25-21*i<=p/\
  5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*(2*r-w+1+e-a)<=2*p) \/
 (T<=0/\2*r-w+1+e-a<=0/\3*e+v-2*i<=1/\5*(8*k-4*w+a+e)+35*e-25-21*i<=p/\
  5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*(3*e+v-2*i)<=2*p):=by
 rcases h.fix with t|⟨t,_,g⟩
 ·right
  obtain ⟨l,extra,_⟩:=h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.pole.1)
  unfold uct.HighLimit at l
  simp only[max_def] at l
  split_ifs at l<;>omega
 exact .inl ⟨t,g⟩
theorem uBVI (h:uba k r e w a H G c b v i p T u z L xT) (q:High53 k r e w a H G b v i):
 2 <= T \/ 1 <= i \/ a <= 1 \/ e = 0 \/ a <= 2*r-w \/ 80*k+5*w+40*a<=4*p+90*r+152:=by
 rcases h.fix with t|⟨t,_,_⟩
 ·have hh:=(h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.pole.1)).2.2
  have he:=h.q.he
  have hi:=h.q.hi
  omega
 exact .inl t
theorem ueM (h:uba k r e w a H G c b v i p T u z L xT) (q:High53 k r e w a H G b v i):
 (2<=T/\5*(8*k-4*w+a+e)-18*T+10*u<=p) \/ (a<=1) \/
 (T<=0/\2<=a/\3*e+v-2*i<=2*r-w+1+e-a/\
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(2*r-w+1+e-a)<=2*p) \/
 (T<=0/\2<=a/\2*r-w+1+e-a<=3*e+v-2*i/\
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(3*e+v-2*i)<=2*p):=by
 rcases h.fix with t|⟨t,_,g⟩
 ·right
  by_cases low:a<=1
  ·exact .inl low
  right
  obtain ⟨l,_⟩:=h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.pole.1)
  unfold uct.HighLimit at l
  simp only[max_def] at l
  split_ifs at l<;>omega
 exact .inl ⟨t,g⟩
theorem high72 (h:uba k r e w a H G c b v i p T u z L xT) (q:High53 k r e w a H G b v i):
 (2<=T/\5*(8*k-4*w+a+e)-18*T+10*u<=p) \/ (a=1) \/
 (T<=0/\3*e+v-2*i<=2*r-w+1+e-a/\
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(2*r-w+1+e-a)<=2*p) \/
 (T<=0/\2*r-w+1+e-a<=3*e+v-2*i/\
  5*(8*k-4*w+a+e)+15*e-42*i-21-15*a-20*(3*e+v-2*i)<=2*p):=by
 rcases h.fix with t|⟨t,_,g⟩
 ·right
  by_cases low:a=1
  ·exact .inl low
  right
  obtain ⟨l,_⟩:=h.pay.litH (by have:=q.hi;have:=h.q.hH;omega) q.hw q.eq (le_antisymm t h.pay.pole.1)
  unfold uct.HighLimit at l
  simp only[max_def] at l
  split_ifs at l<;>omega
 exact .inl ⟨t,g⟩
end
section
theorem neg {k r e w a H c b v i p T u z L xT:ℤ}
 (h:uba k r e w a H 0 c b v i p T u z L xT) (q:Zero53 k r e w v i):
 0<=w\/(w<= -1/\v<=k+w):=by
 by_cases m:0<=w
 ·exact .inl m
 have hi:=h.q.hi
 have hv:=h.q.hv
 have ng:=q.neg (by omega)
 by_cases h1:v=1
 ·have :=(q.hv h1).2.2.2 (by omega)
  omega
 omega
end
end ProximityPrize.SubmissionBinaryLower.ube.ubf.uba
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem uAHW {P:ℤ} (hp:128<=P):Rules53 .f P ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩:=by
 constructor
 intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
 have A:=h.pay.pole.1
 have B:=h.q.hc
 have D:=h.q.hi
 have F:=h.q.hL
 have I:=h.q.he.2
 have J:=h.bi
 have K:=h.cz
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 have lev:128<=H:=by unfold ubJ at lev;split at lev<;>omega
 simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
 obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz;change udL _ _ _ _ _ at cost;rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩;linarith only[lev,D,J,A,un,B,K,ezr,erz,kz,kwz,t,l,y];linarith only[lev,D,J,h.q.he.1,A,un,uv,yn,B,K,F,ezr,erz,t,y,h.oddLimit]
 have low:4*(k-r+w)<= -H:=by have:=h.q.hH;omega
 rcases h.ucJ with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩;rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩;linarith only[lev,D,J,h.so,uv,B,K,F,ez,kz,kwz,low,y,s0x,s1x];linarith only[lev,J,I,h.so,uv,uk,B,K,F,ez,kwz,low,y,s0x,s1x1];linarith only[lev,D,J,ut,uv,uk,B,K,F,ez,kz,kwz,low,y,s0x];linarith only[lev,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2];linarith only[lev,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2];linarith only[lev,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2];linarith only[lev,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2];linarith only[lev,D,J,I,A,uv,B,K,F,ez,kz,kwz,low,y,s0x1,s0x2]
 intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
 have A:=h.pay.pole.1
 have B:=h.oddLimit
 have D:=h.q.hL
 have F:=h.q.hv.2
 have I:=h.b0
 have J:=h.so
 have K:=h.cz
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 have lev:128<=H:=by unfold ubJ at lev;split at lev<;>omega
 simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
 obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
 obtain ⟨qf,fx⟩:=cost;change FarP45 _ _ _ at qf;rcases qf with ⟨t,y⟩|⟨t,y⟩;rcases fx (by have:=h.q.hH;omega) with x|x;linarith only[lev,I,F,h.q.ha,h.q.he.2,J,A,un,uv,ue,h.q.hc,K,D,hg,her,y,x];linarith only[lev,I,F,J,A,un,uv,ue,yn,h.q.hc,K,D,hg,her,y,x,B];rcases hp with a1|⟨a1,l⟩|a1;linarith only[lev,h.q.hi,I,J,A,un,uv,yn,cm,K,D,ie,gr,her,t,y,B];linarith only[lev,h.q.hi,I,J,A,un,uv,ue,yn,cm,K,D,gr,her,a1,y,B];linarith only[lev,h.q.hi,I,F,J,A,uv,ue,yn,cm,K,D,gr,her,a1,y,B]
 intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
 have A:=h.pay.pole.1
 have B:=h.q.he.2
 have D:=h.q.hv.2
 have F:=h.b0
 have I:=h.so
 have J:=h.cz
 have K:=h.q.hi
 have N:=h.q.hc
 have Q:=h.q.ha
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 have lev:128<=H:=by unfold ubJ at lev;split at lev<;>omega
 simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
 have rv:2*v<=r:=by have :=h.q.hv;have :=K;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
 obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost;obtain g|g:=h.step hg;specialize eqn g;simp only[Mode53.spec,ubL,ubM] at eqn;rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩;rcases nu with s0x|s0x;linarith only[lev,F,D,Q,B,I,A,un,uv,N,J,hg,hs,rv,lmu,t,y,s0x];linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,rv,lmu,t,y,s0x];rcases nu with s0x|s0x;linarith only[lev,F,D,Q,B,I,A,un,uv,N,J,hg,hs,rv,t,l,y,s0x];linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,rv,t,l,y,s0x];rcases nu with s0x|s0x;linarith only[lev,F,D,Q,B,I,A,un,uv,N,J,hg,hs,rv,lmu,t,y,s0x];obtain s1x|s1x:=h.byR74 31;linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,lmu,t,y,s0x,s1x];linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,rv,lmu,t,y,s0x,s1x];rcases h.fix with s0x|⟨s0x,s0x1,s0x2⟩;rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩;linarith only[lev,F,re,I,A,uv,ue,cm,J,hk,rv,hL,l,y,g,s1x]
 have s1x6:1<=e:=by have:=K;omega
 have s1x7:=hv s1x;linarith only[lev,K,F,B,I,ut,uv,ue,cm,J,hk,rv,l,y,g,s1x7];linarith only[lev,F,re,I,uv,ue,cm,J,hk,rv,hL,l,y,g,s0x,s0x1]
 have y:=rest (by have:=h.q.hH;omega);simp only[Mode53.spec,ubL,ubM] at y;rcases nu with s0x|s0x;linarith only[lev,K,F,Q,B,I,A,un,uv,N,cm,J,hs,rv,hL,g,y,s0x];rcases uca nuq with s1x|⟨s1x,s1x1⟩;linarith only[lev,F,D,B,I,A,un,uv,cm,J,hk,rv,lmu,g,y,s0x,s1x];rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩;linarith only[lev,K,F,B,I,A,uv,ue,cm,J,hk,rv,g,y,s0x,s1x,s2x];linarith only[lev,K,F,B,I,A,uv,ue,J,hk,rv,hL,g,y,s0x,s1x,s2x1];rcases h.fix with s3x|⟨s3x,s3x1,s3x2⟩;rcases h.vCases with s4x|⟨s4x,s4x1,s4x2,s4x3,s4x4,s4x5⟩;linarith only[lev,F,re,I,A,uv,ue,J,hk,rv,hL,y,s1x,s1x1,s2x,s2x1,s4x]
 have s4x6:1<=e:=by have:=K;omega
 have s4x7:=hv s4x;linarith only[lev,K,F,B,I,ut,uv,ue,J,hk,rv,y,s1x,s1x1,s2x,s2x1,s4x7];linarith only[lev,F,re,I,uv,ue,J,hk,rv,hL,y,s1x,s1x1,s2x,s2x1,s3x,s3x1];linarith only[lev,K,F,B,I,A,uv,ue,cm,J,hk,rv,hL,y,s0x,s1x,s2x1]
 intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
 have A:=h.q.hv.2
 have B:=h.q.he.2
 have D:=h.pay.pole.1
 have F:=h.cz
 have I:=h.q.hL
 have J:=h.q.hc
 have K:=h.b0
 have M:=h.so
 have N:=h.bi
 have Q:=h.q.hi
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 have lev:128<=H:=by unfold ubJ at lev;split at lev<;>omega
 simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
 have hg:=high.hi
 have ie:=high.src
 obtain ⟨lm,la,lb⟩:=h.peak high
 have hw:r+1<=w:=high.hw
 obtain ⟨rest,hb2,hb3,one,se⟩:=cost;rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩;specialize one g;simp only[Main,Mode53.spec,ubL,ubM] at one;rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩;linarith only[lev,K,A,B,D,uv,ue,J,F,hg,high.eq,high.w2,lm,la,y,t,l];linarith only[lev,K,A,h.q.ha,B,D,uv,J,F,I,hg,high.eq,high.w2,lm,la,y,t];linarith only[lev,K,A,B,re,M,D,uv,J,F,high.eq,high.w2,lm,la,y,t,l];linarith only[lev,K,A,B,M,ut,uv,av,J,F,I,hg,high.eq,lm,la,y,t];linarith only[lev,K,A,h.q.ha,B,D,uv,J,cm,F,high.eq,high.w2,lm,la,y,t,l];linarith only[lev,K,A,B,M,ut,uv,av,J,F,I,hg,high.eq,lm,la,y,t];rcases h.ubv high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩;rcases h.fix with s1x|⟨s1x,s1x1,s1x2⟩;linarith only[lev,N,A,B,uv,av,cm,F,high.w2,high.w5,lm,g,y,t,l,s0x,s1x];linarith only[lev,N,A,B,av,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s1x1];rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩;linarith only[lev,N,A,ut,uv,av,cm,F,ie,high.eq,high.w2,g,y,t,l,s0x2,s1x]
 have s1x6:1<=e:=by have:=Q;omega
 linarith only[lev,Q,N,B,ut,cm,F,high.eq,high.w2,g,y,t,l,s0x2,s1x,s1x1,s1x5];rcases h.vCases with s1x|⟨s1x,s1x1,s1x2,s1x3,s1x4,s1x5⟩;linarith only[lev,N,B,ut,av,cm,F,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s1x]
 have s1x6:1<=e:=by have:=Q;omega
 linarith only[lev,Q,N,B,ut,cm,F,high.eq,high.w2,high.w5,g,y,t,l,s1x,s1x1,s1x5];linarith only[lev,N,A,ut,cm,F,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s0x2];linarith only[lev,N,A,ut,cm,F,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0x,s0x2];rcases se g t with ⟨eq7,y7⟩|ge8;simp only at y7;linarith only[lev,K,A,B,M,D,uv,cm,F,I,high.eq,high.w2,lm,la,g,y7,eq7];linarith only[lev,K,A,B,M,D,uv,cm,F,I,high.eq,high.w2,lm,la,g,y,ge8]
 have y:=rest (by have:=h.q.hH;omega);simp only[Mode53.spec,ubL,ubM] at y
 have top:=hb2 g;linarith only[lev,K,A,B,M,D,uv,ue,F,I,high.eq,hw,high.w2,la,g,cg,y]
 have y:=rest (by have:=h.q.hH;omega);simp only[Mode53.spec,ubL,ubM] at y
 have top:=hb3 g;linarith only[lev,K,A,B,M,D,uv,ue,F,I,high.eq,hw,high.w2,la,g,cg,y]
 have y:=rest (by have:=h.q.hH;omega);simp only[Mode53.spec,ubL,ubM] at y;linarith only[lev,K,A,B,M,D,uv,ue,J,cm,F,I,high.eq,high.w2,la,cg,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitPriceSiteF128y60
section UnitSiteMargin67
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf.uba
open ubQ
set_option maxHeartbeats 2000000
variable {k r e w a H G c b v i p T u z L xT:ℤ}
theorem cash67 (h:uba k r e w a H G c b v i p T u z L xT):
 T<=0 \/ (2<=T /\ 5*(8*k-4*w+a+e)-4*T+10*u+48*i-28<=p):=by
 rcases h.fix with t|⟨t,_,_⟩
 ·exact .inl t
 exact .inr ⟨t,h.pay.fixed67 (by omega)⟩
private theorem uDK4 (q x y z r s t:ℤ)
 (d:0<=q+20*max x (max (min y z) (max r (max (s/6) (t/12))))):
 0<=q+20*x \/ (0<=q+20*y /\ 0<=q+20*z) \/ 0<=q+20*r \/
 0<=6*q+20*s \/ 0<=12*q+20*t:=by omega
theorem zero67 (h:uba k r e w a H 0 c b v i p T u z L xT):
 2<=T \/ k<=a-2*w \/
 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*(1-e)+v-2*i) \/
 (0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(a+3*(1-e)+e-4*w) /\
  0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(2*(1-e)+r+1-2*w)) \/
 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*r-2*a+2*(1-e)-e+1) \/
 0<=6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8) \/
 0<=12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16):=by
 rcases h.fix with t|⟨t,_,_⟩
 ·right
  rcases h.pay.litZ67 rfl (le_antisymm t h.pay.pole.1) with l|d
  ·exact .inl l
  right
  apply uDK4
  change 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*uct.cap67 a w r e i v
  split at d <;> omega
 exact .inl t
end ProximityPrize.SubmissionBinaryLower.ube.ubf.uba
end UnitSiteMargin67
section UnitAffineZero68
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf.uba
open ubQ
set_option maxHeartbeats 2000000
variable {k r e w a H G c b v i p T u z L xT:ℤ}
private theorem uDK5 (q x y z r s t:ℤ)
 (d:0<=q+20*max x (max (min y z) (max r (max (s/6) (t/12))))):
 0<=q+20*x \/ (0<=q+20*y /\ 0<=q+20*z) \/ 0<=q+20*r \/
 0<=6*q+20*s \/ 0<=12*q+20*t:=by omega
theorem ucM (h:uba k r e w a H 0 c b v i p T u z L xT):
 2<=T \/ k<=a-2*w \/ a<=1 \/
 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*(1-e)+v-2*i) \/
 (0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(a+3*(1-e)+e-4*w) /\
  0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(2*(1-e)+r+1-2*w)) \/
 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*r-2*a+2*(1-e)-e+1) \/
 0<=6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8) \/
 0<=12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16):=by
 rcases h.fix with t|⟨t,_,_⟩
 ·right
  rcases h.pay.litZ67 rfl (le_antisymm t h.pay.pole.1) with l|d
  ·exact .inl l
  right
  by_cases sm:a<=1
  ·exact .inl sm
  right
  apply uDK5
  change 0<=2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*uct.cap67 a w r e i v
  split at d <;> omega
 exact .inl t
end ProximityPrize.SubmissionBinaryLower.ube.ubf.uba
end UnitAffineZero68
end
