import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.TDich60
import ProximityPrize.SubmissionBinaryLower.BinPack19
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
open Polynomial ubQ ufC
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
private theorem uDjX (d:Hasse F) (s:Coeff F) (J e P Q u z:F)
  (he:e*u=J) (hp:P*z=Q) (hg:g s u=u*z) :
  let A:=e*d.d1 J+J*d.d1 e
  let B:=e*d.d2 J+J*d.d2 e
  let W:=P*d.d1 Q+Q*d.d1 P
  let T:=P*d.d2 Q+Q*d.d2 P
  A^3*g2 s u*P^3 =
   e^3*(A*(T*J*P+W*(d.d1 J*P+J*d.d1 P))+B*W*J*P):=by
 intro A B W T
 have c:=(uATT s u d J e he).2.1
 rw[hg,d.m1,d.m2] at c
 have d2u:e^3*d.d2 u=e*B+d.d1 e*A:=(uzI d J e u he).2.1
 have d1u:e^2*d.d1 u=A:=(uzI d J e u he).1
 have k:A^3*g2 s u=e^3*(J*A*d.d2 z+(A*d.d1 J+J*B)*d.d1 z):=by
  change A^3*g2 s u=A*e^4*_+e^3*(e*B+d.d1 e*A)*_ at c
  rw[c,← he]
  have a:A=e*d.d1 (e*u)+e*u*d.d1 e:=by unfold A; rw[←he]
  linear_combination e*A*z*d2u+(e*(e*B+d.d1 e*A)*z+e^2*A*d.d1 z)*d1u +
   e^2*A*d.d1 z*a+CharTwo.two_eq_zero (R:=F)*(e*A*(e*B+d.d1 e*A)*z+e^3*A*u*d.d1 e*d.d1 z)
 have d1z:P^2*d.d1 z=W:=(uzI d Q P z hp).1
 have d2z:P^3*d.d2 z=P*T+d.d1 P*W:=(uzI d Q P z hp).2.1
 rw[k]
 linear_combination e^3*J*A*d2z+e^3*(A*d.d1 J+J*B)*P*d1z
omit [CharP F 2] in
private theorem uBB7 {p:Place F} {u v w:F} {m:ℤ} (hu:u≠0) (us:p.ord u=1)
  (h:p.lb (v^8+u^4*w^8) m) (lo : -4 < m):p.lb (v^8+u^4*w^8) 0:=by
 obtain ⟨v0,w0⟩:=(p.u1s u hu (Or.inl us) v w m).2 h
 have hv:=improve p (b:=0) v0 (by omega)
 have hw:=improve p (b:=0) w0 (by omega)
 exact hv.add (((p.power_lb hu 4).mul hw).weaken (by omega))
private theorem five60 (p:Place F) (s:Coeff F) (u:F) {f:F} (hu:u≠0)
  (us:p.ord u=1) (fn:f≠0) (fp:f+1≠0) (hf:g s u=u/f) (b:p.ord f=5)
  (alt0:alt s u=0) (raw0:raw s u=0) (gn:g2 s u≠0):0≤p.ord (g2 s u):=by
 have hg:g s u≠0:=hf.symm ▸ div_ne_zero hu fn
 have go:p.ord (g s u) = -4:=by rw[hf,p.div hu fn,us,b]; norm_num
 have z1:p.lb u 1:=Or.inr us.ge
 have tw:t2 s u 1≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 one_ne_zero) gn) hg
 have h:=((uBGI p s u hu us hg one_ne_zero (one_zero p) fn fp hf alt0 tw).2.2 rfl).2.1 b
 rw[t2,one_pow,one_mul,p.div gn hg,go] at h
 have lo:p.lb (g2 s u) (-3):=Or.inr (by omega)
 obtain ⟨a₀,b₀,c₀,d₀,_⟩:=p.uqY s u hu (Or.inl us) (-4) (Or.inr go.ge)
 have l:p.lb (lowPart s u+u) 0:=by
  have av:=improve p (b:=0) a₀ (by omega)
  have bv:=improve p (b:=0) b₀ (by omega)
  have cv:=improve p (b:=0) c₀ (by omega)
  have dv:=improve p (b:=0) d₀ (by omega)
  exact (((av.add ((z1.mul bv).weaken (by omega))).add
   (((p.power_lb hu 2).mul cv).weaken (by omega))).add
    (((p.power_lb hu 3).mul dv).weaken (by omega))).add (z1.weaken (by omega))
 have ld:p.lb (c3 s u) (-3):=by
  by_cases n:c3 s u=0
  ·exact Or.inl n
  have ll:=lo.mul l
  have eq:g2 s u*(lowPart s u+u)=u^4*(c3 s u)^2:=by
   unfold raw at raw0
   exact (eq_neg_of_add_eq_zero_right raw0).trans (CharTwo.neg_eq _)
  rw[eq] at ll
  have v:=ll.resolve_left (mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 n))
  rw[p.mul (pow_ne_zero 4 hu) (pow_ne_zero 2 n),p.pow hu,p.pow n,us] at v
  right; omega
 have ud:=z1.mul (uBB7 (v:=s.d) (w:=s.j) hu us ld (by omega))
 have lc:=lo.add (ud.weaken (by omega))
 have eq:g2 s u+u*c3 s u=c2 s u:=by
  unfold g2
  linear_combination CharTwo.two_eq_zero (R:=F)*(u*c3 s u)
 change p.lb (g2 s u+u*c3 s u) (-3) at lc
 rw[eq] at lc
 exact ((uBB7 (v:=s.c) (w:=s.i) hu us lc (by omega)).add
  (ud.weaken (by omega))).resolve_left gn
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
def Flat60 (J e:F[X]) (f:E):Prop :=
 ∃ s:Coeff E,g s (φ J/φ e)=(φ J/φ e)/f ∧
  raw s (φ J/φ e)=0∧alt s (φ J/φ e)=0
theorem earn60 [PerfectRing F 2] {J e:F[X]} (jn:J≠0) (en:e≠0)
  {f:E} (fn:f≠0) (fp:f+1≠0) (hf:Flat60 J e f)
  (nr:hasseR J e (ratModel f).num (ratModel f).denom≠0)
  (x:F) (jx:(J.rootMultiplicity x:ℤ)=1) (ex:(e.rootMultiplicity x:ℤ)=0)
  (b:ord x f=5):4≤ord x (hasseR J e (ratModel f).num (ratModel f).denom)-|ord x f|:=by
 obtain ⟨d,N⟩:=us7 F
 obtain ⟨s,hg,raw0,alt0⟩:=hf
 let P:=(ratModel f).num
 let Q:=(ratModel f).denom
 let u:=φ J/φ e
 let p:=finite x
 have eq:f=φ P/φ Q:=by
  apply ratModel.injective
  rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes]
  exact (ratModel f).num_div_denom.symm
 obtain ⟨np,nq,_,ho,_⟩:=utr f fn
 have nz (w:F[X]) (n:w≠0):φ w≠0 :=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr n
 have ne:=nz _ en
 have nj:=nz _ jn
 have pn:=nz P np
 have un:=div_ne_zero nj ne
 have ht:=uDjX d s (φ J) (φ e) (φ P) (φ Q) u (φ Q/φ P) (mul_div_cancel₀ _ ne)
   (mul_div_cancel₀ _ pn) (by rw[hg,eq,div_eq_mul_inv _ (_/_),inv_div])
 dsimp only at ht
 let A:=(J*e).derivative
 have iden:(φ A)^3*g2 s u*(φ P)^3=(φ e)^3*φ (hasseRNum J e P Q):=by
  rw[N.Wronskian J e,N.Wronskian Q P] at ht
  simp only[N.map1,N.map2,hasseDeriv_one] at ht
  unfold A hasseRNum hasseD hasseW hasseT
  rw[mul_comm P Q]
  simp only[hasseDeriv_one,derivative_mul,map_add,map_mul] at ht ⊢
  convert ht using 1<;>ring
 have nn:=nz _ ((uw1 J e P Q jn np).mp nr)
 have nzprod:=mul_ne_zero (pow_ne_zero 3 ne) nn
 rw[← iden] at nzprod
 have w:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp nzprod).1)
 have us:p.ord u=1:=by rw[show u=φ J/φ e from rfl,p.div nj ne]; change ord x (φ J) -ord x (φ e)=1;rw[ord_algebraMap,ord_algebraMap,jx,ex,sub_zero]
 have gain:=five60 p s u un us fn fp hg b alt0 raw0 w.2
 have step:=congrArg p.ord iden
 have an:φ A≠0:=fun h => w.1 (by rw[h,zero_pow (by decide:3≠0)])
 rw[p.mul (mul_ne_zero w.1 w.2) (pow_ne_zero 3 pn),p.mul w.1 w.2,p.pow an,p.pow pn,
  p.mul (pow_ne_zero 3 ne) nn,p.pow ne] at step
 have ep (z:F[X]):p.ord (φ z)=(z.rootMultiplicity x:ℤ):=ord_algebraMap x z
 rw[ep,ep,ep,ex] at step
 rw[b,abs_of_pos (by decide:(0:ℤ)<5)]
 change 4≤p.ord (φ (hasseRNum J e P Q)/(φ J*φ P))-5
 rw[p.div nn (mul_ne_zero nj pn),p.mul nj pn,ep J,ep P,jx]
 have hx:=ho x
 rw[b] at hx
 change 5=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ) at hx
 omega
end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
namespace ProximityPrize.SubmissionBinaryLower.ube
section
set_option maxHeartbeats 4300000
set_option maxRecDepth 5300
variable {K r w e v i a H G c L U V:ℤ}
def pay60 (K r w G e c L U v i:ℤ) :=
 236*K+304*r-152*e-152*w-176*G+35*L+640*i-640*v+60*c+12*U
def part60 (G H c:ℤ):=G=H∨(2*H≤G∧2*G≤3*c∧2*H≤c∧G≤c+H)
theorem Point6435.zt60 (q:Point6435 K r w e v i a H 0 c L U)
  (so:4*v-3*i≤2*K-w) (hw:w≤r+i) (hn:w<0→ -w≤K)
  (hh:v=1→2≤r∧w≤0∧(w<0→1-w≤K))
  (gz:4*(K-r+w) ≤ -H∨H≤4*(K-r+w)∨0≤L∧0≤U) :
  0≤pay60 K r w 0 e c L U v i:=by
 unfold pay60
 obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=q
 omega
theorem Point6435.ft60 (q:Point6435 K r w e v i a H G c L U) (d:16∣H)
  (so:4*v-3*i≤2*K-w) (cc:part60 G H c) (hw:w≤r) (g:2*G-i≤r∨2*G+a≤w+r) :
  0≤pay60 K r w G e c L U v i:=by
 have hh:=q.hH
 have ge:H≤G:=by unfold part60 at cc;omega
 have gr:G≤r:=by have:=q.hv;have:=q.ha;omega
 unfold pay60
 linarith only[so,hw,hh,ge,gr,q.hL,q.hX,q.he.2,q.hi,q.hv.2,q.hc]
theorem Point6435.nt60 (q:Point6435 K r w e v i a H G c L U) (d:16∣H)
  (so:4*v-3*i≤2*K-w) (cc:part60 G H c) (kw:K=r-w)
  (win:4*(a+2*G-w-r)≤V∨4*G-2*(r+i)≤V) (vn:V-H≤L) (vt:V-2*H≤U)
  (case1:V=H∨V=3*H∨5*H≤V∨V≤L) (case2:V≤3*H∨(4*H≤V∧3*H≤U)) :
  0≤pay60 K r w G e c L U v i:=by
 have hh:=q.hH
 have hi:=q.hi
 have he:=q.he.2
 have hv:=q.hv
 have hr:=q.hr
 have ha:=q.ha
 have hc:=q.hc
 have upper:3*w≤2*r+3*i-4*v:=by linarith only[kw,so]
 have ge:H≤G:=by unfold part60 at cc;omega
 unfold pay60
 rcases win with first|second
 ·linarith only[first,vn,vt,q.hL,q.hX,kw,upper,ge,hi,hh,he,hv,hr,ha,hc]
 rcases cc with eq|big
 ·by_cases zz:V≤3*H
  ·linarith only[second,vn,vt,kw,upper,eq,hi,hh,he,hv,hr,hc,zz]
  obtain ⟨xl1,xl⟩:=case2.resolve_left zz
  have ll:4*H≤L:=by omega
  have re:e≤r:=by have:=q.hp;have:=q.he;omega
  have rv:v≤r:=by have:=q.hv1;omega
  linarith only[ll,xl,kw,upper,eq,hi,hr,hc,re,rv]
 ·linarith only[big.1,big.2.1,second,vn,vt,kw,upper,hi,hh,he,hv,hr]
theorem Point6435.mt60 (q:Point6435 K r w e v i a H G c L U) (d:16∣H)
  (so:4*v-3*i≤2*K-w) (cc:part60 G H c) (hw:w=2*G+a-r) (w2:w≤2*r+i-4*v)
  (w5:5*w≤4*G+4*r-2*e+5*i+2)
  (q1:G=H → 4*(K-r+w)≤3*H∨(4*(K-r+w)=4*H∧0≤L ∧ -H≤U) ∨
   (4*(K-r+w)=5*H∧4*H≤U)∨7*H≤4*(K-r+w)) :
  0≤pay60 K r w G e c L U v i:=by
 let D:=2*K-w+3*i-4*v
 have ds:0≤D:=by unfold D;linarith only[so]
 have pp:(D-e+a-i)%2=0:=by have:=q.hp;unfold D;clear * - this hw;omega
 have hh:=q.hH
 have hi:=q.hi
 have he:=q.he
 have hv:=q.hv
 have hr:=q.hr
 have ha:=q.ha
 have hc:=q.hc
 have hv1:=q.hv1
 have hl:=q.hL
 have hu:=q.hX
 have va:v≤a:=by omega
 have hd:D=2*K-w+3*i-4*v:=rfl
 unfold pay60
 rcases cc with eq|⟨gg,g2,cc,_⟩
 ·rcases q1 eq with sm|⟨four,ll,uu⟩|⟨five,xx⟩|big
  ·let W:=10*r-9*H-6*a+6*i-8*v
   have ws:2*D≤W:=by unfold W;linarith only[sm,hw,hd,eq]
   have cut:760*e≤6*H+844*a+416*i+512*v+169*W+590*D:=by
    have hW:W=10*r-9*H-6*a+6*i-8*v:=rfl
    clear * - ds pp hh hi he hv ha va ws hW d
    clear_value D W
    by_cases az:a=0
    ·by_cases ix:i=1
     ·by_cases wz:W=0
      ·have h64:64≤H:=by omega
       omega
      omega
     omega
    omega
   unfold W at cut
   linarith only[eq,hw,hd,hl,hu,hc,cut]
  ·linarith only[eq,hw,four,ll,uu,hh,ha,he.2,hi,hv.1,hc,so]
  ·have cut:760*e≤28*H+844*a+416*i+512*v+928*D:=by
    clear * - ds pp hh hi he hv ha
    clear_value D
    by_cases az:a=0<;>omega
   linarith only[eq,hw,hd,five,xx,hl,hc,cut]
  ·by_cases vv:v=0
   ·linarith only[eq,hw,w5,big,hh,hc,hi,ha,he.1,vv,hl,hu]
   have v1:v=1:=by omega
   linarith only[eq,hw,w2,big,hh,hc,hi,he.2,v1,(hv1 v1).1,hl,hu]
 ·have paid:456*e≤338*(3*r-2*G)-102*a+858*i-504*v+15*H:=by
   have yy:a-i+4*v≤3*r-2*G:=by linarith only[hw,w2]
   have py:(3*r-2*G-e)%2=0:=by have:=q.hp;omega
   generalize 3*r-2*G=y at py yy ⊢
   clear * - hh hi he hv ha yy py
   by_cases az:a=0<;>by_cases ix:i=0<;>omega
  linarith only[paid,hw,so,cc,g2,hl,hu]
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
theorem uBTx {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (j:ℕ) (hj:4≤j)
  (b Λ h c bc:ℤ) (bc0:0≤bc)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection):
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
  (G/H=1→b≠6) → (G=H→b=5→4≤h) →
  (0<G→0<n.leading+2*G-w-r→0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν→3≤h)) →
  0≤pay60 K r w G e c Λ (H*h) v δ:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 no five hnear
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 obtain ⟨hc0,hGcase,hG2⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=uod pr
 have he:e=0∨e=1:=pr.second_source_simple
 have hi':0≤δ:=by clear * - hi;omega
 have hz:0≤n.secondDenominator:=pr.second_denominator_nonneg
 have hX: -2*H≤H*h:=by nlinarith only[hH,hh]
 have hr0:0≤r:=by
  by_cases h:n.secondNumerator=0
  ·exact (ul6 pr h).2.1
  have hgp:0<n.secondNumerator:=by have:=pr.second_numerator_nonneg;clear * - this h;omega
  by_cases hd:n.secondNumerator≤n.crossPolynomial
  ·have:=(unb pr hgp hd).2.1
   clear * - this hgp hi;omega
  exact (ukb pr hgp (lt_of_not_ge hd)).2.2.1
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
 have so':4*v-3*δ≤2*K-w:=by
  unfold v δ K w
  linarith only[so,pr.S_eq,pr.det_eq,bc0]
 rcases hGcase with h0|hg
 ·obtain ⟨_,_,_,hw,hn,hv3⟩:=ul6 pr h0
  rw[h0] at q ⊢
  refine q.zt60 so' hw hn hv3 ?_
  obtain ⟨z,hz'⟩:=hzdiv
  have ht:H*(b-4*z)=4*(K-r+w):=by linarith only[hb,hz']
  rcases lt_trichotomy (b-4*z) 0 with lo|eq|hi
  ·left; nlinarith only[hH,lo,ht]
  ·right;right
   have hd:4∣b:=⟨z,by omega⟩
   exact ⟨hL0 (by omega),mul_nonneg (by omega) (hh0 h0 hd)⟩
  ·right;left;nlinarith only[hH,hi,ht]
 have gp:0<G:=by clear * - hH hg;omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear * - h gp<;>omega
 have hgh:H≤G:=by clear * - hH hg;omega
 have hm:=upk hH hGdiv hc hgh
 have cc:part60 G H c:=by
  have ch:G-H≤c:=by
   have m0:(G/H)%2≤1:=by omega
   nlinarith only[hc,hH,m0]
  unfold part60
  clear * - hm ch hH
  rcases hm with h|h|h|h<;>omega
 have far:w≤r→(2*G-δ≤r∨2*G+n.leading≤w+r)→0≤pay60 K r w G e c Λ (H*h) v δ:=
  fun hw ca => q.ft60 h16 so' cc hw ca
 by_cases hcG:n.secondNumerator≤n.crossPolynomial
 ·obtain ⟨_,h2g,hw⟩:=unb pr gp hcG
  exact far hw (Or.inl h2g)
 obtain ⟨_,hθ,_,hLs,hv3⟩:=ukb pr gp (lt_of_not_ge hcG)
 by_cases hLf:0<n.leading+2*G-w-r
 ·obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have hwit:4*(n.leading+2*G-w-r)≤H*ν∨4*G-2*(r+δ)≤H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=pr.uiX
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[pr.uiX,pr.first_denominator_nonneg,hr,hMin]
  apply q.nt60 h16 so' cc hkw hwit
  ·have r2:ν%2≤1:=by omega
   nlinarith only[hH,hΛ,r2]
  ·nlinarith only[hH,hx]
  ·by_cases heven:ν%2=0
   ·right;right;right;rw[heven,sub_zero] at hΛ;exact hΛ
   have hc:ν=1∨ν=3∨5≤ν:=by omega
   rcases hc with he|he|he
   ·left; rw[he,mul_one]
   ·right;left;rw[he,mul_comm]
   ·right;right;left;nlinarith only[hH,he]
  ·obtain h|h:=lt_or_ge ν 4
   ·left;nlinarith only[hH,h]
   right;constructor<;>nlinarith only[hH,h,hx4 h]
 by_cases hw:w≤r
 ·exact far hw (Or.inr (by clear * - hLf;omega))
 obtain ⟨_,_,_,_,hcase⟩:=uwK pr (by clear * - hH hgh;omega) (lt_of_not_ge hw)
 rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  refine q.mt60 h16 so' cc hwr h2r h5 ?_
  intro eq
  have m:G/H=1:=by rw[eq];exact Int.ediv_self (by omega)
  have parts:b≤3∨b=4∨b=5∨7≤b:=by have:=no m;omega
  rcases parts with lt|eq4|eq5|ge
  ·left;nlinarith only[ht,lt,hH]
  ·have hb4:=hh4 (by rw[eq4])
   exact .inr (.inl ⟨by linarith only[ht,congrArg (H*·) eq4],hL0 (by rw[eq4];decide),by nlinarith only[hH,hb4]⟩)
  ·exact .inr (.inr (.inl ⟨by linarith only[ht,congrArg (H*·) eq5],by nlinarith only[hH,five eq eq5]⟩))
  ·right;right;right;nlinarith only[ht,hH,ge]
 exact False.elim (hLf bad.2.2.2.2.2.1)
end
end ProximityPrize.SubmissionBinaryLower.ube
end
section
section UnitGroupOfHasseCap41
section
namespace ProximityPrize.SubmissionBinaryLower.ufC
open Polynomial ubQ ucB ubY
theorem uAUI {F:Type*} [Field F] (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
  (Rn:hasseR J E P Q≠0) (hj0:J.rootMultiplicity x=0)
  (hb:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ) = -1) :
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  (-1:ℤ)≤ord x (hasseR J E P Q) - |b|:=by
 have hp0:P.rootMultiplicity x=0:=by
  by_contra h
  have dp:Polynomial.X-Polynomial.C x∣P:=by
   rw[← pow_one (Polynomial.X-Polynomial.C x),← le_rootMultiplicity_iff Pn]
   omega
  have dq:Polynomial.X-Polynomial.C x∣Q:=by
   rw[← pow_one (Polynomial.X-Polynomial.C x),← le_rootMultiplicity_iff Qn]
   omega
  exact (irreducible_X_sub_C x).not_isUnit (cop.isUnit_of_dvd' dp dq)
 have hnum:=(uw1 J E P Q Jn Pn).mp Rn
 dsimp only
 unfold hasseR
 rw[← map_mul,uo4 x hnum (mul_ne_zero Jn Pn),
  rootMultiplicity_mul (mul_ne_zero Jn Pn),hb,hj0,hp0]
 norm_num<;>omega
end ProximityPrize.SubmissionBinaryLower.ufC
end
section
namespace ProximityPrize.SubmissionBinaryLower.ufC
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
theorem uAg9 (M J E source:F[X]) (j i:ℕ)
  (hlin: ∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2^r)
  (hloc:J^(2^(j+2))=M*E^(2^(j+2))+source)
  (lower:4*(2^j*E.natDegree)≤source.natDegree):
  4*(2^j*(hasseD i J E).natDegree)≤4*(2^j*E.natDegree)+source.natDegree:=by
 let ℓ:=2^(j+2)
 have hℓ:ℓ=4*2^j:=by unfold ℓ;rw[pow_add];ring
 have hid:=uAAy M J E source (j+2) i hloc
 change (hasseD i J E)^ℓ=_ at hid
 have hdeg_lhs:((hasseD i J E)^ℓ).natDegree=ℓ*(hasseD i J E).natDegree:=
  natDegree_pow _ _
 have hdeg1:(E^ℓ*hasseDeriv (i*ℓ) source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   (E^ℓ*hasseDeriv (i*ℓ) source).natDegree
    ≤ (E^ℓ).natDegree+(hasseDeriv (i*ℓ) source).natDegree:=natDegree_mul_le
   _≤ℓ*E.natDegree+source.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left (natDegree_hasseDeriv_le _ _) _
 have hdeg2:((hasseDeriv i E)^ℓ*source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   ((hasseDeriv i E)^ℓ*source).natDegree
    ≤ ((hasseDeriv i E)^ℓ).natDegree+source.natDegree:=natDegree_mul_le
   _=ℓ*(hasseDeriv i E).natDegree+source.natDegree:=by rw[natDegree_pow]
   _≤ℓ*E.natDegree+source.natDegree:=
     Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le i E)) _
 have hdeg_sum:
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree ≤
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk1:1≤k:=(Finset.mem_Icc.mp hk).1
  have hpos:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have hM0:=u2G M hlin (k*ℓ) hpos
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree
    ≤ (hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E)^ℓ).natDegree:=natDegree_mul_le
   _≤0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_right hM0 _
   _≤ℓ*E.natDegree:=by
     rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have hdeg3:
   (E^ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree ≤
    2*(ℓ*E.natDegree):=by
  calc
   _≤(E^ℓ).natDegree +
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree:=
     natDegree_mul_le
   _≤ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left hdeg_sum _
   _=2*(ℓ*E.natDegree):=by ring
 have htot:((hasseD i J E)^ℓ).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  rw[hid]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E^ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E)^ℓ*source)).trans (max_le hdeg1 hdeg2)
  have hden:ℓ*E.natDegree≤source.natDegree:=by rw[hℓ,mul_assoc];exact lower
  exact max_le ha (hdeg3.trans (by omega))
 rw[hdeg_lhs,hℓ] at htot
 have hl1:4*(2^j*(hasseD i J E).natDegree)=4*2^j*(hasseD i J E).natDegree:=by ring
 rw[←hl1,mul_assoc] at htot
 exact htot
end CharTwoHasse
section NativeSpecializations
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem uBFi (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (i:ℕ)
  (lower:4*B.den.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree):
  4*(2^j*(hasseD i J e).natDegree) ≤
   4*B.den.natDegree+(alphaY (C A.eta) B.num B.den).natDegree:=by
 let Y₁:=alphaY (C A.eta) B.num B.den
 let source:=(C A.gamma)^4*Y₁
 have Y_ne:Y₁≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have hpowEq:(2:ℕ)^(j+2)=2^j*4:=by rw[pow_add];rfl
 have hloc:J^(2^(j+2))=Ndom*e^(2^(j+2))+source:=by
  have loc:Ndom*B.den^4=source+(A.secondG B)^4:=B.locator
  rw[gd,ed,← pow_mul,← pow_mul,← hpowEq] at loc
  linear_combination -loc-source*CharTwo.two_eq_zero (R:=K[X])
 have hlin: ∀ n:ℕ,Ndom.coeff n≠0 → ∃ r:ℕ,n=2^r:=by
  have ⟨h,_⟩:=uzT 21 le_rfl
  rw[upX] at h
  exact h
 have hcap:=uAg9 Ndom J e source j i hlin hloc
 have hden:B.den.natDegree=2^j*e.natDegree:=by rw[ed,natDegree_pow]
 rw[hden,← sd]
 apply hcap
 rw[sd]
 rw[hden] at lower
 exact lower
end NativeSpecializations
end ProximityPrize.SubmissionBinaryLower.ufC
end
end UnitGroupOfHasseCap41

section UnitGroupOfAlphaWallGlobal6435
section
namespace ProximityPrize.SubmissionBinaryLower.ube
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
private theorem cost_zero (H b L h z t:ℤ)
  (hH:16≤H) (hz:0≤z) (hd:H∣z) (hb:H*b=4*(z+t))
  (hL : -H≤L) (hL0:b%2=0 → 0≤L)
  (hh : -2≤h) (hh4:4∣b → 0≤h) (hp:b = -1 → -1≤h) :
  (0≤t ∧ -104*t≤6*L+10*(H*h)) ∨
   (4*t ≤ -H∧64*t≤6*L+10*(H*h)+10*z):=by
 obtain ⟨s,hs⟩:=hd
 let u:=b-4*s
 have htu:4*t=H*u:=by unfold u; linarith only[hs,hb]
 have hX : -2*H≤H*h:=by nlinarith only[hh,hH]
 rcases lt_trichotomy u 0 with hn|hn|hn
 ·have ht:4*t ≤ -H:=by nlinarith only[htu,hn,hH]
  refine Or.inr ⟨ht, ?_⟩
  by_cases h2:u ≤ -2
  ·have h2':4*t ≤ -2*H:=by nlinarith only[htu,h2,hH]
   omega
  have hu:u = -1:=by omega
  by_cases zz:z=0
  ·have sz:s=0:=by
    have hHs:H*s=0:=by omega
    exact (mul_eq_zero.mp hHs).resolve_left (by omega)
   have h1:=hp (by unfold u at hu; omega)
   have : -H≤H*h:=by nlinarith only[hH,h1]
   omega
  have:H≤z:=Int.le_of_dvd (by omega) ⟨s,hs⟩
  omega
 ·have ht:t=0:=by rw[hn,mul_zero] at htu; omega
  have hd:4∣b:=⟨s,by unfold u at hn; omega⟩
  have xl:0≤H*h:=mul_nonneg (by omega) (hh4 hd)
  have:=hL0 (by omega)
  left
  omega
 ·have:H≤4*t:=by nlinarith only[htu,hn,hH]
  left
  omega
private theorem cost_main (H b L h t:ℤ)
  (hH:16≤H) (hb:H*b=4*t)
  (hL0:b%2=0 → 0≤L) (hh4:4∣b → -1≤h)
  (hh1:0<b → b%4=1 → 0≤h) :
  4*t≤3*H∨(4*t=4*H∧0≤L ∧ -H≤H*h) ∨
   (4*t=5*H∧0≤H*h)∨(4*t=6*H∧0≤L)∨7*H≤4*t:=by
 have hs:b≤3∨b=4∨b=5∨b=6∨7≤b:=by omega
 rcases hs with hb'|rfl|rfl|rfl|hb'
 ·exact Or.inl (by nlinarith only[hH,hb,hb'])
 ·exact Or.inr (Or.inl ⟨by linarith only[hb],hL0 (by decide),
   by nlinarith only[hH,hh4 (by decide)]⟩)
 ·exact Or.inr (Or.inr (Or.inl ⟨by linarith only[hb],
   mul_nonneg (by omega) (hh1 (by decide) (by decide))⟩))
 ·exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only[hb],hL0 (by decide)⟩)))
 ·exact Or.inr (Or.inr (Or.inr (Or.inr (by nlinarith only[hH,hb,hb']))))
private theorem uBh8 (H G c:ℤ) (hh:16≤H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:G=H∨2*H≤G)
  (h2:2*H≤G → 2*G≤3*c) :
  G=H∨(G=2*H∧c=G)∨(3*H≤G∧2*G≤3*c):=by
 rcases hg with hh'|hh'
 ·left; exact hh'
 right
 obtain ⟨s,hs⟩:=hd
 have h2s:2 ≤ s:=by
  by_contra! hs'
  nlinarith only[hh,hs,hh',hs']
 rcases eq_or_lt_of_le h2s with h|h
 ·have hq:G/H=2:=by rw[hs,← h,Int.mul_ediv_cancel_left _ (by omega)]
  rw[hq] at hc
  norm_num at hc
  exact Or.inl ⟨by rw[hs,← h,mul_comm],hc⟩
 exact Or.inr ⟨by nlinarith only[hh,hs,h],h2 hh'⟩
theorem uCTk {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) :
  let H:ℤ:=((2 ^ j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G → H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H≤Λ → (b % 2=0 → 0≤Λ) →
  -2≤h → (G=0 → 4∣b → 0≤h) → (4∣b → -1≤h) →
  (G=H → 0<b → b % 4=1 → 0≤h) →
  (G=0 → b = -1 → -1≤h) →
  (0<G → 0<n.leading+2*G-w-r → 0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν → 3≤h)) →
  260*v-260*δ≤104*K+95*r-57*w-54*G-38*e+15*c+6*Λ+10*(H*h)+10*n.secondDenominator:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp hnear
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 obtain ⟨hc0,hGcase,hG2⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,_⟩:=uod pr
 have he:e=0∨e=1:=pr.second_source_simple
 have hi':0≤δ:=by omega
 have hz:0≤n.secondDenominator:=pr.second_denominator_nonneg
 have hX : -2*H≤H*h:=by nlinarith only[hH,hh]
 have hr0:0 ≤ r:=by
  by_cases h:n.secondNumerator=0
  ·exact (ul6 pr h).2.1
  have hgp:0<n.secondNumerator:=by have:=pr.second_numerator_nonneg; omega
  by_cases hd:n.secondNumerator≤n.crossPolynomial
  ·have:=(unb pr hgp hd).2.1
   omega
  exact (ukb pr hgp (by omega)).2.2.1
 have hv':v+δ≤1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1; omega
  omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h) :=
  ⟨hH,hc0,hL,hX,by omega,hi',by omega,hr0,pr.leading_nonneg,hK,hs,
   fun h => ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h => by
    rcases he with h'|h'
    ·omega
    rw[h']; exact he1 h h',
   by unfold r e; omega⟩
 rcases hGcase with h0|hg
 ·obtain ⟨_,_,_,hw,hn,hv3⟩:=ul6 pr h0
  rw[h0] at q ⊢
  have h:=q.zero n.secondDenominator hz hw hn hv3
   (cost_zero H b Λ h _ _ hH hz hzdiv (by linarith only[hb]) hL hL0 hh (hh0 h0) (hp h0))
  unfold ux4 at h
  linarith only[h]
 have gp:0<G:=by omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>omega
 have hgh:H≤G:=by omega
 have hm:=uBh8 H G c hH hGdiv hc hg (fun h => (hG2 h).1)
 have hcost:0 ≤ ux4 K r w e v δ G c Λ (H*h):=by
  by_cases hcG:n.secondNumerator≤n.crossPolynomial
  ·obtain ⟨_,h2g,hw⟩:=unb pr gp hcG
   exact q.far hgh hw (Or.inl h2g)
  obtain ⟨_,hθ,_,hLs,hv3⟩:=ukb pr gp (by omega)
  by_cases hLf:0<n.leading+2*G-w-r
  ·obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4⟩:=hnear gp hLf hLs
   have hkw:K=r-w:=by rw[hb0,zz] at hb; linarith only[hb]
   have h3w:3*w≤2*r+3*δ-4*v:=by
    rcases hv with h|h
    ·by_cases hgt:2*w>r+2*δ
     ·linarith only[hshift hgt,hθ,hkw,h]
     linarith only[hgt,hkw,hK,hi',h]
    have:=(hv1 h).2.2.1
    linarith only[this,h,hkw,hi']
   refine q.near (by omega) (hg.imp_right (fun h => ⟨h,(hG2 h).1⟩)) hkw h3w hv3
    (hL0 (by rw[hb0]; decide)) (by nlinarith only[hH,hh4 (by rw[hb0]; exact dvd_zero 4)]) ?_
   refine ⟨H*ν,?_,?_,?_,?_,?_⟩
   ·have:=pr.first_denominator_nonneg
    have:=pr.uiX
    rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
    ·rw[h.1] at hMin
     exact Or.inl hMin
    rw[h.1] at hMin
    right
    linarith only[pr.uiX,pr.first_denominator_nonneg,hr,hMin]
   ·have h:ν-1≤ν-ν%2:=by omega
    nlinarith only[h,hH,hΛ]
   ·nlinarith only[hx,hH]
   ·intro h
    have h3:3≤ν:=by nlinarith only[h,hH]
    have h2:2≤ν-ν%2:=by omega
    constructor
    ·nlinarith only[hH,hΛ,h2]
    ·nlinarith only[hH,h3,hx]
   ·intro h
    have h4:4≤ν:=by nlinarith only[h,hH]
    have h4':4≤ν-ν%2:=by omega
    constructor
    ·nlinarith only[hH,hΛ,h4']
    ·nlinarith only[hH,hx4 h4]
  by_cases hw:w ≤ r
  ·refine q.far hgh hw (Or.inr ⟨by omega,?_⟩)
   by_cases gt:2*w>r+2*δ
   ·exact Or.inl (by linarith only[hshift gt,hθ])
   exact Or.inr (by omega)
  obtain ⟨_,_,_,_,hcase⟩:=uwK pr (by omega) (by omega)
  rcases hcase with ⟨hwr,_,h2r,h2K,h5,hodd⟩|bad
  ·exact q.main hm (by omega) hwr h2r h2K h5 hodd (fun eq =>
    cost_main H b Λ h (K-r+w) hH (by linarith only[zz,hb]) hL0 hh4 (hh1 eq))
  have:=bad.2.2.2.2.2.1
  omega
 unfold ux4 at hcost
 linarith only[hcost,hz]
end
section
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
def uARY (degR zDen degK degU degY nLow nThree:ℚ):Prop :=
 4*(111*524288-57*degR+66*zDen-52*degK-95*degU-260*nLow+260*nThree)+127*degY≤0
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem uCat
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<522963)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:upA A B j e C₄=root ^ (2 ^ (j-4)))
  (hdr:rationalDerivative root≠0)
  (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0) :
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (udG p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  uARY degR zDen degK degU degY nLow nThree:=by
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
  rw[hz,← map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have hr1:root+1≠0:=fun hz => hdr (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,← map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain ⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,_⟩:=utr root rn
 obtain ⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let zV:=ext (planeMap B.den)
 let sites:Finset L :=
  terminalSupport zV ∪
  ((terminalSupport gV ∪ terminalSupport rV) ∪ (terminalSupport kV ∪ terminalSupport dV)) ∪
  ((terminalSupport yV ∪ terminalSupport log) ∪ ((terminalSupport Rexpr ∪ terminalSupport root) ∪ uil D))
 have hsub_z:terminalSupport zV ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have hsub_g:terminalSupport gV ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have hsub_r:terminalSupport rV ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have hsub_k:terminalSupport kV ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have hsub_d:terminalSupport dV ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have hsub_y:terminalSupport yV ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have hsub_log:terminalSupport log ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have hsub_R:terminalSupport Rexpr ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have hsub_root:terminalSupport root ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have hsub_th:uil D ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have hHpos:(0:ℤ)<H:=by dsimp only[H]; positivity
 have hpoint:∀ x∈sites,
   260*udQ D x-260*ucY D x ≤
    104*ord x kV+95*(2*ord x dV+ord x yV) -
    57*(ord x gV-ord x rV)-54*ord x gV-38*ord x yV +
    15*uf0 j J x+6*(H*ord x log) +
    10*(H*(ord x Rexpr - |ord x root|))+10*ord x zV:=by
  intro x _
  obtain ⟨kind,atSite⟩:=ujT D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain ⟨_,hδ_eq,hv_eq⟩:=atSite.site_values
  rw[hδ_eq,hv_eq]
  have hpowG:=uk9 j J Jn x
  have hpowE:=uk9 j e en x
  dsimp only at hpowG hpowE
  rw[← gPow] at hpowG
  rw[← dPow] at hpowE
  have hGdiv:H∣(data.pointNumbers x m).secondNumerator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
  have hzdiv:H∣(data.pointNumbers x m).secondDenominator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
  have hc_eq:uf0 j J x =
    (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change uf0 j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hGdiv':((2 ^ j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hpowG.2.2.1,mul_sub,Int.mul_ediv_cancel' hGdiv']
  have hb_eq:=u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have hlog_bounds:=uAUJ x hPn hQn hcopPQ hWn
  have hΛ_lo : -H≤H*ord x log:=by
   rw[hord_log x,hord_root x]
   have h1:=hlog_bounds.1; nlinarith only[h1,hHpos]
  have hΛ_ev:ord x root % 2=0 → 0≤H*ord x log:=by
   intro hev
   rw[hord_log x,hord_root x]
   have h2:=hlog_bounds.2 (by rwa [← hord_root x]); nlinarith only[h2,hHpos]
  have hh_lo : -2≤ord x Rexpr - |ord x root|:=by
   rw[hord_root x]; exact uAFp x hJnL hPn hQn hcopPQ hRn
  have hJmult:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),ucj]
  have hh_unit:(data.pointNumbers x m).secondNumerator=0 → 4∣ord x root →
    0≤ord x Rexpr - |ord x root|:=by
   intro hG0 h4b
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    omega
   rw[hord_root x] at h4b ⊢
   exact (u0Q x hJnL hPn hQn hcopPQ hRn h4b).2 hJ0
  have hh_pole:(data.pointNumbers x m).secondNumerator=0 → ord x root = -1 →
    -1≤ord x Rexpr - |ord x root|:=by
   intro hG0 hb
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    omega
   rw[hord_root x] at hb ⊢
   exact uAUI x hJnL hPn hQn hcopPQ hRn hJ0 hb
  have hh_4:4∣ord x root → -1≤ord x Rexpr - |ord x root|:=by
   intro h4b
   rw[hord_root x] at h4b ⊢
   exact (u0Q x hJnL hPn hQn hcopPQ hRn h4b).1
  have hh_mod1:(data.pointNumbers x m).secondNumerator=H → 0<ord x root →
    ord x root % 4=1 → 0≤ord x Rexpr - |ord x root|:=by
   intro hGH hbpos hbmod1
   have hJ1:JL.rootMultiplicity x=1:=by
    rw[hGH] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[hJmult,hHpos]
    omega
   rw[hord_root x] at hbpos hbmod1 ⊢
   exact uAFq x hJnL hPn hQn hcopPQ hRn hJ1 hbpos hbmod1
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
     (4≤ν → 3≤ord x Rexpr - |ord x root|):=by
   intro hGpos hLF hLS
   have hz0:(data.pointNumbers x m).secondDenominator=0:=by
    rcases pr.coprime_second with h' | h'<;>omega
   obtain ⟨hb0,hνpos,hHν⟩ :=
    uAX3 data j level e en dPow C₄ root cPow ratioPow rn hr1 x m hz0 hLF hLS
   have hνpos':0<(P+Q).rootMultiplicity x:=hνpos
   refine ⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast hνpos',hHν, ?_, ?_, ?_⟩
   ·rw[hord_log x,hb0,abs_zero,sub_zero]
    have hne:=uAUK x hWn
    nlinarith only[hne,hHpos]
   ·rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← hord_root x]; exact hb0
    exact (u2H x hJnL hPn hQn hcopPQ hRn hb0').1 (Nat.succ_le_of_lt hνpos')
   ·intro hν4
    rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← hord_root x]; exact hb0
    exact (u2H x hJnL hPn hQn hcopPQ hRn hb0').2 (by exact_mod_cast hν4)
  exact uCTk pr j level (ord x root) (H*ord x log)
   (ord x Rexpr - |ord x root|) (uf0 j J x)
   hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1 hh_pole hnear
 have hsum:=Finset.sum_le_sum hpoint
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
  ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
  ucW kV sites hsub_k,ucW dV sites hsub_d,
  ucW yV sites hsub_y,ucW log sites hsub_log] at hsum
 have hth_sum:=uo9 D cap sites hsub_th
 have hlow_sum:=umP D sites
 have hc_cap:=u09 A B j J e Jn en df gPow dPow sites
 have hR_cap:=uAGf A B j J e Jn gPow dPow root rn hRn sites hsub_R hsub_root
 have hlog_deg:spatialDegree log ≤ -1:=utG rn hdr
 have hlog_le0:H*spatialDegree log≤0:=by nlinarith only[hlog_deg,hHpos]
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have hsum_R_mul :
   4*(H*(∑ x∈sites,ord x Rexpr - ∑ x∈sites, |ord x root|)) ≤
    8*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[← Finset.sum_sub_distrib]
  simpa only [mul_assoc] using hR_cap
 have hdZ:spatialDegree zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[uec _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
 have hInt :
   444*524288-228*spatialDegree R+264*(B.den.natDegree:ℤ) ≤
    208*spatialDegree (udG p q r) +
    380*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) -
    127*((alphaY (C A.eta) B.num B.den).natDegree:ℤ) +
    1040*((D.n0+D.n1:ℕ):ℤ)-1040*(D.n3:ℤ):=by
  rw[hth_sum,hdG,hdY,hdR,hdZ] at hsum
  linarith only[hsum,hlow_sum,hc_cap,hsum_R_mul,hlog_le0,hdK,hdD]
 have hQ:=Int.cast_le (R:=ℚ).mpr hInt
 push_cast at hQ
 unfold uARY
 push_cast
 linarith only[hQ]
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.ube
end
end UnitGroupOfAlphaWallGlobal6435

section UnitWallLaw67
section EarlierProof
section
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower.ube
structure WallPoint6434 (K r w e v i a H G:ℤ):Prop where
 hH:16≤H
 ha:0≤a
 hi:0 ≤ i∧i≤1
 hv:0≤v∧v+i≤1
 he:0≤e∧e≤1
 hr:0 ≤ r
 hp:(r-e) % 2=0
 hK : -i≤K
 hshift:2*w-r-6*i≤4*K
 hv1:v=1 → w+4≤2*K∧a=1∧1 ≤ r
 hm:4∣K-r+w
 hG:0=G∨H≤G
end ProximityPrize.SubmissionBinaryLower.ube
end
end EarlierProof
end UnitWallLaw67
end
section
section UnitAlphaApply43
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace ubf
def ufo (t H:ℤ):Prop :=
 if t=0 then H=512∨1024≤ H else if t= -512 then H=512 else if t= -1 then 32≤ H else H=t
structure Valid43 (t:ℤ) (d:Spec) (P:Weight):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT →
  ufo t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤ z → (t= -512 → z=0) →
  H%16=0 → w≤ r+i → (e=1 → w< r) → (w<0 → -w≤ K) → (v=1 → e=0∧2≤ r∧w≤0∧(w<0 → 1-w≤ K)) →
  Zero d H (K-r+w) z L xT yT → 0≤ P.localPrice K r w 0 e c L xT yT z v i b 0
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  ufo t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z → 16∣H → H≤ G → w≤ r →
  (2*G-i≤ r∨2*G+a≤ w+r) →
  (4*(K-r+w)≤ H∨(4*(K-r+w)=2*H∧0≤ L)∨3*H≤4*(K-r+w)) →
  d.low*H+d.penalty*min 0 (4*(K-r+w))≤ yT →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  ufo t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c)) →
  K=r-w → 3*w≤2*r+3*i-4*v → (16∣H∧(v=1 → 2≤ r∧e=1)) → 0≤ L → -H≤ xT →
  Near d G H a r w i L xT yT → 0≤ P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  ufo t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c)) →
  r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
  (2*H≤ G → d.rest*H≤ yT) →
  (G=2*H → 4*(K-r+w)≤9*H∨(4*(K-r+w)=10*H∧0≤ L)∨11*H≤4*(K-r+w)) →
  (G=3*H → (4*(K-r+w)≤15*H∧(4*(K-r+w)≤14*H∨4*(K-r+w)=15*H))∨(4*(K-r+w)=16*H∧0≤ L ∧ -H≤ xT)∨17*H≤4*(K-r+w)) →
  (G=H → Main d H (K-r+w) L xT yT) →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
end ubf
end ProximityPrize.SubmissionBinaryLower.ube
end UnitAlphaApply43

section UnitGroupOfG45512Two
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
open FifthJet.Trial
def ubL:Spec:=⟨-12,0,0,-3,-4,-5,2,9,-12,-12,-9,-6,-3,0,-4,-12,-3,false,9,3⟩
variable {m b ν y z H G L h K r w a i:ℤ}
theorem u33 (tab:un2 m z b ν y) (lo:min 0 b≤ν) :
  un2 m z b (min 0 b) y:=by
 obtain ⟨a,b0,c,d⟩:=tab
 refine ⟨a,b0,fun h => ?_,fun h => by have:=d h; omega⟩
 obtain ⟨l,r,s,t,u,v,w,_⟩:=c h
 exact ⟨l,r,s,t,u,v,w,by omega⟩
theorem uys (hm:1≤ m) (hb:0≤ b) (hn:0≤ν)
  (p:un2 m z b ν y):Info ubL m b ν y z:=by
 obtain ⟨_,_,simple,multi⟩:=p
 have rest:2≤ m → -3+3*ν≤ y:=by intro h; have:=multi h; omega
 have floor : -12≤y:=by
  rcases eq_or_lt_of_le hm with h|h
  ·have:=(simple h.symm).1; omega
  ·have:=rest (by omega); omega
 constructor<;>(try simp only[ubL])<;>try omega
 all_goals try exact Or.inl trivial
 all_goals
  intro h
  obtain ⟨h0,h2,h3,h4,h5,h6,h7,hZ⟩:=simple h
  first | omega | (intro hh; exact ⟨h6 hh,trivial⟩)
def Zero45 (H t L xT yT:ℤ):Prop :=
 (t=0∧0≤ L∧0≤ xT∧0≤ yT)∨(4*t=H ∧ -4*H≤ yT) ∨
 (4*t=2*H ∧ -8*H≤ yT)∨(3*H≤4*t ∧ -12*H≤ yT) ∨
 (4*t≤ -H∧3*(4*t)≤ yT)
theorem zero45 (t:ℤ) (hH:16≤ H) (hz:0≤ z) (hd:H∣z) (hb:H*b=4*(z+t))
  (hL0:b%2=0 → 0≤L) (hh4:4∣b → 0≤ h)
  (p:un2 (0/H) (z/H) b (min 0 b) y):Zero45 H t L (H*h) (H*y):=by
 obtain ⟨s,rfl⟩:=hd
 have hn:0≤ s:=by by_contra! h; nlinarith
 rw[Int.zero_ediv,Int.mul_ediv_cancel_left s (by omega:H≠0)] at p
 let v:=b-4*s
 have hv:H*v=4*t:=by unfold v; linarith
 have big:(if v≤0 then 3*v else max (-4*v) (-12))≤y:=by
  by_cases h:s=0
  ·subst s; simpa [v] using (p.1 rfl rfl)
  have h1:=p.2.1 rfl (by omega)
  unfold v
  split<;>omega
 rcases (show v=0∨v=1∨v=2∨3≤ v∨v≤ -1 by omega) with x|x|x|x|x
 ·have hb4:4∣b:=⟨s,by unfold v at x; omega⟩
  have hl:=hL0 (by unfold v at x; omega)
  have hx:=hh4 hb4
  have hy:0≤ y:=by rw[x] at big; norm_num at big; omega
  rw[x,mul_zero] at hv
  exact .inl ⟨by omega,hl,mul_nonneg (by omega) hx,mul_nonneg (by omega) hy⟩
 ·have hy : -4≤ y:=by rw[x] at big; norm_num at big; omega
  exact .inr (.inl ⟨by rw[x,mul_one] at hv; omega,by nlinarith only[hH,hy]⟩)
 ·have hy : -8≤ y:=by rw[x] at big; norm_num at big; omega
  exact .inr (.inr (.inl ⟨by rw[x] at hv; omega,by nlinarith only[hH,hy]⟩))
 ·have hy : -12≤ y:=by split at big<;>omega
  exact .inr (.inr (.inr (.inl ⟨by nlinarith only[hH,hv,x],by nlinarith only[hH,hy]⟩)))
 have hy:3*v≤ y:=by split at big<;>omega
 exact .inr (.inr (.inr (.inr ⟨by nlinarith only[hH,hv,x],by nlinarith only[hH,hy,hv]⟩)))
def Far45 (H t yT:ℤ):Prop :=
 (4*t≤0 ∧ -12*H+3*(4*t)≤ yT)∨(4*t=H ∧ -12*H≤ yT) ∨
 (2*H≤4*t∧4*t≤4*H∧3*(4*t)-15*H≤ yT) ∨
 (5*H≤4*t∧4*t≤6*H ∧ -4*H≤ yT)∨(7*H≤4*t ∧ -12*H≤ yT)
theorem far45 {t:ℤ} (hH:16≤ H) (hb:H*b=4*t)
  (hm:1≤ m) (p:un2 m z b (min 0 b) y):Far45 H t (H*y):=by
 have h : -12+3*min 0 b≤ y∧(2≤ b → b≤4 → 3*b-15≤ y)∧(5≤ b → b≤6 → -4≤ y):=by
  rcases eq_or_lt_of_le hm with h|h
  ·obtain ⟨h0,h2,h3,h4,h5,h6,_,_⟩:=p.2.2.1 h.symm; omega
  have:=p.2.2.2 (by omega); omega
 rcases (show b≤0∨b=1∨(2≤ b∧b≤4)∨(5≤ b∧b≤6)∨7≤ b by omega) with x|x|x|x|x
 ·have hy : -12+3*b≤ y:=by omega
  exact .inl ⟨by nlinarith only[hb,hH,x],by nlinarith only[hH,hy,hb]⟩
 ·have hy : -12≤ y:=by omega
  exact .inr (.inl ⟨by rw[x,mul_one] at hb; omega,by nlinarith only[hH,hy]⟩)
 ·have hy:=h.2.1 x.1 x.2
  exact .inr (.inr (.inl ⟨by nlinarith only[hH,hb,x.1],by nlinarith only[hH,hb,x.2],
   by nlinarith only[hH,hy,hb]⟩))
 ·have hy:=h.2.2 x.1 x.2
  exact .inr (.inr (.inr (.inl ⟨by nlinarith only[hH,hb,x.1],by nlinarith only[hH,hb,x.2],
   by nlinarith only[hH,hy]⟩)))
 have hy : -12≤ y:=by omega
 exact .inr (.inr (.inr (.inr ⟨by nlinarith only[hH,hb,x],by nlinarith only[hH,hy]⟩)))
end ProximityPrize.SubmissionBinaryLower.ube.ubf
namespace ProximityPrize.SubmissionBinaryLower.ube
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem threeSource {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hx:kind.threeCredit=1) :
  n.finalSource=(if 0< n.secondNumerator then 1 else 0):=by
 apply pr.originY1
 cases kind<;>simp[TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hx ⊢
private theorem upl {H G c:ℤ} (hH:16≤H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:4*H≤G):4*H ≤ c:=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4 ≤ m:=by by_contra! h; nlinarith only[h,hg,hH]
 have mm:4 ≤ m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem upj {H b t:ℤ} (hH:16≤H) (ht:H*b=4*t)
  (le:4*t≤15*H):4*t≤14*H∨4*t=15*H:=by
 by_cases hb:b≤14
 ·left; nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
private theorem uzl {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hg:n.secondNumerator=0) (he:n.finalSource=1) :
  n.secondNumerator-n.firstDirection<2*n.terminalDenominator+n.finalSource:=by
 obtain ⟨wf,hr,src,hw,_,_⟩:=ul6 pr hg
 have ha:=pr.first_numerator_nonneg
 have hc:=pr.cross_polynomial_nonneg
 have hv:=pr.wronskian
 have hD:=pr.D_eq
 have hF:=pr.second_factor
 have hE:=pr.umD
 have hi:kind.lowAllowance=0:=by
  have hh:kind.lowAllowance=0∨kind.lowAllowance=1:=by cases kind<;>decide
  rcases hh with h|h
  ·exact h
  exact (by have:=src h; omega)
 have hc1:=pr.phi_eq
 have hl:=pr.loss
 have shift:=pr.shift_cap
 have hm:=pr.middle_plane
 have low:=pr.middle_lower
 have en:=pr.effective_pole_nonneg
 unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at hm
 omega
namespace ubf
structure Valid45 (t:ℤ) (d:Spec) (P:Weight):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT →
  ufo t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤ z → (t= -512 → z=0) →
  H%16=0 → w≤ r+i → (e=1 → w< r) → (w<0 → -w≤ K) → (v=1 → e=0∧2≤ r∧w≤0∧(w<0 → 1-w≤ K)) →
  Zero45 H (K-r+w) L xT yT → 0≤ P.localPrice K r w 0 e c L xT yT z v i b 0
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  ufo t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z → 16∣H → H≤ G → (G=H∨2*H≤ G) → w≤ r →
  (2*G-i≤ r∨2*G+a≤ w+r) →
  (4*(K-r+w)≤ H∨(4*(K-r+w)=2*H∧0≤ L)∨3*H≤4*(K-r+w)) →
  Far45 H (K-r+w) yT →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  ufo t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c)) →
  K=r-w → 3*w≤2*r+3*i-4*v → (16∣H∧(v=1 → 2≤ r∧e=1)) → 0≤ L → -H≤ xT →
  Near d G H a r w i L xT yT → 0≤ P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  ufo t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c)) →
  r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
  (2*H≤ G → d.rest*H≤ yT) →
  (G=2*H → 4*(K-r+w)≤9*H∨(4*(K-r+w)=10*H∧0≤ L)∨11*H≤4*(K-r+w)) →
  (G=3*H → (4*(K-r+w)≤15*H∧(4*(K-r+w)≤14*H∨4*(K-r+w)=15*H))∨(4*(K-r+w)=16*H∧0≤ L ∧ -H≤ xT)∨17*H≤4*(K-r+w)) →
  (G=H → Main d H (K-r+w) L xT yT) →
  (G=H → 7*H≤4*(K-r+w) → (4*(K-r+w)=7*H ∧ -8*H≤ yT)∨8*H≤4*(K-r+w)) →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
end ubf
theorem ubf.uD2U {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (pzero:P.V=0) (val:Valid45 t ubL P)
  (range:ufo t ((2^j:ℕ):ℤ)) (bc0:0≤bc) (bci:bc≤kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (hsp:t= -512 → n.secondDenominator=0) :
  let H:ℤ:=((2 ^ j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G → H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H≤Λ → (b % 2=0 → 0≤Λ) →
  -2≤h → (G=0 → 4∣b → 0≤h) → (4∣b → -1≤h) →
  (G=H → 0<b → b % 4=1 → 0≤h) →
  FifthJet.Trial.un2 (G/H) (n.secondDenominator/H) b (min 0 b) S →
  (0<G → 0<n.leading+2*G-w-r → 0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν → 3≤h) ∧
    FifthJet.Trial.un2 (G/H) (n.secondDenominator/H) b ν S) →
  0≤P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S):=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear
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
 have he:e=0∨e=1:=pr.second_source_simple
 have hi':0≤δ:=by clear * - hi; omega
 have hz:0≤n.secondDenominator:=pr.second_denominator_nonneg
 have hX : -2*H≤H*h:=by nlinarith only[hH,hh]
 have hr0:0 ≤ r:=by
  by_cases h:n.secondNumerator=0
  ·exact (ul6 pr h).2.1
  have hgp:0<n.secondNumerator:=by have:=pr.second_numerator_nonneg; clear * - this h; omega
  by_cases hd:n.secondNumerator≤n.crossPolynomial
  ·have:=(unb pr hgp hd).2.1
   clear * - this hgp hi; omega
  exact (ukb pr hgp (lt_of_not_ge hd)).2.2.1
 have hv':v+δ≤1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1; clear * - this h; omega
  clear * - h hv hi; omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h) :=
  ⟨hH,hc0,hL,hX,by clear * - he; omega,hi',by clear * - hv hv'; omega,hr0,pr.leading_nonneg,hK,hs,
   fun h => ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h => by
    rcases he with h'|h'
    ·rw[h']; exact hr0
    rw[h']; exact he1 h h',
   by unfold r e; clear * - hj; omega⟩
 have so':4*v-3*δ+bc≤2*K-w:=by
  unfold v δ K w
  linarith only[so,pr.S_eq,pr.det_eq]
 rcases hGcase with h0|hg
 ·obtain ⟨_,_,src0,hw,hn,hv3⟩:=ul6 pr h0
  rw[h0] at q fresh ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=zero45 (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) fresh
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  have src3:v=1 → e=0:=by
   intro hx
   have hY:=threeSource pr hx
   change n.secondNumerator=0 at h0
   rw[h0] at hY
   simpa [e] using hY
  exact val.zero q range bc0 bci so' src0 hz hsp mod16 hw (uzl pr h0) hn (fun h => ⟨src3 h,hv3 h⟩) zz
 have gp:0<G:=by clear * - hH hg; omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear * - h gp<;>omega
 have hgh:H≤G:=by clear * - hH hg; omega
 have mg:1≤ G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul]; exact hgh)
 have hm:=upk hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=src gp
 have ve44:v=1 → e=1:=by
  intro hx
  have hY:=threeSource pr hx
  change 0< n.secondNumerator at gp
  rw[ite_eq_left gp] at hY
  exact hY
 have far:w≤ r → (2*G-δ≤ r∨2*G+n.leading≤ w+r) →
   0≤P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh (by clear * - hH hm; omega) hw ca py
   (far45 hH (by linarith only[hb,zz]) mg fresh)
 by_cases hcG:n.secondNumerator≤n.crossPolynomial
 ·obtain ⟨_,h2g,hw⟩:=unb pr gp hcG
  exact far hw (Or.inl h2g)
 obtain ⟨_,hθ,_,hLs,hv3⟩:=ukb pr gp (lt_of_not_ge hcG)
 by_cases hLf:0<n.leading+2*G-w-r
 ·obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb; linarith only[hb]
  have h3w:3*w≤2*r+3*δ-4*v:=by
   rcases hv with h|h
   ·by_cases hgt:2*w>r+2*δ
    ·linarith only[hshift hgt,hθ,hkw,h]
    linarith only[hgt,hkw,hK,hi',h]
   have:=(hv1 h).2.2.1
   linarith only[this,h,hkw,hi']
  have hwit:4*(n.leading+2*G-w-r)≤H*ν∨4*G-2*(r+δ)≤H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=pr.uiX
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[pr.uiX,pr.first_denominator_nonneg,hr,hMin]
  have hhL:0≤Λ:=hL0 (by rw[hb0]; decide)
  have hhX : -H≤H*h:=by nlinarith only[hH,hh4 (by rw[hb0]; exact dvd_zero 4)]
  have haG:G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear * - hs' hH; omega,by clear * - hs' hH; omega⟩)
  have nw:=nearCost hH hGdiv hg (uys mg (by omega) hν.le two) hb0 hν hwit hΛ hx hx4
  have src3:v=1 → e=1:=by
   intro hx
   have hY:=threeSource pr hx
   change 0< n.secondNumerator at gp
   rw[ite_eq_left gp] at hY
   exact hY
  exact val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h => ⟨hv3 h,src3 h⟩⟩ hhL hhX nw
 by_cases hw:w ≤ r
 ·exact far hw (Or.inr (by clear * - hLf; omega))
 obtain ⟨_,_,_,_,hcase⟩:=uwK pr (by clear * - hH hgh; omega) (lt_of_not_ge hw)
 rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0≤K-r+w:=by clear * - hw' hK hi; omega
  have tm:=uve hH ht hL0 hh4
  have bt:0≤b:=by by_contra! h'; nlinarith only[ht,ht0,h',hH]
  have lp:=uys mg bt (by omega) fresh
  rw[min_eq_left bt] at lp
  have m2:2*H≤ G → spec.rest*H≤H*τ:=by
   intro mg
   have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH; omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H ≤ c:=by
   have m0:(G/H)%2≤1:=by clear * - hH; omega
   nlinarith only[hc,hH,m0]
  have hm':G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,upl hH hGdiv hc hs'.1,ch⟩))
  refine val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _ => tm.1)
   (fun _ => tm.2.imp (fun le => ⟨le,upj hH ht le⟩) id)
   (fun hq => mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ?_
  intro hq seven
  have bg:7≤ b:=by by_contra! h'; nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(fresh.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
   exact .inl ⟨by rw[←b7] at ht; omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8≤ b by omega])
 exact False.elim (hLf bad.2.2.2.2.2.1)
end
end ProximityPrize.SubmissionBinaryLower.ube
end
end UnitGroupOfG45512Two

section UnitPackOfFourthMoveCharge47
section
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
structure MoveRaw47 (d:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers):Prop where
 low:kind.lowAllowance=0
 three:kind.threeCredit=0
 middle:n.middle=n.leading+2*d
 det:n.determinant=2*n.leading+4*d
 wr:n.wronskianOrder=n.leading+d
 cross:2*n.crossOrder=n.leading+d
 noG:n.secondNumerator=0
theorem MoveRaw47.paid {d:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (raw:MoveRaw47 d kind n) (pr:TerminalPointRows kind n) :
  n.determinantRoot-2*d=n.leading ∧
  2*n.terminalDenominator+n.finalSource-d=n.leading ∧
  n.secondNumerator-n.firstDirection+d=0∧n.finalSource=0:=by
 obtain ⟨_,_,a,b,c,e,f⟩:=raw
 have a1:=pr.first_factor
 have a2:=pr.first_source_simple
 have a3:=pr.second_factor
 have a4:=pr.second_source_simple
 have a5:=pr.wronskian
 have a6:=pr.umD
 have a7:=pr.w_eq
 have a8:=pr.phi_eq
 have a9:=pr.det_eq
 have a10:=pr.polar_eq
 have a11:=pr.polar_triangle
 have a12:=pr.root_triangle
 have a13:=pr.shift_triangle
 have a14:=pr.D_eq
 omega
end
section
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem up1 {x:L} (site:TerminalSiteAt D x .zero):uem D x=0:=by
 cases site with
 | zero i hx hi =>
  rw[uem,ite_eq_right]
  intro h
  obtain ⟨j,hj,h⟩:=Finset.mem_map.mp h
  have e:j=i:=BinaryIRSProfile.domain.injective
   ((jK).injective (h.trans hx))
  subst j
  have hj:=(Finset.mem_filter.mp hj).2
  omega
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.ube
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
structure uuC (i a h u y g G e p m K w r:ℤ):Prop where
 low:i=0∨i=1
 lead:0≤ a
 mid : -i≤ h
 first : -i≤ u
 org:y=0∨y=1
 src:e=0∨e=1
 num:0≤ g
 poly:0≤ p
 nonneg:0≤ m
 factor:a+h=2*u+y
 pay:r=u+2*p
 parity:(r-e)%2=0
 wr:m≤2*(u+2*g)
 det:m≤2*K+2*i
 shift:2*w-r≤ max 0 (2*m-(u+2*g))+2*i
 midpay:g-i-G+w-(max 0 (u+2*g-(m+1)/2-h-i)+1)/2≤(u-e)/2+2*p
 origin:i=1 → y=(if 0< g then 1 else 0)
 zero:G=0 → i=1 → e=0
 pos:0< G → i=1 → e=1
 cross:0< G → (p< G → g=p)∧(G≤ p → G≤ g)
 triP:min K (u+g+p-w)≤ a+2*G-2*w
 triK:min (a+2*G-2*w) (u+g+p-w)≤ K
 triS:min K (a+2*G-2*w)≤ u+g+p-w
namespace uuC
variable {i a h u y g G e p m K w r:ℤ} (s:uuC i a h u y g G e p m K w r)
include s
theorem basic (gn:0≤ G):0≤ r ∧ -i≤ K∧2*w-r-6*i≤4*K:=by
 have i0:=s.low
 have m0:=s.nonneg
 have d:=s.det
 have b:=s.shift
 have v:=s.wr
 have ur:=s.pay
 have n:=s.num
 have first:=s.first
 have p0:=s.poly
 have e0:=s.src
 have par:=s.parity
 have ge:0≤ r:=by
  rcases eq_or_lt_of_le gn with z|l
  ·have h:=s.zero z.symm
   omega
  by_cases h:p< G
  ·have :=(s.cross l).1 h
   omega
  omega
 omega
theorem atZero (z:G=0) :
  w≤ r+i∧(e=1 → w< r)∧(w<0 → -w≤ K):=by
 subst z
 have a0:=s.lead
 have b0:=s.mid
 have u0:=s.first
 have p0:=s.poly
 have g0:=s.num
 have i0:=s.low
 have y0:=s.org
 have e0:=s.src
 have o:=s.origin
 have d:=s.zero rfl
 have m0:=s.nonneg
 have fa:=s.factor
 have ur:=s.pay
 have pe:=s.parity
 have mp:=s.midpay
 have k:=s.triK
 have sh:=s.shift
 have wr:=s.wr
 have nn:0≤ u:=by
  clear * - a0 b0 u0 i0 y0 e0 o d fa ur pe g0
  rcases i0 with rfl|rfl
  · omega
  · have := d rfl; have := o rfl; split_ifs at * <;> omega
 refine ⟨?_,?_,?_⟩
 ·clear * - a0 b0 u0 p0 g0 i0 y0 e0 o d m0 fa ur pe mp sh wr nn
  rcases i0 with rfl|rfl
  · rcases e0 with rfl|rfl <;> omega
  · have := d rfl; have := o rfl; split_ifs at * <;> omega
 ·intro he
  clear * - a0 b0 u0 p0 g0 i0 y0 d m0 fa ur pe mp sh wr nn he
  rcases i0 with rfl|rfl
  · subst he; omega
  · have := d rfl; omega
 ·clear * - a0 p0 g0 nn k
  omega
theorem atFar (pos:0< G) (pg:G≤ p):2*G-i≤ r∧w≤ r:=by
 have h0:=s.basic pos.le
 have gg:=(s.cross pos).2 pg
 have i0:=s.low
 have fa:=s.factor
 have mi:=s.mid
 have fs:=s.first
 have yo:=s.org
 have ur:=s.pay
 have t:=s.triP
 omega
theorem atNear (pos:0< G) (pg:p< G) (kw:K=r-w):3*w≤2*r+3*i:=by
 have gg:=(s.cross pos).1 pg
 have ur:=s.pay
 have sh:=s.shift
 have det:=s.det
 have nn:=s.nonneg
 have i0:=s.low
 omega
theorem atMain (pos:16≤ G) (pg:p< G) (lf:a+2*G-w-r≤0) (rw:r< w) :
  w=2*G+a-r∧w≤2*r+i∧5*w≤4*G+4*r-2*e+5*i+2:=by
 have gg:=(s.cross (by omega)).1 pg
 have ur:=s.pay
 have sh:=s.shift
 have wr:=s.wr
 have tp:=s.triP
 have ts:=s.triS
 have a0:=s.lead
 have i0:=s.low
 have br:=s.basic (by omega)
 have he:=s.mid
 have mp:=s.midpay
 have par:=s.parity
 have eq:w=2*G+a-r:=by omega
 have mw:w-i≤ m:=by omega
 refine ⟨eq,by omega,?_⟩
 have mp4:4*((max 0 (u+2*g-(m+1)/2-h-i)+1)/2)≤2*r-m+2:=by omega
 omega
end uuC
end
section
theorem t_s47 (d L i B a b u y wr m K w e:ℤ)
  (l0:0≤L) (l1:L≤1) (i0:0 ≤ i) (i1:i≤1) (bc:0≤B) (bi:B ≤ i)
  (al:4*d+L≤a) (bl:2*d+L≤b+i)
  (ff:a+b=2*u+y) (ya:y≤1) (wy:u≤wr) (wl:i=1 → y=1 → u+2≤wr)
  (pe:(u-3*d+L-e)%2=0) (e0:0≤e) (e1:e≤1)
  (k0:2*d+L≤K+i)
  (km:m+3*d+L+B≤2*K+2*i)
  (ka:min (a-1+max L B) (wr+(b+i+max L B)/2)≤2*K+2*i)
  (qw:4*w≤e+max (a+3*i-max L B) (max (4*m+3*i) (2*m+a+2*i-b))) :
  B-3*i≤2*(K-2*d)-(w-d+L):=by
 have wu:a+b+i≤2*wr+1:=by clear * - ff ya wy wl i0 i1; omega
 have ak:a-4*d+2*L≤4*(K-2*d)+4*i+1:=by
  clear * - al bl k0 ka wu l0 bc i1
  omega
 have ex:B=1 → K-2*d= -1 → a-4*d+e≤1:=by
  intro b1 k
  have hka:=min_le_iff.mp ka
  have wr0:3*d-1≤u:=by clear * - al bl ff ya l0 i0 i1; omega
  have wr1:a>4*d → wr≤3*d:=by clear * - hka al bl k0 b1 k l0 l1 i0 i1 bc bi; omega
  by_cases gt:a>4*d
  ·have uu:u=3*d:=by clear * - gt wr0 wr1 wy al bl ff ya wl b1 l0 l1 i0 i1; omega
   clear * - gt uu al bl ff ya wl wr1 wy pe b1 k l0 l1 i0 i1 e0 e1; omega
  clear * - gt e1; omega
 obtain h|h:=le_total (max (4*m+3*i) (2*m+a+2*i-b)) (a+3*i-max L B)
 ·rw[max_eq_left h] at qw
  clear * - qw ak k0 i1 i0 bc bi e1 l0 l1 ex
  omega
 rw[max_eq_right h] at qw
 clear * - qw ak k0 km bl i1 i0 bc bi e1 l0 l1
 omega
structure uuB (d:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers) (B m:ℤ):Prop where
 low:kind.isNode=kind.lowAllowance
 three:kind.threeCredit=0
 b0:0≤B
 bi:B≤kind.lowAllowance
 one:kind=.one → B=1
 pos:1≤d
 a:4*d+d%2≤n.leading
 b:2*d+d%2≤n.middle+kind.lowAllowance
 m0:0 ≤ m
 wr:3*d+d%2≤n.wronskianOrder
 wrm:m+5*d+2*(d%2)≤2*n.wronskianOrder
 det:2*d+d%2≤n.determinantRoot+kind.lowAllowance
 detm:m+3*d+d%2+B≤2*n.determinantRoot+2*kind.lowAllowance
 deta:min (n.leading-1+max (d%2) B) (n.wronskianOrder+(n.middle+kind.lowAllowance+max (d%2) B)/2) ≤
  2*n.determinantRoot+2*kind.lowAllowance
 slope:4*(n.secondNumerator-n.firstDirection)≤n.finalSource+
  max (n.leading+3*kind.lowAllowance-max (d%2) B)
   (max (4*m+3*kind.lowAllowance) (2*m+n.leading+2*kind.lowAllowance-n.middle))
 shift:n.shiftedLoss ≤ max (-d-d%2) (2*m-n.wronskianOrder)+2*kind.lowAllowance
 middle:n.firstNumerator-kind.lowAllowance-n.firstDirection+
  min ((d+1)/2) ((n.middle+kind.lowAllowance+max (2*d) ((m+3*d+2*(d%2)+1)/2)-n.wronskianOrder)/2)
    ≤ n.crossOrder
namespace uuB
variable {kind:TerminalSiteKind} {n:TerminalPointNumbers} {d B m:ℤ}
  (raw:uuB d kind n B m) (pr:TerminalPointRows kind n)
include raw pr
theorem so (bc:ℤ) (bci:bc≤kind.lowAllowance) (bcz:kind=.zero → bc=0) :
  4*kind.threeCredit-3*kind.lowAllowance+bc ≤
  2*(n.determinantRoot-2*d)-(n.secondNumerator-n.firstDirection-d+d%2):=by
 have bi:=raw.bi
 have b0:=raw.b0
 have bo:=raw.one
 have le:bc≤B:=by
  clear * - bi b0 bo bci bcz
  cases kind<;>simp[TerminalSiteKind.lowAllowance] at *<;>omega
 have i0:0≤kind.lowAllowance:=by cases kind<;>decide
 have i1:kind.lowAllowance≤1:=by cases kind<;>decide
 have org:=pr.originY
 have low:=raw.low
 have wf:=pr.wronskian
 have oo:=pr.first_numerator_nonneg
 have sf:=pr.second_factor
 have y:=pr.first_source_simple
 have e:=pr.second_source_simple
 have s:=t_s47 d (d%2) _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)
  i0 i1 b0 bi raw.a raw.b pr.first_factor (by omega) (by omega) (by
   intro one hy
   have z:=org (by omega)
   split_ifs at z<;>omega) (by omega) (by omega) (by omega) raw.det raw.detm raw.deta raw.slope
 rw[raw.three]
 omega
end uuB
end
namespace uuB
variable {kind:TerminalSiteKind} {n:TerminalPointNumbers} {d B m:ℤ}
  (raw:uuB d kind n B m) (pr:TerminalPointRows kind n)
include raw pr
theorem normalize :
  uuC kind.lowAllowance (n.leading-4*d+2*(d%2)) (n.middle-2*d)
   (n.firstCoefficient-3*d+d%2) n.initialSource n.firstNumerator n.secondNumerator n.finalSource
   n.crossPolynomial (max 0 (m-d+d%2)) (n.determinantRoot-2*d)
   (n.secondNumerator-n.firstDirection-d+d%2) (2*n.terminalDenominator+n.finalSource-3*d+d%2):=by
 obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=uod pr
 have pe:=pr.second_factor
 have org:=pr.first_source_simple
 have ff:=pr.first_factor
 have a:=raw.a
 have b:=raw.b
 have low:=raw.low
 have v:=raw.three
 have ow:=pr.wronskian
 refine ⟨hi,by omega,by omega,by omega,org,pr.second_source_simple,pr.first_numerator_nonneg,
  pr.cross_polynomial_nonneg,le_max_left _ _,by omega,by omega,by omega,?_,?_,?_,?_,
  fun i=>pr.originY (low.trans i),?_,src,?_,?_,?_,?_⟩
 ·have x:=raw.wr
  have y:=raw.wrm
  omega
 ·have x:=raw.det
  have y:=raw.detm
  have z:=raw.b0
  omega
 ·have x:=raw.shift
  have y:=pr.loss
  have z:=pr.phi_eq
  omega
 ·have x:=raw.middle
  have y:=pr.umD
  clear * - x y ow pe
  omega
 ·intro z i
  have o:=pr.originY1 (low.trans i)
  simp[z] at o
  exact o
 ·intro pos
  exact ⟨fun h=>(ukb pr pos h).1,fun h=>(unb pr pos h).1⟩
 all_goals
  have x:=pr.w_eq
  have y:=pr.phi_eq
  have z:=pr.polar_eq
  first
  | have t:=pr.polar_triangle; clear * - x y z t; omega
  | have t:=pr.root_triangle; clear * - x y z t; omega
  | have t:=pr.shift_triangle; clear * - x y z t; omega
end uuB
end ProximityPrize.SubmissionBinaryLower.ube
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
def uwW (db dt:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers):Prop:=
 (db=0∧dt=0)∨(dt=n.leading∧MoveRaw47 db kind n) ∨
  (db=0∧∃d B m:ℤ,dt=2*d∧uuB d kind n B m)
def uBQ9 (data:A.TerminalData B r) (cut pole:K[X]):Prop:=
 ∀ (x:L) (m:ℤ) (kind:TerminalSiteKind),TerminalSiteAt D x kind →
  TerminalPointRows kind (data.pointNumbers x m) →
  uwW (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) kind (data.pointNumbers x m)
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.ube
end
end UnitPackOfFourthMoveCharge47
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAQX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem charge_gap (wf:ℕ) (k:I→ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,ucU.charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2∧exceptional f i
private theorem ue9 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=(uc1.exceptions f).card:=rfl
private theorem ud4 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
private theorem ufr:(∑ i∈Finset.range 1,((2664:ℤ)+3*i+1))=2665:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 1,((2664:ℤ)+3*i+1)*(2*(i:ℤ)+12761+5*i+1))=34010730:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows (Fin n) 2664 12761 T H (fun _=> 1)):ℤ) -
   Fintype.card (ExceptionalColumns (Fin n) 2664 12761 T H (fun _=> 1) (fun _=> 2)) ≤
   n*(5330*((T:ℤ)+1)+34010730*H):=by
 have single:
   (∑ i:Fin 1,(((testBox 2664 12761 T H i.val).card:ℤ)-(auxBox 2664 12761 T H 2 i.val).card)) ≤
    5330*((T:ℤ)+1)+34010730*H:=by
  have hsum:(∑ i∈Finset.range 1,((2664:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(12761+5*(i:ℤ)+1)*H)) =
    5330*((T:ℤ)+1)+34010730*H:=by
   have hsplit:(∑ i∈Finset.range 1,((2664:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(12761+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((2664:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 1,((2664:ℤ)+3*i+1)*(2*(i:ℤ)+12761+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤12761+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2664:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 2664 12761 T H (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((testBox 2664 12761 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 2664 12761 T H (fun _=> 1) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((auxBox 2664 12761 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(3397*A+1144*(regular f).card+459*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 3397+(if i∈regular f then 1144 else 0)+(if i∈three f then 459 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1144 else 0)+(if i∈excTwo f then 1 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (14832885895:ℤ)-2288*(n₀+n₁)-1370*n₃-2286*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2664:ℤ)*(T+1)-q*(localMoment m 2664) -
  ((rankKerD (m-k) 2663:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2663))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=702996082*q
 (W+1)*((T+1)*26906121-q*171667777248-h*3152795604) -
  (T+1)*180006503695593696+q*1404917936955789150708+h*37784438273476453314 -
  tau*((T+1)*3152795604-q*36034088713128-h*4200311499540)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=702996082*q
 (W-WF+2)*((T-H+1)*26885369-q*171468160878-h*3149247156) -
  (T-H+1)*179797191001500107+q*1402732934324204575638+h*37727052173533691562 -
  tau*((T-H+1)*3149247156-q*35979361002288-h*4194009456780)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=702996082*q
 n₀*localCost q T H 3397 0 +
 n₁*localCost q T H 3397 1 +
 nₑ*localCost q T H 3398 2 +
 nᵣ*localCost q T H 4541 2 +
 n₃*localCost q T H 3856 3 +
 nᵣ*(feeRows 4541 2664 1144 10097)*((T:ℤ)+2664*H+1) +
 nₑ*(5330*((T:ℤ)+1)+34010730*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(10097+2664)+2664*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(10097+2664-5)+2663*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤522962) (ec:E+3*n₃≤275570)
  (tight42:1000*t+1317*(n₀+n₁)≤319855000+1145*n₃) (upper:t≤421126) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<293474*1000000)
  (row:278465*1000000≤1000000*t+2157363*n₀+1078506*n₁-1072975*n₃-131578*tau+63*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 ·unfold affineWeight
  linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.regularCost,
    uA4H.1,uA4H.2,
    uA4G.1,uA4G.2,
    uA4I.1,uA4I.2,
    uA4F.1,uA4F.2,
    uA4v.1,uA4v.2,
    uA4u.1,uA4u.2,
    uA4V.1,uA4V.2,
    uA4U.1,uA4U.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugr (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau:ℤ) (pass:udx q t n₀ n₁ n₃ E tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1 (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(3397*1476980+1144*nr+459*n₃+1*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(3397*1476980+1144*nr+459*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*3397 else 0) +
    (if i∈regular f then 2*1144 else 0) +
    (if i∈three f then 2*459 else 0) +
    (if i∈excTwo f then 2*1 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476980:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476980≤a)=>
  (by omega:2*(3397*1476980+1144*r+459*t+1*e)-1 <
   a*(2*3397)+r*(2*1144)+t*(2*459)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (3397+r+t+e) k 2664≤l+2*r):
  (2*3397:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2664*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf≤5664000) (h2:ne+3*nt≤275570)
  (h3:w+2*1144*nr≤2*(3397*1476980+1144*nr+459*nt+1*ne)-1+2664*(wf-1048574)):
  w≤22414420795:=by
 omega
private theorem ufw {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5664000) (charge:(excTwo f).card+3*(three f).card≤275570)
  (wt:ubm Q wY+2*1144*(regular f).card≤weight f+2664*(f.WF-(wY-1))):
  ubm Q wY≤22414420795:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476980:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤275570)
  (wt:ubm Q wY+2*1144*(regular f).card≤weight f+2664*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2664≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2288 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3397:ℤ)*((Az.card:ℤ)-(A:ℤ))≤215003140:=by
 classical
 have site (i:I):
   (6794:ℤ)+(if i∈three f then (918:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+2664*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1144 else 0) (if i∈three f then 459 else 0)
   (if i∈excTwo f then 1 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(ubm Q wY:ℤ)+2288*((regular f).card:ℤ) ≤
   2*(3397*1476980+1144*((regular f).card:ℤ)+459*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+2664*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(3397*1476980+1144*(regular f).card+459*(three f).card+1*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(3397*1476980+1144*r+459*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(3397*1476980+1144*((regular f).card:ℤ)+459*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476980:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤80500:=by omega
 have hEC:((excTwo f).card:ℤ)≤275570:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(3397:ℤ)*((Az.card:ℤ)-(1476980:ℕ))≤(215003140:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 3397 0 +
   (count f.k 1:ℤ)*localCost q T H 3397 1 +
   (exceptionalCount f:ℤ)*localCost q T H 3398 2 +
   ((regular f).card:ℤ)*localCost q T H 4541 2 +
   (count f.k 3:ℤ)*localCost q T H 3856 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 3397 0 else 0) +
   (if i∈s1 then localCost q T H 3397 1 else 0) +
   (if i∈s2e then localCost q T H 3398 2 else 0) +
   (if i∈s2r then localCost q T H 4541 2 else 0) +
   (if i∈s3 then localCost q T H 3856 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];rfl
private theorem ugg {α:Type*} (s:Finset α) (f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I):
  ∃ r:Fin S.card→I,(∀ j,r j∈S)∧(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 ∧
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=4541∧missDepth f i=1144:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2∧exceptional f i∧missDepth f i=1:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤H) (i:I) (hi:i∈excTwo f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 2 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i≤5001:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 ∧
  (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card≤count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r≤c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤702996082*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf≤5664000):
  wf≤2*(3397*1476980+1144*r+459*t+1*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(10097+2664)+h*2664≤702996082*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(10097+2664-5)+h*2663≤702996082*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤5001):
  q*(2664+2*pd)≤702996082*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤5001):
  q*(2663+2*(pd-k))≤702996082*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤702996082*q+2664*H):d≤703107970*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n→ℕ) (s v J T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.Tests (a j) s v J T)) =
  n*Fintype.card (ubo.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5664000) (n3:(three f).card≤91857)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=702996082*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card≤275570:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476980:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(10097+2664)+2664*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1476980:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(10097+2664-5)+2663*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(10097+2664)+h*2664≤T+1:=ugw hq height hseed
 have cr:q*(10097+2664-5)+h*2663≤T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2664 q T 10097 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 2664 q T 10097 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 2664 q T 10097 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2663 q (T-H) 10093 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 2663 q (T-H) 10093 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 2663 q (T-H) 10093 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2664 q T 10097 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2663 q (T-H) 10093 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 2664 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2663 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2664+2*primaryDepth f i)≤T+1:=ugp hq hd
  have r2:q*(2663+2*(primaryDepth f i-f.k i))≤T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 2664 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2663 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2663 q (T-H) 10093 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 4541 2664 1144 10097)*((T:ℤ)+2664*H+1) +
    (exceptionalCount f:ℤ)*(5330*((T:ℤ)+1)+34010730*H)) <
   rectangleDimension 1048575 (weight f) 2664 q T 10097 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 4541 2664 1144 10097 (T+2664*H)):ℤ) =
   (feeRows 4541 2664 1144 10097:ℤ)*((T:ℤ)+2664*H+1):=by
  rw[ubo.card_tests 4541 2664 1144 10097 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2664 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 4541 2664 1144 10097 (T+2664*H)) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2664 12761 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 2663 q (T-H) 10093 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2664 q T 10097 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2663 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2664 12761 T H (fun _=> 1) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2664 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2664 1144 10097 (T+2664*H))) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2664 12761 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2663 q (T-mixed q f.F) 10093 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2664 q T 10097 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2663 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2664 12761 T H (fun _=> 1) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2664 1144 10097 (T+2664*H))) =
    (regular f).card*Fintype.card (ubo.Tests 4541 2664 1144 10097 (T+2664*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2663 q (T-mixed q f.F) 10093 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 2663 q (T-H) 10093 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1144:ℕ)=1144:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1144=missDepth f i)∨(∃ j,e j=i∧1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=upP
  (J:=10097) (JB:=12761) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1144 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1144) (fun _=> 1) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤703107970*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤275570:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY≤22414420795:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree≤wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A≤(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(3397:ℤ)*((Az z).card-(A:ℤ))≤215003140:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 3397 20753 (703107970*q) 22414420795 215003140
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.uAQX
end
