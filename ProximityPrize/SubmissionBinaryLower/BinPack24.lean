import ProximityPrize.SubmissionBinaryLower.BinPack22
import ProximityPrize.SubmissionBinaryLower.PayD53
import ProximityPrize.SubmissionBinaryLower.BinPack21
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
structure EdgeRate70 where
 k:ℤ
 r:ℤ
 e:ℤ
 g:ℤ
 i:ℤ
 v:ℤ
 d:ℤ
 m:ℤ
 c:ℤ
 x:ℤ

def EdgeRate70.value (q:EdgeRate70) (i v k r e g c x D:ℤ):ℤ:=
 q.k*k+q.r*r+q.e*e+q.g*g+q.i*i+q.v*v+q.d*D+q.m*(if 0<g then e else 0)+q.c*c+q.x*x
def EdgeRate70.due (q:EdgeRate70) (db dp:ℤ):ℤ:=(2*q.k+q.r)*db+(q.k+q.r)*dp

structure EdgeCore70 (i v k r e w g a c x D h:ℤ) : Prop where
 t0 : 0≤ i
 t1 : 0≤v
 t2 : 0≤1-i-v
 t3 : 0≤e
 t4 : 0≤1-e
 t5 : 0≤r
 t6 : 0≤k+i
 t7 : 0≤2*k-w-4*v+3*i
 t8 : 0≤a
 t9 : 0≤c
 t10 : 0≤x
 t11 : 0≤D+h
 t12 : 0≤r-e-2*((r-e)/2) ∧ 0≤2*((r-e)/2)+e-r

structure EdgeCase070 (i v k r e w g a c x D h:ℤ) : Prop where
 t13 : 0≤g ∧ 0≤-g
 t14 : 0≤r+i-w
 t15 : 0≤w ∨ 0≤k+w
 t16 : 0≤-v ∨ 0≤r-2 ∧ 0≤-w
 t17 : 0≤-v ∨ 0≤w ∨ 0≤k+w-1
 t18 : 0≤1-i-v ∨ 0≤-e
 t19 : 0≤r-2 ∨ 0≤-r ∨ 0≤w-2 ∨ 0≤-w
 t20 : 0≤D ∨ 0≤r-w-k-h ∨ 0≤k-r+w-3*h ∨ 0≤x-4*h
 t21 : 0≤r-w-k-h ∨ 0≤k-r+w-h ∨ 0≤k-r+w ∧ 0≤r-w-k
 t22 : 0≤D ∨ 0≤r-w-k-h ∨ 0≤k-r+w-h

structure EdgeCase170 (i v k r e w g a c x D h:ℤ) : Prop where
 t13 : 0≤g-4*h
 t14 : 0≤e-v
 t15 : 0≤g-8*h ∨ 0≤4*h-g
 t16 : 0≤c-g+4*h
 t17 : 0≤g-12*h ∨ 0≤4*h-g ∨ 0≤c-g
 t18 : 0≤g-8*h ∨ 0≤D ∨ 0≤5*h-k+r-w ∨ 0≤k-r+w-9*h
 t19 : 0≤k-r+w-h ∨ 0≤r-w-k-h ∨ 0≤k-r+w ∧ 0≤r-w-k
 t20 : 0≤D ∨ 0≤k-r+w-h ∨ 0≤r-w-k-h
 t21 : 0≤D ∨ 0≤k-r+w-3*h ∨ 0≤r-w-k-3*h ∨ 0≤k-r+w-h ∧ 0≤h-k+r-w ∨ 0≤r-w-k-h ∧ 0≤h-r+w+k
 t22 : 0≤g-8*h ∨ 0≤r-w-k ∨ 0≤h-k+r-w ∨ 0≤k-r+w-4*h
 t23 : 0≤g-8*h ∨ 0≤D ∨ 0≤h-k+r-w ∨ 0≤k-r+w-5*h
 t24 : 0≤r-g
 t25 : 0≤w+r-2*g ∨ 0≤r+i-2*g
 t26 : 0≤4*r-5*g ∨ 0≤w+r-2*g
 t27 : 0≤r+i-w ∨ 0≤w+r-2*g-a ∧ 0≤2*g+a-w-r
 t28 : 0≤2*r+i-w

structure EdgeCase270 (i v k r e w g a c x D h:ℤ) : Prop where
 t13 : 0≤g-4*h
 t14 : 0≤e-v
 t15 : 0≤g-8*h ∨ 0≤4*h-g
 t16 : 0≤c-g+4*h
 t17 : 0≤g-12*h ∨ 0≤4*h-g ∨ 0≤c-g
 t18 : 0≤g-8*h ∨ 0≤D ∨ 0≤5*h-k+r-w ∨ 0≤k-r+w-9*h
 t19 : 0≤k-r+w-h ∨ 0≤r-w-k-h ∨ 0≤k-r+w ∧ 0≤r-w-k
 t20 : 0≤D ∨ 0≤k-r+w-h ∨ 0≤r-w-k-h
 t21 : 0≤D ∨ 0≤k-r+w-3*h ∨ 0≤r-w-k-3*h ∨ 0≤k-r+w-h ∧ 0≤h-k+r-w ∨ 0≤r-w-k-h ∧ 0≤h-r+w+k
 t22 : 0≤g-8*h ∨ 0≤r-w-k ∨ 0≤h-k+r-w ∨ 0≤k-r+w-4*h
 t23 : 0≤g-8*h ∨ 0≤D ∨ 0≤h-k+r-w ∨ 0≤k-r+w-5*h
 t24 : 0≤k-r+w ∧ 0≤r-w-k
 t25 : 0≤D-g+r+i
 t26 : 0≤D-g ∨ 0≤r+i-h
 t27 : 0≤-v ∨ 0≤r-2
 t28 : 0≤D
 t29 : 0≤g-8*h ∨ 0≤D-2*h
 t30 : 0≤g-8*h ∨ 0≤D-6*h ∨ 0≤3*h-a-2*g+w+r ∨ 0≤6*h-2*g+r+i

structure EdgeCase370 (i v k r e w g a c x D h:ℤ) : Prop where
 t13 : 0≤g-4*h
 t14 : 0≤e-v
 t15 : 0≤g-8*h ∨ 0≤4*h-g
 t16 : 0≤c-g+4*h
 t17 : 0≤g-12*h ∨ 0≤4*h-g ∨ 0≤c-g
 t18 : 0≤g-8*h ∨ 0≤D ∨ 0≤5*h-k+r-w ∨ 0≤k-r+w-9*h
 t19 : 0≤k-r+w-h ∨ 0≤r-w-k-h ∨ 0≤k-r+w ∧ 0≤r-w-k
 t20 : 0≤D ∨ 0≤k-r+w-h ∨ 0≤r-w-k-h
 t21 : 0≤D ∨ 0≤k-r+w-3*h ∨ 0≤r-w-k-3*h ∨ 0≤k-r+w-h ∧ 0≤h-k+r-w ∨ 0≤r-w-k-h ∧ 0≤h-r+w+k
 t22 : 0≤g-8*h ∨ 0≤r-w-k ∨ 0≤h-k+r-w ∨ 0≤k-r+w-4*h
 t23 : 0≤g-8*h ∨ 0≤D ∨ 0≤h-k+r-w ∨ 0≤k-r+w-5*h
 t24 : 0≤w-2*g-a+r ∧ 0≤2*g+a-r-w
 t25 : 0≤2*r+i-4*v-w
 t26 : 0≤4*g+4*r-2*e+5*i+2-5*w
 t27 : 0≤-v ∨ 0≤a-1 ∧ 0≤1-a

def uAQo (i v k r e w g a c x D h:ℤ) : Prop :=
 EdgeCore70 i v k r e w g a c x D h ∧
 (EdgeCase070 i v k r e w g a c x D h ∨
  EdgeCase170 i v k r e w g a c x D h ∨
  EdgeCase270 i v k r e w g a c x D h ∨
  EdgeCase370 i v k r e w g a c x D h)

def EdgeRate70.Good (q:EdgeRate70) (h:ℤ) : Prop :=
 0≤q.r ∧ 0≤q.d ∧ 0≤q.x ∧ 0≤q.c ∧
 ∀ {i v k r e w g a c x D:ℤ},
   uAQo i v k r e w g a c x D h → 0≤q.value i v k r e g c x D

def EdgeRate70.Good72 (q:EdgeRate70) (p:ℤ) (h:ℤ) : Prop :=
 4*p≤q.r ∧ 0≤p ∧ 0≤q.d ∧ 0≤q.x ∧ 0≤q.c ∧
 ∀ {i v k r e w g a c x D:ℤ},
   uAQo i v k r e w g a c x D h → ∀ fund:ℤ, 0≤fund → 8*k-4*w-34-31*i≤fund → 0≤q.value i v k r e g c x D+p*fund

def uyC : EdgeRate70 :=⟨1,4,-3,-3,6,-6,2,0,2,1⟩
def uyD : EdgeRate70 :=⟨2,13,-9,-9,18,-20,6,4,5,1⟩
def uyK : EdgeRate70 :=⟨4,27,-31,-18,37,-41,12,0,9,4⟩
def uyL : EdgeRate70 :=⟨2,13,3,-9,18,-19,6,0,5,1⟩
def uyM : EdgeRate70 :=⟨2,13,-15,-9,18,-19,6,18,5,2⟩
def uyN : EdgeRate70 :=⟨2,13,-15,-9,17,-19,6,18,5,1⟩
def uyO : EdgeRate70 :=⟨2,13,-15,-9,18,-19,6,18,5,1⟩
def ur7 : EdgeRate70 :=⟨5,31,-36,-21,19,-50,14,1,11,3⟩
def uyP : EdgeRate70 :=⟨20,126,-137,-87,175,-184,58,147,44,24⟩
def uyQ : EdgeRate70 :=⟨7,44,-51,-30,58,-64,20,0,15,4⟩
def uyE : EdgeRate70 :=⟨18,118,-136,-81,155,-175,54,133,68,9⟩
def uyF : EdgeRate70 :=⟨10,66,-76,-45,79,-104,30,0,23,5⟩
def uyG : EdgeRate70 :=⟨16,105,-121,-72,147,-165,48,172,36,8⟩
def uyH : EdgeRate70 :=⟨10,66,-76,-45,91,-100,30,0,31,5⟩
def uyI : EdgeRate70 :=⟨13,83,-96,-57,13,-132,38,23,34,7⟩
def uyJ : EdgeRate70 :=⟨10,66,-76,-45,93,-100,30,0,28,5⟩
end ProximityPrize.SubmissionBinaryLower.T60
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube
section
open ubQ
theorem uAlp (K r w i d Q B C ρ:ℤ)
  (dn:0≤d-d%2) (old:C+4*Q≤B) (qn:0≤ρ)
  (qh:8*K-4*w-34-31*i≤ρ)
  (bo:5*(8*K-4*w-34-31*i)-40*(r-2*d)+urP (8*K-4*w-34-31*i) (2*d)≤3*ρ) :
  ∃ σ:ℤ,0≤σ ∧
   (8*K-4*(w-d+d%2)-34-31*i≤σ ∧
    (C+20*Q≤B → 0<8*K-4*(w-d+d%2)-34-31*i →
     5*(8*K-4*(w-d+d%2)-34-31*i)-40*(r-3*d+d%2)+66≤3*σ)) ∧
   Q*σ+C*(d-d%2)≤Q*ρ+B*(d-d%2):=by
 by_cases strong:C+20*Q≤B
 ·refine ⟨ρ+20*(d-d%2),by omega,⟨by omega,?_⟩,?_⟩
  ·intro _ rise
   unfold urP at bo
   rw[if_pos (by omega)] at bo
   omega
  ·linarith only[mul_le_mul_of_nonneg_right strong dn]
 ·refine ⟨ρ+4*(d-d%2),by omega,⟨by omega,fun h => (strong h).elim⟩,?_⟩
  linarith only[mul_le_mul_of_nonneg_right old dn]
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem upl {H G c:ℤ} (hH:16≤H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:4*H≤G):4*H≤c:=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4≤m:=by by_contra! h;nlinarith only[h,hg,hH]
 have mm:4≤m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem upj {H b t:ℤ} (hH:16≤H) (ht:H*b=4*t)
  (le:4*t≤15*H):4*t≤14*H∨4*t=15*H:=by
 by_cases hb:b≤14
 ·left;nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
theorem uwW.uBTw {db dt:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (a48:uwW db dt kind n) (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0≤ Q) (val:ValidP50 t ubM P Q)
  (plus:0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B) (bcz:kind=.zero→bc=0)
  (range:ufo t ((2^j:ℕ):ℤ)) (bc0:0≤bc) (bci:bc≤kind.lowAllowance)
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
  (0< G→K-r+w<0→n.leading+2*G≤ K+2*w∨G+n.firstDenominator-n.crossPolynomial≤ K-r+w) →
  H∣G→H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H≤Λ→(b % 2=0→0≤Λ) →
  -2≤h→(G=0→4∣b→0≤h)→(4∣b → -1≤h) →
  (G=H→0<b→b % 4=1→0≤h) →
  FifthJet.Trial.utW (G/H) (n.secondDenominator/H) b (min 0 b) S →
  (0<G→0<n.leading+2*G-w-r→0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν→3≤h) ∧
    FifthJet.Trial.utW (G/H) (n.secondDenominator/H) b ν S) →
  ∀ρ:ℤ,0≤ρ→8*(K-2*db-dt)-4*(w+db)-34-31*δ≤ρ →
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+
  urP (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt≤3*ρ →
  0≤P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r₀ w₀ δ v G K₀ e hfar hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear ρ qn qh bo
 rcases a48 with ⟨rfl,rfl⟩|⟨rfl,raw⟩|⟨rfl,d,B,m,htd,raw⟩
 ·simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
  have neg:0< G→K₀-r₀+w₀<0→n.leading+2*G≤ K₀+2*w₀∨2*G+r₀-δ≤2*K₀+2*w₀:=by
   intro gp neg
   rcases hfar gp neg with h|h
   ·exact Or.inl h
   right
   have low:2*n.crossPolynomial≤r₀+δ:=by
    unfold r₀ δ
    linarith only[pr.D_eq,pr.uiX,pr.second_factor]
   linarith only[low,h,pr.first_denominator_nonneg]
  exact ubf.uBTv pr j hj b Λ h c t bc V S P pzero Q qp val range bc0 bci so hsp neg hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear ρ qn ⟨qh,fun _ rise => by
   unfold urP at bo
   rw[if_pos (by omega)] at bo
   exact bo⟩
 ·obtain ⟨dK,dr,dw,de⟩:=raw.paid pr
  change K₀-2*db=_ at dK
  change r₀-db=_ at dr
  change w₀+db=_ at dw
  change e=0 at de
  have d0:δ=0:=raw.low
  have v0:v=0:=raw.three
  have g0:G=0:=raw.noG
  have i0:bc=0:=by change bc≤δ at bci;omega
  have h0:=hh0 g0
  rw[g0] at fresh hc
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
  have zz:=uAYA (0-0+0) hH hzd hzdiv
   (by linarith only[hb,dK,dr,dw]) hL0 h0 fresh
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
  linarith only[hb]
 obtain ⟨τρ,qn',qh',le⟩:=uAlp K r₀ w₀ δ d Q P.B P.C ρ
  (by have:=raw.pos;omega) plus.2.2 qn qh bo
 suffices hh:0≤P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)+Q*τρ by
  unfold Weight.score K r w at hh
  unfold Weight.score
  linarith only[le,hh]
 let spec:=ubM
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
  have zz:=uAYA (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) fresh
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  exact val.zero q range bc0 bci so' (sh.zero h0) hz hsp mod16 hw gap hn (fun h=> (v1 h).elim) zz τρ qn' qh'
 have gp:0<G:=by clear * - hH hg;omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear * - h gp<;>omega
 have hgh:H≤G:=by clear * - hH hg;omega
 have mg:1≤ G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact hgh)
 have hm:=upk hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=sh.pos gp
 have ve44:v=1→e=1:=fun h=> (v1 h).elim
 have far:w≤ r→(2*G-δ≤ r∨2*G+a≤ w+r) →
   0≤P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  have neg:K-r+w<0→a+2*G≤ K+2*w∨2*G+r-δ≤2*K+2*w:=by
   intro neg
   have eq:K-r+w=K₀-r₀+w₀:=by unfold K r w;ring
   rcases hfar gp (eq ▸ neg) with h|h
   ·left;unfold a K w;linarith only[h]
   right
   linarith only[h,eq,sh.pay,sh.first,pr.first_denominator_nonneg]
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh hw ca py neg
   (farP45 hH (by linarith only[hb,zz]) mg fresh)
 by_cases hcG:n.secondNumerator≤n.crossPolynomial
 ·obtain ⟨h2g,hw⟩:=sh.atFar gp hcG
  exact add_nonneg (far hw (Or.inl h2g)) (mul_nonneg qp qn')
 have hLs:=(ukb pr gp (lt_of_not_ge hcG)).2.2.2.1
 by_cases hLf:0<a+2*G-w-r
 ·have eq:n.leading+2*G-w₀-r₀=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at hnear
  obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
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
  have nw:=nearCost hH hGdiv hg (uAG0 mg (by omega) hν.le two) hb0 hν hwit hΛ hx hx4
  exact add_nonneg (val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h=> (v1 h).elim⟩ hhL hhX nw) (mul_nonneg qp qn')
 by_cases hw:w≤r
 ·exact add_nonneg (far hw (Or.inr (by clear * - hLf;omega))) (mul_nonneg qp qn')
 obtain ⟨hwr,h2r₀,h5⟩:=sh.atMain (hH.trans hgh) (lt_of_not_ge hcG) (le_of_not_gt hLf) (lt_of_not_ge hw)
 have h2r:w≤2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0≤K-r+w:=by clear * - hw' hK hi;omega
  have tm:=uve hH ht hL0 hh4
  have bt:0≤b:=by by_contra! h';nlinarith only[ht,ht0,h',hH]
  have lp:=uAG0 mg bt (by omega) fresh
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
   ·exact .inr (.inr (.inr ⟨hs'.1,upl hH hGdiv hc hs'.1,ch⟩))
  refine val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _=> tm.1)
   (fun _=> tm.2.imp (fun le=> ⟨le,upj hH ht le⟩) id)
   (fun hq=> mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ?_ τρ qn' qh'.1
  intro hq seven
  have bg:7≤ b:=by by_contra! h';nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(fresh.2.2.1 hp).2.2.2.2.2.2.2.2.1 b7.symm
   exact .inl ⟨by rw[←b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8≤ b by omega])
end
end ProximityPrize.SubmissionBinaryLower.ube
end
