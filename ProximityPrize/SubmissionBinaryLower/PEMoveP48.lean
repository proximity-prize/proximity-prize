import ProximityPrize.SubmissionBinaryLower.PayD53
import ProximityPrize.SubmissionBinaryLower.GroupOfP45256Two
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ube
section
open ubQ
theorem Jrj (K r w i d Q B C ρ:ℤ)
  (dn:0<=d-d%2) (yL:C+4*Q<=B) (qn:0<=ρ)
  (qh:8*K-4*w-34-31*i<=ρ)
  (bo:5*(8*K-4*w-34-31*i)-40*(r-2*d)+urP (8*K-4*w-34-31*i) (2*d)<=3*ρ):
  ∃ σ:ℤ,0<=σ/\
   (8*K-4*(w-d+d%2)-34-31*i<=σ/\
    (C+20*Q<=B ->0<8*K-4*(w-d+d%2)-34-31*i ->
     5*(8*K-4*(w-d+d%2)-34-31*i)-40*(r-3*d+d%2)+66<=3*σ))/\
   Q*σ+C*(d-d%2)<=Q*ρ+B*(d-d%2):=by
 by_cases AA0:C+20*Q<=B
 .refine ⟨ρ+20*(d-d%2),by omega,⟨by omega,?_⟩,?_⟩
  .intro _ BqO
   unfold urP at bo
   rw[if_pos (by omega)] at bo
   omega
  .linarith only[mul_le_mul_of_nonneg_right AA0 dn]
 .refine ⟨ρ+4*(d-d%2),by omega,⟨by omega,fun h=>(AA0 h).elim⟩,?_⟩
  linarith only[mul_le_mul_of_nonneg_right yL dn]
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open MY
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
 .left;nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
theorem uwW.uBTw {db dt:ℤ} {kind:ZR} {n:lI}
  (vQ:uwW db dt kind n) (pr:AIk kind n)
  (j:ℕ) (hj:4<=j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (BLD:P.V=0) (Q:ℤ) (qp:0<=Q) (val:GT6 t ubM P Q)
  (plus:0<=P.A/\0<=P.B/\P.C+4*Q<=P.B) (bcz:kind=.zero->bc=0)
  (range:ufo t ((2^j:ℕ):ℤ)) (bc0:0<=bc) (bci:bc<=kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.Akp)
  (hsp:t= -512→n.kU=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.Xq+n.RE
  let w:=n.Np-n.W4
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.Np
  let K:=n.tE
  let e:=n.RE
  (0<G->K-r+w<0→n.leading+2*G<=K+2*w\/G+n.AOs-n.ABa<=K-r+w) ->
  H∣G->H∣n.kU ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.kU+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b→b % 4=1->0<=h) ->
  FifthJet.ABt.utW (G/H) (n.kU/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.AOs-n.ABa ->
   b=0/\∃ ν:ℤ,0<ν/\
    4*min (n.leading+2*G-w-r) (G+n.AOs-n.ABa)<=H*ν/\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h)/\
    FifthJet.ABt.utW (G/H) (n.kU/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-dt)-4*(w+db)-34-31*δ<=ρ ->
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+
  urP (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt<=3*ρ ->
  0<=P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.kU v δ bc (if 0<G then e else 0) (H*S)+Q*ρ:=by
 intro H AE9 AQi δ v G AS7 e hfar AQT Ab2 hc hb hL hL0 hh Tj SX mZ AP9 A8T ρ qn qh bo
 rcases vQ with ⟨rfl,rfl⟩|⟨rfl,raw⟩|⟨rfl,d,B,m,htd,raw⟩
 .simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
  have neg:0<G->AS7-AE9+AQi<0→n.leading+2*G<=AS7+2*AQi\/2*G+AE9-δ<=2*AS7+2*AQi:=by
   intro gp neg
   rcases hfar gp neg with h|h
   .exact Or.inl h
   right
   have low:2*n.ABa<=AE9+δ:=by
    unfold AE9 δ
    linarith only[pr.AmH,pr.uiX,pr.Zd]
   linarith only[low,h,pr.AmB]
  exact MY.uBTv pr j hj b Λ h c t bc V S P BLD Q qp val range bc0 bci so hsp neg AQT Ab2 hc hb hL hL0 hh Tj SX mZ AP9 A8T ρ qn ⟨qh,fun _ BqO=>by
   unfold urP at bo
   rw[if_pos (by omega)] at bo
   exact bo⟩
 .obtain ⟨dK,dr,dw,de⟩:=raw.RA pr
  change AS7-2*db=_ at dK
  change AE9-db=_ at dr
  change AQi+db=_ at dw
  change e=0 at de
  have d0:δ=0:=raw.low
  have v0:v=0:=raw.three
  have g0:G=0:=raw.noG
  have i0:bc=0:=by change bc<=δ at bci;omega
  have h0:=Tj g0
  rw[g0] at AP9 hc
  rw[dK,dr,dw,g0,de,d0,v0,i0]
  have hzd:=pr.BFv
  obtain ⟨hH,YF,_,_⟩:=BhO j hj
  change 16<=H at hH
  change 16∣H at YF
  have c0:c=0:=by simpa using hc
  have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
  have q:AtH 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
   ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide⟩
  have zz:=IEL (0-0+0) hH hzd Ab2
   (by linarith only[hb,dK,dr,dw]) hL0 h0 AP9
  have v:=val.zero (b:=0) q range (by decide) (by decide) (by decide)
   (by decide) hzd hsp (Int.emod_eq_zero_of_dvd YF) (by decide) (by decide)
   (by decide) (by decide) zz 0 (by decide) (by norm_num)
  simp only[Weight.score,Weight.localPrice,BLD,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
  linarith only[v,mul_nonneg qp qn]
 subst dt
 simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
 let r:=AE9-3*d+d%2
 let w:=AQi-d+d%2
 let K:=AS7-2*d
 let a:=n.leading-4*d+2*(d%2)
 have sh:=raw.normalize pr
 have v0:v=0:=raw.three
 have hb:H*b=4*(n.kU+K-r+w):=by
  unfold K r w
  linarith only[hb]
 obtain ⟨τρ,qn',qh',le⟩:=Jrj K AE9 AQi δ d Q P.B P.C ρ
  (by have:=raw.pos;omega) plus.2.2 qn qh bo
 suffices hh:0<=P.score K r w G e c Λ (H*h) (H*V) n.kU v δ bc
   (if 0<G then e else 0) (H*S)+Q*τρ by
  unfold Weight.score K r w at hh
  unfold Weight.score
  linarith only[le,hh]
 let spec:=ubM
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.kU v δ bc
   (if 0<G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.kU v δ bc (if 0<G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[BLD]
  ring
 rw[eq]
 obtain ⟨hH,YF,_,_⟩:=BhO j hj
 obtain ⟨hc0,hGcase,hG2⟩:=unj H G c hH pr.Awx AQT hc
 have ⟨hr0,hK,hs⟩:=sh.basic pr.Awx
 have he:e=0\/e=1:=pr.A7M
 have hi:δ=0\/δ=1:=sh.low
 have hi':0<=δ:=by omega
 have hz:0<=n.kU:=pr.BFv
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have v1:v=1->False:=by omega
 have q:AtH K r w e v δ a H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear * - he;omega,hi',OC v0 hi,hr0,sh.ADK,hK,hs,
   fun h=> (v1 h).elim,fun _=> by have par:=sh.AE6;clear * - par he hr0;omega,sh.AE6⟩
 have so':4*v-3*δ+bc<=2*K-w:=raw.so pr bc bci bcz
 rcases hGcase with h0|hg
 .obtain ⟨hw,O1,hn⟩:=sh.CWt h0
  rw[h0] at q AP9 ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=IEL (K-r+w) hH hz Ab2
   (by linarith only[hb]) hL0 (Tj h0) AP9
  have BbF:H%16=0:=Int.emod_eq_zero_of_dvd YF
  exact val.zero q range bc0 bci so' (sh.zero h0) hz hsp BbF hw O1 hn (fun h=>(v1 h).elim) zz τρ qn' qh'
 have gp:0<G:=OC hH hg
 have zz:n.kU=0:=by rcases pr.A3N with h|h<;>clear * - h gp<;>omega
 have hgh:H<=G:=OC hH hg
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hgh)
 have hm:=upk hH AQT hc hgh
 rw[ite_eq_left gp]
 have he':=sh.pos gp
 have Bzx:v=1→e=1:=fun h=>(v1 h).elim
 have X4:w<=r->(2*G-δ<=r\/2*G+a<=w+r) ->
   0<=P.localPrice K r w G e c Λ (H*h) (H*τ) n.kU v δ bc e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  have neg:K-r+w<0→a+2*G<=K+2*w\/2*G+r-δ<=2*K+2*w:=by
   intro neg
   have eq:K-r+w=AS7-AE9+AQi:=by unfold K r w;ring
   rcases hfar gp (eq ▸ neg) with h|h
   .left;unfold a K w;linarith only[h]
   right
   linarith only[h,eq,sh.KX,sh.first,pr.AmB]
  exact val.X4 q range bc0 bci so' he' Bzx hz YF hgh hw ca py neg
   (Ik8 hH (by linarith only[hb,zz]) mg AP9)
 by_cases hcG:n.Np<=n.ABa
 .obtain ⟨h2g,hw⟩:=sh.DFc gp hcG
  exact add_nonneg (X4 hw (Or.inl h2g)) (mul_nonneg qp qn')
 have hLs:=(ukb pr gp (lt_of_not_ge hcG)).2.2.2.1
 by_cases hLf:0<a+2*G-w-r
 .have eq:n.leading+2*G-AQi-AE9=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at A8T
  obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=A8T gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have h3w:3*w<=2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero]
   exact sh.D1q gp (lt_of_not_ge hcG) hkw
  have CZP:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=pr.AmB
   have:=sh.first
   rcases min_cases (a+2*G-w-r) (G+n.AOs-n.ABa) with h|h
   .rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[sh.first,pr.AmB,sh.KX,hMin]
  have hhL:0<=Λ:=hL0 (by rw[hb0];decide)
  have hhX: -H<=H*h:=by nlinarith only[hH,SX (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   .exact .inl hs'
   .exact .inr (.inl hs')
   .exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   .exact .inr (.inr ⟨OC hs' hH,OC hs' hH⟩)
  have nw:=CG4 hH AQT hg (G2t mg (by omega) hν.le two) hb0 hν CZP hΛ hx hx4
  exact add_nonneg (val.Wu q range bc0 bci so' he' hz haG hkw h3w ⟨YF,fun h=>(v1 h).elim⟩ hhL hhX nw) (mul_nonneg qp qn')
 by_cases hw:w<=r
 .exact add_nonneg (X4 hw (Or.inr (by clear * - hLf;omega))) (mul_nonneg qp qn')
 obtain ⟨hwr,h2r₀,h5⟩:=sh.EYD (hH.trans hgh) (lt_of_not_ge hcG) (le_of_not_gt hLf) (lt_of_not_ge hw)
 have h2r:w<=2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 .have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0<=K-r+w:=by clear * - hw' hK hi;omega
  have tm:=uve hH ht hL0 SX
  have bt:0<=b:=by by_contra! h';nlinarith only[ht,ht0,h',hH]
  have lp:=G2t mg bt (by omega) AP9
  rw[min_eq_left bt] at lp
  have m2:2*H<=G->spec.ADd*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear * - hH;omega
   nlinarith only[hc,hH,m0]
  have hm':G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c):=by
   rcases hm with hs'|hs'|hs'|hs'
   .exact .inl hs'
   .exact .inr (.inl hs')
   .exact .inr (.inr (.inl hs'))
   .exact .inr (.inr (.inr ⟨hs'.1,upl hH AQT hc hs'.1,ch⟩))
  refine val.main q range bc0 bci so' he' Bzx hz hm' hw' hwr h2r h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,upj hH ht le⟩) id)
   (fun hq=>Cp0 hH ht ht0 hL0 SX (mZ hq) lp hq) ?_ τρ qn' qh'.1
  intro hq Bhp
  have bg:7<=b:=by by_contra! h';nlinarith only[ht,h',hH,Bhp]
  rcases eq_or_lt_of_le bg with b7|b8
  .have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(AP9.2.2.1 hp).2.2.2.2.2.2.2.2.1 b7.symm
   exact .inl ⟨by rw[<-b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8<=b by omega])
