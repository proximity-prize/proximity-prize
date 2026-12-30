import ProximityPrize.SubmissionBinaryLower.PayD53
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
open MY
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace MY
section
structure Fm4 (t:ℤ) (d:Spec) (P:Weight) (Q:ℤ):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},AtH K r w e v i a H 0 c L xT ->
  ufo t H ->0<=b ->b<=i ->4*v-3*i+b<=2*K-w ->(i=1 ->e=0) ->0<=z ->(t= -512 ->z=0) ->
  H%16=0 ->w<=r+i ->(e=1 ->w<r) ->(w<0 -> -w<=K) ->(v=1 ->e=0/\2<=r/\w<=0/\(w<0 ->1-w<=K)) ->
  CRY H (K-r+w) L xT yT ->∀ρ:ℤ,0<=ρ ->8*K-4*w-34-31*i<=ρ ->0<=P.localPrice K r w 0 e c L xT yT z v i b 0+Q*ρ
 X4:∀ {K r w G e v i a H c L xT yT b z:ℤ},AtH K r w e v i a H G c L xT ->
  ufo t H ->0<=b ->b<=i ->4*v-3*i+b<=2*K-w ->(i=1 ->e=1) ->(v=1 ->e=1) ->0<=z ->16∣H ->H<=G ->(G=H\/2*H<=G) ->w<=r ->
  (2*G-i<=r\/2*G+a<=w+r) ->
  (4*(K-r+w)<=H\/(4*(K-r+w)=2*H/\0<=L)\/3*H<=4*(K-r+w)) ->
  DoO H (K-r+w) yT ->
  0<=P.localPrice K r w G e c L xT yT z v i b e
 Wu:∀ {K r w G e v i a H c L xT yT b z:ℤ},AtH K r w e v i a H G c L xT ->
  ufo t H ->0<=b ->b<=i ->4*v-3*i+b<=2*K-w ->(i=1 ->e=1) ->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c)) ->
  K=r-w ->3*w<=2*r+3*i-4*v ->(16∣H/\(v=1 ->2<=r/\e=1)) ->0<=L -> -H<=xT ->
  BHH d G H a r w i L xT yT ->0<=P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},AtH K r w e v i a H G c L xT ->
  ufo t H ->0<=b ->b<=i ->4*v-3*i+b<=2*K-w ->(i=1 ->e=1) ->(v=1 ->e=1) ->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c)) ->
  r<w ->w=2*G+a-r ->w<=2*r+i-4*v ->5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<=G ->d.ADd*H<=yT) ->
  (G=2*H ->4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<=L)\/11*H<=4*(K-r+w)) ->
  (G=3*H ->(4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<=L/\ -H<=xT)\/17*H<=4*(K-r+w)) ->
  (G=H ->Main d H (K-r+w) L xT yT) ->
  (G=H ->7*H<=4*(K-r+w) ->(4*(K-r+w)=7*H/\ -8*H<=yT)\/8*H<=4*(K-r+w)) ->
  ∀ρ:ℤ,0<=ρ ->8*K-4*w-34-31*i<=ρ ->0<=P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
theorem Iht.fee49 {t:ℤ} {d:Spec} {P:Weight} (v:Iht t d P):Fm4 t d P 0:=by
 refine ⟨?_,v.X4,v.Wu,?_⟩
 .intro K r w e v0 i a H c L xT yT b z q rg b0 bi so src hz hsp mo hw O1 hn h3 cost ρ _ _
  simpa using v.zero q rg b0 bi so src hz hsp mo hw O1 hn h3 cost
 .intro K r w G e v0 i a H c L xT yT b z q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5 y6 ρ _ _
  simpa using v.main q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5 y6
end
section
structure Dmf (K r w a v i u ρ:ℤ):Prop where
 pos:0<=ρ
 floor:8*K-4*w-34-31*i<=ρ
 AAO:5*(8*K-4*w-34-31*i)-40*r<=3*ρ
 ZU:0<8*K-4*w-34-31*i ->5*(8*K-4*w-34-31*i)-40*r+66<=3*ρ
 Qw:u=0\/(u=1/\v=0/\3<=a/\1<=K+i/\2<=r+i)
structure Eqr (t:ℤ) (d:Spec) (P:Weight) (Q:ℤ):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},AtH K r w e v i a H 0 c L xT ->
  ufo t H ->0<=b ->b<=i ->4*v-3*i+b<=2*K-w ->(i=1 ->e=0) ->0<=z ->(t= -512 ->z=0) ->
  H%16=0 ->w<=r+i ->(e=1 ->w<r) ->(w<0 -> -w<=K) ->(v=1 ->e=0/\2<=r/\w<=0/\(w<0 ->1-w<=K)) ->
  CRY H (K-r+w) L xT yT ->
  ∀u ρ:ℤ,Dmf K r w a v i u ρ ->(P.B-P.C-4*Q)*u<=P.localPrice K r w 0 e c L xT yT z v i b 0+Q*ρ
 X4:∀ {K r w G e v i a H c L xT yT b z:ℤ},AtH K r w e v i a H G c L xT ->
  ufo t H ->0<=b ->b<=i ->4*v-3*i+b<=2*K-w ->(i=1 ->e=1) ->(v=1 ->e=1) ->0<=z ->16∣H ->H<=G ->(G=H\/2*H<=G) ->w<=r ->
  (2*G-i<=r\/2*G+a<=w+r) ->
  (4*(K-r+w)<=H\/(4*(K-r+w)=2*H/\0<=L)\/3*H<=4*(K-r+w)) ->
  DoO H (K-r+w) yT ->
  ∀u ρ:ℤ,Dmf K r w a v i u ρ ->(P.B-P.C-4*Q)*u<=P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
 Wu:∀ {K r w G e v i a H c L xT yT b z:ℤ},AtH K r w e v i a H G c L xT ->
  ufo t H ->0<=b ->b<=i ->4*v-3*i+b<=2*K-w ->(i=1 ->e=1) ->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c)) ->
  K=r-w ->3*w<=2*r+3*i-4*v ->(16∣H/\(v=1 ->2<=r/\e=1)) ->0<=L -> -H<=xT ->
  BHH d G H a r w i L xT yT ->∀u ρ:ℤ,Dmf K r w a v i u ρ ->(P.B-P.C-4*Q)*u<=P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},AtH K r w e v i a H G c L xT ->
  ufo t H ->0<=b ->b<=i ->4*v-3*i+b<=2*K-w ->(i=1 ->e=1) ->(v=1 ->e=1) ->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c)) ->
  r<w ->w=2*G+a-r ->w<=2*r+i-4*v ->5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<=G ->d.ADd*H<=yT) ->
  (G=2*H ->4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<=L)\/11*H<=4*(K-r+w)) ->
  (G=3*H ->(4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<=L/\ -H<=xT)\/17*H<=4*(K-r+w)) ->
  (G=H ->Main d H (K-r+w) L xT yT) ->
  (G=H ->7*H<=4*(K-r+w) ->(4*(K-r+w)=7*H/\ -8*H<=yT)\/8*H<=4*(K-r+w)) ->
  ∀u ρ:ℤ,Dmf K r w a v i u ρ ->(P.B-P.C-4*Q)*u<=P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
end
end MY
end ProximityPrize.SubmissionBinaryLower.ube
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
open MY
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
private theorem Cce {kind:ZR} {n:lI}
  (pr:AIk kind n) (hx:kind.threeCredit=1):
  n.RE=(if 0<n.Np then 1 else 0):=by
 apply pr.BO2
 cases kind<;>simp[ZR.threeCredit,ZR.isNode] at hx ⊢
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
private theorem uzl {kind:ZR} {n:lI}
  (pr:AIk kind n) (hg:n.Np=0) (he:n.RE=1):
  n.Np-n.W4<2*n.Xq+n.RE:=by
 obtain ⟨wf,hr,src,hw,_,_⟩:=ul6 pr hg
 have ha:=pr.BmB
 have hc:=pr.A1b
 have hv:=pr.tX
 have hD:=pr.AmH
 have hF:=pr.Zd
 have hE:=pr.umD
 have hi:kind.lowAllowance=0:=by
  have hh:kind.lowAllowance=0\/kind.lowAllowance=1:=by cases kind<;>decide
  rcases hh with h|h
  .exact h
  exact (by have:=src h;omega)
 have hc1:=pr.BJv
 have hl:=pr.XC
 have shift:=pr.CLx
 have hm:=pr.B84
 have low:=pr.Avg
 have en:=pr.Bxn
 unfold lI.AXk lI.ATJ at hm
 omega
theorem MY.uBTq {kind:ZR} {n:lI}
  (pr:AIk kind n)
  (j:ℕ) (hj:4<=j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (BLD:P.V=0) (Q:ℤ) (qp:0<=Q) (val:Eqr t ubL P Q)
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
  H∣G->H∣n.kU ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.kU+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b→b % 4=1->0<=h) ->
  FifthJet.ABt.un2 (G/H) (n.kU/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.AOs-n.ABa ->
   b=0/\∃ ν:ℤ,0<ν/\
    4*min (n.leading+2*G-w-r) (G+n.AOs-n.ABa)<=H*ν/\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h)/\
    FifthJet.ABt.un2 (G/H) (n.kU/H) b ν S) ->
  ∀ρ:ℤ,Dmf K r w n.leading v δ 0 ρ ->
  (P.B-P.C-4*Q)*0<=P.score K r w G e c Λ (H*h) (H*V) n.kU v δ bc (if 0<G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e AQT Ab2 hc hb hL hL0 hh Tj SX mZ AP9 A8T ρ RA
 let spec:=ubL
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
 obtain ⟨hr,_,hK,hs,BQq,he1,hi,hv,hv1,src⟩:=uod pr
 have he:e=0\/e=1:=pr.A7M
 have hi':0<=δ:=OB hi
 have hz:0<=n.kU:=pr.BFv
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have hr0:0<=r:=by
  by_cases h:n.Np=0
  .exact (ul6 pr h).2.1
  have hgp:0<n.Np:=by have:=pr.Awx;clear * - this h;omega
  by_cases hd:n.Np<=n.ABa
  .have:=(unb pr hgp hd).2.1
   clear * - this hgp hi;omega
  exact (ukb pr hgp (lt_of_not_ge hd)).2.2.1
 have hv':v+δ<=1:=by
  by_cases h:v=1
  .have:=(hv1 h).1;clear * - this h;omega
  clear * - h hv hi;omega
 have q:AtH K r w e v δ n.leading H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,OB he,hi',OC hv hv',hr0,pr.BL8,hK,hs,
   fun h=>⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h=>by
    rcases he with h'|h'
    .rw[h'];exact hr0
    rw[h'];exact he1 h h',
   by unfold r e;clear * - hj;omega⟩
 have so':4*v-3*δ+bc<=2*K-w:=by
  unfold v δ K w
  linarith only[so,pr.BTx,pr.det_eq]
 rcases hGcase with h0|hg
 .obtain ⟨_,_,src0,hw,hn,hv3⟩:=ul6 pr h0
  rw[h0] at q AP9 ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=FIk (K-r+w) hH hz Ab2
   (by linarith only[hb]) hL0 (Tj h0) AP9
  have BbF:H%16=0:=Int.emod_eq_zero_of_dvd YF
  have Cmm:v=1→e=0:=by
   intro hx
   have hY:=Cce pr hx
   change n.Np=0 at h0
   rw[h0] at hY
   simpa [e] using hY
  exact val.zero q range bc0 bci so' src0 hz hsp BbF hw (uzl pr h0) hn (fun h=>⟨Cmm h,hv3 h⟩) zz 0 ρ RA
 have gp:0<G:=OC hH hg
 have zz:n.kU=0:=by rcases pr.A3N with h|h<;>clear * - h gp<;>omega
 have hgh:H<=G:=OC hH hg
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hgh)
 have hm:=upk hH AQT hc hgh
 rw[ite_eq_left gp]
 have he':=src gp
 have Bzx:v=1→e=1:=by
  intro hx
  have hY:=Cce pr hx
  change 0<n.Np at gp
  rw[ite_eq_left gp] at hY
  exact hY
 have X4:w<=r->(2*G-δ<=r\/2*G+n.leading<=w+r) ->
   (P.B-P.C-4*Q)*0<=P.localPrice K r w G e c Λ (H*h) (H*τ) n.kU v δ bc e+Q*ρ:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.X4 q range bc0 bci so' he' Bzx hz YF hgh (OC hH hm) hw ca py
   (Gbt hH (by linarith only[hb,zz]) mg AP9) 0 ρ RA
 by_cases hcG:n.Np<=n.ABa
 .obtain ⟨_,h2g,hw⟩:=unb pr gp hcG
  exact X4 hw (Or.inl h2g)
 obtain ⟨_,hθ,_,hLs,hv3⟩:=ukb pr gp (lt_of_not_ge hcG)
 by_cases hLf:0<n.leading+2*G-w-r
 .obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=A8T gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have h3w:3*w<=2*r+3*δ-4*v:=by
   rcases hv with h|h
   .by_cases hgt:2*w>r+2*δ
    .linarith only[BQq hgt,hθ,hkw,h]
    linarith only[hgt,hkw,hK,hi',h]
   have:=(hv1 h).2.2.1
   linarith only[this,h,hkw,hi']
  have CZP:4*(n.leading+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=pr.AmB
   have:=pr.uiX
   rcases min_cases (n.leading+2*G-w-r) (G+n.AOs-n.ABa) with h|h
   .rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[pr.uiX,pr.AmB,hr,hMin]
  have hhL:0<=Λ:=hL0 (by rw[hb0];decide)
  have hhX: -H<=H*h:=by nlinarith only[hH,SX (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   .exact .inl hs'
   .exact .inr (.inl hs')
   .exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   .exact .inr (.inr ⟨OC hs' hH,OC hs' hH⟩)
  have nw:=CG4 hH AQT hg (uys mg (by omega) hν.le two) hb0 hν CZP hΛ hx hx4
  have Cmm:v=1→e=1:=by
   intro hx
   have hY:=Cce pr hx
   change 0<n.Np at gp
   rw[ite_eq_left gp] at hY
   exact hY
  exact val.Wu q range bc0 bci so' he' hz haG hkw h3w ⟨YF,fun h=>⟨hv3 h,Cmm h⟩⟩ hhL hhX nw 0 ρ RA
 by_cases hw:w<=r
 .exact X4 hw (Or.inr (OB hLf))
 obtain ⟨_,_,_,_,ATR⟩:=uwK pr (OC hH hgh) (lt_of_not_ge hw)
 rcases ATR with ⟨hwr,_,h2r,_,h5,_⟩|KG
 .have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0<=K-r+w:=by clear * - hw' hK hi;omega
  have tm:=uve hH ht hL0 SX
  have bt:0<=b:=by by_contra! h';nlinarith only[ht,ht0,h',hH]
  have lp:=uys mg bt (by omega) AP9
  rw[min_eq_left bt] at lp
  have m2:2*H<=G->spec.ADd*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=OB hH
   nlinarith only[hc,hH,m0]
  have hm':G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c):=by
   rcases hm with hs'|hs'|hs'|hs'
   .exact .inl hs'
   .exact .inr (.inl hs')
   .exact .inr (.inr (.inl hs'))
   .exact .inr (.inr (.inr ⟨hs'.1,upl hH AQT hc hs'.1,ch⟩))
  refine val.main q range bc0 bci so' he' Bzx hz hm' hw' hwr h2r h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,upj hH ht le⟩) id)
   (fun hq=>Cp0 hH ht ht0 hL0 SX (mZ hq) lp hq) ?_ 0 ρ RA
  intro hq Bhp
  have bg:7<=b:=by by_contra! h';nlinarith only[ht,h',hH,Bhp]
  rcases eq_or_lt_of_le bg with b7|b8
  .have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(AP9.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
   exact .inl ⟨by rw[<-b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8<=b by omega])
 exact False.elim (hLf KG.2.2.2.2.2.1)
end
section
def u9f (db dt d:ℤ) (kind:ZR) (n:lI):Prop:=∀
  (j:ℕ) (hj:4<=j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (BLD:P.V=0) (Q:ℤ) (qp:0<=Q) (val:Eqr t ubL P Q) (plus:0<=P.A/\0<=P.B/\P.C+4*Q<=P.B)
  (range:ufo t ((2^j:ℕ):ℤ)) (bc0:0<=bc) (bci:bc<=kind.lowAllowance) (bcz:kind=.zero->bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.Akp)
  (hsp:t= -512→n.kU=0),
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.Xq+n.RE
  let w:=n.Np-n.W4
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.Np
  let K:=n.tE
  let e:=n.RE
  H∣G->H∣n.kU ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.kU+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b→b % 4=1->0<=h) ->
  FifthJet.ABt.un2 (G/H) (n.kU/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.AOs-n.ABa ->
   b=0/\∃ ν:ℤ,0<ν/\
    4*min (n.leading+2*G-w-r) (G+n.AOs-n.ABa)<=H*ν/\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h)/\
    FifthJet.ABt.un2 (G/H) (n.kU/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-dt)-4*(w+db)-34-31*δ<=ρ ->
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+urP (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt<=3*ρ ->
  0<=P.score (K-2*db-dt) (r-db-dt-d) (w+db-d) G e c Λ (H*h) (H*V) n.kU v δ bc (if 0<G then e else 0) (H*S)+Q*(ρ+4*d+8*dt)
theorem u9f.free {kind:ZR} {n:lI}
  (pr:AIk kind n):u9f 0 0 0 kind n:=by
 intro j hj b Λ h c t bc V S P BLD Q qp val plus range bc0 bci bcz so hsp
 intro H r w δ v G K e g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ pos floor ABc
 simp only[mul_zero,sub_zero,add_zero] at floor ABc ⊢
 have aux:Dmf K r w n.leading v δ 0 ρ:=by
  refine ⟨pos,floor,?_,?_,Or.inl rfl⟩
  .unfold urP at ABc;split_ifs at ABc<;>omega
  intro h
  unfold urP at ABc;split_ifs at ABc<;>omega
 have z:=MY.uBTq pr j hj b Λ h c t bc V S P BLD Q qp val range bc0 bci so hsp
  g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ aux
 simpa only [mul_zero] using z
theorem MY.uCX0 {kind:ZR} {n:lI}
  (pr:AIk kind n) (db:ℤ) (raw:Dzi db kind n)
  (j:ℕ) (hj:4<=j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (BLD:P.V=0) (Q:ℤ) (qp:0<=Q) (val:Eqr t ubL P Q) (plus:0<=P.A/\0<=P.B)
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
  H∣G->H∣n.kU ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.kU+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b→b % 4=1->0<=h) ->
  FifthJet.ABt.un2 (G/H) (n.kU/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.AOs-n.ABa ->
   b=0/\∃ ν:ℤ,0<ν/\
    4*min (n.leading+2*G-w-r) (G+n.AOs-n.ABa)<=H*ν/\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h)/\
    FifthJet.ABt.un2 (G/H) (n.kU/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-n.leading)-4*(w+db)-34-31*δ<=ρ ->
  0<=P.score (K-2*db-n.leading) (r-db-n.leading) (w+db) G e c Λ (H*h) (H*V) n.kU v δ bc (if 0<G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e AQT Ab2 hc hb hL hL0 hh Tj SX mZ AP9 A8T ρ n0 n1
 obtain ⟨dK,dr,dw,de⟩:=raw.RA pr
 change K-2*db=_ at dK
 change r-db=_ at dr
 change w+db=_ at dw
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
 have zz:=FIk (0-0+0) hH hzd Ab2
  (by linarith only[hb,dK,dr,dw]) hL0 h0 AP9
 have v:=val.zero (b:=0) q range (by decide) (by decide) (by decide)
  (by decide) hzd hsp (Int.emod_eq_zero_of_dvd YF) (by decide) (by decide)
  (by decide) (by decide) zz 0 ρ ⟨n0,by omega,by omega,by omega,Or.inl rfl⟩
 simp only[Weight.score,Weight.localPrice,BLD,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
 linarith only[v]
theorem Dzi.uBb4 {db:ℤ} {kind:ZR} {n:lI}
  (raw:Dzi db kind n) (pr:AIk kind n):u9f db n.leading 0 kind n:=by
 intro j hj b Λ h c t bc V S P BLD Q qp val plus range bc0 bci bcz so hsp
 intro H r w δ v G K e g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ pos floor _
 have z:=MY.uCX0 pr db raw j hj b Λ h c t bc V S P BLD Q qp val
  ⟨plus.1,plus.2.1⟩ range bc0 bci so hsp g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ pos floor
 simp only[sub_zero,mul_zero,add_zero]
 exact z.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
  (le_add_of_nonneg_right (mul_nonneg (by decide) pr.BL8)) qp))
end
end ProximityPrize.SubmissionBinaryLower.ube
