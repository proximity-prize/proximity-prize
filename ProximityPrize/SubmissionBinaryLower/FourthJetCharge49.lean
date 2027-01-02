import ProximityPrize.SubmissionBinaryLower.Net4964BigK0
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.jZ
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
open jY
open ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
private lemma aYY{a:oY}{n:TerminalPointNumbers}
  (c:aaH a n)(b:a.RO=1):
  n.finalSource=(if 0< n.secondNumerator then 1 else 0):=by
 apply c.originY1
 cases a<;>simp[oY.RO,oY.isNode] at b ⊢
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
private lemma uzl{a:oY}{n:TerminalPointNumbers}
  (b:aaH a n)(e:n.secondNumerator=0)(r:n.finalSource=1):
  n.secondNumerator-n.firstDirection<2*n.terminalDenominator+n.finalSource:=by
 obtain⟨wf,hr,src,hw,_,_⟩:=ul6 b e
 have p:=b.first_numerator_nonneg
 have q:=b.cross_polynomial_nonneg
 have u:=b.wronskian
 have l:=b.D_eq
 have o:=b.second_factor
 have m:=b.umD
 have s:a.qW=0:=by
  have f:a.qW=0\/a.qW=1:=by cases a<;>decide
  rcases f with h|h
  ·exact h
  exact(by have:=src h;omega)
 have d:=b.amv
 have t:=b.Di
 have c:=b.aJQ
 have g:=b.middle_plane
 have j:=b.middle_lower
 have k:=b.effective_pole_nonneg
 unfold TerminalPointNumbers.HG TerminalPointNumbers.GP at g
 omega
lemma jY.lhL{g:oY}{n:TerminalPointNumbers}
  (d:aaH g n)
  (j:ℕ)(hj:4<=j)
  (b Λ h c:ℤ)(t:ℤ)(C:ℤ)(V:ℤ)
  (S:ℤ)(P:Weight)(F:P.V=0)(Q:ℤ)(qp:0<=Q)(B:cvq t ubL P Q)
  (l:ufo t ((2^j:ℕ):ℤ))(s:0<=C)(u:C<=g.qW)
  (so:4*g.RO-3*g.qW+C<=n.resultantDirection)
  (wr:t= -512->n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=g.qW
  let v:=g.RO
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b->b % 4=1->0<=h) ->
  Gj.KO.un2 (G/H) (n.secondDenominator/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    Gj.KO.un2 (G/H) (n.secondDenominator/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*K-4*w-34-31*δ<=ρ ->
  0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ C (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e k W hc hb hL m hh wm N wn f R ρ n0 n1
 let wh:=ubL
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ C
   (if 0< G then e else 0) (H*S)=P.afy K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ C (if 0< G then e else 0):=by
  unfold Weight.score Weight.afy τ
  rw[F]
  ring
 rw[eq]
 obtain⟨hH,Cl,_,_⟩:=ayb j hj
 obtain⟨hc0,hGcase,hG2⟩:=unj H G c hH d.second_numerator_nonneg k hc
 obtain⟨hr,_,hK,hs,aCN,he1,hi,hv,hv1,src⟩:=uod d
 have he:e=0\/e=1:=d.second_source_simple
 have O:0<=δ:=by clear*-hi;omega
 have hz:0<=n.secondDenominator:=d.second_denominator_nonneg
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have wd:0<=r:=by
  by_cases h:n.secondNumerator=0
  ·exact(ul6 d h).2.1
  have M:0<n.secondNumerator:=by have:=d.second_numerator_nonneg;clear*-this h;omega
  by_cases hd:n.secondNumerator<=n.crossPolynomial
  ·have:=(unb d M hd).2.1
   clear*-this M hi;omega
  exact(ukb d M (lt_of_not_ge hd)).2.2.1
 have ws:v+δ<=1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1;clear*-this h;omega
  clear*-h hv hi;omega
 have q:ahX K r w e v δ n.leading H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,O,by clear*-hv ws;omega,wd,d.leading_nonneg,hK,hs,
   fun h=>⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h=>by
    rcases he with D|D
    ·rw[D];exact wd
    rw[D];exact he1 h D,
   by unfold r e;clear*-hj;omega⟩
 have A:4*v-3*δ+C<=2*K-w:=by
  unfold v δ K w
  linarith only[so,d.S_eq,d.det_eq]
 rcases hGcase with h0|hg
 ·obtain⟨_,_,src0,z,hn,hv3⟩:=ul6 d h0
  rw[h0] at q f ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=cfi (K-r+w) hH hz W
   (by linarith only[hb]) m (wm h0) f
  have i:H%16=0:=Int.emod_eq_zero_of_dvd Cl
  have o:v=1->e=0:=by
   intro U
   have E:=aYY d U
   change n.secondNumerator=0 at h0
   rw[h0] at E
   simpa [e] using E
  exact B.zero q l s u A src0 hz wr i z (uzl d h0) hn (fun h=>⟨o h,hv3 h⟩) zz ρ n0 n1
 have p:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases d.coprime_second with h|h<;>clear*-h p<;>omega
 have x:H<=G:=by clear*-hH hg;omega
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact x)
 have hm:=upk hH k hc x
 rw[ite_eq_left p]
 have L:=src p
 have I:v=1->e=1:=by
  intro U
  have E:=aYY d U
  change 0< n.secondNumerator at p
  rw[ite_eq_left p] at E
  exact E
 have HZ:w<=r->(2*G-δ<=r\/2*G+n.leading<=w+r) ->
   0<=P.afy K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ C e:=by
  intro z ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) m
  exact B.HZ q l s u A L I hz Cl x (by clear*-hH hm;omega) z ca py
   (cYY hH (by linarith only[hb,zz]) mg f)
 by_cases wb:n.secondNumerator<=n.crossPolynomial
 ·obtain⟨_,h2g,z⟩:=unb d p wb
  exact add_nonneg (HZ z (Or.inl h2g)) (mul_nonneg qp n0)
 obtain⟨_,hθ,_,hLs,hv3⟩:=ukb d p (lt_of_not_ge wb)
 by_cases J:0<n.leading+2*G-w-r
 ·obtain⟨hb0,ν,hν,hMin,hΛ,U,hx4,two⟩:=R p J hLs
  have y:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have wk:3*w<=2*r+3*δ-4*v:=by
   rcases hv with h|h
   ·by_cases wc:2*w>r+2*δ
    ·linarith only[aCN wc,hθ,y,h]
    linarith only[wc,y,hK,O,h]
   have:=(hv1 h).2.2.1
   linarith only[this,h,y,O]
  have wg:4*(n.leading+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=d.first_denominator_nonneg
   have:=d.uiX
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[d.uiX,d.first_denominator_nonneg,hr,hMin]
  have wo:0<=Λ:=m (by rw[hb0];decide)
  have wp: -H<=H*h:=by nlinarith only[hH,N (by rw[hb0];exact dvd_zero 4)]
  have wl:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with a|a|a|a
   ·exact .inl a
   ·exact .inr (.inl a)
   ·exact .inr (.inr ⟨le_of_eq a.1.symm,a.2⟩)
   ·exact .inr (.inr ⟨by clear*-a hH;omega,by clear*-a hH;omega⟩)
  have nw:=aNd hH k hg (uys mg (by omega) hν.le two) hb0 hν wg hΛ U hx4
  have o:v=1->e=1:=by
   intro U
   have E:=aYY d U
   change 0< n.secondNumerator at p
   rw[ite_eq_left p] at E
   exact E
  exact add_nonneg (B.KI q l s u A L hz wl y wk ⟨Cl,fun h=>⟨hv3 h,o h⟩⟩ wo wp nw) (mul_nonneg qp n0)
 by_cases z:w<=r
 ·exact add_nonneg (HZ z (Or.inr (by clear*-J;omega))) (mul_nonneg qp n0)
 obtain⟨_,_,_,_,hcase⟩:=uwK d (by clear*-hH x;omega) (lt_of_not_ge z)
 rcases hcase with ⟨wt,_,wj,_,h5,_⟩|wi
 ·have T:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have wf:r<w:=lt_of_not_ge z
  have we:0<=K-r+w:=by clear*-wf hK hi;omega
  have tm:=uve hH T m N
  have bt:0<=b:=by by_contra! D;nlinarith only[T,we,D,hH]
  have lp:=uys mg bt (by omega) f
  rw[min_eq_left bt] at lp
  have m2:2*H<=G->wh.Tj*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear*-hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear*-hH;omega
   nlinarith only[hc,hH,m0]
  have wq:G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c):=by
   rcases hm with a|a|a|a
   ·exact .inl a
   ·exact .inr (.inl a)
   ·exact .inr (.inr (.inl a))
   ·exact .inr (.inr (.inr ⟨a.1,upl hH k hc a.1,ch⟩))
  refine B.main q l s u A L I hz wq wf wt wj h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,upj hH T le⟩) id)
   (fun hq=>a2j hH T we m N (wn hq) lp hq) ?_ ρ n0 n1
  intro hq wa
  have bg:7<=b:=by by_contra! D;nlinarith only[T,D,hH,wa]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(f.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
   exact .inl ⟨by rw[<-b7] at T;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[T,hH,show 8<=b by omega])
 exact False.elim (J wi.2.2.2.2.2.1)
end
section
def u9e(db dt:ℤ)(a:oY)(n:TerminalPointNumbers):Prop:= ∀
  (j:ℕ)(hj:4<=j)
  (b Λ h c:ℤ)(t:ℤ)(bc:ℤ)(V:ℤ)
  (S:ℤ)(P:Weight)(pzero:P.V=0)(Q:ℤ)(qp:0<=Q)(val:cvq t ubL P Q)(plus:0<=P.A/\0<=P.B/\P.C+4*Q<=P.B)
  (range:ufo t ((2^j:ℕ):ℤ))(bc0:0<=bc)(bci:bc<=a.qW)(bcz:a=.zero->bc=0)
  (so:4*a.RO-3*a.qW+bc<=n.resultantDirection)
  (hsp:t= -512->n.secondDenominator=0),
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=a.qW
  let v:=a.RO
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b->b % 4=1->0<=h) ->
  Gj.KO.un2 (G/H) (n.secondDenominator/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    Gj.KO.un2 (G/H) (n.secondDenominator/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-dt)-4*(w+db)-34-31*δ<=ρ ->
  0<=P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ
lemma u9e.free{a:oY}{n:TerminalPointNumbers}
  (r:aaH a n):u9e 0 0 a n:=by
 intro j q b Λ h c t o V S P d Q s l m e f g p u k
 simpa only[mul_zero,sub_zero,add_zero] using
  jY.lhL r j q b Λ h c t o V S P d Q s l e f g u k
lemma jY.l3x{a:oY}{n:TerminalPointNumbers}
  (I:aaH a n)(db:ℤ)(raw:byW db a n)
  (j:ℕ)(F:4<=j)
  (b Λ h c:ℤ)(t:ℤ)(l:ℤ)(V:ℤ)
  (S:ℤ)(P:Weight)(g:P.V=0)(Q:ℤ)(qp:0<=Q)(C:cvq t ubL P Q)(E:0<=P.A/\0<=P.B)
  (k:ufo t ((2^j:ℕ):ℤ))(J:0<=l)(o:l<=a.qW)
  (so:4*a.RO-3*a.qW+l<=n.resultantDirection)
  (z:t= -512->n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=a.qW
  let v:=a.RO
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b->b % 4=1->0<=h) ->
  Gj.KO.un2 (G/H) (n.secondDenominator/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    Gj.KO.un2 (G/H) (n.secondDenominator/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-n.leading)-4*(w+db)-34-31*δ<=ρ ->
  0<=P.score (K-2*db-n.leading) (r-db-n.leading) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ l (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e s f D T O u U x i W d y ρ n0 n1
 obtain⟨dK,dr,dw,de⟩:=raw.paid I
 change K-2*db=_ at dK
 change r-db=_ at dr
 change w+db=_ at dw
 change e=0 at de
 have M:δ=0:=raw.low
 have v0:v=0:=raw.three
 have p:G=0:=raw.noG
 have i0:l=0:=by change l<=δ at o;omega
 have N:=x p
 rw[p] at d D
 rw[dK,dr,dw,p,de,M,v0,i0]
 have m:=I.second_denominator_nonneg
 obtain⟨hH,Cl,_,_⟩:=ayb j F
 change 16<=H at hH
 change 16∣H at Cl
 have L:c=0:=by simpa using D
 have R: -2*H<=H*h:=by nlinarith only[hH,U]
 have q:ahX 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
  ⟨hH,L.ge,O,R,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   by decide,by decide,by decide⟩
 have zz:=cfi (0-0+0) hH m f
  (by linarith only[T,dK,dr,dw]) u N d
 have v:=C.zero (b:=0) q k (by decide) (by decide) (by decide)
  (by decide) m z (Int.emod_eq_zero_of_dvd Cl) (by decide) (by decide)
  (by decide) (by decide) zz ρ n0 (by omega)
 simp only[Weight.score,Weight.afy,g,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
 linarith only[v]
lemma byW.u99{db:ℤ}{a:oY}{n:TerminalPointNumbers}
  (raw:byW db a n)(r:aaH a n):u9e db n.leading a n:=by
 intro j q b Λ h c t o V S P e Q s m d f g k p u l
 exact jY.l3x r db raw j q b Λ h c t o V S P e Q s m
  ⟨d.1,d.2.1⟩ f g k u l
