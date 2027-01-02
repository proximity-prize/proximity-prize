import ProximityPrize.SubmissionLower.ClaimBasis19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
structure gXe where
 s:ℕ
 t:ℕ
 k:ℤ
 tax:ℕ
 aTa:ℕ
structure gXd where
 lo:ℤ
 hi:ℕ
 u:ℕ
namespace gXe
variable(G:gXe)(A:gjB)
def gT4:ℤ:=if G.aTa≤1 then -86 else if G.aTa=2 then -180 else 2851
def gT5:ℤ:=if G.aTa≤1 then -521 else if G.aTa=2 then -100 else -1500
def point:ℤ:=if G.aTa=0 then A.δ else if G.aTa=1 then A.δ+630 else if G.aTa=2 then A.η else A.β
def valid(V:giA):Prop:=
 0<V.b0∧0<V.u0∧A.tax≤G.tax∧(G.aTa=0∨G.aTa=2∨36≤V.b0+A.r)
instance (V:giA):Decidable (G.valid A V):=by unfold valid;infer_instance
def bm1:gwX:=⟨G.point A,200,1500,G.gT4,G.gT5⟩
def flat(E:giA)(i:ℕ):gwX:=
 if i=1 then ⟨0,114,979,0,0⟩ else if i=2 then ⟨0,20,1400,0,0⟩ else ⟨gw5 E.b0 E.u0,0,0,0,0⟩
def gXA(E:giA)(i:ℕ):Prop:=
 (i=1→94*E.b1≤421*E.u0)∧(i=2→421*E.u1≤94*E.b0)
instance (E:giA) (i:ℕ):Decidable (gXA E i):=by unfold gXA;infer_instance
variable(H:gXd)(E V:giA)(i:ℕ)
def low:gwX:=if i%4=3 then ⟨G.point A-H.hi,200,1500,G.gT4,G.gT5⟩ else flat E (i%4)
def high:gwX:=if i<4 then ⟨G.point A+A.E-H.lo,200,1500,G.gT4,G.gT5⟩
 else ⟨giI E.b1 E.u1,0,0,0,0⟩
def gXn:gwX:=if i=3 then ⟨H.lo,200,1500,0,0⟩ else flat E i
def gXm:gwX:=
 ⟨min H.hi (if E.u1≤31 then 19100 else if E.u1≤32 then 22900 else 24126),200,1500,0,0⟩
def width(H:gXd):gwT:=⟨0,H.hi,H.u⟩
def gXg(A:gjB)(V:giA):ℤ:=
 ((gjs:ℤ)-dLX 144500 63000 (V.b0+A.r) (V.u0+A.w) 0 0 0)/giF
def prime:gUy:=
 ⟨⟨gXg A V-A.C-G.k+G.tax*G.point A,G.s+(G.tax:ℤ)*200,G.t+(G.tax:ℤ)*1500,
  (G.tax:ℤ)*G.gT4-G.s,(G.tax:ℤ)*G.gT5-G.t⟩,G.tax,A.r,A.w⟩
def extra:gUy:=
 ⟨⟨G.k,G.s+(G.tax:ℤ)*200,G.t+(G.tax:ℤ)*1500,0,0⟩,G.tax,A.r,A.w⟩
def side:gUy:=⟨⟨0,G.s,G.t,0,0⟩,0,A.r,A.w⟩
def aaP(B U:ℕ):ℚ:=((gjc 200 1500 B U):ℚ)
def gXi(B U:ℕ):ℚ:=((gjc G.s G.t B U):ℚ)
variable{G A H E V i}
variable{j g B U R W:ℕ}{t q z e:ℚ}{d:ℕ}
theorem g6Y(hc:((giF*gw5 j g:ℕ):ℚ)≤t)
  (he:E.has j g)(hf:gXA E i):((flat E i).eval j g B U:ℚ)≤t:=by
 apply le_trans _ hc
 rw[←Int.cast_natCast,Int.cast_le,Int.natCast_mul]
 unfold gwX.eval
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 obtain⟨ha,hb,hu,hv⟩:=he
 unfold flat gw5
 split_ifs<;>dsimp only<;>unfold gXA at hf<;>omega
theorem g6U(x y r w:ℕ):aaP (x+r) (y+w)=aaP x y+aaP r w:=by
 unfold aaP gjc
 push_cast
 ring
theorem he9(x y r w:ℕ):G.gXi (x+r) (y+w)=G.gXi x y+G.gXi r w:=by
 unfold gXi gjc
 push_cast
 ring
theorem abd{D:ℕ}{p:Prop}(h:A.accept R W z e p)(hq:G.valid A V)
  (hv:V.has B U)(hb:B+R≤335)(hu:U+W≤145)
  (hj:j≤B)(hg:g≤U):
  ((G.bm1 A).eval j g B U:ℚ)+e+aaP (B-j) (U-g)+z ≤
   ((giF*gjk (B+R) (U+W) D:ℕ):ℚ):=by
 have hx:(G.bm1 A).eval j g B U+(giF:ℤ)*(A.Q R W+↑(200*(B-j)+1500*(U-g):ℕ)) ≤
   (giF:ℤ)*(gjk (B+R) (U+W) D:ℤ):=by
  unfold gwX.eval
  rw[←mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₂:=h.second
  have h₃:=h.arP
  have h₄:=hq.2.2.2
  have h₅:=h.small
  have h₆:=hv.1
  unfold bm1 gT4 gT5 point gjk
  unfold gjB.Q at *
  dsimp only
  split_ifs<;>(try dsimp only)<;>omega
 have hy:=Int.cast_le (R:=ℚ) |>.mpr hx
 simp only[Int.cast_add,Int.cast_natCast,Int.cast_mul] at hy
 rw[Nat.cast_mul]
 unfold aaP gjc
 rw[Nat.cast_mul]
 linarith only[h.first,hy]
end gXe
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gXe
structure gXy(G:gXe) (A:gjB) (H:gXd) (j g B U:ℕ)
  (t e z:ℚ):Prop where
 first:gi2 j g t
 width:j+(H.u+2)/3≤B
 weight:g+H.u≤U
 law:U-g≤3*(B-j)
 ati:g-j+(U-g-(B-j))≤81
 top:e≤((A.E*giF:ℕ):ℚ)
 base:0≤e
 left:H.lo*(giF:ℚ)≤z
 right:z≤H.hi*(giF:ℚ)
 total:((G.bm1 A).eval j g B U:ℚ)+e≤t+z
variable(G:gXe)(A:gjB)(H:gXd)(V E:giA)
def eligible:Prop:=
 let x:=if G.aTa<3 then V.b1 else V.b0
 let y:=((gXe.width H).aEe E V).u1
 E.b0≤E.b1∧E.u0≤E.u1∧E.b0+(H.u+2)/3≤V.b1∧E.u0+H.u≤V.u1 ∧
 E.u0≤3*E.b1∧E.u0≤E.b1+81∧4939≤35*E.b1+118*E.u1 ∧
 E.u0-E.b1+(V.u0-E.u1-(V.b1-E.b0))≤81∧V.u0≤3*(V.b1-E.b0)+E.u1 ∧
 gw5 E.b0 E.u0≤giI E.b1 E.u1 ∧
 G.point A+200*(E.b0:ℤ)+1500*(E.u0:ℤ)+G.gT4*x+G.gT5*y ≤
  (giI E.b1 E.u1:ℤ)+H.hi
instance:Decidable (G.eligible A H V E):=by unfold eligible;dsimp only;infer_instance
variable{G A H V E}{j g B U:ℕ}{t e z:ℚ}
theorem gXy.aEe(h:G.gXy A H j g B U t e z)(hv:V.has B U)
  (he:E.has j g):((gXe.width H).aEe E V).has B U:=by
 have hb:=h.width
 have hu:=h.weight
 have hx:=h.law
 have hd:=h.ati
 unfold gwT.aEe gXe.width giA.has at *
 dsimp only
 exact⟨by omega,hv.2.1,by omega,by omega⟩
theorem gXy.eligible(h:G.gXy A H j g B U t e z)
  (hv:V.has B U)(he:E.has j g):G.eligible A H V E:=by
 have hh:=h.first.cap.trans (Nat.cast_le.mpr
  (Nat.mul_le_mul_left giF (giI.mono he.2.1 he.2.2.2)))
 have hz:=Nat.le_of_mul_le_mul_left (Nat.cast_le.mp (h.first.low.trans hh))
  (show 0<giF by decide)
 have hj:(G.bm1 A).eval j g B U≤(giF:ℤ)*((giI E.b1 E.u1:ℤ)+H.hi):=by
  rw[←Int.cast_le (R:=ℚ),Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast]
  rw[Nat.cast_mul] at hh
  linarith only[hh,h.total,h.base,h.right]
 unfold gwX.eval at hj
 have hp:=le_of_mul_le_mul_left hj (show(0:ℤ)<giF by decide)
 have hw:=(h.aEe hv he).2.2.2
 have hb:=h.width
 have hu:=h.weight
 have hq:=h.law
 have hd:=h.ati
 have hline:=h.first.line
 have hg:=h.first.ux
 obtain⟨ha,hb',hi,hk⟩:=hv
 obtain⟨hc,hd',hr,ht'⟩:=he
 refine⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
  by unfold gw5 at *;omega,?_⟩
 unfold bm1 at hp
 dsimp only at hp ⊢
 unfold gT4 gT5 at *
 split_ifs at *<;>omega
theorem gXy.edge{i:ℕ}(h:G.gXy A H j g B U t e z)(he:E.has j g)
  (ht:gXA E (i%4)):
  ((G.low A H E i).eval j g B U:ℚ)≤t ∧
  ((G.bm1 A).eval j g B U:ℚ)+e-z≤((G.high A H E i).eval j g B U:ℚ):=by
 constructor
 · unfold low
   split
   · have hz:=h.total
     unfold bm1 gwX.eval at hz
     unfold gwX.eval
     dsimp only at *
     push_cast at hz ⊢
     linarith only[hz,h.base,h.right]
   exact g6Y h.first.low he ht
 unfold high
 split
 · unfold bm1 gwX.eval
   dsimp only
   have hz:=h.top
   push_cast at hz ⊢
   linarith only[hz,h.left]
 have hh:=h.first.cap.trans (Nat.cast_le.mpr
  (Nat.mul_le_mul_left giF (giI.mono he.2.1 he.2.2.2)))
 unfold gwX.eval
 dsimp only
 push_cast at hh ⊢
 have hz:=h.total
 unfold gwX.eval at hz
 push_cast at hz
 linarith only[hz,hh]
end gXe
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gUx
def ceil(a b:ℕ):=(a+b-1)/b
def aSa(d:ℕ):=max (118093*18002) (ceil (75521*76061*(64013+380*d)) 250000+21000000)
def aeX(s v b u r:ℕ):=aSa (max (if r=1 then 108 else 0)
 (max (ceil (500*b) (s*r)) (ceil (500*u) (v*r))))
def aas(s v:ℕ):=
 let scale:=fun f x y=>max (ceil (f*x*x) (s*s)) (ceil (f*y*y) (v*v))
 let d:=max 108 (max (ceil (500*97) s) (ceil (500*50) v))
 let r:=max d (max (ceil (500*(s/2+1)) s) (ceil (500*((v+1)/2+3)) v))
 let a:=max (aeX s v 97 50 1) (scale 3840504244 192 97)
 min (if r≤330 then min a (aSa r) else a)
  (min (max (aeX s v 141 74 2) (scale 2993578986 282 151))
   (max (aeX s v 184 94 3) (scale 2364933434 366 185)))
def value(a:ℕ):=(a >>> 6) <<< (a%64)
def decode(E V:giA)(s v f o x:ℕ):gUx:=
 let p:=value ((x >>> 44)%32768)
 let q:=f*(s*v*6*f)
 let k:=gjO v E.b1 E.u1 s V.b1 V.u1
 let a:=o*gjO v E.b1 E.u1 s 144503 63003*max (144503*20*v) (63003*s)
 let c:=if (x >>> 59)%2=0 then 4320 else 8640
 let d:=if (x >>> 59)%2=0 then 3 else 1
 ⟨s,v,f,o,value (x%4194304),value ((x >>> 22)%4194304),p,
  ceil (p*p*q+a*(c+d*k*f)) (2*p*q),ceil (a*(c*giF)) (2*p*q)⟩
def aha(E V:giA)(i:ℕ)(w:Bool):gUx:=
 let code:=(i >>> 3)%64
 let x:=i >>> 9
 let v₀:=2*E.u1-5
 if code=0 then
  if w then decode E V 5440 117 5821000000 354069 (x >>> 60)
  else decode E V 7320 185 2370000000 354069 x
 else if code≤16 then
  let d:=([33,39,45,50,56,65,73,83]:List ℕ).getD ((code-1)%8) 33
  decode E V (max (40*(E.b1-1)) (d*v₀)) v₀ (if code≤8 then 7766500000 else 118023^2) 118023 x
 else
  let v:=([76,84,max 95 v₀,max 97 (v₀+1)]:List ℕ).getD ((code-17)/8) 76
  let a:=max 188 (max (ceil (33*v) 20) (2*(E.b1-1)))
  let s:=([a,212,250,282,382,392,400,425]:List ℕ).getD ((code-17)%8) a
  decode E V (20*s) v (aas s v) 118023 x
variable{p:gUx}{E V:giA}{wide:Bool}{j g B U:ℕ}
def primary(p:gUx)(E:giA)(wide:Bool):Prop:=
 gw1 p.s p.v p.f p.rate wide∨gw0 E.b1 E.u1 p.s p.v p.f p.rate ∨
  (p.rate=118023∧40*(E.b1-1)≤p.s∧2*E.u1≤p.v+5 ∧
   (p.f=118023^2∨E.b1≤251∧p.f=7766500000))
instance:Decidable (p.primary E wide):=by unfold primary;infer_instance
theorem primary.ticket(h:p.primary E wide)(he:E.has j g)
  (hp:dLX 540 235 j g 0 0 0≤187475410)(hs:33*p.v≤p.s):
  dNg j g p.s p.v p.f p.rate wide:=by
 obtain⟨_,hb,_,hu⟩:=he
 rcases h with hw|hc|⟨hr,hb',hu',hf⟩
 · exact .inr ⟨hp,.inl hw⟩
 · obtain⟨hr,hg,he,hb',hu',hB⟩:=hc
   exact .inr ⟨hp,.inr ⟨hr,hb.trans hg,he,by omega,by omega,hB⟩⟩
 · refine .inl ⟨hr,by omega,hs,by omega,?_⟩
   exact hf.imp_right fun h=>⟨hb.trans h.1,h.2,.inr hp⟩
def gw2(p:gUx)(E:giA):Prop:=
 p.rate=118023∧40*(E.b1-1)≤p.s∧2*E.u1≤p.v+5 ∧
  (p.f=118023^2∨(E.b1≤251∧p.f=7766500000∧0<E.b0∧0<E.u0 ∧
   gwZ E.b0 E.u0=true))
instance:Decidable (p.gw2 E):=by unfold gw2;infer_instance
theorem gw2.ticket(h:p.gw2 E)(he:E.has j g)(hs:33*p.v≤p.s)(wide:Bool):
  dNg j g p.s p.v p.f p.rate wide:=by
 obtain⟨hR,hS,hV,hF⟩:=h
 obtain⟨hb,hb₁,hu,hu₁⟩:=he
 refine .inl ⟨hR,by omega,hs,by omega,?_⟩
 rcases hF with hf|⟨h₁,h₂,h₃,h₄,h₅⟩
 · exact .inl hf
 refine .inr ⟨hb₁.trans h₁,h₂,.inl ?_⟩
 unfold gwZ at *
 rw[decide_eq_true_eq,gj4 (h₃.trans_le hb) (h₄.trans_le hu)]
 rw[decide_eq_true_eq,gj4 h₃ h₄] at h₅
 exact(gw3 _ _ _ _ _ _ hb hu).trans h₅
end gUx
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gXe
variable{j g B U r w i:ℕ}{p:gUx}{E V:giA}{G:gXe}{A:gjB}
def coin(G:gXe)(A:gjB)(p:gUx)(V:giA)(L₀:gwX)
  (j g:ℕ):Prop:=
 let n:=L₀.eval j g V.b0 V.u0
 let k:=gjO p.v j g p.s V.b0 V.u0
 let c:=gjO p.v j g p.s A.r A.w
 let y:=gjO p.v j g p.s 144503 63003
 let h:=gjN p.v j g p.s
 let a:=gjc G.s G.t j g
 let m:=gjO p.v j g p.s V.b1 V.u1
 let z:=y+(p.base+p.aIb*(n.toNat/giF))
 0<n∧n.toNat/giF*giF=n.toNat∧m*p.slope≤a+k*p.slope ∧
 gjM h k c z (720*n.toNat) p.f (144500/(A.r+V.b0)+1) (a+k*p.slope-m*p.slope) p.slope
instance {L₀:gwX}:Decidable (G.coin A p V L₀ j g):=by unfold coin;dsimp only;infer_instance
structure Token(G:gXe) (A:gjB) (p:gUx) (V:giA) (L₀:gwX)
  (j g:ℕ):Prop where
 pos:0<L₀.eval j g V.b0 V.u0
 bGl:gjH (gTX p.v j g p.s) (gjT p.v j g p.s V.b0 V.u0)
  (gjT p.v j g p.s A.r A.w)
  (gjT p.v j g p.s 144503 63003+gUy.line p.base p.aIb (L₀.eval j g V.b0 V.u0))
  ((720/p.f)*(L₀.eval j g V.b0 V.u0)) (144500/(A.r+V.b0)+1) V.b1
  (gjT p.v j g p.s V.b1 V.u1) (G.gXi j g) p.slope
variable{L₀:gwX}
theorem coin.sound(h:G.coin A p V L₀ j g)(hs:33*p.v≤p.s):
  G.Token A p V L₀ j g:=by
 obtain⟨hn,hr,ha,hp⟩:=h
 have hi:=hp.sound V.b1
 have eq:(((L₀.eval j g V.b0 V.u0).toNat/giF:ℕ):ℚ) =
   ((L₀.eval j g V.b0 V.u0):ℚ)/giF:=by
  rw[eq_div_iff (show(giF:ℚ)≠0 by norm_num[giF]),←Nat.cast_mul,hr,gUy.of_nat hn.le]
 rw[Nat.cast_mul,gUy.of_nat hn.le,Nat.cast_ofNat,
  Nat.cast_add,Nat.cast_add,Nat.cast_mul,eq,Nat.cast_sub ha,Nat.cast_add,
  Nat.cast_mul,Nat.cast_mul,gjR hs,gjS hs,gjS hs,gjS hs,gjS hs] at hi
 obtain⟨a,ha₀,h'a⟩:=hi.bound
 refine⟨hn,hi.pos,?_,a,?_,?_⟩
 · rw[div_mul_eq_mul_div];exact hi.fee
 · rw[div_mul_eq_mul_div];exact ha₀
 unfold gXi
 linarith only[h'a]
theorem Token.axis{a b c d:ℕ}{x y:ℚ}(h:G.Token A p V L₀ a b)
  (h':G.Token A p V L₀ c d)(hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d):G.Token A p V L₀ j g:=by
 have aux (v:ℚ):v=x*v+y*v:=by rw[←add_mul,hs,one_mul]
 have he:=L₀.combine hs ha hb (aux V.b0) (aux V.u0)
 have h₀:=Int.cast_pos (R:=ℚ) |>.mpr h.pos
 have h₁:=Int.cast_pos (R:=ℚ) |>.mpr h'.pos
 have auP (B U:ℕ):gjT p.v j g p.s B U =
   x*gjT p.v a b p.s B U+y*gjT p.v c d p.s B U:=by
  unfold gjT
  dsimp only
  rw[ha,hb];ring
 constructor
 · apply Int.cast_pos (R:=ℚ) |>.mp
   rw[he]
   rcases hx.eq_or_lt with hh|hh
   · subst x;rw[zero_add] at hs
     simpa[hs] using h₁
   exact add_pos_of_pos_of_nonneg (mul_pos hh h₀) (mul_nonneg hy h₁.le)
 refine h.bGl.mix h'.bGl hx hy hs ?_ (auP ..) (auP ..) ?_ ?_ (auP ..) ?_
 · unfold gTX;dsimp only;rw[ha,hb];ring
 · unfold gUy.line
   rw[auP,he]
   linear_combination aux p.base
 · rw[he];ring
 unfold gXi gjc
 push_cast
 rw[ha,hb];exact le_of_eq (by ring)
open gUy gwU
def small(G:gXe)(A:gjB)(V E:giA)(p:gUx)(i:ℕ):Prop:=
 let k:=gjO p.v E.b1 E.u1 p.s V.b1 V.u1
 let y:=gjO p.v E.b1 E.u1 p.s 144503 63003
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 0<p.v∧33*p.v≤p.s∧0<p.f∧0<p.rate∧0<p.base ∧
  gXK p.pivot p.base p.aIb (p.rate*y*a) k p.f q∧p.gw2 E∧gXA E i ∧
  vertices E (G.coin A p V (flat E i))
instance:Decidable (G.small A V E p i):=by unfold small;dsimp only;infer_instance
theorem small.sound{t:ℚ}(h:G.small A V E p i)(hF:Frugal19 j g t)
  (he:E.has j g)(hv':V.has B U)(hmin:0<V.b0)(hb₀:A.r≤r)(hu₀:A.w≤w)
  (wide:Bool):giE wide j g B U r w t (G.gXi j g):=by
 obtain⟨hv,hs,hf,hr,her,hm,ht,ht',h₁,h₂,h₃,h₄⟩:=h
 have hn':vertices E (G.Token A p V (flat E i)):=
  ⟨h₁.sound hs,h₂.sound hs,h₃.sound hs,h₄.sound hs⟩
 have h₀:=hn'.all (fun hu hw=>Token.axis hu hw) he
 let n:=((flat E i).eval j g V.b0 V.u0).toNat
 have hn:(n:ℚ)=((flat E i).eval j g V.b0 V.u0:ℚ):=of_nat h₀.pos.le
 have hl:0<n:=by have:=h₀.pos;unfold n;omega
 have hc':=h₀.bGl
 rw[←hn] at hc'
 refine⟨n,p.s,p.v,p.f,p.rate,line p.base p.aIb n,hn.le.trans (g6Y hF.low he ht'),ht.ticket he hs wide,?_⟩
 intro box l hg
 obtain⟨hb,hb',hw,hw'⟩:=hv'
 have hd:144500/(r+B)≤144500/(A.r+V.b0):=
  Nat.div_le_div_left (Nat.add_le_add hb₀ hb) (by omega)
 have hc:=(hc'.weaken (gjT.asC hs le_rfl le_rfl hb hw)
  (gjT.asC hs le_rfl le_rfl hb' hw') (Nat.succ_le_succ hd) hb').forward
  (gjT.asC hs le_rfl le_rfl hb₀ hu₀) le_rfl le_rfl le_rfl
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤a*p.s:=by
  dsimp[q,a]
  exact(show 144503*20*(p.s*p.v)=144503*20*p.v*p.s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤a*p.v:=by
  rw[show 63003*q=63003*p.s*p.v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ha:0≤(a:ℚ)/q:=by positivity
 refine⟨hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq]
   exact hc.pos
 · have heps:(0:ℚ)<line p.base p.aIb n:=by unfold line;positivity
   refine⟨heps,(a:ℚ)/q,ha,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (aRS hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact aSs hq h₂
   rw[hg.aDD,hg.aDD,←gjS hs,←gjS hs]
   apply gXJ hf hq
   have hg₁:=gjO.asC hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
   have hg₂:=gjO.asC hs he.2.1 he.2.2.2 hb' hw'
   have hv₁:=hm.sound n
   rw[Nat.cast_mul,Nat.cast_mul] at hv₁
   refine le_trans ?_ hv₁
   gcongr
 rw[hg.volume_eq,hg.aDD,hg.aDD,hg.aDD]
 intro J
 exact hc.valid
end gXe
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gwX
def gXz(d:ℤ)(b u:ℕ):ℤ:=if 0≤d then d*b else d*u
theorem gXz.sound{d:ℤ}{b u j:ℕ}(h:b≤j)(h':j≤u):gXz d b u≤d*j:=by
 unfold gXz
 split
 · exact mul_le_mul_of_nonneg_left (by omega) ‹_›
 exact mul_le_mul_of_nonpos_left (by omega) (by omega)
def ordered(P Q:gwX)(E V:giA):Prop:=
 0≤Q.offset-P.offset+gXz (Q.b-P.b) E.b0 E.b1+gXz (Q.u-P.u) E.u0 E.u1 +
  gXz (Q.x-P.x) V.b0 V.b1+gXz (Q.y-P.y) V.u0 V.u1
variable{P Q:gwX}{E V:giA}
instance:Decidable (P.ordered Q E V):=by unfold ordered;infer_instance
theorem ordered.sound{j g B U:ℕ}(h:P.ordered Q E V)(he:E.has j g)(hv:V.has B U):
  (P.eval j g B U:ℚ)≤Q.eval j g B U:=by
 rw[Int.cast_le]
 unfold eval
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 unfold ordered at h
 have h₁:=gXz.sound (d:=Q.b-P.b) he.1 he.2.1
 have h₂:=gXz.sound (d:=Q.u-P.u) he.2.2.1 he.2.2.2
 have h₃:=gXz.sound (d:=Q.x-P.x) hv.1 hv.2.1
 have h₄:=gXz.sound (d:=Q.y-P.y) hv.2.2.1 hv.2.2.2
 linarith only[h,h₁,h₂,h₃,h₄]
end gwX
namespace gXe
variable(G:gXe)(A:gjB)(H:gXd)(V E:giA)
variable{j g B U R W i:ℕ}{t e z:ℚ}{pay wide:Bool}
def dec(a:ℕ)(wide:Bool):Prop:=
 let F:=(width H).aEe E V
 let p:=gUx.aha E F a wide
 p.primary E wide∧(G.prime A F).gUB E F p (G.low A H E (a%8)) (G.high A H E (a%8))
instance (a:ℕ):Decidable (G.dec A H V E a wide):=by unfold dec;dsimp only;infer_instance
def collect(a:ℕ):Prop:=
 let F:=(width H).aEe E V
 gXA E ((a%8)%4)∧(G.low A H E (a%8)).ordered (G.high A H E (a%8)) E F ∧
  G.dec A H V E a false∧(if (a >>> 3)%64=0 then G.dec A H V E a true else True)
instance (a:ℕ):Decidable (G.collect A H V E a):=by unfold collect;dsimp only;infer_instance
def dLS(G:gXe)(A:gjB)(H:gXd)(V E:giA)(pay:Bool):gwS→Bool
 | .skip=> !decide (G.eligible A H V E)
 | .pay a=>pay && decide (G.collect A H V E a)
 | .fork u l r=>G.dLS A H V (E.giS u false) pay l && G.dLS A H V (E.giS u true) pay r
variable{G A H V E}
theorem collect.take{a:ℕ}(h:G.collect A H V E a)(wide:Bool):G.dec A H V E a wide:=by
 obtain⟨_,_,hp,hq⟩:=h
 cases wide
 · exact hp
 split at hq
 · exact hq
 rename_i he
 unfold dec at *
 dsimp only at *
 have eq:gUx.aha E ((width H).aEe E V) a true =
   gUx.aha E ((width H).aEe E V) a false:=by
  unfold gUx.aha
  dsimp only
  rw[if_neg he,if_neg he]
 rw[eq]
 refine⟨?_,hp.2⟩
 rcases hp.1 with hf|other
 · have hu:=hf.1
   unfold gUx.aha at hu
   dsimp only at hu
   rw[if_neg he] at hu
   split at hu<;>change (118023:ℕ)=354069 at hu<;>omega
 exact .inr other
def gXx(G:gXe)(A:gjB)(j g B U R W:ℕ)(t e z:ℚ)(wide:Bool):Prop:=
 ∃(F:giA) (μ:ℚ),F.has B U∧0<F.b0∧0<F.u0 ∧
  giE wide j g B U R W t μ ∧
  μ+G.tax*(((G.bm1 A).eval j g B U:ℚ)+e-z)≤((G.prime A F).fee.eval j g B U:ℚ)
theorem dLS.sound{s:gwS}(h:G.dLS A H V E pay s=true)
  (hp:G.gXy A H j g B U t e z)(hv:V.has B U)(he:E.has j g)
  (hz:G.valid A V)(hr:A.r≤R)(hw:A.w≤W):
  pay=true∧ ∀wide,G.gXx A j g B U R W t e z wide:=by
 induction s generalizing E with
 | skip=>
  have h':=hp.eligible hv he
  simp[dLS,h'] at h
 | pay a=>
  simp only[dLS,Bool.and_eq_true,decide_eq_true_eq] at h
  have hV:=hp.aEe hv he
  have hx:0<((width H).aEe E V).b0:=hz.1.trans_le (le_max_left _ _)
  have hy:0<((width H).aEe E V).u0:=hz.2.1.trans_le (le_max_left _ _)
  refine⟨h.1,fun wide=> ?_⟩
  have hq:=h.2.take wide
  have hm:=hp.edge (i:=a%8) he h.2.1
  have hm':=h.2.2.1.sound he hV
  have ht:=hq.1.ticket he (hp.first.bho.upper hp.first.us hp.first.ux) hq.2.2.1
  obtain⟨μ,hμ,hpaid⟩:=hq.2.sound he hV hx hr hw (le_min hm.1 hm') (min_le_right ..)
    (see:=false) (.inl ht)
  refine⟨_,μ,hV,hx,hy,(hpaid.raise (min_le_left ..)).simple,?_⟩
  have hn:=le_min (show((G.bm1 A).eval j g B U:ℚ)+e-z≤t from by linarith only[hp.total]) hm.2
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))) hμ
 | fork u _ _ hl hr'=>
  simp only[dLS,Bool.and_eq_true] at h
  rcases he.giS u with hx|hx
  · exact hl h.1 hx
  exact hr' h.2 hx
end gXe
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gXe
variable{G:gXe}{A:gjB}{H:gXd}{E V:giA}
 {p:gUx}{j g B U R W i:ℕ}{t:ℚ}{s:gwS}
def g6P(G:gXe)(A:gjB)(V E:giA):gwS→Bool
 | .skip=>decide E.gT1
 | .pay a=>decide (G.small A V E (gUx.aha E V a false) (a%8))
 | .fork u l r=>G.g6P A V (E.giS u false) l && G.g6P A V (E.giS u true) r
theorem g6P.sound(h:G.g6P A V E s=true)
  (hp:Frugal19 j g t)(hv:V.has B U)(he:E.has j g)
  (hz:G.valid A V)(hr:A.r≤R)(hw:A.w≤W)(wide:Bool):
  giE wide j g B U R W t (G.gXi j g):=by
 induction s generalizing E with
 | skip=>
  simp[g6P,hp.gT0 he] at h
 | pay a=>
  simp only[g6P,decide_eq_true_eq] at h
  exact h.sound hp he hv hz.1 hr hw wide
 | fork u _ _ hl hr'=>
  simp only[g6P,Bool.and_eq_true] at h
  rcases he.giS u with hx|hx
  · exact hl h.1 hx
  exact hr' h.2 hx
def g6Z(G:gXe)(A:gjB)(H:gXd)(V E:giA)
  (p:gUx)(i:ℕ):Prop:=
 p.gw2 E∧gXA E i∧(G.extra A).gUB E V p (gXn H E i) (gXm H E)
instance:Decidable (G.g6Z A H V E p i):=by unfold g6Z;infer_instance
def gXh(G:gXe)(A:gjB)(H:gXd)(V E:giA):gwS→Bool
 | .skip=>decide E.gT1
 | .pay a=>decide (G.g6Z A H V E (gUx.aha E V a false) (a%8))
 | .fork u l r=>G.gXh A H V (E.giS u false) l && G.gXh A H V (E.giS u true) r
def Over(H:gXd)(j g:ℕ)(t:ℚ):Prop:=
 H.u≤g∧H.lo*(giF:ℚ)≤t-aaP j g∧t-aaP j g≤H.hi*(giF:ℚ)
theorem gXh.sound(h:G.gXh A H V E s=true)
  (hp:Frugal19 j g t)(hv:V.has B U)(he:E.has j g)
  (hz:G.valid A V)(hr:A.r≤R)(hw:A.w≤W)(wide:Bool)
  (hh:Over H j g t)(ht:t≤((giF*gja j g:ℕ):ℚ)):
  ∃μ,μ+G.tax*(t-aaP j g)≤G.gXi j g+G.k*(giF:ℚ) ∧
   giE wide j g B U R W t μ:=by
 induction s generalizing E with
 | skip=>
  simp[gXh,hp.gT0 he] at h
 | pay a=>
  simp only[gXh,decide_eq_true_eq] at h
  have hT:=h.1.ticket he h.2.2.2.1 wide
  have hl:((gXn H E (a%8)).eval j g B U:ℚ)≤t:=by
   unfold gXn
   split
   · have ha:=hh.2.1
     unfold aaP gjc at ha
     unfold gwX.eval
     dsimp only
     push_cast at ha ⊢
     linarith only[ha]
   exact g6Y hp.low he h.2.1
  have hu:t≤((gXm H E).eval j g B U:ℚ):=by
   let w:=if E.u1≤31 then 19100 else if E.u1≤32 then 22900 else 24126
   have ht₀:t≤((giF*(200*j+1500*g+w):ℕ):ℚ):=by
    refine ht.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ ?_))
    have hx:=he.2.2.2
    unfold gja w
    split_ifs<;>omega
   have ht₁:=hh.2.2
   unfold aaP gjc at ht₁
   unfold gXm gwX.eval
   dsimp only
   have km:(min (H.hi:ℤ) (if E.u1≤31 then 19100 else if E.u1≤32 then 22900 else 24126))=((min H.hi w:ℕ):ℤ):=by
    unfold w;split_ifs<;>omega
   rw[km]
   change t≤((↑giF*((↑(min H.hi w:ℕ):ℤ)+200*j+1500*g+0*B+0*U):ℤ):ℚ)
   cases le_total H.hi w with
   | inl h=>rw[min_eq_left h];push_cast at ht₁ ⊢;linarith only[ht₁]
   | inr h=>rw[min_eq_right h];push_cast at ht₀ ⊢;linarith only[ht₀]
  obtain⟨μ,hμ,hp⟩:=h.2.2.sound he hv hz.1 hr hw hl hu (see:=false) (.inl hT)
  refine⟨μ,?_,hp.simple⟩
  unfold extra gwX.eval at hμ
  unfold aaP gXi gjc
  dsimp only at hμ
  push_cast at hμ ⊢
  linarith only[hμ]
 | fork u _ _ hl hr'=>
  simp only[gXh,Bool.and_eq_true] at h
  rcases he.giS u with hx|hx
  · exact hl h.1 hx
  exact hr' h.2 hx
end gXe
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gUx
def gXo(E V:giA)(i:ℕ)(wide:Bool):gUx:=
 let code:=(i >>> 3)%64
 if code<49 then aha E V i wide
 else
  let v:=([86,88,90,92,94,85,87,89,91,93]:List ℕ).getD (code-49) 84
  let a:=max 188 (max (ceil (33*v) 20) (2*(E.b1-1)))
  decode E V (20*a) v (aas a v) 118023 (i >>> 9)
theorem gXo.other{E V:giA}{i:ℕ}(h:(i >>> 3)%64≠0):
  gXo E V i true=gXo E V i false∧(gXo E V i false).rate=118023:=by
 unfold gXo
 dsimp only
 split
 · unfold aha
   dsimp only
   rw[if_neg h,if_neg h]
   split<;>exact⟨rfl,rfl⟩
 exact⟨rfl,rfl⟩
end gUx
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gXe
variable(G:gXe)(A:gjB)(H:gXd)(V E:giA)
variable{j g B U R W i:ℕ}{t e z:ℚ}{pay wide:Bool}
def gXI(a:ℕ)(wide:Bool):Prop:=
 let F:=(width H).aEe E V
 let p:=gUx.gXo E F a wide
 p.primary E wide∧(G.prime A F).gUB E F p (G.low A H E (a%8)) (G.high A H E (a%8))
instance (a:ℕ):Decidable (G.gXI A H V E a wide):=by unfold gXI;dsimp only;infer_instance
def gXH(a:ℕ):Prop:=
 let F:=(width H).aEe E V
 gXA E ((a%8)%4)∧(G.low A H E (a%8)).ordered (G.high A H E (a%8)) E F ∧
  G.gXI A H V E a false∧(if (a >>> 3)%64=0 then G.gXI A H V E a true else True)
instance (a:ℕ):Decidable (G.gXH A H V E a):=by unfold gXH;dsimp only;infer_instance
def gXG(G:gXe)(A:gjB)(H:gXd)(V E:giA)(pay:Bool):gwS→Bool
 | .skip=> !decide (G.eligible A H V E)
 | .pay a=>pay && decide (G.gXH A H V E a)
 | .fork u l r=>G.gXG A H V (E.giS u false) pay l && G.gXG A H V (E.giS u true) pay r
variable{G A H V E}
theorem gXH.take{a:ℕ}(h:G.gXH A H V E a)(wide:Bool):G.gXI A H V E a wide:=by
 obtain⟨_,_,hp,hq⟩:=h
 cases wide
 · exact hp
 split at hq
 · exact hq
 rename_i he
 unfold gXI at *
 dsimp only at *
 obtain⟨eq,hr⟩:=gUx.gXo.other (E:=E) (V:=(width H).aEe E V) he
 rw[eq]
 refine⟨?_,hp.2⟩
 rcases hp.1 with hf|other
 · have hu:=hf.1
   rw[hr] at hu
   cases hu
 exact .inr other
theorem gXG.sound{s:gwS}(h:G.gXG A H V E pay s=true)
  (hp:G.gXy A H j g B U t e z)(hv:V.has B U)(he:E.has j g)
  (hz:G.valid A V)(hr:A.r≤R)(hw:A.w≤W):
  pay=true∧ ∀wide,G.gXx A j g B U R W t e z wide:=by
 induction s generalizing E with
 | skip=>
  have h':=hp.eligible hv he
  simp[gXG,h'] at h
 | pay a=>
  simp only[gXG,Bool.and_eq_true,decide_eq_true_eq] at h
  have hV:=hp.aEe hv he
  have hx:0<((width H).aEe E V).b0:=hz.1.trans_le (le_max_left _ _)
  have hy:0<((width H).aEe E V).u0:=hz.2.1.trans_le (le_max_left _ _)
  refine⟨h.1,fun wide=> ?_⟩
  have hq:=h.2.take wide
  have hm:=hp.edge (i:=a%8) he h.2.1
  have hm':=h.2.2.1.sound he hV
  have ht:=hq.1.ticket he (hp.first.bho.upper hp.first.us hp.first.ux) hq.2.2.1
  obtain⟨μ,hμ,hpaid⟩:=hq.2.sound he hV hx hr hw (le_min hm.1 hm') (min_le_right ..)
    (see:=false) (.inl ht)
  refine⟨_,μ,hV,hx,hy,(hpaid.raise (min_le_left ..)).simple,?_⟩
  have hn:=le_min (show((G.bm1 A).eval j g B U:ℚ)+e-z≤t from by linarith only[hp.total]) hm.2
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))) hμ
 | fork u _ _ hl hr'=>
  simp only[gXG,Bool.and_eq_true] at h
  rcases he.giS u with hx|hx
  · exact hl h.1 hx
  exact hr' h.2 hx
end gXe
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gXe
/-- Several front estimates may fund one common estimate for the remaining factors.
An increase in the reserved mass can be used to pay the difference between two tariffs. -/
def g6W(G:gXe)(A F:gjB):Prop:=
 let d:=G.point A-G.point F
 F.r≤A.r∧F.w≤A.w∧0≤d ∧
  A.C≤F.C+G.tax*d ∧
  A.C+(A.tax:ℤ)*A.E≤F.C+(G.tax:ℤ)*(d+A.E) ∧
  A.C+(A.tax:ℤ)*A.E≤F.C+(G.tax:ℤ)*F.E
variable{G:gXe}{A F:gjB}{p:Prop}{V:giA}
 {R W j g B U D:ℕ}{e z:ℚ}
instance:Decidable (G.g6W A F):=by unfold g6W;dsimp only;infer_instance
theorem g6W.step(h:G.g6W A F)(h₁:0≤e)(h₂:e≤((A.E*giF:ℕ):ℚ)):
  ∃e':ℚ,0≤e'∧e'≤((F.E*giF:ℕ):ℚ) ∧
  e'≤e+((G.point A:ℚ)-G.point F)*giF ∧
  (A.C:ℚ)*giF+A.tax*e≤(F.C:ℚ)*giF+G.tax*e':=by
 obtain⟨_,_,hd,hx,hy,hz⟩:=h
 have hd':=Int.cast_nonneg (R:=ℚ) hd
 rw[Int.cast_sub] at hd'
 have hx':=Int.cast_le (R:=ℚ) |>.mpr hx
 have hy':=Int.cast_le (R:=ℚ) |>.mpr hy
 have hz':=Int.cast_le (R:=ℚ) |>.mpr hz
 simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast] at hx' hy' hz'
 have hp:=Nat.cast_nonneg (α:=ℚ) giF
 have hu:=mul_le_mul_of_nonneg_right hx' hp
 have hv:=mul_le_mul_of_nonneg_right hy' hp
 have hw:=mul_le_mul_of_nonneg_right hz' hp
 rw[Nat.cast_mul] at h₂
 let w:=e+((G.point A:ℚ)-G.point F)*giF
 refine⟨min w ((F.E*giF:ℕ):ℚ),
  le_min (add_nonneg h₁ (mul_nonneg hd' hp)) (Nat.cast_nonneg _),min_le_right ..,min_le_left ..,?_⟩
 rcases le_total w ((F.E*giF:ℕ):ℚ) with hw'|hw'
 · rw[min_eq_left hw']
   unfold w
   rcases le_total (A.tax:ℚ) G.tax with he|he
   · linarith only[hu,mul_le_mul_of_nonneg_right he h₁]
   linarith only[hv,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr he)]
 rw[min_eq_right hw',Nat.cast_mul]
 linarith only[hw,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℚ) A.tax)]
theorem g6W.apply(h:G.g6W A F)(ha:A.accept R W z e p)
  (hv:V.has B U)(hg:G.valid F V)(hB:B+R≤335)(hU:U+W≤145)
  (hj:j≤B)(hu:g≤U)(D:ℕ):
  ∃e':ℚ,0≤e'∧e'≤ ((F.E*giF:ℕ):ℚ) ∧
   (A.C:ℚ)*giF+A.tax*e≤(F.C:ℚ)*giF+G.tax*e' ∧
   ((G.bm1 F).eval j g B U:ℚ)+e'+aaP (B-j) (U-g)+z ≤
    ((giF*gjk (B+R) (U+W) D:ℕ):ℚ):=by
 let G':gXe:={G with tax:=A.tax}
 have hG:G'.valid A V:=by
  refine⟨hg.1,hg.2.1,le_rfl,?_⟩
  have:=h.1
  have hw:=hg.2.2.2
  dsimp only[G'];omega
 have hh:=abd (D:=D) ha hG hv hB hU hj hu
 obtain⟨e',h₀,h₁,he,hc⟩:=h.step ha.aLs ha.top
 refine⟨e',h₀,h₁,hc,le_trans ?_ hh⟩
 refine add_le_add (add_le_add ?_ le_rfl) le_rfl
 change ((G.bm1 F).eval j g B U:ℚ)+e'≤((G.bm1 A).eval j g B U:ℚ)+e
 unfold gwX.eval bm1
 dsimp only
 push_cast
 linarith only[he]
end gXe
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gXe
variable{α:Type*}{j g B U R W c v:ℕ}{μ t e z:ℚ}{G:gXe}
  {V:giA}{F:gjB}{H:gXd}{K:Finset α}{b u:α→ℕ}{m:α→ℚ}
  {s:gwS}
def gXf(H:gXd)(K:Finset α)(b u:α→ℕ)(m:α→ℚ):Prop:=
 (K=∅ ∧ H.u=0∧H.lo=0)∨ ∃i,K={i}∧0<H.u∧Over H (b i) (u i) (m i)
def whole(H:gXd):=(width H).band
def aaE(K:Finset α)(b u:α→ℕ)(m:α→ℚ):=
 (∑i∈K,m i)-aaP (∑i∈K,b i) (∑i∈K,u i)
theorem gXf.total(h:gXf H K b u m):
  H.u≤(∑i∈K,u i)∧H.lo*(giF:ℚ)≤aaE K b u m ∧
  aaE K b u m≤H.hi*(giF:ℚ):=by
 rcases h with ⟨rfl,h₀,h₁⟩|⟨i,rfl,_,hi⟩
 · simp[aaE,aaP,gjc,h₀,h₁]
   positivity
 simpa only[aaE,Over,Finset.sum_singleton] using hi
theorem gXf.aav(h:gXf H K b u m)
  (hk:∀i∈K,Frugal19 (b i) (u i) (m i)∧b i≤33∧25≤u i ∧
    m i≤((giF*gja (b i) (u i):ℕ):ℚ))
  (hv:V.has B U)(hz:G.valid F V)(hr:F.r≤R)(hw:F.w≤W)
  (hc:if H.u=0 then G.k=0 else G.gXh F H V (whole H) s=true)
  (wide:Bool):
  ∃η:α→ℚ,
   ((∑i∈K,η i)+G.tax*aaE K b u m ≤
    G.gXi (∑i∈K,b i) (∑i∈K,u i)+G.k*(giF:ℚ)) ∧
   (∀i∈K,giE wide (b i) (u i) B U R W (m i) (η i)):=by
 classical
 rcases h with ⟨rfl,h₀,_⟩|⟨i,rfl,hh,hi⟩
 · rw[if_pos h₀] at hc
   exact⟨fun _=>0,by simp[hc,aaE,gXi,aaP,gjc],by simp⟩
 rw[if_neg hh.ne'] at hc
 obtain⟨hp,hb,hu,hc'⟩:=hk i (mem_singleton_self _)
 have hj:=hp.ux
 have htop:=hp.extent.2.2.2
 have hmin:=hi.1
 have he:(whole H).has (b i) (u i):=by
  unfold whole gwT.band width giA.has
  dsimp only
  exact⟨by omega,hb,hmin,htop⟩
 obtain⟨μ,hμ,hm⟩:=gXh.sound hc hp hv he hz hr hw wide hi hc'
 refine⟨fun _=>μ,?_,?_⟩
 · simpa only[aaE,sum_singleton] using hμ
 simpa using hm
theorem balance
  (hw:V.has (j+B+c) (g+U+v))(h₀:0<V.b0)(h₁:0<V.u0)
  (hr:F.r≤R)(hz:F.w≤W)
  (hμ:μ+G.tax*(((G.bm1 F).eval j g (j+B+c) (g+U+v):ℚ)+e-z) ≤
   ((G.prime F V).fee.eval j g (j+B+c) (g+U+v):ℚ)):
  (dLX 144500 63000 (j+B+c+R) (g+U+v+W) 0 0 0:ℚ)+μ +
   (G.gXi B U+G.k*(giF:ℚ)-G.tax*z)+G.gXi c v +
   (F.C*(giF:ℚ)+G.tax*e)≤gjs:=by
 have hb:=Nat.add_le_add hw.1 hr
 have hu:=Nat.add_le_add hw.2.2.1 hz
 have ho:dLX 144500 63000 (j+B+c+R) (g+U+v+W) 0 0 0 ≤
   dLX 144500 63000 (V.b0+F.r) (V.u0+F.w) 0 0 0:=by
  rw[gj4 (show 0<j+B+c+R by omega) (show 0<g+U+v+W by omega),
   gj4 (show 0<V.b0+F.r by omega) (show 0<V.u0+F.w by omega)]
  exact gw3 _ _ _ _ _ _ hb hu
 have hx:gXg F V*(giF:ℤ) ≤
   (gjs:ℤ)-dLX 144500 63000 (V.b0+F.r) (V.u0+F.w) 0 0 0:=
  Int.ediv_mul_le _ (show(giF:ℤ)≠0 by decide)
 have hh:=Int.cast_le (R:=ℚ) |>.mpr hx
 rw[Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast] at hh
 unfold gXi gjc
 unfold bm1 prime gwX.eval at hμ
 dsimp only at hμ
 push_cast at hμ ⊢
 linarith only[hh,Nat.cast_le (α:=ℚ) |>.mpr ho,hμ]
end gXe
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gXe
variable{α:Type*}{j g:ℕ}{t:ℚ}{G:gXe}
  {V:giA}{A F:gjB}{H:gXd}{D K S:Finset α}
  {b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
  {wide pay:Bool}{s l r:gwS}
def review(G:gXe)(F:gjB)(H:gXd)(V:giA)
  (pay:Bool)(s l r:gwS):Prop:=
 G.valid F V∧G.gXG F H V ((width H).scope V) pay s=true ∧
  (pay=true→G.g6P F V gwW l=true ∧
   (if H.u=0 then G.k=0 else G.gXh F H V (whole H) r=true))
instance:Decidable (G.review F H V pay s l r):=by unfold review;infer_instance
theorem gXD{I:Finset α}(h:∀i∈I,Frugal19 (b i) (u i) (m i)):
  (∑i∈I,u i)≤3*(∑i∈I,b i) ∧
  (∑i∈I,u i)≤(∑i∈I,b i) + ∑i∈I,(u i-b i):=by
 rw[mul_sum,←sum_add_distrib]
 exact⟨sum_le_sum fun i hi=>(h i hi).ux,sum_le_sum fun i _=>by omega⟩
theorem g6V{I:Finset α}
  (h:∀i∈I,m i≤(gjc 200 1500 (b i) (u i):ℚ)):
  (∑i∈I,m i)≤aaP (∑i∈I,b i) (∑i∈I,u i):=by
 have hh:=sum_le_sum h
 unfold aaP gjc at *
 rw[←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hh
 exact hh
theorem g6X:(∑i∈S,G.gXi (b i) (u i))=G.gXi (∑i∈S,b i) (∑i∈S,u i):=by
 unfold gXi gjc
 rw[←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum]
theorem review.sound(hv:G.review F H V pay s l r)(hpool:G.g6W A F)
  (h:gi5 j g t D K S b u m see)(hf:A.covers wide D K b u m see)
  (hh:gXf H K b u m)
  (hV:V.has (j+(∑i∈K,b i)+∑i∈S,b i) (g+(∑i∈K,u i)+∑i∈S,u i)):
  gjj wide j g t D K S b u m see:=by
 obtain⟨ξ,e,ha,hξ,hξ'⟩:=hf
 let B:=j+(∑i∈K,b i)+∑i∈S,b i
 let U:=g+(∑i∈K,u i)+∑i∈S,u i
 have hj:j≤B:=by unfold B;omega
 have hg:g≤U:=by unfold U;omega
 obtain⟨v,h₀,h₁,ad3,hpay⟩:=hpool.apply ha hV hv.1 h.hB h.hU hj hg
  (g-j+(∑i∈K,(u i-b i))+(∑i∈S,(u i-b i))+(∑i∈D,(u i-b i)))
 have hr:=hpool.1.trans ha.small
 have hw:=hpool.2.1.trans ha.few
 have hq:=g6V fun i hi=>(h.extra i hi).2
 have⟨hk,hk'⟩:=gXD fun i hi=>(h.second i hi).1
 have⟨hs,hs'⟩:=gXD fun i hi=>(h.extra i hi).1
 have hD:=h.hD
 obtain⟨hu,hleft,hright⟩:=hh.total
 have hd:j+(H.u+2)/3≤B:=by unfold B;omega
 have hw₁:g+H.u≤U:=by unfold U;omega
 have hp:G.gXy F H j g B U t v (aaE K b u m):=by
  refine⟨h.first,hd,hw₁,by unfold B U;omega,by unfold B U;omega,h₁,h₀,hleft,hright,?_⟩
  have hp:=hpay.trans h.mass
  rw[show B-j=(∑i∈K,b i)+(∑i∈S,b i) by unfold B;omega,
    show U-g=(∑i∈K,u i)+(∑i∈S,u i) by unfold U;omega,g6U] at hp
  unfold aaE
  linarith only[hp,hq]
 have he:((width H).scope V).has j g:=by
  have hB:B≤V.b1:=hV.2.1
  have hU:U≤V.u1:=hV.2.2.2
  refine⟨h.first.aaS,?_,h.first.us,?_⟩<;>dsimp[gwT.scope,width]<;>omega
 obtain⟨hy,bpa⟩:=gXG.sound hv.2.1 hp hV he hv.1 hr hw
 obtain⟨W,hμ,hV',hz,hz',hglide,hcharge⟩:=bpa wide
 obtain⟨ha₀,ha₁⟩:=hv.2.2 hy
 obtain⟨η,hη,hη'⟩:=hh.aav h.second hV hv.1 hr hw ha₁ wide
 have hminor (i) (hi:i∈S):=g6P.sound ha₀ (h.extra i hi).1 hV
  (h.extra i hi).1.extent hv.1 hr hw wide
 refine⟨hμ,η,fun i=>G.gXi (b i) (u i),ξ,?_,hglide,hη',hminor,hξ'⟩
 rw[g6X]
 have hh':=hξ.trans ad3
 have hη₀:=le_sub_iff_add_le.mpr hη
 refine le_trans (add_le_add (add_le_add (add_le_add le_rfl hη₀) le_rfl) hh') ?_
 exact balance (j:=j) (g:=g) (B:=∑i∈K,b i) (U:=∑i∈K,u i)
  (c:=∑i∈S,b i) (v:=∑i∈S,u i) hV' hz hz' hr hw hcharge
end gXe
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gXe
def parse:ℕ→ℕ→ gwS×ℕ
 | 0,_=>(.skip,0)
 | d+1,n=>
  let head:=n%4
  let adu:=n >>> 2
  if head=0 then (.skip,adu)
  else if head=3 then
   let z:=if (adu >>> 3)%64=0 then 129 else 69
   (.pay (adu%(1 <<< z)),adu >>> z)
  else
   let l:=parse d adu
   let r:=parse d l.2
   (.fork (head==2) l.1 r.1,r.2)
def heU(a:ℕ):=(parse 20 a).1
def band(i:ℕ):gXd:=
 if i=0 then ⟨0,0,0⟩ else
 if i=1 then ⟨-22500,24126,25⟩ else
 if i=2 then ⟨-22500,0,25⟩ else
 if i=3 then ⟨0,19100,25⟩ else
 if i=4 then ⟨19100,22900,32⟩ else ⟨22900,24126,33⟩
def dHd(G:gXe)(F:gjB)(i:ℕ)(V:giA)
  (p l r:ℕ):Prop:=
 G.review F (band i) V (l != 0) (heU p) (heU l) (heU r)
instance (G:gXe) (F:gjB) (i:ℕ) (V:giA) (p l r:ℕ):
  Decidable (G.dHd F i V p l r):=by unfold dHd;infer_instance
end gXe
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gXe
variable{α:Type*}{j g:ℕ}{t:ℚ}{G:gXe}
  {V:giA}{A F:gjB}{H:gXd}{D K S:Finset α}
  {b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
  {wide:Bool}{i:ℕ}
theorem dOq(h:gi5 j g t D K S b u m see):
  gXf (band 0) K b u m∨gXf (band 1) K b u m:=by
 rcases eq_empty_or_nonempty K with ha|ha
 · exact .inl (.inl ⟨ha,rfl,rfl⟩)
 obtain⟨i,hi⟩:=Finset.card_eq_one.mp (show K.card=1 from
  le_antisymm h.size (Finset.card_pos.mpr ha))
 obtain⟨hp,hb,hu,hhi⟩:=h.second i (by simp[hi])
 refine .inr (.inr ⟨i,hi,by decide,hu,?_,?_⟩)
 · have h₁:=hp.low
   have h₂:200*b i+1500*u i≤gw5 (b i) (u i)+22500:=by
    have hh:=hp.extent.2.2.2
    change _≤37 at hh
    unfold gw5
    omega
   have h₃:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left giF h₂)
   unfold aaP gjc
   dsimp[band]
   push_cast at h₁ h₃ ⊢
   linarith only[h₁,h₃]
 · have h₁:gja (b i) (u i)≤200*b i+1500*u i+24126:=by
    unfold gja;split_ifs<;>omega
   have h₂:=hhi.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left giF h₁))
   unfold aaP gjc
   dsimp[band]
   push_cast at h₂ ⊢
   linarith only[h₂]
theorem divide(h:gi5 j g t D K S b u m see)
  (ha:gXf (band 1) K b u m):
  gXf (band 2) K b u m∨gXf (band 3) K b u m ∨
  gXf (band 4) K b u m∨gXf (band 5) K b u m:=by
 rcases ha with ⟨_,hn,_⟩ | ⟨a,rfl,_,hlo,hL,hH⟩
 · exact absurd hn (by decide)
 have hh:=(h.second a (mem_singleton_self _)).2.2.2
 by_cases h₀:m a-aaP (b a) (u a)≤0
 · exact .inl (.inr ⟨a,rfl,by decide,hlo,hL,by simpa[band] using h₀⟩)
 by_cases h₁:m a-aaP (b a) (u a)≤19100*(giF:ℚ)
 · exact .inr (.inl (.inr ⟨a,rfl,by decide,hlo,by simpa[band] using (not_le.mp h₀).le,
    by simpa[band] using h₁⟩))
 have h₂:32≤u a:=by
  by_contra! hc
  have hs:u a≤31:=by omega
  apply h₁
  simp only[gja,if_pos hs] at hh
  unfold aaP gjc
  push_cast at hh ⊢
  linarith only[hh]
 by_cases h₃:m a-aaP (b a) (u a)≤22900*(giF:ℚ)
 · exact .inr (.inr (.inl (.inr ⟨a,rfl,by decide,h₂,
    by simpa[band] using (not_le.mp h₁).le,by simpa[band] using h₃⟩)))
 have h₄:33≤u a:=by
  by_contra! hc
  have hs:u a=32:=by omega
  apply h₃
  simp only[gja,hs] at hh
  norm_num at hh
  unfold aaP gjc
  rw[hs]
  push_cast at hh ⊢
  linarith only[hh]
 exact .inr (.inr (.inr (.inr ⟨a,rfl,by decide,h₄,
  by simpa[band] using (not_le.mp h₃).le,hH⟩)))
end gXe
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gXe
variable{α:Type*}{j g:ℕ}{t:ℚ}{G:gXe}
  {V E:giA}{A F:gjB}{H:gXd}{D K S:Finset α}
  {b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
  {wide pay:Bool}{s l r:gwS}
def afH(G:gXe)(F:gjB)(H:gXd)(V E:giA)
  (pay:Bool)(s l r:gwS):Prop:=
 G.valid F V∧G.gXG F H V E pay s=true ∧
  (pay=true→G.g6P F V gwW l=true ∧
   (if H.u=0 then G.k=0 else G.gXh F H V (whole H) r=true))
instance:Decidable (G.afH F H V E pay s l r):=by unfold afH;infer_instance
theorem afH.sound(hv:G.afH F H V E pay s l r)(hpool:G.g6W A F)
  (h:gi5 j g t D K S b u m see)(hf:A.covers wide D K b u m see)
  (hh:gXf H K b u m)(he:E.has j g)
  (hV:V.has (j+(∑i∈K,b i)+∑i∈S,b i) (g+(∑i∈K,u i)+∑i∈S,u i)):
  gjj wide j g t D K S b u m see:=by
 obtain⟨ξ,e,ha,hξ,hξ'⟩:=hf
 let B:=j+(∑i∈K,b i)+∑i∈S,b i
 let U:=g+(∑i∈K,u i)+∑i∈S,u i
 have hj:j≤B:=by unfold B;omega
 have hg:g≤U:=by unfold U;omega
 obtain⟨v,h₀,h₁,ad3,hpay⟩:=hpool.apply ha hV hv.1 h.hB h.hU hj hg
  (g-j+(∑i∈K,(u i-b i))+(∑i∈S,(u i-b i))+(∑i∈D,(u i-b i)))
 have hr:=hpool.1.trans ha.small
 have hw:=hpool.2.1.trans ha.few
 have hq:=g6V fun i hi=>(h.extra i hi).2
 have⟨hk,hk'⟩:=gXD fun i hi=>(h.second i hi).1
 have⟨hs,hs'⟩:=gXD fun i hi=>(h.extra i hi).1
 have hD:=h.hD
 obtain⟨hu,hleft,hright⟩:=hh.total
 have hd:j+(H.u+2)/3≤B:=by unfold B;omega
 have hw₁:g+H.u≤U:=by unfold U;omega
 have hp:G.gXy F H j g B U t v (aaE K b u m):=by
  refine⟨h.first,hd,hw₁,by unfold B U;omega,by unfold B U;omega,h₁,h₀,hleft,hright,?_⟩
  have hp:=hpay.trans h.mass
  rw[show B-j=(∑i∈K,b i)+(∑i∈S,b i) by unfold B;omega,
    show U-g=(∑i∈K,u i)+(∑i∈S,u i) by unfold U;omega,g6U] at hp
  unfold aaE
  linarith only[hp,hq]
 obtain⟨hy,bpa⟩:=gXG.sound hv.2.1 hp hV he hv.1 hr hw
 obtain⟨W,hμ,hV',hz,hz',hglide,hcharge⟩:=bpa wide
 obtain⟨ha₀,ha₁⟩:=hv.2.2 hy
 obtain⟨η,hη,hη'⟩:=hh.aav h.second hV hv.1 hr hw ha₁ wide
 have hminor (i) (hi:i∈S):=g6P.sound ha₀ (h.extra i hi).1 hV
  (h.extra i hi).1.extent hv.1 hr hw wide
 refine⟨hμ,η,fun i=>G.gXi (b i) (u i),ξ,?_,hglide,hη',hminor,hξ'⟩
 rw[g6X]
 have hh':=hξ.trans ad3
 have hη₀:=le_sub_iff_add_le.mpr hη
 refine le_trans (add_le_add (add_le_add (add_le_add le_rfl hη₀) le_rfl) hh') ?_
 exact balance (j:=j) (g:=g) (B:=∑i∈K,b i) (U:=∑i∈K,u i)
  (c:=∑i∈S,b i) (v:=∑i∈S,u i) hV' hz hz' hr hw hcharge
end gXe
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset gXe
structure gXk where
 V:giA
 E:giA
namespace gXk
def full:gXk:=⟨⟨13,3,335,145⟩,⟨13,3,335,145⟩⟩
def contains(Fx:gXk)(j g B U:ℕ):Prop:=Fx.V.has B U∧Fx.E.has j g
def adG(Fx Fy:gXk):Prop:=
 Fy.V.b0≤Fx.V.b0∧Fx.V.b1≤Fy.V.b1∧Fy.V.u0≤Fx.V.u0∧Fx.V.u1≤Fy.V.u1 ∧
 Fy.E.b0≤Fx.E.b0∧Fx.E.b1≤Fy.E.b1∧Fy.E.u0≤Fx.E.u0∧Fx.E.u1≤Fy.E.u1
def empty(Fx:gXk):Prop:=
 Fx.V.b1<Fx.V.b0∨Fx.V.u1<Fx.V.u0∨Fx.E.b1<Fx.E.b0∨Fx.E.u1<Fx.E.u0 ∨
 35*Fx.E.b1+118*Fx.E.u1<4939∨3*Fx.E.b1<Fx.E.u0∨Fx.E.b1+81<Fx.E.u0
def restrict(Fx:gXk)(A:gjB)(H:gXd):gXk:=
 let x:=min Fx.V.b1 (335-A.r)
 let y:=min Fx.V.u1 (145-A.w)
 let E:giA:=⟨Fx.E.b0,Fx.E.u0,min Fx.E.b1 (x-(H.u+2)/3),min Fx.E.u1 (y-H.u)⟩
 ⟨(width H).aEe E ⟨Fx.V.b0,Fx.V.u0,x,y⟩,E⟩
def irrelevant(Fx:gXk)(A:gjB)(H:gXd):Prop:=
 (A.asW=true∧H.u=0)∨(Fx.restrict A H).empty
variable{Fx Fy:gXk}{A:gjB}{H:gXd}{B U j g:ℕ}
instance:Decidable (Fx.adG Fy):=by unfold adG;infer_instance
instance:Decidable Fx.empty:=by unfold empty;infer_instance
instance:Decidable (Fx.irrelevant A H):=by unfold irrelevant;infer_instance
structure a9j(A:gjB) (H:gXd) (j g B U:ℕ):Prop where
 gate:A.asW=true→0<H.u
 rb:B+A.r≤335
 ru:U+A.w≤145
 jb:j+(H.u+2)/3≤B
 gu:g+H.u≤U
 first:full.contains j g B U
 aaS:4939≤35*j+118*g
 line:g≤3*j
 ati:g-j+(U-g-(B-j))≤81
 law:U-g≤3*(B-j)
theorem contains.up(h:Fx.contains j g B U)(h₁:Fx.adG Fy):Fy.contains j g B U:=by
 unfold contains giA.has at *
 unfold adG at h₁
 omega
theorem a9j.akE(h:a9j A H j g B U)(h₀:Fx.contains j g B U):
  ¬ Fx.irrelevant A H∧(Fx.restrict A H).contains j g B U:=by
 obtain⟨ha,hb,hu,hj,hg,_,hl,hh,hd,hq⟩:=h
 have hs:(Fx.restrict A H).contains j g B U:=by
  unfold contains giA.has at *
  dsimp only[restrict,width,gwT.aEe]
  omega
 refine⟨?_,hs⟩
 unfold irrelevant empty
 unfold contains giA.has at hs
 rintro (⟨hn,he⟩|hne)
 · exact(ha hn).ne' he
 omega
variable{α:Type*}{t:ℚ}{D K S:Finset α}{b u:α→ℕ}{m:α→ℚ}
  {see:α→Bool}{wide:Bool}
theorem real(h:gi5 j g t D K S b u m see)(hf:A.covers wide D K b u m see)
  (hh:gXf H K b u m):
  a9j A H j g (j+(∑i∈K,b i)+∑i∈S,b i) (g+(∑i∈K,u i)+∑i∈S,u i):=by
 obtain⟨ξ,e,ha,_⟩:=hf
 have hr:=ha.small
 have hw:=ha.few
 have hB:=h.hB
 have hU:=h.hU
 have hD:=h.hD
 have hu:=hh.total.1
 have⟨hk,hk'⟩:=gXD fun i hi=>(h.second i hi).1
 have⟨hs,hs'⟩:=gXD fun i hi=>(h.extra i hi).1
 have hj:=h.first.aaS
 have hg:=h.first.us
 refine⟨?_,by omega,by omega,by omega,by omega,?_,?_,h.first.ux,by omega,by omega⟩
 · intro hn
   rcases hh with ⟨hK,_,_⟩|⟨_,_,hu,_⟩
   · exact((ha.gate hn).ne_empty hK).elim
   exact hu
 · dsimp only[full,contains,giA.has];omega
 exact h.first.line
end gXk
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset gXe
namespace heW
def msb(n i e:ℕ):=if (n >>> (e+i-1))=0 then e else e+i
def flt(n:ℕ):=
 let k:=(n-1)/65535
 let e:=msb k 1 (msb k 2 (msb k 4 (msb k 8 (msb k 16 (msb k 32 0)))))
 (gUx.ceil n (1 <<< e) <<< 6)+e
def fCz(p:gUx)(A:gjB)(E V:giA)
  (R:gwX)(i:ℕ):=
 let b:=if i%2=0 then E.b0 else E.b1
 let u:=if i/2%2=0 then E.u0 else E.u1
 let x:=if i/4%2=0 then V.b0 else V.b1
 let y:=if i/8%2=0 then V.u0 else V.u1
 let n:=(R.eval b u x y).toNat
 let d:=720*n
 let k:=gjO p.v b u p.s x y
 let c:=gjO p.v b u p.s A.r A.w
 let h:=gjN p.v b u p.s
 let z:=gjO p.v b u p.s 144503 63003+(p.base+p.aIb*(n/giF))
 let l:=144500/(A.r+V.b0)+1
 let B:=gjL h k c z d p.f l
 let P:=aR7 h z (k+c) l
 let a:=if B=0 then P else min P (gUx.ceil (P^2*(c*p.f+d)) (4*B*d))
 gUx.ceil (p.f*a) d
def restore(G:gXe)(A:gjB)(H:gXd)(E V:giA)
  (m i code c:ℕ)(wide:Bool):=
 let w:=(c >>> 8) <<< 44
 let p:=if code=0 then
   if wide then gUx.decode E V 5440 117 5821000000 354069 w
   else gUx.decode E V 7320 185 2370000000 354069 w
  else gUx.gXo E V ((code <<< 3)+(w <<< 9)) false
 let L:=if m=0 then G.low A H E i else if m=1 then gXe.flat E i else gXn H E i
 let M:=if m=0 then G.high A H E i else if m=1 then L else gXm H E
 let a:=fCz p A E V L (c%16)
 let b:=if m=1 then a else fCz p A E V M ((c >>> 4)%16)
 flt (max a b)+(flt b <<< 22)+w
def anG(G:gXe)(A:gjB)(H:gXd)
  (E V:giA)(m z:ℕ):=
 let code:=(z >>> 3)%64
 let W:=if m=0 then (width H).aEe E V else V
 let left:=restore G A H E W m (z%8) code ((z >>> 9)%16777216) false
 let right:=if code=0 then restore G A H E W m (z%8) code (z >>> 33) true else 0
 z%512+(left <<< 9)+(right <<< 69)
def parse(G:gXe)(A:gjB)(H:gXd)(V:giA)(m:ℕ):
  ℕ→ giA→ℕ→ gwS×ℕ
 | 0,_,_=>(.skip,0)
 | d+1,E,n=>
  let head:=n%4
  let adu:=n >>> 2
  if head=0 then (.skip,adu)
  else if head=3 then
   let z:=if (adu >>> 3)%64=0 then 57 else 33
   (.pay (anG G A H E V m (adu%(1 <<< z))),adu >>> z)
  else
   let w:=head==2
   let l:=parse G A H V m d (E.giS w false) adu
   let r:=parse G A H V m d (E.giS w true) l.2
   (.fork w l.1 r.1,r.2)
def grade(G:gXe)(A:gjB)(H:gXd)(W:gXk)(m n:ℕ):=
 let E:=if m=0 then W.E else if m=1 then gwW else whole H
 (parse G A H W.V m 20 E n).1
end heW
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset gXe
namespace gXk
variable{Fx Fy:gXk}{j g B U:ℕ}
def left(Fx:gXk)(n:ℕ):gXk:=
 let k:=n/4
 if n%4=0 then {Fx with V:={Fx.V with b1:=k}} else
 if n%4=1 then {Fx with V:={Fx.V with u1:=k}} else
 if n%4=2 then {Fx with E:={Fx.E with b1:=k}} else
 {Fx with E:={Fx.E with u1:=k}}
def right(Fx:gXk)(n:ℕ):gXk:=
 let k:=n/4+1
 if n%4=0 then {Fx with V:={Fx.V with b0:=k}} else
 if n%4=1 then {Fx with V:={Fx.V with u0:=k}} else
 if n%4=2 then {Fx with E:={Fx.E with b0:=k}} else
 {Fx with E:={Fx.E with u0:=k}}
theorem contains.split(n:ℕ)(h:Fx.contains j g B U):
  (Fx.left n).contains j g B U∨(Fx.right n).contains j g B U:=by
 unfold contains giA.has at *
 unfold left right
 dsimp only
 split_ifs<;>dsimp only<;>omega
end gXk
inductive gXp
 | stop
 | ticket (Fy:gXk) (G:gXe) (F:gjB) (p l r:ℕ)
 | fork (n:ℕ) (s t:gXp)
 | divide (m:ℕ) (s t:gXp)
namespace gXp
abbrev g60:=List (gjB×ℕ)
def yes(L:g60)(m:ℕ):=L.filter (fun x=>m.testBit x.2)
def no(L:g60)(m:ℕ):=L.filter (fun x=> !(m.testBit x.2))
def check(H:gXd)(L:g60)(Fx:gXk):gXp→Bool
 | .stop=>L.all fun p=>decide (Fx.irrelevant p.1 H)
 | .ticket Fy G F p l r=>
   decide (G.afH F H Fy.V Fy.E (l != 0) (heW.grade G F H Fy 0 p) (heW.grade G F H Fy 1 l) (heW.grade G F H Fy 2 r)) &&
   L.all fun x=>decide (Fx.irrelevant x.1 H ∨
    ((Fx.restrict x.1 H).adG Fy∧G.g6W x.1 F))
 | .fork n s t=>check H L (Fx.left n) s && check H L (Fx.right n) t
 | .divide n s t=>check H (yes L n) Fx s && check H (no L n) Fx t
universe v
def rules(H:gXd)(L:g60)(Fx:gXk):Prop:=
 ∀{α:Type v} {j g:ℕ} {t:ℚ} {D K S:Finset α}
  {b u:α→ℕ}{m:α→ℚ}{see:α→Bool}{wide:Bool}{A:gjB}{k:ℕ},
  (A,k)∈L→ gi5 j g t D K S b u m see→ A.covers wide D K b u m see →
  gXf H K b u m →
  Fx.contains j g (j+(∑i∈K,b i)+∑i∈S,b i) (g+(∑i∈K,u i)+∑i∈S,u i) →
  gjj wide j g t D K S b u m see
variable{H:gXd}{L:g60}{Fx:gXk}{R:gXp}
theorem rules.fork(n:ℕ)(hs:rules.{v} H L (Fx.left n))(ht:rules.{v} H L (Fx.right n)):
  rules.{v} H L Fx:=by
 intro α j g t D K S b u m see wide A k hk h hf hh hx
 exact(hx.split n).elim (hs hk h hf hh) (ht hk h hf hh)
theorem rules.divide(n:ℕ)(hs:rules.{v} H (yes L n) Fx)(ht:rules.{v} H (no L n) Fx):
  rules.{v} H L Fx:=by
 intro α j g t D K S b u m see wide A k hk h hf hh hx
 by_cases hn:n.testBit k=true
 · exact hs (List.mem_filter.mpr ⟨hk,hn⟩) h hf hh hx
 exact ht (List.mem_filter.mpr ⟨hk,by simpa using hn⟩) h hf hh hx
theorem check.sound(hc:check H L Fx R=true):rules.{v} H L Fx:=by
 induction R generalizing L Fx with
 | stop=>
  intro α j g t D K S b u m see wide A k hk h hf hh hx
  simp only[check,List.all_eq_true,decide_eq_true_eq] at hc
  exact(((gXk.real h hf hh).akE hx).1 (hc _ hk)).elim
 | ticket Fy G F p l r=>
  intro α j g t D K S b u m see wide A k hk h hf hh hx
  simp only[check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  have ha:=(gXk.real h hf hh).akE hx
  have hb:=(hc.2 _ hk).resolve_left ha.1
  have hs:=ha.2.up hb.1
  exact afH.sound hc.1 hb.2 h hf hh hs.2 hs.1
 | fork n s t ih il=>
  simp only[check,Bool.and_eq_true] at hc
  exact rules.fork n (ih hc.1) (il hc.2)
 | divide n s t ih il=>
  simp only[check,Bool.and_eq_true] at hc
  exact rules.divide n (ih hc.1) (il hc.2)
end gXp
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open Finset aaq
namespace gXl
def value(z k:ℚ)(n:ℕ):= ∑i∈range n,aum (z-i*k)
def slope(z k:ℚ)(n:ℕ):= ∑i∈range n,4*(i:ℚ)*(max 0 (z-i*k))^3
variable{z k h p q:ℚ}{n:ℕ}
theorem support(z p q:ℚ)(n:ℕ):
  value z p n≤value z q n+(q-p)*slope z p n:=by
 unfold value slope
 rw[mul_sum,←sum_add_distrib]
 apply sum_le_sum
 intro i hi
 linarith only[aEa (le_max_left 0 (z-i*p)) (z-i*q),aC4 (z-i*p)]
theorem lower(z k:ℚ)(n:ℕ):
  k*slope z k n+n*aum (z-((n-1:ℕ):ℚ)*k)≤value z k n:=by
 unfold slope value
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,sum_range_succ,Nat.cast_succ,Nat.succ_sub_one]
  cases n with
  | zero=>simp
  | succ n=>
   rw[Nat.succ_sub_one] at ih
   push_cast at ih ⊢
   have hx:=aEa (le_max_left 0 (z-(n+1:ℚ)*k)) (z-n*k)
   have hy:=aC4 (z-(n+1:ℚ)*k)
   have hp:0≤(n:ℚ)+1:=by positivity
   linarith only[ih,mul_le_mul_of_nonneg_left hx hp,congrArg (fun x:ℚ=>((n:ℚ)+1)*x) hy]
theorem lower'(z k:ℚ)(n:ℕ):k*slope z k n≤value z k n:=
 (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (aDr _))).trans (lower z k n)
theorem step(z:ℚ)(n:ℕ)(hp:p≤q)(hk:k≤p):
  p*value z p n≤q*value z q n+(q-p)^2*slope z k n:=by
 have hs:slope z p n≤ slope z k n:=by
  unfold slope
  refine sum_le_sum (fun i _=> ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  gcongr
 have hn:0≤q-p:=sub_nonneg.mpr hp
 by_cases hq:0≤q
 · linarith only[mul_le_mul_of_nonneg_left (support z p q n) hq,
    mul_le_mul_of_nonneg_left (lower' z p n) hn,mul_le_mul_of_nonneg_left hs (sq_nonneg (q-p))]
 have hx:value z q n≤value z p n:=by
  unfold value
  refine sum_le_sum fun i _=> ?_
  unfold aum
  gcongr
 have hm:0≤value z p n:=sum_nonneg fun i _=>aDr _
 have hs':0≤ slope z k n:=sum_nonneg (fun _ _=>by positivity)
 linarith only[mul_le_mul_of_nonpos_left hx (le_of_not_ge hq),mul_le_mul_of_nonneg_right hp hm,
  mul_nonneg (sq_nonneg (q-p)) hs']
theorem steps(z:ℚ)(n:ℕ)(k:ℚ)(hq:0≤q)(i:ℕ):
  k*value z k n≤(k+i*q)*value z (k+i*q) n+i*q^2*slope z k n:=by
 induction i with
 | zero=>simp
 | succ i ih=>
  have hi:k≤k+i*q:=le_add_of_nonneg_right (by positivity)
  have hj:=step z n (show k+i*q≤k+i*q+q by linarith only[hq]) hi
  rw[Nat.cast_succ,show k+((i:ℚ)+1)*q=k+i*q+q by ring]
  linarith only[ih,hj]
theorem mono(z:ℚ)(n:ℕ)(hp:p≤q):p*value z p n≤q*value z q n:=by
 by_contra! hx
 let gap:=p*value z p n-q*value z q n
 have hg:0<gap:=sub_pos.mpr hx
 obtain⟨i,hi⟩:=exists_nat_gt ((q-p)^2*slope z p n/gap)
 have ho:(0:ℚ)≤slope z p n:=sum_nonneg fun _ _=>by positivity
 have hi':0<(i:ℚ):=lt_of_le_of_lt (by positivity) hi
 have hh:=steps z n p (div_nonneg (sub_nonneg.mpr hp) hi'.le) i
 rw[mul_div_cancel₀ _ hi'.ne',add_sub_cancel] at hh
 have ht:=(div_lt_iff₀ hg).mp hi
 have he:(i:ℚ)*(i*((q-p)/i)^2*slope z p n)=(q-p)^2*slope z p n:=by field_simp
 dsimp only[gap] at ht
 linarith only[ht,mul_le_mul_of_nonneg_left hh hi'.le,he]
theorem monotone(h z:ℚ)(n:ℕ)(hp:p≤q):p*aaL h z p n≤q*aaL h z q n:=by
 unfold aaL
 rw[←mul_div_assoc,←mul_div_assoc]
 exact div_le_div_of_nonneg_right (mono z n hp) (by positivity)
end gXl
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.gXl
open Finset aaq
variable{k c d t e B A M h z:ℚ}
theorem aC7(a x:ℚ)(ha:0≤a)(hx:0≤x):
  27*a^2*(x-a)≤4*x^3:=by
 linarith only[mul_nonneg (sq_nonneg (2*x-3*a)) (show 0≤x+3*a by positivity)]
theorem rate(hk:0<k)(hc:0<c)(hd:0<d)(he:1≤e)
  (ht:0≤t)(hb:0≤B)(hs:4*B*d^2≤t*k^2*(16*d+27*c)):
  B*(e*d-k)≤t*e*(k+e*c)*(c+e*d):=by
 have he':0<e:=by linarith only[he]
 rcases le_total (e*d) k with h₀|h₀
 · exact(mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr h₀)).trans (by positivity)
 have hx:=aC7 k (e*d) hk.le (by positivity)
 have hq:k^2*(16*d+27*c)*(e*d-k)≤4*d^2*e*(k+e*c)*(c+e*d):=by
  linarith only[mul_nonneg (sq_nonneg (e*d-2*k)) (show 0≤4*k*d by positivity),
   mul_le_mul_of_nonneg_left hx hc.le,show 0≤4*d^2*e*c*(k+e*c) by positivity]
 apply le_of_mul_le_mul_left _ (show 0<4*d^2 by positivity)
 linarith only[mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h₀),
  mul_le_mul_of_nonneg_left hq ht]
theorem agx(hk:0<k)(hc:0<c)(hd:0<d)(he:1≤e)
  (ha:B*(c+d)=A)(hv:(k+c)*A≤(k+e*c)*M)
  (hs:B*(e*d-k)≤t*e*(k+e*c)*(c+e*d)):
  B-e*M/(c+e*d)≤t*c*e*(e-1):=by
 have he':0<e:=by linarith only[he]
 rw[sub_le_comm,le_div_iff₀ (by positivity:0<c+e*d)]
 apply le_of_mul_le_mul_left _ (show 0<k+e*c by positivity)
 rw[←ha] at hv
 linarith only[mul_le_mul_of_nonneg_left hv he'.le,mul_le_mul_of_nonneg_left hs
  (show 0≤c*(e-1) from mul_nonneg hc.le (sub_nonneg.mpr he))]
theorem bound(hk:0<k)(hc:0<c)(hd:0<d)(hh:0<h)(ht:0≤t)(N m:ℕ)
  (hs:4*(aaL h z (k+c) N/(c+d))*d^2≤t*k^2*(16*d+27*c)):
  gjI.Bound h k c z d N m (aaL h z (k+c) N/(c+d)) (d*t):=by
 refine⟨by positivity,?_⟩
 intro i hi _
 have he:1≤(i:ℚ):=by exact_mod_cast hi
 have hp:=rate hk hc hd he ht (div_nonneg (aDt h z (k+c) N) (by positivity)) hs
 have hv:=monotone h z N (show k+c≤k+i*c by gcongr;exact le_mul_of_one_le_left hc.le he)
 have hx:=agx hk hc hd he (div_mul_cancel₀ _ (by positivity:(c+d)≠0)) hv hp
 exact(gjI.aCU hi hc hd hh k z N).trans
  (aD5 hc hd he (by linarith only[mul_le_mul_of_nonneg_left hx hd.le]))
end aaa.aeP.gXl
end
end
