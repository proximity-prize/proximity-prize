import ProximityPrize.SubmissionLower.FixedShiftGlide19
import ProximityPrize.SubmissionLower.FixedManyScene19
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
structure Track19 where
 s:ℕ
 t:ℕ
 k:ℤ
 tax:ℕ
 tier:ℕ
structure Drift19 where
 lo:ℤ
 hi:ℕ
 u:ℕ
namespace Track19
variable(G:Track19)(A:Anchor19)
def slopeB:ℤ:=if G.tier≤1 then -86 else if G.tier=2 then -180 else 2851
def slopeU:ℤ:=if G.tier≤1 then -521 else if G.tier=2 then -100 else -1500
def point:ℤ:=if G.tier=0 then A.δ else if G.tier=1 then A.δ+630 else if G.tier=2 then A.η else A.β
def valid(V:Extent19):Prop:=
 0<V.b0∧0<V.u0∧A.tax≤G.tax∧(G.tier=0∨G.tier=2∨36≤V.b0+A.r)
instance (V:Extent19):Decidable (G.valid A V):=by unfold valid;infer_instance
def peak:LinearBill19:=⟨G.point A,200,1500,G.slopeB,G.slopeU⟩
def flat(E:Extent19)(i:ℕ):LinearBill19:=
 if i=1 then ⟨0,114,979,0,0⟩ else if i=2 then ⟨0,20,1400,0,0⟩ else ⟨nam3 E.b0 E.u0,0,0,0,0⟩
def testFlat(E:Extent19)(i:ℕ):Prop:=
 (i=1→94*E.b1≤421*E.u0)∧(i=2→421*E.u1≤94*E.b0)
instance (E:Extent19) (i:ℕ):Decidable (testFlat E i):=by unfold testFlat;infer_instance
variable(H:Drift19)(E V:Extent19)(i:ℕ)
def low:LinearBill19:=if i%4=3 then ⟨G.point A-H.hi,200,1500,G.slopeB,G.slopeU⟩ else flat E (i%4)
def high:LinearBill19:=if i<4 then ⟨G.point A+A.E-H.lo,200,1500,G.slopeB,G.slopeU⟩
 else ⟨naj2 E.b1 E.u1,0,0,0,0⟩
def lowH:LinearBill19:=if i=3 then ⟨H.lo,200,1500,0,0⟩ else flat E i
def highH:LinearBill19:=
 ⟨min H.hi (if E.u1≤31 then 19100 else if E.u1≤32 then 22900 else 24126),200,1500,0,0⟩
def width(H:Drift19):HighBand19:=⟨0,H.hi,H.u⟩
def avail(A:Anchor19)(V:Extent19):ℤ:=
 ((nag5:ℤ)-nae3 144500 63000 (V.b0+A.r) (V.u0+A.w) 0 0 0)/naa8
def prime:ShiftBill19:=
 ⟨⟨avail A V-A.C-G.k+G.tax*G.point A,G.s+(G.tax:ℤ)*200,G.t+(G.tax:ℤ)*1500,
  (G.tax:ℤ)*G.slopeB-G.s,(G.tax:ℤ)*G.slopeU-G.t⟩,G.tax,A.r,A.w⟩
def extra:ShiftBill19:=
 ⟨⟨G.k,G.s+(G.tax:ℤ)*200,G.t+(G.tax:ℤ)*1500,0,0⟩,G.tax,A.r,A.w⟩
def income(B U:ℕ):ℚ:=((naf4 200 1500 B U):ℚ)
def refund(B U:ℕ):ℚ:=((naf4 G.s G.t B U):ℚ)
variable{G A H E V i}
variable{j g B U R W:ℕ}{t q z e:ℚ}{d:ℕ}
theorem flat_ok(hc:((naa8*nam3 j g:ℕ):ℚ)≤t)
  (he:E.has j g)(hf:testFlat E i):((flat E i).eval j g B U:ℚ)≤t:=by
 apply le_trans _ hc
 rw[←Int.cast_natCast,Int.cast_le,Int.natCast_mul]
 unfold LinearBill19.eval
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 obtain⟨ha,hb,hu,hv⟩:=he
 unfold flat nam3
 split_ifs<;>dsimp only<;>unfold testFlat at hf<;>omega
theorem income_add(x y r w:ℕ):income (x+r) (y+w)=income x y+income r w:=by
 unfold income naf4
 push_cast
 ring
theorem supply{D:ℕ}{p:Prop}(h:A.accept R W z e p)(hq:G.valid A V)
  (hv:V.has B U)(hb:B+R≤335)(hu:U+W≤145)
  (hj:j≤B)(hg:g≤U):
  ((G.peak A).eval j g B U:ℚ)+e+income (B-j) (U-g)+z ≤
   ((naa8*nae2 (B+R) (U+W) D:ℕ):ℚ):=by
 have hx:(G.peak A).eval j g B U+(naa8:ℤ)*(A.Q R W+↑(200*(B-j)+1500*(U-g):ℕ)) ≤
   (naa8:ℤ)*(nae2 (B+R) (U+W) D:ℤ):=by
  unfold LinearBill19.eval
  rw[←mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₂:=h.second
  have h₃:=h.third
  have h₄:=hq.2.2.2
  have h₅:=h.small
  have h₆:=hv.1
  unfold peak slopeB slopeU point nae2
  unfold Anchor19.Q at *
  dsimp only
  split_ifs<;>(try dsimp only)<;>omega
 have hy:=Int.cast_le (R:=ℚ) |>.mpr hx
 simp only[Int.cast_add,Int.cast_natCast,Int.cast_mul] at hy
 rw[Nat.cast_mul]
 unfold income naf4
 rw[Nat.cast_mul]
 linarith only[h.first,hy]
end Track19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace Track19
structure Subject(G:Track19) (A:Anchor19) (H:Drift19) (j g B U:ℕ)
  (t e z:ℚ):Prop where
 first:Item19 j g t
 width:j+(H.u+2)/3≤B
 weight:g+H.u≤U
 law:U-g≤3*(B-j)
 slack:g-j+(U-g-(B-j))≤81
 top:e≤((A.E*naa8:ℕ):ℚ)
 base:0≤e
 left:H.lo*(naa8:ℚ)≤z
 right:z≤H.hi*(naa8:ℚ)
 total:((G.peak A).eval j g B U:ℚ)+e≤t+z
variable(G:Track19)(A:Anchor19)(H:Drift19)(V E:Extent19)
def eligible:Prop:=
 let x:=if G.tier<3 then V.b1 else V.b0
 let y:=((Track19.width H).window E V).u1
 E.b0≤E.b1∧E.u0≤E.u1∧E.b0+(H.u+2)/3≤V.b1∧E.u0+H.u≤V.u1 ∧
 E.u0≤3*E.b1∧E.u0≤E.b1+81∧4939≤35*E.b1+118*E.u1 ∧
 E.u0-E.b1+(V.u0-E.u1-(V.b1-E.b0))≤81∧V.u0≤3*(V.b1-E.b0)+E.u1 ∧
 nam3 E.b0 E.u0≤naj2 E.b1 E.u1 ∧
 G.point A+200*(E.b0:ℤ)+1500*(E.u0:ℤ)+G.slopeB*x+G.slopeU*y ≤
  (naj2 E.b1 E.u1:ℤ)+H.hi
instance:Decidable (G.eligible A H V E):=by unfold eligible;dsimp only;infer_instance
variable{G A H V E}{j g B U:ℕ}{t e z:ℚ}
theorem Subject.window(h:G.Subject A H j g B U t e z)(hv:V.has B U)
  (he:E.has j g):((Track19.width H).window E V).has B U:=by
 have hb:=h.width
 have hu:=h.weight
 have hx:=h.law
 have hd:=h.slack
 unfold HighBand19.window Track19.width Extent19.has at *
 dsimp only
 exact⟨by omega,hv.2.1,by omega,by clear * - hv he hb hu hx hd; omega⟩
theorem Subject.eligible(h:G.Subject A H j g B U t e z)
  (hv:V.has B U)(he:E.has j g):G.eligible A H V E:=by
 have hh:=h.first.cap.trans (Nat.cast_le.mpr
  (Nat.mul_le_mul_left naa8 (naj2.mono he.2.1 he.2.2.2)))
 have hz:=Nat.le_of_mul_le_mul_left (Nat.cast_le.mp (h.first.low.trans hh))
  (show 0<naa8 by decide)
 have hj:(G.peak A).eval j g B U≤(naa8:ℤ)*((naj2 E.b1 E.u1:ℤ)+H.hi):=by
  rw[←Int.cast_le (R:=ℚ),Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast]
  rw[Nat.cast_mul] at hh
  linarith only[hh,h.total,h.base,h.right]
 unfold LinearBill19.eval at hj
 have hp:=le_of_mul_le_mul_left hj (show(0:ℤ)<naa8 by decide)
 have hw:=(h.window hv he).2.2.2
 have hb:=h.width
 have hu:=h.weight
 have hq:=h.law
 have hd:=h.slack
 have hline:=h.first.line
 have hg:=h.first.ux
 obtain⟨ha,hb',hi,hk⟩:=hv
 obtain⟨hc,hd',hr,ht'⟩:=he
 refine⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by clear * - hb hu hq hd hb' hi hc ht'; omega,
  by unfold nam3 at *;clear * - hz hb hu hd hline hc hr; omega,?_⟩
 unfold peak at hp
 dsimp only at hp ⊢
 unfold slopeB slopeU at *
 split_ifs at *<;>omega
theorem Subject.edge{i:ℕ}(h:G.Subject A H j g B U t e z)(he:E.has j g)
  (ht:testFlat E (i%4)):
  ((G.low A H E i).eval j g B U:ℚ)≤t ∧
  ((G.peak A).eval j g B U:ℚ)+e-z≤((G.high A H E i).eval j g B U:ℚ):=by
 constructor
 · unfold low
   split
   · have hz:=h.total
     unfold peak LinearBill19.eval at hz
     unfold LinearBill19.eval
     dsimp only at *
     push_cast at hz ⊢
     linarith only[hz,h.base,h.right]
   exact flat_ok h.first.low he ht
 unfold high
 split
 · unfold peak LinearBill19.eval
   dsimp only
   have hz:=h.top
   push_cast at hz ⊢
   linarith only[hz,h.left]
 have hh:=h.first.cap.trans (Nat.cast_le.mpr
  (Nat.mul_le_mul_left naa8 (naj2.mono he.2.1 he.2.2.2)))
 unfold LinearBill19.eval
 dsimp only
 push_cast at hh ⊢
 have hz:=h.total
 unfold LinearBill19.eval at hz
 push_cast at hz
 linarith only[hz,hh]
end Track19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace Glide19
def ceil(a b:ℕ):=(a+b-1)/b
def prize(d:ℕ):=max (118093*18002) (ceil (75521*76061*(64013+380*d)) 250000+21000000)
def chart(s v b u r:ℕ):=prize (max (if r=1 then 108 else 0)
 (max (ceil (500*b) (s*r)) (ceil (500*u) (v*r))))
def amount(s v:ℕ):=
 let scale:=fun f x y=>max (ceil (f*x*x) (s*s)) (ceil (f*y*y) (v*v))
 let d:=max 108 (max (ceil (500*97) s) (ceil (500*50) v))
 let r:=max d (max (ceil (500*(s/2+1)) s) (ceil (500*((v+1)/2+3)) v))
 let a:=max (chart s v 97 50 1) (scale 3840504244 192 97)
 min (if r≤330 then min a (prize r) else a)
  (min (max (chart s v 141 74 2) (scale 2993578986 282 151))
   (max (chart s v 184 94 3) (scale 2364933434 366 185)))
def value(a:ℕ):=(a >>> 6) <<< (a%64)
def decode(E V:Extent19)(s v f o x:ℕ):Glide19:=
 let p:=value ((x >>> 44)%32768)
 let q:=f*(s*v*6*f)
 let k:=netM18 v E.b1 E.u1 s V.b1 V.u1
 let a:=o*netM18 v E.b1 E.u1 s 144503 63003*max (144503*20*v) (63003*s)
 let c:=if (x >>> 59)%2=0 then 4320 else 8640
 let d:=if (x >>> 59)%2=0 then 3 else 1
 ⟨s,v,f,o,value (x%4194304),value ((x >>> 22)%4194304),p,
  ceil (p*p*q+a*(c+d*k*f)) (2*p*q),ceil (a*(c*naa8)) (2*p*q)⟩
def strip(E V:Extent19)(i:ℕ)(w:Bool):Glide19:=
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
  decode E V (20*s) v (amount s v) 118023 x
variable{p:Glide19}{E V:Extent19}{wide:Bool}{j g B U:ℕ}
def primary(p:Glide19)(E:Extent19)(wide:Bool):Prop:=
 na2z p.s p.v p.f p.rate wide∨na0i E.b1 E.u1 p.s p.v p.f p.rate ∨
  (p.rate=118023∧40*(E.b1-1)≤p.s∧2*E.u1≤p.v+5 ∧
   (p.f=118023^2∨E.b1≤251∧p.f=7766500000))
instance:Decidable (p.primary E wide):=by unfold primary;infer_instance
theorem primary.ticket(h:p.primary E wide)(he:E.has j g)
  (hp:nae3 540 235 j g 0 0 0≤187475410)(hs:33*p.v≤p.s):
  naF7 j g p.s p.v p.f p.rate wide:=by
 obtain⟨_,hb,_,hu⟩:=he
 rcases h with hw|hc|⟨hr,hb',hu',hf⟩
 · exact .inr ⟨hp,.inl hw⟩
 · obtain⟨hr,hg,he,hb',hu',hB⟩:=hc
   exact .inr ⟨hp,.inr ⟨hr,hb.trans hg,he,by omega,by clear * - hu hu'; omega,hB⟩⟩
 · refine .inl ⟨hr,by clear * - hb hb' hf; omega,hs,by omega,?_⟩
   exact hf.imp_right fun h=>⟨hb.trans h.1,h.2,.inr hp⟩
def modest(p:Glide19)(E:Extent19):Prop:=
 p.rate=118023∧40*(E.b1-1)≤p.s∧2*E.u1≤p.v+5 ∧
  (p.f=118023^2∨(E.b1≤251∧p.f=7766500000∧0<E.b0∧0<E.u0 ∧
   naY9 E.b0 E.u0=true))
instance:Decidable (p.modest E):=by unfold modest;infer_instance
theorem modest.ticket(h:p.modest E)(he:E.has j g)(hs:33*p.v≤p.s)(wide:Bool):
  naF7 j g p.s p.v p.f p.rate wide:=by
 obtain⟨hR,hS,hV,hF⟩:=h
 obtain⟨hb,hb₁,hu,hu₁⟩:=he
 refine .inl ⟨hR,by omega,hs,by clear * - hV hu₁; omega,?_⟩
 rcases hF with hf|⟨h₁,h₂,h₃,h₄,h₅⟩
 · exact .inl hf
 refine .inr ⟨hb₁.trans h₁,h₂,.inl ?_⟩
 unfold naY9 at *
 rw[decide_eq_true_eq,nal6 (h₃.trans_le hb) (h₄.trans_le hu)]
 rw[decide_eq_true_eq,nal6 h₃ h₄] at h₅
 exact(naR7 _ _ _ _ _ _ hb hu).trans h₅
end Glide19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace Track19
variable{j g B U r w i:ℕ}{p:Glide19}{E V:Extent19}{G:Track19}{A:Anchor19}
def coin(G:Track19)(A:Anchor19)(p:Glide19)(V:Extent19)(L₀:LinearBill19)
  (j g:ℕ):Prop:=
 let n:=L₀.eval j g V.b0 V.u0
 let k:=netM18 p.v j g p.s V.b0 V.u0
 let c:=netM18 p.v j g p.s A.r A.w
 let y:=netM18 p.v j g p.s 144503 63003
 let h:=netH18 p.v j g p.s
 let a:=naf4 G.s G.t j g
 let m:=netM18 p.v j g p.s V.b1 V.u1
 let z:=y+(p.base+p.grad*(n.toNat/naa8))
 0<n∧n.toNat/naa8*naa8=n.toNat∧m*p.slope≤a+k*p.slope ∧
 naY8 h k c z (720*n.toNat) p.f (144500/(A.r+V.b0)+1) (a+k*p.slope-m*p.slope) p.slope
instance {L₀:LinearBill19}:Decidable (G.coin A p V L₀ j g):=by unfold coin;dsimp only;infer_instance
structure Token(G:Track19) (A:Anchor19) (p:Glide19) (V:Extent19) (L₀:LinearBill19)
  (j g:ℕ):Prop where
 pos:0<L₀.eval j g V.b0 V.u0
 chord:Chord19 (naE2 p.v j g p.s) (nad6 p.v j g p.s V.b0 V.u0)
  (nad6 p.v j g p.s A.r A.w)
  (nad6 p.v j g p.s 144503 63003+ShiftBill19.line p.base p.grad (L₀.eval j g V.b0 V.u0))
  ((720/p.f)*(L₀.eval j g V.b0 V.u0)) (144500/(A.r+V.b0)+1) V.b1
  (nad6 p.v j g p.s V.b1 V.u1) (G.refund j g) p.slope
variable{L₀:LinearBill19}
theorem coin.sound(h:G.coin A p V L₀ j g)(hs:33*p.v≤p.s):
  G.Token A p V L₀ j g:=by
 obtain⟨hn,hr,ha,hp⟩:=h
 have hi:=hp.sound V.b1
 have eq:(((L₀.eval j g V.b0 V.u0).toNat/naa8:ℕ):ℚ) =
   ((L₀.eval j g V.b0 V.u0):ℚ)/naa8:=by
  rw[eq_div_iff (show(naa8:ℚ)≠0 by norm_num[naa8]),←Nat.cast_mul,hr,ShiftBill19.of_nat hn.le]
 rw[Nat.cast_mul,ShiftBill19.of_nat hn.le,Nat.cast_ofNat,
  Nat.cast_add,Nat.cast_add,Nat.cast_mul,eq,Nat.cast_sub ha,Nat.cast_add,
  Nat.cast_mul,Nat.cast_mul,naX1 hs,nag6 hs,nag6 hs,nag6 hs,nag6 hs] at hi
 obtain⟨a,ha₀,h'a⟩:=hi.bound
 refine⟨hn,hi.pos,?_,a,?_,?_⟩
 · rw[div_mul_eq_mul_div];exact hi.fee
 · rw[div_mul_eq_mul_div];exact ha₀
 unfold refund
 linarith only[h'a]
theorem Token.axis{a b c d:ℕ}{x y:ℚ}(h:G.Token A p V L₀ a b)
  (h':G.Token A p V L₀ c d)(hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d):G.Token A p V L₀ j g:=by
 have aux (v:ℚ):v=x*v+y*v:=by rw[←add_mul,hs,one_mul]
 have he:=L₀.combine hs ha hb (aux V.b0) (aux V.u0)
 have h₀:=Int.cast_pos (R:=ℚ) |>.mpr h.pos
 have h₁:=Int.cast_pos (R:=ℚ) |>.mpr h'.pos
 have same (B U:ℕ):nad6 p.v j g p.s B U =
   x*nad6 p.v a b p.s B U+y*nad6 p.v c d p.s B U:=by
  unfold nad6
  dsimp only
  rw[ha,hb];ring
 constructor
 · apply Int.cast_pos (R:=ℚ) |>.mp
   rw[he]
   rcases hx.eq_or_lt with hh|hh
   · subst x;rw[zero_add] at hs
     simpa[hs] using h₁
   exact add_pos_of_pos_of_nonneg (mul_pos hh h₀) (mul_nonneg hy h₁.le)
 refine h.chord.mix h'.chord hx hy hs ?_ (same ..) (same ..) ?_ ?_ (same ..) ?_
 · unfold naE2;dsimp only;rw[ha,hb];ring
 · unfold ShiftBill19.line
   rw[same,he]
   linear_combination aux p.base
 · rw[he];ring
 unfold refund naf4
 push_cast
 rw[ha,hb];exact le_of_eq (by ring)
open ShiftBill19 OnePlan19
def small(G:Track19)(A:Anchor19)(V E:Extent19)(p:Glide19)(i:ℕ):Prop:=
 let k:=netM18 p.v E.b1 E.u1 p.s V.b1 V.u1
 let y:=netM18 p.v E.b1 E.u1 p.s 144503 63003
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 0<p.v∧33*p.v≤p.s∧0<p.f∧0<p.rate∧0<p.base ∧
  assures p.pivot p.base p.grad (p.rate*y*a) k p.f q∧p.modest E∧testFlat E i ∧
  vertices E (G.coin A p V (flat E i))
instance:Decidable (G.small A V E p i):=by unfold small;dsimp only;infer_instance
theorem small.sound{t:ℚ}(h:G.small A V E p i)(hF:Frugal19 j g t)
  (he:E.has j g)(hv':V.has B U)(hmin:0<V.b0)(hb₀:A.r≤r)(hu₀:A.w≤w)
  (wide:Bool):nag3 wide j g B U r w t (G.refund j g):=by
 obtain⟨hv,hs,hf,hr,her,hm,ht,ht',h₁,h₂,h₃,h₄⟩:=h
 have hn':vertices E (G.Token A p V (flat E i)):=
  ⟨h₁.sound hs,h₂.sound hs,h₃.sound hs,h₄.sound hs⟩
 have h₀:=hn'.all (fun hu hw=>Token.axis hu hw) he
 let n:=((flat E i).eval j g V.b0 V.u0).toNat
 have hn:(n:ℚ)=((flat E i).eval j g V.b0 V.u0:ℚ):=of_nat h₀.pos.le
 have hl:0<n:=by have:=h₀.pos;unfold n;omega
 have hc':=h₀.chord
 rw[←hn] at hc'
 refine⟨n,p.s,p.v,p.f,p.rate,line p.base p.grad n,hn.le.trans (flat_ok hF.low he ht'),ht.ticket he hs wide,?_⟩
 intro box l hg
 obtain⟨hb,hb',hw,hw'⟩:=hv'
 have hd:144500/(r+B)≤144500/(A.r+V.b0):=
  Nat.div_le_div_left (Nat.add_le_add hb₀ hb) (by omega)
 have hc:=(hc'.weaken (nad6.grow hs le_rfl le_rfl hb hw)
  (nad6.grow hs le_rfl le_rfl hb' hw') (Nat.succ_le_succ hd) hb').forward
  (nad6.grow hs le_rfl le_rfl hb₀ hu₀) le_rfl le_rfl le_rfl
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by clear * - hv hs; omega) hv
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
 · have heps:(0:ℚ)<line p.base p.grad n:=by unfold line;positivity
   refine⟨heps,(a:ℚ)/q,ha,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (horizontalI hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact verticalI hq h₂
   rw[hg.mixed_eq,hg.mixed_eq,←nag6 hs,←nag6 hs]
   apply nbh9 hf hq
   have hg₁:=netM18.grow hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
   have hg₂:=netM18.grow hs he.2.1 he.2.2.2 hb' hw'
   have hv₁:=hm.sound n
   rw[Nat.cast_mul,Nat.cast_mul] at hv₁
   refine le_trans ?_ hv₁
   gcongr
 rw[hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq]
 intro J
 exact hc.valid
end Track19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace LinearBill19
def atLeast(d:ℤ)(b u:ℕ):ℤ:=if 0≤d then d*b else d*u
theorem atLeast.sound{d:ℤ}{b u j:ℕ}(h:b≤j)(h':j≤u):atLeast d b u≤d*j:=by
 unfold atLeast
 split
 · exact mul_le_mul_of_nonneg_left (by omega) ‹_›
 exact mul_le_mul_of_nonpos_left (by omega) (by omega)
def ordered(P Q:LinearBill19)(E V:Extent19):Prop:=
 0≤Q.offset-P.offset+atLeast (Q.b-P.b) E.b0 E.b1+atLeast (Q.u-P.u) E.u0 E.u1 +
  atLeast (Q.x-P.x) V.b0 V.b1+atLeast (Q.y-P.y) V.u0 V.u1
variable{P Q:LinearBill19}{E V:Extent19}
instance:Decidable (P.ordered Q E V):=by unfold ordered;infer_instance
theorem ordered.sound{j g B U:ℕ}(h:P.ordered Q E V)(he:E.has j g)(hv:V.has B U):
  (P.eval j g B U:ℚ)≤Q.eval j g B U:=by
 rw[Int.cast_le]
 unfold eval
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 unfold ordered at h
 have h₁:=atLeast.sound (d:=Q.b-P.b) he.1 he.2.1
 have h₂:=atLeast.sound (d:=Q.u-P.u) he.2.2.1 he.2.2.2
 have h₃:=atLeast.sound (d:=Q.x-P.x) hv.1 hv.2.1
 have h₄:=atLeast.sound (d:=Q.y-P.y) hv.2.2.1 hv.2.2.2
 linarith only[h,h₁,h₂,h₃,h₄]
end LinearBill19
namespace Track19
variable(G:Track19)(A:Anchor19)(H:Drift19)(V E:Extent19)
variable{j g B U R W i:ℕ}{t e z:ℚ}{pay wide:Bool}
def dec(a:ℕ)(wide:Bool):Prop:=
 let F:=(width H).window E V
 let p:=Glide19.strip E F a wide
 p.primary E wide∧(G.prime A F).glide E F p (G.low A H E (a%8)) (G.high A H E (a%8))
instance (a:ℕ):Decidable (G.dec A H V E a wide):=by unfold dec;dsimp only;infer_instance
def collect(a:ℕ):Prop:=
 let F:=(width H).window E V
 testFlat E ((a%8)%4)∧(G.low A H E (a%8)).ordered (G.high A H E (a%8)) E F ∧
  G.dec A H V E a false∧(if (a >>> 3)%64=0 then G.dec A H V E a true else True)
instance (a:ℕ):Decidable (G.collect A H V E a):=by unfold collect;dsimp only;infer_instance
def audit(G:Track19)(A:Anchor19)(H:Drift19)(V E:Extent19)(pay:Bool):Grade19→Bool
 | .skip=> !decide (G.eligible A H V E)
 | .pay a=>pay && decide (G.collect A H V E a)
 | .fork u l r=>G.audit A H V (E.chop u false) pay l && G.audit A H V (E.chop u true) pay r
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
 have eq:Glide19.strip E ((width H).window E V) a true =
   Glide19.strip E ((width H).window E V) a false:=by
  unfold Glide19.strip
  dsimp only
  rw[if_neg he,if_neg he]
 rw[eq]
 refine⟨?_,hp.2⟩
 rcases hp.1 with hf|other
 · have hu:=hf.1
   unfold Glide19.strip at hu
   dsimp only at hu
   rw[if_neg he] at hu
   split at hu<;>change (118023:ℕ)=354069 at hu<;>omega
 exact .inr other
def Offered(G:Track19)(A:Anchor19)(j g B U R W:ℕ)(t e z:ℚ)(wide:Bool):Prop:=
 ∃(F:Extent19) (μ:ℚ),F.has B U∧0<F.b0∧0<F.u0 ∧
  nag3 wide j g B U R W t μ ∧
  μ+G.tax*(((G.peak A).eval j g B U:ℚ)+e-z)≤((G.prime A F).fee.eval j g B U:ℚ)
theorem audit.sound{s:Grade19}(h:G.audit A H V E pay s=true)
  (hp:G.Subject A H j g B U t e z)(hv:V.has B U)(he:E.has j g)
  (hz:G.valid A V)(hr:A.r≤R)(hw:A.w≤W):
  pay=true∧ ∀wide,G.Offered A j g B U R W t e z wide:=by
 induction s generalizing E with
 | skip=>
  have h':=hp.eligible hv he
  simp[audit,h'] at h
 | pay a=>
  simp only[audit,Bool.and_eq_true,decide_eq_true_eq] at h
  have hV:=hp.window hv he
  have hx:0<((width H).window E V).b0:=hz.1.trans_le (le_max_left _ _)
  have hy:0<((width H).window E V).u0:=hz.2.1.trans_le (le_max_left _ _)
  refine⟨h.1,fun wide=> ?_⟩
  have hq:=h.2.take wide
  have hm:=hp.edge (i:=a%8) he h.2.1
  have hm':=h.2.2.1.sound he hV
  have ht:=hq.1.ticket he (hp.first.pocket.upper hp.first.us hp.first.ux) hq.2.2.1
  obtain⟨μ,hμ,hpaid⟩:=hq.2.sound he hV hx hr hw (le_min hm.1 hm') (min_le_right ..)
    (see:=false) (.inl ht)
  refine⟨_,μ,hV,hx,hy,(hpaid.raise (min_le_left ..)).simple,?_⟩
  have hn:=le_min (show((G.peak A).eval j g B U:ℚ)+e-z≤t from by linarith only[hp.total]) hm.2
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))) hμ
 | fork u _ _ hl hr'=>
  simp only[audit,Bool.and_eq_true] at h
  rcases he.chop u with hx|hx
  · exact hl h.1 hx
  exact hr' h.2 hx
end Track19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace Track19
variable{G:Track19}{A:Anchor19}{H:Drift19}{E V:Extent19}
 {p:Glide19}{j g B U R W i:ℕ}{t:ℚ}{s:Grade19}
def baseCheck(G:Track19)(A:Anchor19)(V E:Extent19):Grade19→Bool
 | .skip=>decide E.openLow
 | .pay a=>decide (G.small A V E (Glide19.strip E V a false) (a%8))
 | .fork u l r=>G.baseCheck A V (E.chop u false) l && G.baseCheck A V (E.chop u true) r
theorem baseCheck.sound(h:G.baseCheck A V E s=true)
  (hp:Frugal19 j g t)(hv:V.has B U)(he:E.has j g)
  (hz:G.valid A V)(hr:A.r≤R)(hw:A.w≤W)(wide:Bool):
  nag3 wide j g B U R W t (G.refund j g):=by
 induction s generalizing E with
 | skip=>
  simp[baseCheck,hp.not_open he] at h
 | pay a=>
  simp only[baseCheck,decide_eq_true_eq] at h
  exact h.sound hp he hv hz.1 hr hw wide
 | fork u _ _ hl hr'=>
  simp only[baseCheck,Bool.and_eq_true] at h
  rcases he.chop u with hx|hx
  · exact hl h.1 hx
  exact hr' h.2 hx
def upgrade(G:Track19)(A:Anchor19)(H:Drift19)(V E:Extent19)
  (p:Glide19)(i:ℕ):Prop:=
 p.modest E∧testFlat E i∧(G.extra A).glide E V p (lowH H E i) (highH H E)
instance:Decidable (G.upgrade A H V E p i):=by unfold upgrade;infer_instance
def overCheck(G:Track19)(A:Anchor19)(H:Drift19)(V E:Extent19):Grade19→Bool
 | .skip=>decide E.openLow
 | .pay a=>decide (G.upgrade A H V E (Glide19.strip E V a false) (a%8))
 | .fork u l r=>G.overCheck A H V (E.chop u false) l && G.overCheck A H V (E.chop u true) r
def Over(H:Drift19)(j g:ℕ)(t:ℚ):Prop:=
 H.u≤g∧H.lo*(naa8:ℚ)≤t-income j g∧t-income j g≤H.hi*(naa8:ℚ)
theorem overCheck.sound(h:G.overCheck A H V E s=true)
  (hp:Frugal19 j g t)(hv:V.has B U)(he:E.has j g)
  (hz:G.valid A V)(hr:A.r≤R)(hw:A.w≤W)(wide:Bool)
  (hh:Over H j g t)(ht:t≤((naa8*nau9 j g:ℕ):ℚ)):
  ∃μ,μ+G.tax*(t-income j g)≤G.refund j g+G.k*(naa8:ℚ) ∧
   nag3 wide j g B U R W t μ:=by
 induction s generalizing E with
 | skip=>
  simp[overCheck,hp.not_open he] at h
 | pay a=>
  simp only[overCheck,decide_eq_true_eq] at h
  have hT:=h.1.ticket he h.2.2.2.1 wide
  have hl:((lowH H E (a%8)).eval j g B U:ℚ)≤t:=by
   unfold lowH
   split
   · have ha:=hh.2.1
     unfold income naf4 at ha
     unfold LinearBill19.eval
     dsimp only
     push_cast at ha ⊢
     linarith only[ha]
   exact flat_ok hp.low he h.2.1
  have hu:t≤((highH H E).eval j g B U:ℚ):=by
   let w:=if E.u1≤31 then 19100 else if E.u1≤32 then 22900 else 24126
   have ht₀:t≤((naa8*(200*j+1500*g+w):ℕ):ℚ):=by
    refine ht.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ ?_))
    have hx:=he.2.2.2
    unfold nau9 w
    split_ifs<;>omega
   have ht₁:=hh.2.2
   unfold income naf4 at ht₁
   unfold highH LinearBill19.eval
   dsimp only
   have km:(min (H.hi:ℤ) (if E.u1≤31 then 19100 else if E.u1≤32 then 22900 else 24126))=((min H.hi w:ℕ):ℤ):=by
    unfold w;split_ifs<;>omega
   rw[km]
   change t≤((↑naa8*((↑(min H.hi w:ℕ):ℤ)+200*j+1500*g+0*B+0*U):ℤ):ℚ)
   cases le_total H.hi w with
   | inl h=>rw[min_eq_left h];push_cast at ht₁ ⊢;linarith only[ht₁]
   | inr h=>rw[min_eq_right h];push_cast at ht₀ ⊢;linarith only[ht₀]
  obtain⟨μ,hμ,hp⟩:=h.2.2.sound he hv hz.1 hr hw hl hu (see:=false) (.inl hT)
  refine⟨μ,?_,hp.simple⟩
  unfold extra LinearBill19.eval at hμ
  unfold income refund naf4
  dsimp only at hμ
  push_cast at hμ ⊢
  linarith only[hμ]
 | fork u _ _ hl hr'=>
  simp only[overCheck,Bool.and_eq_true] at h
  rcases he.chop u with hx|hx
  · exact hl h.1 hx
  exact hr' h.2 hx
end Track19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace Glide19
def solar(E V:Extent19)(i:ℕ)(wide:Bool):Glide19:=
 let code:=(i >>> 3)%64
 if code<49 then strip E V i wide
 else
  let v:=([86,88,90,92,94,85,87,89,91,93]:List ℕ).getD (code-49) 84
  let a:=max 188 (max (ceil (33*v) 20) (2*(E.b1-1)))
  decode E V (20*a) v (amount a v) 118023 (i >>> 9)
theorem solar.other{E V:Extent19}{i:ℕ}(h:(i >>> 3)%64≠0):
  solar E V i true=solar E V i false∧(solar E V i false).rate=118023:=by
 unfold solar
 dsimp only
 split
 · unfold strip
   dsimp only
   rw[if_neg h,if_neg h]
   split<;>exact⟨rfl,rfl⟩
 exact⟨rfl,rfl⟩
end Glide19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace Track19
variable(G:Track19)(A:Anchor19)(H:Drift19)(V E:Extent19)
variable{j g B U R W i:ℕ}{t e z:ℚ}{pay wide:Bool}
def decP(a:ℕ)(wide:Bool):Prop:=
 let F:=(width H).window E V
 let p:=Glide19.solar E F a wide
 p.primary E wide∧(G.prime A F).glide E F p (G.low A H E (a%8)) (G.high A H E (a%8))
instance (a:ℕ):Decidable (G.decP A H V E a wide):=by unfold decP;dsimp only;infer_instance
def collectP(a:ℕ):Prop:=
 let F:=(width H).window E V
 testFlat E ((a%8)%4)∧(G.low A H E (a%8)).ordered (G.high A H E (a%8)) E F ∧
  G.decP A H V E a false∧(if (a >>> 3)%64=0 then G.decP A H V E a true else True)
instance (a:ℕ):Decidable (G.collectP A H V E a):=by unfold collectP;dsimp only;infer_instance
def auditP(G:Track19)(A:Anchor19)(H:Drift19)(V E:Extent19)(pay:Bool):Grade19→Bool
 | .skip=> !decide (G.eligible A H V E)
 | .pay a=>pay && decide (G.collectP A H V E a)
 | .fork u l r=>G.auditP A H V (E.chop u false) pay l && G.auditP A H V (E.chop u true) pay r
variable{G A H V E}
theorem collectP.take{a:ℕ}(h:G.collectP A H V E a)(wide:Bool):G.decP A H V E a wide:=by
 obtain⟨_,_,hp,hq⟩:=h
 cases wide
 · exact hp
 split at hq
 · exact hq
 rename_i he
 unfold decP at *
 dsimp only at *
 obtain⟨eq,hr⟩:=Glide19.solar.other (E:=E) (V:=(width H).window E V) he
 rw[eq]
 refine⟨?_,hp.2⟩
 rcases hp.1 with hf|other
 · have hu:=hf.1
   rw[hr] at hu
   cases hu
 exact .inr other
theorem auditP.sound{s:Grade19}(h:G.auditP A H V E pay s=true)
  (hp:G.Subject A H j g B U t e z)(hv:V.has B U)(he:E.has j g)
  (hz:G.valid A V)(hr:A.r≤R)(hw:A.w≤W):
  pay=true∧ ∀wide,G.Offered A j g B U R W t e z wide:=by
 induction s generalizing E with
 | skip=>
  have h':=hp.eligible hv he
  simp[auditP,h'] at h
 | pay a=>
  simp only[auditP,Bool.and_eq_true,decide_eq_true_eq] at h
  have hV:=hp.window hv he
  have hx:0<((width H).window E V).b0:=hz.1.trans_le (le_max_left _ _)
  have hy:0<((width H).window E V).u0:=hz.2.1.trans_le (le_max_left _ _)
  refine⟨h.1,fun wide=> ?_⟩
  have hq:=h.2.take wide
  have hm:=hp.edge (i:=a%8) he h.2.1
  have hm':=h.2.2.1.sound he hV
  have ht:=hq.1.ticket he (hp.first.pocket.upper hp.first.us hp.first.ux) hq.2.2.1
  obtain⟨μ,hμ,hpaid⟩:=hq.2.sound he hV hx hr hw (le_min hm.1 hm') (min_le_right ..)
    (see:=false) (.inl ht)
  refine⟨_,μ,hV,hx,hy,(hpaid.raise (min_le_left ..)).simple,?_⟩
  have hn:=le_min (show((G.peak A).eval j g B U:ℚ)+e-z≤t from by linarith only[hp.total]) hm.2
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))) hμ
 | fork u _ _ hl hr'=>
  simp only[auditP,Bool.and_eq_true] at h
  rcases he.chop u with hx|hx
  · exact hl h.1 hx
  exact hr' h.2 hx
end Track19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace Track19
/-- Several front estimates may fund one common estimate for the remaining factors.
An increase in the reserved mass can be used to pay the difference between two tariffs. -/
def pools(G:Track19)(A F:Anchor19):Prop:=
 let d:=G.point A-G.point F
 F.r≤A.r∧F.w≤A.w∧0≤d ∧
  A.C≤F.C+G.tax*d ∧
  A.C+(A.tax:ℤ)*A.E≤F.C+(G.tax:ℤ)*(d+A.E) ∧
  A.C+(A.tax:ℤ)*A.E≤F.C+(G.tax:ℤ)*F.E
variable{G:Track19}{A F:Anchor19}{p:Prop}{V:Extent19}
 {R W j g B U D:ℕ}{e z:ℚ}
instance:Decidable (G.pools A F):=by unfold pools;dsimp only;infer_instance
theorem pools.step(h:G.pools A F)(h₁:0≤e)(h₂:e≤((A.E*naa8:ℕ):ℚ)):
  ∃e':ℚ,0≤e'∧e'≤((F.E*naa8:ℕ):ℚ) ∧
  e'≤e+((G.point A:ℚ)-G.point F)*naa8 ∧
  (A.C:ℚ)*naa8+A.tax*e≤(F.C:ℚ)*naa8+G.tax*e':=by
 obtain⟨_,_,hd,hx,hy,hz⟩:=h
 have hd':=Int.cast_nonneg (R:=ℚ) hd
 rw[Int.cast_sub] at hd'
 have hx':=Int.cast_le (R:=ℚ) |>.mpr hx
 have hy':=Int.cast_le (R:=ℚ) |>.mpr hy
 have hz':=Int.cast_le (R:=ℚ) |>.mpr hz
 simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast] at hx' hy' hz'
 have hp:=Nat.cast_nonneg (α:=ℚ) naa8
 have hu:=mul_le_mul_of_nonneg_right hx' hp
 have hv:=mul_le_mul_of_nonneg_right hy' hp
 have hw:=mul_le_mul_of_nonneg_right hz' hp
 rw[Nat.cast_mul] at h₂
 let w:=e+((G.point A:ℚ)-G.point F)*naa8
 refine⟨min w ((F.E*naa8:ℕ):ℚ),
  le_min (add_nonneg h₁ (mul_nonneg hd' hp)) (Nat.cast_nonneg _),min_le_right ..,min_le_left ..,?_⟩
 rcases le_total w ((F.E*naa8:ℕ):ℚ) with hw'|hw'
 · rw[min_eq_left hw']
   unfold w
   rcases le_total (A.tax:ℚ) G.tax with he|he
   · linarith only[hu,mul_le_mul_of_nonneg_right he h₁]
   linarith only[hv,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr he)]
 rw[min_eq_right hw',Nat.cast_mul]
 linarith only[hw,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℚ) A.tax)]
theorem pools.apply(h:G.pools A F)(ha:A.accept R W z e p)
  (hv:V.has B U)(hg:G.valid F V)(hB:B+R≤335)(hU:U+W≤145)
  (hj:j≤B)(hu:g≤U)(D:ℕ):
  ∃e':ℚ,0≤e'∧e'≤ ((F.E*naa8:ℕ):ℚ) ∧
   (A.C:ℚ)*naa8+A.tax*e≤(F.C:ℚ)*naa8+G.tax*e' ∧
   ((G.peak F).eval j g B U:ℚ)+e'+income (B-j) (U-g)+z ≤
    ((naa8*nae2 (B+R) (U+W) D:ℕ):ℚ):=by
 let G':Track19:={G with tax:=A.tax}
 have hG:G'.valid A V:=by
  refine⟨hg.1,hg.2.1,le_rfl,?_⟩
  have:=h.1
  have hw:=hg.2.2.2
  dsimp only[G'];clear * - this hw; omega
 have hh:=supply (D:=D) ha hG hv hB hU hj hu
 obtain⟨e',h₀,h₁,he,hc⟩:=h.step ha.bottom ha.top
 refine⟨e',h₀,h₁,hc,le_trans ?_ hh⟩
 refine add_le_add (add_le_add ?_ le_rfl) le_rfl
 change ((G.peak F).eval j g B U:ℚ)+e'≤((G.peak A).eval j g B U:ℚ)+e
 unfold LinearBill19.eval peak
 dsimp only
 push_cast
 linarith only[he]
end Track19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace Track19
variable{α:Type*}{j g B U R W c v:ℕ}{μ t e z:ℚ}{G:Track19}
  {V:Extent19}{F:Anchor19}{H:Drift19}{K:Finset α}{b u:α→ℕ}{m:α→ℚ}
  {s:Grade19}
def assigned(H:Drift19)(K:Finset α)(b u:α→ℕ)(m:α→ℚ):Prop:=
 (K=∅ ∧ H.u=0∧H.lo=0)∨ ∃i,K={i}∧0<H.u∧Over H (b i) (u i) (m i)
def whole(H:Drift19):=(width H).band
def drift(K:Finset α)(b u:α→ℕ)(m:α→ℚ):=
 (∑i∈K,m i)-income (∑i∈K,b i) (∑i∈K,u i)
theorem assigned.total(h:assigned H K b u m):
  H.u≤(∑i∈K,u i)∧H.lo*(naa8:ℚ)≤drift K b u m ∧
  drift K b u m≤H.hi*(naa8:ℚ):=by
 rcases h with ⟨rfl,h₀,h₁⟩|⟨i,rfl,_,hi⟩
 · simp[drift,income,naf4,h₀,h₁]
   positivity
 simpa only[drift,Over,Finset.sum_singleton] using hi
theorem assigned.bill(h:assigned H K b u m)
  (hk:∀i∈K,Frugal19 (b i) (u i) (m i)∧b i≤33∧25≤u i ∧
    m i≤((naa8*nau9 (b i) (u i):ℕ):ℚ))
  (hv:V.has B U)(hz:G.valid F V)(hr:F.r≤R)(hw:F.w≤W)
  (hc:if H.u=0 then G.k=0 else G.overCheck F H V (whole H) s=true)
  (wide:Bool):
  ∃η:α→ℚ,
   ((∑i∈K,η i)+G.tax*drift K b u m ≤
    G.refund (∑i∈K,b i) (∑i∈K,u i)+G.k*(naa8:ℚ)) ∧
   (∀i∈K,nag3 wide (b i) (u i) B U R W (m i) (η i)):=by
 classical
 rcases h with ⟨rfl,h₀,_⟩|⟨i,rfl,hh,hi⟩
 · rw[if_pos h₀] at hc
   exact⟨fun _=>0,by simp[hc,drift,refund,income,naf4],by simp⟩
 rw[if_neg hh.ne'] at hc
 obtain⟨hp,hb,hu,hc'⟩:=hk i (mem_singleton_self _)
 have hj:=hp.ux
 have htop:=hp.extent.2.2.2
 have hmin:=hi.1
 have he:(whole H).has (b i) (u i):=by
  unfold whole HighBand19.band width Extent19.has
  dsimp only
  exact⟨by clear * - hj hmin; omega,hb,hmin,htop⟩
 obtain⟨μ,hμ,hm⟩:=overCheck.sound hc hp hv he hz hr hw wide hi hc'
 refine⟨fun _=>μ,?_,?_⟩
 · simpa only[drift,sum_singleton] using hμ
 simpa using hm
theorem balance
  (hw:V.has (j+B+c) (g+U+v))(h₀:0<V.b0)(h₁:0<V.u0)
  (hr:F.r≤R)(hz:F.w≤W)
  (hμ:μ+G.tax*(((G.peak F).eval j g (j+B+c) (g+U+v):ℚ)+e-z) ≤
   ((G.prime F V).fee.eval j g (j+B+c) (g+U+v):ℚ)):
  (nae3 144500 63000 (j+B+c+R) (g+U+v+W) 0 0 0:ℚ)+μ +
   (G.refund B U+G.k*(naa8:ℚ)-G.tax*z)+G.refund c v +
   (F.C*(naa8:ℚ)+G.tax*e)≤nag5:=by
 have hb:=Nat.add_le_add hw.1 hr
 have hu:=Nat.add_le_add hw.2.2.1 hz
 have ho:nae3 144500 63000 (j+B+c+R) (g+U+v+W) 0 0 0 ≤
   nae3 144500 63000 (V.b0+F.r) (V.u0+F.w) 0 0 0:=by
  rw[nal6 (show 0<j+B+c+R by omega) (show 0<g+U+v+W by omega),
   nal6 (show 0<V.b0+F.r by omega) (show 0<V.u0+F.w by omega)]
  exact naR7 _ _ _ _ _ _ hb hu
 have hx:avail F V*(naa8:ℤ) ≤
   (nag5:ℤ)-nae3 144500 63000 (V.b0+F.r) (V.u0+F.w) 0 0 0:=
  Int.ediv_mul_le _ (show(naa8:ℤ)≠0 by decide)
 have hh:=Int.cast_le (R:=ℚ) |>.mpr hx
 rw[Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast] at hh
 unfold refund naf4
 unfold peak prime LinearBill19.eval at hμ
 dsimp only at hμ
 push_cast at hμ ⊢
 linarith only[hh,Nat.cast_le (α:=ℚ) |>.mpr ho,hμ]
end Track19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace Track19
variable{α:Type*}{j g:ℕ}{t:ℚ}{G:Track19}
  {V:Extent19}{A F:Anchor19}{H:Drift19}{D K S:Finset α}
  {b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
  {wide pay:Bool}{s l r:Grade19}
def review(G:Track19)(F:Anchor19)(H:Drift19)(V:Extent19)
  (pay:Bool)(s l r:Grade19):Prop:=
 G.valid F V∧G.auditP F H V ((width H).scope V) pay s=true ∧
  (pay=true→G.baseCheck F V naD1 l=true ∧
   (if H.u=0 then G.k=0 else G.overCheck F H V (whole H) r=true))
instance:Decidable (G.review F H V pay s l r):=by unfold review;infer_instance
theorem totalU{I:Finset α}(h:∀i∈I,Frugal19 (b i) (u i) (m i)):
  (∑i∈I,u i)≤3*(∑i∈I,b i) ∧
  (∑i∈I,u i)≤(∑i∈I,b i) + ∑i∈I,(u i-b i):=by
 rw[mul_sum,←sum_add_distrib]
 exact⟨sum_le_sum fun i hi=>(h i hi).ux,sum_le_sum fun i _=>by omega⟩
theorem income_sum{I:Finset α}
  (h:∀i∈I,m i≤(naf4 200 1500 (b i) (u i):ℚ)):
  (∑i∈I,m i)≤ income (∑i∈I,b i) (∑i∈I,u i):=by
 have hh:=sum_le_sum h
 unfold income naf4 at *
 rw[←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hh
 exact hh
theorem refund_sum:(∑i∈S,G.refund (b i) (u i))=G.refund (∑i∈S,b i) (∑i∈S,u i):=by
 unfold refund naf4
 rw[←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum]
theorem review.sound(hv:G.review F H V pay s l r)(hpool:G.pools A F)
  (h:ShiftMix19 j g t D K S b u m see)(hf:A.covers wide D K b u m see)
  (hh:assigned H K b u m)
  (hV:V.has (j+(∑i∈K,b i)+∑i∈S,b i) (g+(∑i∈K,u i)+∑i∈S,u i)):
  na6t wide j g t D K S b u m see:=by
 obtain⟨ξ,e,ha,hξ,hξ'⟩:=hf
 let B:=j+(∑i∈K,b i)+∑i∈S,b i
 let U:=g+(∑i∈K,u i)+∑i∈S,u i
 have hj:j≤B:=by unfold B;omega
 have hg:g≤U:=by unfold U;omega
 obtain⟨v,h₀,h₁,hcost,hpay⟩:=hpool.apply ha hV hv.1 h.hB h.hU hj hg
  (g-j+(∑i∈K,(u i-b i))+(∑i∈S,(u i-b i))+(∑i∈D,(u i-b i)))
 have hr:=hpool.1.trans ha.small
 have hw:=hpool.2.1.trans ha.few
 have hq:=income_sum fun i hi=>(h.extra i hi).2
 have⟨hk,hk'⟩:=totalU fun i hi=>(h.second i hi).1
 have⟨hs,hs'⟩:=totalU fun i hi=>(h.extra i hi).1
 have hD:=h.hD
 obtain⟨hu,hleft,hright⟩:=hh.total
 have hd:j+(H.u+2)/3≤B:=by unfold B;clear * - hj hg hk hk' hs hs' hD hu; omega
 have hw₁:g+H.u≤U:=by unfold U;omega
 have hp:G.Subject F H j g B U t v (drift K b u m):=by
  refine⟨h.first,hd,hw₁,by unfold B U;omega,by unfold B U;clear * - hj hk' hs' hD; omega,h₁,h₀,hleft,hright,?_⟩
  have hp:=hpay.trans h.mass
  rw[show B-j=(∑i∈K,b i)+(∑i∈S,b i) by unfold B;omega,
    show U-g=(∑i∈K,u i)+(∑i∈S,u i) by unfold U;omega,income_add] at hp
  unfold drift
  linarith only[hp,hq]
 have he:((width H).scope V).has j g:=by
  have hB:B≤V.b1:=hV.2.1
  have hU:U≤V.u1:=hV.2.2.2
  refine⟨h.first.large,?_,h.first.us,?_⟩<;>dsimp[HighBand19.scope,width]<;>omega
 obtain⟨hy,offer⟩:=auditP.sound hv.2.1 hp hV he hv.1 hr hw
 obtain⟨W,hμ,hV',hz,hz',hglide,hcharge⟩:=offer wide
 obtain⟨ha₀,ha₁⟩:=hv.2.2 hy
 obtain⟨η,hη,hη'⟩:=hh.bill h.second hV hv.1 hr hw ha₁ wide
 have hminor (i) (hi:i∈S):=baseCheck.sound ha₀ (h.extra i hi).1 hV
  (h.extra i hi).1.extent hv.1 hr hw wide
 refine⟨hμ,η,fun i=>G.refund (b i) (u i),ξ,?_,hglide,hη',hminor,hξ'⟩
 rw[refund_sum]
 have hh':=hξ.trans hcost
 have hη₀:=le_sub_iff_add_le.mpr hη
 refine le_trans (add_le_add (add_le_add (add_le_add le_rfl hη₀) le_rfl) hh') ?_
 exact balance (j:=j) (g:=g) (B:=∑i∈K,b i) (U:=∑i∈K,u i)
  (c:=∑i∈S,b i) (v:=∑i∈S,u i) hV' hz hz' hr hw hcharge
end Track19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace Track19
def parse:ℕ→ℕ→Grade19×ℕ
 | 0,_=>(.skip,0)
 | d+1,n=>
  let head:=n%4
  let rest:=n >>> 2
  if head=0 then (.skip,rest)
  else if head=3 then
   let z:=if (rest >>> 3)%64=0 then 129 else 69
   (.pay (rest%(1 <<< z)),rest >>> z)
  else
   let l:=parse d rest
   let r:=parse d l.2
   (.fork (head==2) l.1 r.1,r.2)
def readGrade(a:ℕ):=(parse 20 a).1
def band(i:ℕ):Drift19:=
 if i=0 then ⟨0,0,0⟩ else
 if i=1 then ⟨-22500,24126,25⟩ else
 if i=2 then ⟨-22500,0,25⟩ else
 if i=3 then ⟨0,19100,25⟩ else
 if i=4 then ⟨19100,22900,32⟩ else ⟨22900,24126,33⟩
def receipt(G:Track19)(F:Anchor19)(i:ℕ)(V:Extent19)
  (p l r:ℕ):Prop:=
 G.review F (band i) V (l != 0) (readGrade p) (readGrade l) (readGrade r)
instance (G:Track19) (F:Anchor19) (i:ℕ) (V:Extent19) (p l r:ℕ):
  Decidable (G.receipt F i V p l r):=by unfold receipt;infer_instance
end Track19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace Track19
variable{α:Type*}{j g:ℕ}{t:ℚ}{G:Track19}
  {V:Extent19}{A F:Anchor19}{H:Drift19}{D K S:Finset α}
  {b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
  {wide:Bool}{i:ℕ}
theorem bands(h:ShiftMix19 j g t D K S b u m see):
  assigned (band 0) K b u m∨assigned (band 1) K b u m:=by
 rcases eq_empty_or_nonempty K with ha|ha
 · exact .inl (.inl ⟨ha,rfl,rfl⟩)
 obtain⟨i,hi⟩:=Finset.card_eq_one.mp (show K.card=1 from
  le_antisymm h.size (Finset.card_pos.mpr ha))
 obtain⟨hp,hb,hu,hhi⟩:=h.second i (by simp[hi])
 refine .inr (.inr ⟨i,hi,by decide,hu,?_,?_⟩)
 · have h₁:=hp.low
   have h₂:200*b i+1500*u i≤nam3 (b i) (u i)+22500:=by
    have hh:=hp.extent.2.2.2
    change _≤37 at hh
    unfold nam3
    clear * - hb hu hh; omega
   have h₃:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left naa8 h₂)
   unfold income naf4
   dsimp[band]
   push_cast at h₁ h₃ ⊢
   linarith only[h₁,h₃]
 · have h₁:nau9 (b i) (u i)≤200*b i+1500*u i+24126:=by
    unfold nau9;split_ifs<;>omega
   have h₂:=hhi.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left naa8 h₁))
   unfold income naf4
   dsimp[band]
   push_cast at h₂ ⊢
   linarith only[h₂]
theorem divide(h:ShiftMix19 j g t D K S b u m see)
  (ha:assigned (band 1) K b u m):
  assigned (band 2) K b u m∨assigned (band 3) K b u m ∨
  assigned (band 4) K b u m∨assigned (band 5) K b u m:=by
 rcases ha with ⟨_,hn,_⟩ | ⟨a,rfl,_,hlo,hL,hH⟩
 · exact absurd hn (by decide)
 have hh:=(h.second a (mem_singleton_self _)).2.2.2
 by_cases h₀:m a-income (b a) (u a)≤0
 · exact .inl (.inr ⟨a,rfl,by decide,hlo,hL,by simpa[band] using h₀⟩)
 by_cases h₁:m a-income (b a) (u a)≤19100*(naa8:ℚ)
 · exact .inr (.inl (.inr ⟨a,rfl,by decide,hlo,by simpa[band] using (not_le.mp h₀).le,
    by simpa[band] using h₁⟩))
 have h₂:32≤u a:=by
  by_contra! hc
  have hs:u a≤31:=by omega
  apply h₁
  simp only[nau9,if_pos hs] at hh
  unfold income naf4
  push_cast at hh ⊢
  linarith only[hh]
 by_cases h₃:m a-income (b a) (u a)≤22900*(naa8:ℚ)
 · exact .inr (.inr (.inl (.inr ⟨a,rfl,by decide,h₂,
    by simpa[band] using (not_le.mp h₁).le,by simpa[band] using h₃⟩)))
 have h₄:33≤u a:=by
  by_contra! hc
  have hs:u a=32:=by omega
  apply h₃
  simp only[nau9,hs] at hh
  norm_num at hh
  unfold income naf4
  rw[hs]
  push_cast at hh ⊢
  linarith only[hh]
 exact .inr (.inr (.inr (.inr ⟨a,rfl,by decide,h₄,
  by simpa[band] using (not_le.mp h₃).le,hH⟩)))
end Track19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace Track19
variable{α:Type*}{j g:ℕ}{t:ℚ}{G:Track19}
  {V E:Extent19}{A F:Anchor19}{H:Drift19}{D K S:Finset α}
  {b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
  {wide pay:Bool}{s l r:Grade19}
def tile(G:Track19)(F:Anchor19)(H:Drift19)(V E:Extent19)
  (pay:Bool)(s l r:Grade19):Prop:=
 G.valid F V∧G.auditP F H V E pay s=true ∧
  (pay=true→G.baseCheck F V naD1 l=true ∧
   (if H.u=0 then G.k=0 else G.overCheck F H V (whole H) r=true))
instance:Decidable (G.tile F H V E pay s l r):=by unfold tile;infer_instance
theorem tile.sound(hv:G.tile F H V E pay s l r)(hpool:G.pools A F)
  (h:ShiftMix19 j g t D K S b u m see)(hf:A.covers wide D K b u m see)
  (hh:assigned H K b u m)(he:E.has j g)
  (hV:V.has (j+(∑i∈K,b i)+∑i∈S,b i) (g+(∑i∈K,u i)+∑i∈S,u i)):
  na6t wide j g t D K S b u m see:=by
 obtain⟨ξ,e,ha,hξ,hξ'⟩:=hf
 let B:=j+(∑i∈K,b i)+∑i∈S,b i
 let U:=g+(∑i∈K,u i)+∑i∈S,u i
 have hj:j≤B:=by unfold B;omega
 have hg:g≤U:=by unfold U;omega
 obtain⟨v,h₀,h₁,hcost,hpay⟩:=hpool.apply ha hV hv.1 h.hB h.hU hj hg
  (g-j+(∑i∈K,(u i-b i))+(∑i∈S,(u i-b i))+(∑i∈D,(u i-b i)))
 have hr:=hpool.1.trans ha.small
 have hw:=hpool.2.1.trans ha.few
 have hq:=income_sum fun i hi=>(h.extra i hi).2
 have⟨hk,hk'⟩:=totalU fun i hi=>(h.second i hi).1
 have⟨hs,hs'⟩:=totalU fun i hi=>(h.extra i hi).1
 have hD:=h.hD
 obtain⟨hu,hleft,hright⟩:=hh.total
 have hd:j+(H.u+2)/3≤B:=by unfold B;clear * - hj hg hk hk' hs hs' hD hu; omega
 have hw₁:g+H.u≤U:=by unfold U;omega
 have hp:G.Subject F H j g B U t v (drift K b u m):=by
  refine⟨h.first,hd,hw₁,by unfold B U;omega,by unfold B U;omega,h₁,h₀,hleft,hright,?_⟩
  have hp:=hpay.trans h.mass
  rw[show B-j=(∑i∈K,b i)+(∑i∈S,b i) by unfold B;omega,
    show U-g=(∑i∈K,u i)+(∑i∈S,u i) by unfold U;omega,income_add] at hp
  unfold drift
  linarith only[hp,hq]
 obtain⟨hy,offer⟩:=auditP.sound hv.2.1 hp hV he hv.1 hr hw
 obtain⟨W,hμ,hV',hz,hz',hglide,hcharge⟩:=offer wide
 obtain⟨ha₀,ha₁⟩:=hv.2.2 hy
 obtain⟨η,hη,hη'⟩:=hh.bill h.second hV hv.1 hr hw ha₁ wide
 have hminor (i) (hi:i∈S):=baseCheck.sound ha₀ (h.extra i hi).1 hV
  (h.extra i hi).1.extent hv.1 hr hw wide
 refine⟨hμ,η,fun i=>G.refund (b i) (u i),ξ,?_,hglide,hη',hminor,hξ'⟩
 rw[refund_sum]
 have hh':=hξ.trans hcost
 have hη₀:=le_sub_iff_add_le.mpr hη
 refine le_trans (add_le_add (add_le_add (add_le_add le_rfl hη₀) le_rfl) hh') ?_
 exact balance (j:=j) (g:=g) (B:=∑i∈K,b i) (U:=∑i∈K,u i)
  (c:=∑i∈S,b i) (v:=∑i∈S,u i) hV' hz hz' hr hw hcharge
end Track19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset Track19
structure Field19 where
 V:Extent19
 E:Extent19
namespace Field19
def full:Field19:=⟨⟨13,3,335,145⟩,⟨13,3,335,145⟩⟩
def contains(Fx:Field19)(j g B U:ℕ):Prop:=Fx.V.has B U∧Fx.E.has j g
def within(Fx Fy:Field19):Prop:=
 Fy.V.b0≤Fx.V.b0∧Fx.V.b1≤Fy.V.b1∧Fy.V.u0≤Fx.V.u0∧Fx.V.u1≤Fy.V.u1 ∧
 Fy.E.b0≤Fx.E.b0∧Fx.E.b1≤Fy.E.b1∧Fy.E.u0≤Fx.E.u0∧Fx.E.u1≤Fy.E.u1
def empty(Fx:Field19):Prop:=
 Fx.V.b1<Fx.V.b0∨Fx.V.u1<Fx.V.u0∨Fx.E.b1<Fx.E.b0∨Fx.E.u1<Fx.E.u0 ∨
 35*Fx.E.b1+118*Fx.E.u1<4939∨3*Fx.E.b1<Fx.E.u0∨Fx.E.b1+81<Fx.E.u0
def restrict(Fx:Field19)(A:Anchor19)(H:Drift19):Field19:=
 let x:=min Fx.V.b1 (335-A.r)
 let y:=min Fx.V.u1 (145-A.w)
 let E:Extent19:=⟨Fx.E.b0,Fx.E.u0,min Fx.E.b1 (x-(H.u+2)/3),min Fx.E.u1 (y-H.u)⟩
 ⟨(width H).window E ⟨Fx.V.b0,Fx.V.u0,x,y⟩,E⟩
def irrelevant(Fx:Field19)(A:Anchor19)(H:Drift19):Prop:=
 (A.need=true∧H.u=0)∨(Fx.restrict A H).empty
variable{Fx Fy:Field19}{A:Anchor19}{H:Drift19}{B U j g:ℕ}
instance:Decidable (Fx.within Fy):=by unfold within;infer_instance
instance:Decidable Fx.empty:=by unfold empty;infer_instance
instance:Decidable (Fx.irrelevant A H):=by unfold irrelevant;infer_instance
structure actual(A:Anchor19) (H:Drift19) (j g B U:ℕ):Prop where
 gate:A.need=true→0<H.u
 rb:B+A.r≤335
 ru:U+A.w≤145
 jb:j+(H.u+2)/3≤B
 gu:g+H.u≤U
 first:full.contains j g B U
 large:4939≤35*j+118*g
 line:g≤3*j
 slack:g-j+(U-g-(B-j))≤81
 law:U-g≤3*(B-j)
theorem contains.up(h:Fx.contains j g B U)(h₁:Fx.within Fy):Fy.contains j g B U:=by
 unfold contains Extent19.has at *
 unfold within at h₁
 clear * - h h₁; omega
theorem actual.live(h:actual A H j g B U)(h₀:Fx.contains j g B U):
  ¬ Fx.irrelevant A H∧(Fx.restrict A H).contains j g B U:=by
 obtain⟨ha,hb,hu,hj,hg,_,hl,hh,hd,hq⟩:=h
 have hs:(Fx.restrict A H).contains j g B U:=by
  unfold contains Extent19.has at *
  dsimp only[restrict,width,HighBand19.window]
  omega
 refine⟨?_,hs⟩
 unfold irrelevant empty
 unfold contains Extent19.has at hs
 rintro (⟨hn,he⟩|hne)
 · exact(ha hn).ne' he
 clear * - hb hu hj hg hl hh hd hq hs hne; omega
variable{α:Type*}{t:ℚ}{D K S:Finset α}{b u:α→ℕ}{m:α→ℚ}
  {see:α→Bool}{wide:Bool}
theorem real(h:ShiftMix19 j g t D K S b u m see)(hf:A.covers wide D K b u m see)
  (hh:assigned H K b u m):
  actual A H j g (j+(∑i∈K,b i)+∑i∈S,b i) (g+(∑i∈K,u i)+∑i∈S,u i):=by
 obtain⟨ξ,e,ha,_⟩:=hf
 have hr:=ha.small
 have hw:=ha.few
 have hB:=h.hB
 have hU:=h.hU
 have hD:=h.hD
 have hu:=hh.total.1
 have⟨hk,hk'⟩:=totalU fun i hi=>(h.second i hi).1
 have⟨hs,hs'⟩:=totalU fun i hi=>(h.extra i hi).1
 have hj:=h.first.large
 have hg:=h.first.us
 refine⟨?_,by omega,by omega,by omega,by omega,?_,?_,h.first.ux,by omega,by clear * - hk hs; omega⟩
 · intro hn
   rcases hh with ⟨hK,_,_⟩|⟨_,_,hu,_⟩
   · exact((ha.gate hn).ne_empty hK).elim
   exact hu
 · dsimp only[full,contains,Extent19.has];clear * - hr hw hB hU hj hg; omega
 exact h.first.line
end Field19
end Aster71.Layers
end
end
end
section
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
universe l
variable{α:Type l}
def na0B:Anchor19:=
 ⟨0,0,84164,55239,264939-3051*335,0,0,0,true⟩
structure Rear19(I H S:Finset α) (b u:α→ℕ) (m:α→ℚ)
  (k B U R W:ℕ)(A:Anchor19)(F:ℚ):Prop where
 many:k≤I.card
 size:H.card≤k-1
 first:∀i∈I,Item19 (b i) (u i) (m i)
 high:∀i∈H,Frugal19 (b i) (u i) (m i)∧b i≤33∧25≤u i ∧
   (k=3→(naf4 200 1500 (b i) (u i):ℚ)≤ m i) ∧
   m i≤((naa8*nau9 (b i) (u i):ℕ):ℚ)
 extra:∀i∈S,Frugal19 (b i) (u i) (m i)∧m i≤(naf4 200 1500 (b i) (u i):ℚ)
 width:(∑i∈I,b i)+(∑i∈H,b i)+(∑i∈S,b i)=B
 weight:(∑i∈I,u i)+(∑i∈H,u i)+(∑i∈S,u i)=U
 hB:B+R≤335
 hU:U+W≤145
 hD:(∑i∈I,(u i-b i))+(∑i∈H,(u i-b i))+(∑i∈S,(u i-b i))≤81
 front:∃M e:ℚ,A.accept R W M e H.Nonempty ∧
    F≤(A.C:ℚ)*naa8+A.tax*e ∧
    ((naa8*nae2 (B+R) (U+W) 0:ℕ):ℚ) ≤
     (∑i∈I,m i)+(∑i∈H,m i)+(∑i∈S,m i)+M
def ncV0(wide:Bool)(I H S:Finset α)(b u:α→ℕ)(m:α→ℚ)
  (B U R W:ℕ)(F:ℚ):Prop:=
 ∃(μ η ν:α→ℚ),(nae3 144500 63000 (B+R) (U+W) 0 0 0:ℚ)+(∑i∈I,μ i)+
  (∑i∈H,η i)+(∑i∈S,ν i)+F≤nag5 ∧
  (∀i∈I,nag3 wide (b i) (u i) B U R W (m i) (μ i)) ∧
  (∀i∈H,nag3 wide (b i) (u i) B U R W (m i) (η i)) ∧
  ∀i∈S,nag3 wide (b i) (u i) B U R W (m i) (ν i)
def na9e(k:ℕ)(A:Anchor19)(V:Extent19):Prop:=
 ∀{α:Type l} {I H S:Finset α} {b u:α→ℕ} {m:α→ℚ} {B U R W:ℕ} {F:ℚ},
  Rear19 I H S b u m k B U R W A F→V.has B U→ ∀wide,ncV0 wide I H S b u m B U R W F
variable{I D H S:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
 {k B U R W:ℕ}{A:Anchor19}{F:ℚ}
theorem Rear19.frame(h:Rear19 I H S b u m k B U R W A F):
  (⟨0,0,335-A.r,145-A.w⟩:Extent19).has B U:=by
 obtain⟨_,_,hh,_⟩:=h.front
 have:=hh.small
 have:=hh.few
 have:=h.hB
 have:=h.hU
 unfold Extent19.has
 dsimp only
 omega
theorem ManyHigh19.reduce(h:ManyHigh19 I H S b u m)(wide:Bool)
  (proof:na9e.{l} 3 na0B ⟨0,0,335,145⟩):
  nba0 wide I H S b u m:=by
 let x:=(∑i∈I,b i)+(∑i∈H,b i)+(∑i∈S,b i)
 let y:=(∑i∈I,u i)+(∑i∈H,u i)+(∑i∈S,u i)
 have hp:Rear19 I H S b u m 3 x y 0 0 na0B 0:=by
  refine⟨h.many,h.size,h.first,?_,h.extra,rfl,rfl,h.hB,h.hU,h.hD,0,0,?_,?_,?_⟩
  · intro i hi
    obtain⟨ha,hb,hc,hd,he⟩:=h.high i hi
    exact⟨ha,hb,hc,fun _=>hd,he⟩
  · refine⟨by decide,by decide,?_,by decide,by decide,le_rfl,?_,fun _=>h.nonempty⟩ <;>
     norm_num[na0B,Anchor19.Q]
  · norm_num[na0B]
  simp only[add_zero]
  exact(Nat.cast_le.mpr (Nat.mul_le_mul_left _ (nae2.mono le_rfl le_rfl (Nat.zero_le _)))).trans h.mass
 obtain⟨μ,η,ν,hp,hq⟩:=proof hp hp.frame wide
 exact⟨μ,η,ν,by rwa[add_zero] at hp,hq⟩
theorem ShiftMany19.reduce(h:ShiftMany19 I D H S b u m see)(wide:Bool)
  (ha:A.covers wide D H b u m see)
  (proof:na9e.{l} 2 A ⟨0,0,335-A.r,145-A.w⟩):
  na84 wide I D H S b u m see:=by
 obtain⟨ξ,e,hw,hf,ht⟩:=ha
 let x:=(∑i∈I,b i)+(∑i∈H,b i)+(∑i∈S,b i)
 let y:=(∑i∈I,u i)+(∑i∈H,u i)+(∑i∈S,u i)
 have hp:Rear19 I H S b u m 2 x y (∑i∈D,b i) (∑i∈D,u i) A (∑i∈D,ξ i):=by
  refine⟨h.many,h.size,h.first,?_,h.extra,rfl,rfl,h.hB,h.hU,(Nat.le_add_right _ _).trans h.hD,
   _,e,hw,hf,?_⟩
  · intro i hi
    obtain⟨ha,hb,hc,hd⟩:=h.second i hi
    exact⟨ha,hb,hc,by omega,hd⟩
  exact(Nat.cast_le.mpr (Nat.mul_le_mul_left _ (nae2.mono le_rfl le_rfl (Nat.zero_le _)))).trans h.mass
 obtain⟨μ,η,ν,hp,hq,hr,hs⟩:=proof hp hp.frame wide
 exact⟨μ,η,ν,ξ,hp,hq,hr,hs,ht⟩
end Aster71.Layers
end
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
universe l
structure RearGrid19 where
 k:ℕ
 h:ℕ
 r:ℕ
 w:ℕ
def RearGrid19.admits(Gr:RearGrid19)(A:Anchor19):Prop:=
 2≤Gr.k∧Gr.h≤1∧(Gr.h=1→ A.need=true)∧Gr.r≤A.r∧Gr.w≤A.w
instance (Gr:RearGrid19) (A:Anchor19):Decidable (Gr.admits A):=by unfold RearGrid19.admits;infer_instance
structure RearPlan19 where
 s:ℕ
 t:ℕ
 d:ℕ
 gap:ℕ
 bonus:ℤ
 gx:ℕ
 gy:ℕ
namespace RearPlan19
variable(G:RearPlan19)(Gr:RearGrid19)(V:Extent19)(A:Anchor19)
def shift(B U:ℕ):ℤ:=
  G.gx*((V.b1:ℤ)-B)+G.gy*((V.u1:ℤ)-U)-G.gap
def main:LinearBill19:=
  ⟨G.shift V 0 0,G.s,G.t,-(G.gx:ℤ),-(G.gy:ℤ)⟩
def high:LinearBill19:=⟨G.bonus,G.s,G.t,0,0⟩
def low:LinearBill19:=⟨0,G.s,G.t,0,0⟩
def net:ℤ:=A.C+(↑(A.tax-G.d:ℕ):ℤ)*A.E
def front(a c:ℕ)(q:ℤ):Prop:=
 a*G.d+Gr.k*G.gx≤G.s∧c*G.d+Gr.k*G.gy≤G.t ∧
 (nae3 144500 63000 (V.b0+Gr.r) (V.u0+Gr.w) 0 0 0:ℤ)+naa8*
  ((G.s:ℤ)*V.b1+G.t*V.u1-Gr.k*G.gap+G.bonus+G.net A-
   G.d*(q+(a:ℤ)*V.b1+(c:ℤ)*V.u1))≤nag5
instance (a c:ℕ) (q:ℤ):Decidable (G.front Gr V A a c q):=by unfold front;infer_instance
def funded:Prop:=
 0<V.b0∧0<V.u0∧G.shift V V.b0 V.u0≤0 ∧
 (G.bonus<0→Gr.h=1)∧(0<G.bonus→Gr.k=2) ∧
  (G.front Gr V A 114 979 (A.δ+if 36≤V.b0+A.r then 630 else 0) ∨
  G.front Gr V A 20 1400 A.η ∨
  36≤V.b0+A.r∧G.front Gr V A 0 0 (A.β+3051*V.b0))
instance:Decidable (G.funded Gr V A):=by unfold funded;infer_instance
variable{G Gr V A}{α:Type l}{I H S:Finset α}{b u:α→ℕ}{m:α→ℚ}
 {B U R W:ℕ}{F e M:ℚ}
theorem debit(G:RearPlan19)(h:A.accept R W M e H.Nonempty)
  (hf:F≤(A.C:ℚ)*naa8+A.tax*e):
  F≤(G.net A:ℚ)*naa8+G.d*e:=by
 have he:=mul_le_mul_of_nonneg_left h.top (Nat.cast_nonneg (α:=ℚ) (A.tax-G.d))
 have htax:=mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr
  (show A.tax≤A.tax-G.d+G.d by omega)) h.bottom
 unfold net
 push_cast at he htax ⊢
 linarith only[he,htax,hf]
theorem allowance(hg:G.funded Gr V A)(h:Rear19 I H S b u m Gr.k B U R W A F)
  (hv:V.has B U):
  ∃a c:ℕ, ∃q:ℤ,G.front Gr V A a c q ∧
   F+G.d*((q:ℚ)+a*B+c*U)*naa8≤(G.net A:ℚ)*naa8+
    G.d*((∑i∈I,m i)+(∑i∈H,m i)+∑i∈S,m i):=by
 obtain⟨M,e,hw,hf,hm⟩:=h.front
 have step (a c:ℕ) (q:ℤ) (ht:G.front Gr V A a c q)
   (hn:q+(a:ℤ)*B+(c:ℤ)*U+A.Q R W≤nae2 (B+R) (U+W) 0):
    F+G.d*((q:ℚ)+a*B+c*U)*naa8≤(G.net A:ℚ)*naa8+
    G.d*((∑i∈I,m i)+(∑i∈H,m i)+∑i∈S,m i):=by
  have hn':=mul_le_mul_of_nonneg_left (Int.cast_le (R:=ℚ) |>.mpr hn) (Nat.cast_nonneg naa8)
  push_cast at hn' hm
  have h₁:((q:ℚ)+a*B+c*U)*naa8+e ≤
    (∑i∈I,m i)+(∑i∈H,m i)+∑i∈S,m i:=by linarith only[hn',hw.first,hm]
  linarith only[G.debit hw hf,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℚ) G.d)]
 have hb:=h.hB
 have hu:=h.hU
 have hx:=hv.1
 have hs:=hw.small
 have h₀:=hw.second
 have h₁:=hw.third
 rcases hg.2.2.2.2.2 with ht|ht|⟨he,ht⟩
 · refine⟨_,_,_,ht,step _ _ _ ht ?_⟩
   unfold Anchor19.Q nae2
   dsimp only
   split_ifs<;>omega
 · refine⟨_,_,_,ht,step _ _ _ ht ?_⟩
   unfold nae2
   dsimp only
   split_ifs<;>omega
 · refine⟨_,_,_,ht,step _ _ _ ht ?_⟩
   unfold nae2
   dsimp only
   split_ifs<;>omega
theorem rebates(hg:G.funded Gr V A)(h:Rear19 I H S b u m Gr.k B U R W A F)
  (hz:Gr.admits A)(hv:V.has B U):
  (I.card:ℤ)*G.shift V B U≤Gr.k*G.shift V B U∧(H.card:ℤ)*G.bonus≤G.bonus:=by
 have hd:G.shift V B U≤0:=by
  refine le_trans ?_ hg.2.2.1
  unfold shift
  have h₁:=hv.1
  have h₂:=hv.2.2.1
  gcongr
 refine⟨mul_le_mul_of_nonpos_right (by exact_mod_cast h.many) hd,?_⟩
 rcases lt_trichotomy G.bonus 0 with ha|ha|ha
 · obtain⟨M,e,hw,_⟩:=h.front
   have he:=card_pos.mpr (hw.gate (hz.2.2.1 (hg.2.2.2.1 ha)))
   simpa only[one_mul] using mul_le_mul_of_nonpos_right (show(1:ℤ)≤H.card by omega) ha.le
 · simp[ha]
 · have ht:=hg.2.2.2.2.1 ha
   have hs:=h.size
   simpa only[one_mul] using mul_le_mul_of_nonneg_right (show(H.card:ℤ)≤1 by omega) ha.le
end RearPlan19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
universe l
namespace RearPlan19
variable{G:RearPlan19}{Gr:RearGrid19}{V:Extent19}{A:Anchor19}
 {α:Type l}{I H S J:Finset α}{b u:α→ℕ}{m:α→ℚ}
 {B U R W:ℕ}{F:ℚ}{wide:Bool}
def atPoint(G:RearPlan19)(L:LinearBill19)(wide:Bool)(j g B U R W:ℕ)(t:ℚ):Prop:=
 ∃μ,μ+G.d*t≤(L.eval j g B U:ℚ)∧nag3 wide j g B U R W t μ
theorem grouped{L:LinearBill19}
  (p:∀i∈J,G.atPoint L wide (b i) (u i) B U R W (m i))
  (hb:L.b=G.s)(hu:L.u=G.t):
  ∃μ:α→ℚ,
   (∑i∈J,μ i)+G.d*(∑i∈J,m i)≤(naa8:ℚ)*
    (G.s*↑(∑i∈J,b i)+G.t*↑(∑i∈J,u i)+J.card*((L.offset:ℚ)+L.x*B+L.y*U)) ∧
   ∀i∈J,nag3 wide (b i) (u i) B U R W (m i) (μ i):=by
 classical
 unfold atPoint at p
 choose! μ hμ hp using p
 refine⟨μ,?_,hp⟩
 have h:=sum_le_sum hμ
 unfold LinearBill19.eval at h
 rw[hb,hu,sum_add_distrib,←mul_sum,←Int.cast_sum,←mul_sum,
  sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
  sum_const,sum_const,sum_const,←mul_sum,←mul_sum] at h
 simp only[nsmul_eq_mul] at h
 push_cast at h ⊢
 linarith only[h]
theorem collect(hg:G.funded Gr V A)(h:Rear19 I H S b u m Gr.k B U R W A F)
  (hz:Gr.admits A)(hv:V.has B U)
  (hp:∀i∈I,G.atPoint (G.main V) wide (b i) (u i) B U R W (m i))
  (hq:∀i∈H,G.atPoint G.high wide (b i) (u i) B U R W (m i))
  (hr:∀i∈S,G.atPoint G.low wide (b i) (u i) B U R W (m i)):
  ncV0 wide I H S b u m B U R W F:=by
 obtain⟨μ,hμ,h₁⟩:=grouped hp rfl rfl
 obtain⟨η,hη,h₂⟩:=grouped hq rfl rfl
 obtain⟨ν,hν,h₃⟩:=grouped hr rfl rfl
 refine⟨μ,η,ν,?_,h₁,h₂,h₃⟩
 obtain⟨a,c,q,⟨h₄,h₅,h₆⟩,h₇⟩:=allowance hg h hv
 obtain⟨h₈,h₉⟩:=rebates hg h hz hv
 obtain⟨_,_,hh,_⟩:=h.front
 have hs:=Nat.add_le_add hv.1 (hz.2.2.2.1.trans hh.small)
 have ht:=Nat.add_le_add hv.2.2.1 (hz.2.2.2.2.trans hh.few)
 have ho:nae3 144500 63000 (B+R) (U+W) 0 0 0 ≤
   nae3 144500 63000 (V.b0+Gr.r) (V.u0+Gr.w) 0 0 0:=by
  have hB:=Nat.add_pos_left hg.1 Gr.r
  have hU:=Nat.add_pos_left hg.2.1 Gr.w
  rw[nal6 (hB.trans_le hs) (hU.trans_le ht),nal6 hB hU]
  exact naR7 _ _ _ _ _ _ hs ht
 have hb:=Nat.cast_le (α:=ℚ) |>.mpr ho
 have hl:=mul_le_mul_of_nonneg_left (Int.cast_le (R:=ℚ) |>.mpr h₈) (Nat.cast_nonneg naa8)
 have hh':=mul_le_mul_of_nonneg_left (Int.cast_le (R:=ℚ) |>.mpr h₉) (Nat.cast_nonneg naa8)
 have hv₁:=Nat.cast_le (α:=ℚ) |>.mpr hv.2.1
 have hv₂:=Nat.cast_le (α:=ℚ) |>.mpr hv.2.2.2
 have hx:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
  (Nat.cast_le (α:=ℚ) |>.mpr h₄) (sub_nonneg.mpr hv₁)) (Nat.cast_nonneg naa8)
 have hy:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
  (Nat.cast_le (α:=ℚ) |>.mpr h₅) (sub_nonneg.mpr hv₂)) (Nat.cast_nonneg naa8)
 have ht':=Int.cast_le (R:=ℚ) |>.mpr h₆
 have he:=congrArg (fun n:ℕ=>(naa8:ℚ)*G.s*n) h.width
 have hf:=congrArg (fun n:ℕ=>(naa8:ℚ)*G.t*n) h.weight
 dsimp only[main,high,low,shift] at hμ hη hν hl
 push_cast at hμ hη hν hb hl hh' hx hy ht' he hf
 linarith only[hμ,hη,hν,hb,hl,hh',hx,hy,ht',he,hf,h₇]
end RearPlan19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
universe l
namespace RearGrid19
variable(Gr:RearGrid19)
def line(d:ℕ):=4939*(Gr.k-d)+3265*Gr.h
def left(d:ℕ):=13*(Gr.k-d)+9*Gr.h
def bottom(d:ℕ):=3*(Gr.k-d)+25*Gr.h
def tighten(V:Extent19):Extent19:=
 ⟨max V.b0 (max (Gr.left 0) ((Gr.line 0-118*V.u1+34)/35)),
  max V.u0 (max (Gr.bottom 0) ((Gr.line 0-35*V.b1+117)/118)),V.b1,V.u1⟩
def region(V:Extent19)(mode:ℕ):Extent19:=
 if mode=0 then ⟨13,3,V.b1-Gr.left 1,V.u1-Gr.bottom 1⟩
 else if mode=1 then naD1 else ⟨9,25,33,37⟩
def crop(V E:Extent19)(mode:ℕ):Extent19:=
 if mode=0 then
  ⟨max V.b0 (E.b0+max (Gr.left 1) ((Gr.line 1-118*(V.u1-E.u0)+34)/35)),
   max V.u0 (E.u0+max (Gr.bottom 1) ((Gr.line 1-35*(V.b1-E.b0)+117)/118)),
   V.b1,min V.u1 (min (E.u1+3*(V.b1-E.b0)) (V.b1+E.b1-E.b0+81))⟩
 else V
def skip(V E:Extent19)(mode:ℕ):Prop:=
 if mode=0 then
  (3*E.b1<E.u0∨E.b1+81<E.u0∨naj2 E.b1 E.u1<nam3 E.b0 E.u0 ∨
   35*E.b1+118*E.u1<4939∨81<E.u0-E.b1+(V.u0-E.u1-(V.b1-E.b0)) ∨
   E.u1+3*(V.b1-E.b0)<V.u0∨35*(V.b1-E.b0)+118*(V.u1-E.u0)<Gr.line 1)
 else E.openLow
instance (V E:Extent19) (mode:ℕ):Decidable (Gr.skip V E mode):=by unfold skip;split<;>infer_instance
structure Main(j g B U:ℕ) (t:ℚ):Prop where
 item:Item19 j g t
 width:j+Gr.left 1≤B
 weight:g+Gr.bottom 1≤U
 bill:Gr.line 1≤35*(B-j)+118*(U-g)
 thin:U-g≤3*(B-j)
 slack:g-j+(U-g-(B-j))≤81
 maxB:B≤335
 maxU:U≤145
def applies(mode j g B U:ℕ)(t:ℚ):Prop:=
 if mode=0 then Gr.Main j g B U t
 else Frugal19 j g t∧(if mode=1 then t≤(naf4 200 1500 j g:ℚ)
  else (Gr.k=3→(naf4 200 1500 j g:ℚ)≤t)∧t≤((naa8*nau9 j g:ℕ):ℚ))
variable{Gr}{V E:Extent19}{mode j g B U:ℕ}{t:ℚ}
theorem Main.crop(h:Gr.Main j g B U t)(hv:V.has B U)(he:E.has j g):
  (Gr.crop V E 0).has B U:=by
 obtain⟨_,hx,hy,h₀,h₁,hd,_⟩:=h
 obtain⟨_,_,_,_⟩:=hv
 obtain⟨_,_,_,_⟩:=he
 simp only[RearGrid19.crop,if_true,Extent19.has]
 omega
theorem applies.possible(h:Gr.applies mode j g B U t)(hv:V.has B U)(he:E.has j g):
  ¬ Gr.skip V E mode:=by
 unfold applies at h
 unfold skip
 split_ifs at h ⊢
 · have hi:=h.item
   have t₀:=hi.low.trans hi.cap
   have t₁:=Nat.le_of_mul_le_mul_left (Nat.cast_le.mp t₀) (show 0<naa8 by decide)
   have t₂:=naj2.mono he.2.1 he.2.2.2
   obtain⟨_,hx,hy,h₀,h₁,hd,_⟩:=h
   have h₂:=hi.ux
   have h₃:=hi.line
   obtain⟨_,_,_,_⟩:=hv
   obtain⟨_,_,_,_⟩:=he
   unfold nam3 at *
   omega
 all_goals exact h.1.not_open he
theorem applies.crop(h:Gr.applies mode j g B U t)(hv:V.has B U)(he:E.has j g):
  (Gr.crop V E mode).has B U:=by
 by_cases hm:mode=0
 · subst mode
   simp only[applies,if_true] at h
   exact h.crop hv he
 simpa only[RearGrid19.crop,if_neg hm] using hv
end RearGrid19
namespace Rear19
open scoped Classical
variable{Gr:RearGrid19}{V:Extent19}{A:Anchor19}
 {α:Type l}{I H S J:Finset α}{b u:α→ℕ}{m:α→ℚ}
 {B U R W:ℕ}{F:ℚ}{i:α}
theorem frameCost(h:Rear19 I H S b u m Gr.k B U R W A F)(hz:Gr.admits A)
  (hJ:J⊆I)(d:ℕ)(hk:Gr.k-d≤J.card):
  let x:=(∑i∈J,b i)+(∑i∈H,b i)+(∑i∈S,b i)
  let y:=(∑i∈J,u i)+(∑i∈H,u i)+(∑i∈S,u i)
  let z:=(∑i∈J,(u i-b i))+(∑i∈H,(u i-b i))+(∑i∈S,(u i-b i))
  Gr.left d≤x∧Gr.bottom d≤y∧Gr.line d≤35*x+118*y∧y≤3*x∧y≤x+z:=by
 have p (j) (hj:j∈J):=h.first j (hJ hj)
 have hx:13*J.card≤ ∑i∈J,b i:=by simpa[Nat.mul_comm] using sum_le_sum (s:=J) fun i hi=>(p i hi).large
 have hy:3*J.card≤ ∑i∈J,u i:=by simpa[Nat.mul_comm] using sum_le_sum (s:=J) fun i hi=>(p i hi).us
 have ht:=sum_le_sum (s:=J) fun i hi=>(p i hi).line
 rw[sum_const,sum_add_distrib,←mul_sum,←mul_sum,smul_eq_mul,Nat.mul_comm] at ht
 have ha:=sum_le_sum (s:=H) fun i hi=>(h.high i hi).2.2.1
 rw[sum_const,smul_eq_mul,Nat.mul_comm] at ha
 have hb (i) (hi:i∈H):9≤b i:=by
  have:=(h.high i hi).2.2.1
  have:=(h.high i hi).1.ux
  omega
 have hc:9*H.card≤ ∑i∈H,b i:=by simpa[Nat.mul_comm] using sum_le_sum hb
 have hn:Gr.h≤H.card:=by
  obtain⟨_,_,hw,_⟩:=h.front
  have:=hz.2.1
  by_cases hh:Gr.h=1
  · exact hh.trans_le (card_pos.mpr (hw.gate (hz.2.2.1 hh)))
  clear * - this hh; omega
 dsimp only[RearGrid19.left,RearGrid19.bottom,RearGrid19.line]
 refine⟨by omega,by omega,by clear * - hk ht ha hc hn; omega,?_,?_⟩
 · rw[Nat.mul_add,Nat.mul_add,mul_sum,mul_sum,mul_sum]
   exact add_le_add (add_le_add (sum_le_sum fun i hi=>(p i hi).ux)
    (sum_le_sum fun i hi=>(h.high i hi).1.ux)) (sum_le_sum fun i hi=>(h.extra i hi).1.ux)
 have slice (T:Finset α):
   (∑i∈T,u i)≤(∑i∈T,b i)+(∑i∈T,(u i-b i)):=by
  rw[←sum_add_distrib];exact sum_le_sum fun i hi=>by omega
 have:=slice J
 have:=slice H
 have:=slice S
 omega
theorem tighten(h:Rear19 I H S b u m Gr.k B U R W A F)(hz:Gr.admits A)
  (hv:V.has B U):(Gr.tighten V).has B U:=by
 have hn:=h.frameCost hz (show I⊆I from fun _ h=>h) 0 h.many
 dsimp only at hn
 rw[h.width,h.weight] at hn
 obtain⟨_,_,_,_⟩:=hv
 dsimp only[RearGrid19.tighten,Extent19.has]
 omega
theorem selection(h:Rear19 I H S b u m Gr.k B U R W A F)(hz:Gr.admits A)
  (hi:i∈I):Gr.Main (b i) (u i) B U (m i):=by
 have hn:=h.frameCost hz (erase_subset i I) 1 (by rw[card_erase_of_mem hi];exact Nat.sub_le_sub_right h.many 1)
 have hb:=sum_erase_add I b hi
 have hu:=sum_erase_add I u hi
 have he:=sum_erase_add I (fun j=>u j-b j) hi
 have:=h.hD
 have:=h.width
 have:=h.weight
 have:=h.hB
 have:=h.hU
 dsimp only at hn
 exact⟨h.first i hi,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
end Rear19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace RearGrid19
variable{Gr:RearGrid19}{V E:Extent19}{mode j g B U:ℕ}{t:ℚ}
def lower(E:Extent19)(flag:ℕ):LinearBill19:=
 if flag%4=1 then ⟨0,114,979,0,0⟩
 else if flag%4=2 then ⟨0,20,1400,0,0⟩
 else if flag%4=3 then ⟨0,200,1500,0,0⟩
 else ⟨nam3 E.b0 E.u0,0,0,0,0⟩
def upper(E:Extent19)(mode flag:ℕ):LinearBill19:=
 if mode=0 then
  if flag<4 then ⟨naj2 E.b1 E.u1,0,0,0,0⟩
  else ⟨(naC2 E.b1 E.u1:ℤ)-60000,200,1500,0,0⟩
 else if mode=1 then ⟨0,200,1500,0,0⟩
 else ⟨if E.u1≤31 then 19100 else if E.u1≤32 then 22900 else 24126,200,1500,0,0⟩
def permits(Gr:RearGrid19)(mode flag:ℕ)(E:Extent19):Prop:=
 (flag%4=1→94*E.b1≤421*E.u0) ∧
 (flag%4=2→421*E.u1≤94*E.b0) ∧
 (flag%4=3→mode=2∧Gr.k=3)
instance (Gr:RearGrid19) (flag:ℕ):Decidable (Gr.permits mode flag E):=by unfold permits;infer_instance
theorem applies.low(h:Gr.applies mode j g B U t):
  ((naa8*nam3 j g:ℕ):ℚ)≤t:=by
 unfold applies at h
 split at h
 · exact h.item.low
 exact h.1.low
theorem applies.left{flag:ℕ}(h:Gr.applies mode j g B U t)
  (he:E.has j g)(hp:Gr.permits mode flag E):
  ((lower E flag).eval j g B U:ℚ)≤t:=by
 by_cases h₀:flag%4=3
 · obtain⟨rfl,h₁⟩:=hp.2.2 h₀
   simp only[applies,show ¬(2:ℕ)=0 by decide,show ¬(2:ℕ)=1 by decide,if_false] at h
   refine le_trans ?_ (h.2.1 h₁)
   norm_num[lower,h₀,LinearBill19.eval,naf4]
 refine le_trans ?_ h.low
 rw[←Int.cast_natCast,Int.cast_le,Int.natCast_mul]
 unfold lower LinearBill19.eval
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 obtain⟨h₁,h₂,h₃,h₄⟩:=he
 obtain⟨hp₁,hp₂,hp₃⟩:=hp
 unfold nam3
 split_ifs<;>dsimp only<;>omega
theorem applies.right(h:Gr.applies mode j g B U t)(he:E.has j g)(flag:ℕ):
  t≤((upper E mode flag).eval j g B U:ℚ):=by
 unfold applies at h
 split at h
 · rename_i hm
   subst mode
   have hj:=h.item
   have:=h.width
   have:=h.weight
   have:=h.maxB
   have:=h.maxU
   have:=h.slack
   obtain⟨h₀,h₁⟩:=naC2.take (show j≤335 by omega) (show g≤145 by omega)
    hj.large hj.us hj.ux (by omega) hj.line
   have hx:=naC2.mono he.2.1 he.2.2.2
   have hy:=naj2.mono he.2.1 he.2.2.2
   refine hj.cap.trans ?_
   rw[←Int.cast_natCast,Int.cast_le,Int.natCast_mul]
   unfold upper LinearBill19.eval
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   split_ifs<;>dsimp only<;>omega
 rename_i hm
 obtain⟨_,ht⟩:=h
 split at ht
 · rename_i h₁
   refine ht.trans ?_
   norm_num[upper,hm,h₁,LinearBill19.eval,naf4]
 rename_i h₁
 have:=he.2.2.2
 refine ht.2.trans ?_
 rw[←Int.cast_natCast,Int.cast_le,Int.natCast_mul]
 unfold upper LinearBill19.eval nau9
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 split_ifs<;>dsimp only<;>omega
def accepts(E:Extent19)(mode:ℕ)(p:Glide19)(wide:Bool):Prop:=
 (mode=0∧(na2z p.s p.v p.f p.rate wide∨na0i E.b1 E.u1 p.s p.v p.f p.rate)) ∨
 (p.rate=118023∧40*(E.b1-1)≤p.s∧2*E.u1≤p.v+5 ∧
   (p.f=118023^2∨(E.b1≤251∧p.f=7766500000 ∧
    (mode=0∨0<E.b0∧0<E.u0∧naY9 E.b0 E.u0=true))))
instance (p:Glide19) (wide:Bool):Decidable (accepts E mode p wide):=by
 unfold accepts;infer_instance
theorem applies.ticket(h:Gr.applies mode j g B U t)(he:E.has j g)
  {wide:Bool}{p:Glide19}(ha:accepts E mode p wide)(hs:33*p.v≤p.s):
  naL4 j g p.s p.v p.f p.rate wide false:=by
 have hupp (hm:mode=0):nae3 540 235 j g 0 0 0≤187475410:=by
  simp only[applies,hm,if_true] at h
  exact h.item.pocket.upper h.item.us h.item.ux
 obtain⟨hb,hb₁,hu,hu₁⟩:=he
 refine .inl ?_
 rcases ha with ⟨hm,hf|⟨hr,hg,he,hb',hu',hB⟩⟩|⟨hr,hs',hv,hf⟩
 · exact .inr ⟨hupp hm,.inl hf⟩
 · exact .inr ⟨hupp hm,.inr ⟨hr,hb₁.trans hg,he,by omega,by clear * - hu₁ hu'; omega,hB⟩⟩
 refine .inl ⟨hr,by clear * - hs hb₁ hs' hf; omega,hs,by omega,?_⟩
 rcases hf with hf|⟨h₁,h₂,h₃⟩
 · exact .inl hf
 refine .inr ⟨hb₁.trans h₁,h₂,?_⟩
 rcases h₃ with hm|⟨ha,hb',hc⟩
 · exact .inr (hupp hm)
 refine .inl ?_
 unfold naY9 at *
 rw[decide_eq_true_eq,nal6 (ha.trans_le hb) (hb'.trans_le hu)]
 rw[decide_eq_true_eq,nal6 ha hb'] at hc
 exact(naR7 _ _ _ _ _ _ hb hu).trans hc
theorem plain{wide:Bool}{R W:ℕ}{μ:ℚ}(h:nav1 wide false j g B U R W t μ):
  nag3 wide j g B U R W t μ:=by
 obtain⟨n,s,v,f,r,ε,hn,ht,hp⟩:=h
 exact⟨n,s,v,f,r,ε,hn,ht.resolve_right (by simp),hp⟩
end RearGrid19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
universe l
namespace RearPlan19
open RearGrid19
variable(G:RearPlan19)(Gr:RearGrid19)(V E:Extent19)(mode flag:ℕ)
def menu:LinearBill19:=
 if mode=0 then G.main V else if mode=1 then G.low else G.high
def office:ShiftBill19:=⟨G.menu V mode,G.d,Gr.r,Gr.w⟩
def sheet(p:Glide19)(wide:Bool):Prop:=
 accepts E mode p wide∧(G.office Gr V mode).glide E (Gr.crop V E mode) p
  (lower E flag) (upper E mode flag)
instance (p:Glide19) (wide:Bool):Decidable (G.sheet Gr V E mode flag p wide):=by
 unfold sheet;infer_instance
def signed(a:ℕ):Prop:=
 Gr.permits mode (a%8) E ∧
 G.sheet Gr V E mode (a%8) (Glide19.strip E (Gr.crop V E mode) a false) false ∧
  (if (a >>> 3)%64≠0 then (Glide19.strip E (Gr.crop V E mode) a false).rate=118023
   else G.sheet Gr V E mode (a%8) (Glide19.strip E (Gr.crop V E mode) a true) true)
instance (a:ℕ):Decidable (G.signed Gr V E mode a):=by unfold signed;infer_instance
def test(G:RearPlan19)(Gr:RearGrid19)(V E:Extent19)(mode:ℕ):Grade19→Bool
 | .skip=>decide (Gr.skip V E mode)
 | .pay a=>decide (G.signed Gr V E mode a)
 | .fork top l r=>
  G.test Gr V (E.chop top false) mode l && G.test Gr V (E.chop top true) mode r
variable{G Gr V E mode flag}{a B U R W j g:ℕ}{t:ℚ}{s:Grade19}
theorem signed.take(h:G.signed Gr V E mode a)(wide:Bool):
  ∃p,G.sheet Gr V E mode (a%8) p wide:=by
 obtain⟨_,h,f⟩:=h
 cases wide
 · exact⟨_,h⟩
 split at f
 · refine⟨Glide19.strip E (Gr.crop V E mode) a false,?_,h.2⟩
   rcases h.1 with ⟨hm,hf|hn⟩|hc
   · have:=hf.1
     omega
   · exact .inl ⟨hm,.inr hn⟩
   exact .inr hc
 exact⟨_,f⟩
theorem test.sound(h:G.test Gr V E mode s=true)
  (hj:Gr.applies mode j g B U t)(he:E.has j g)(hv:V.has B U)
  (hv₀:0<V.b0)(hr:Gr.r≤R)(hw:Gr.w≤W)(wide:Bool):
  G.atPoint (G.menu V mode) wide j g B U R W t:=by
 induction s generalizing E with
 | skip=>exact(hj.possible hv he (of_decide_eq_true h)).elim
 | pay a=>
  have hs:G.signed Gr V E mode a:=of_decide_eq_true h
  obtain⟨p,h₀,h₁⟩:=hs.take wide
  have hp:0<(Gr.crop V E mode).b0:=by
   unfold RearGrid19.crop
   split<;>simp only[hv₀,lt_max_iff,true_or]
  obtain⟨μ,hμ,hf⟩:=h₁.sound he (hj.crop hv he) hp hr hw
   (hj.left he hs.1) (hj.right he _) (hj.ticket he h₀ h₁.2.1)
  exact⟨μ,hμ,plain hf⟩
 | fork top l r hl hr'=>
  simp only[test,Bool.and_eq_true] at h
  rcases he.chop top with hh|hh
  · exact hl h.1 hh
  exact hr' h.2 hh
theorem finish{A:Anchor19}{q p:Grade19}
  (hz:Gr.admits A)(hg:G.funded Gr V A)
  (h₁:G.test Gr V (Gr.region V 0) 0 s=true)
  (h₂:G.test Gr V (Gr.region V 1) 1 q=true)
  (h₃:G.test Gr V (Gr.region V 2) 2 p=true):na9e.{l} Gr.k A V:=by
 intro α I H S b u m B U R W F h hv wide
 obtain⟨_,_,hw,_⟩:=h.front
 have hr:=hz.2.2.2.1.trans hw.small
 have hu:=hz.2.2.2.2.trans hw.few
 refine collect hg h hz hv ?_ ?_ ?_
 · intro i hi
   have hf:=h.selection hz hi
   have ha:Gr.applies 0 (b i) (u i) B U (m i):=hf
   refine test.sound h₁ ha ?_ hv hg.1 hr hu wide
   have:=hf.item.large
   have:=hf.item.us
   have:=hf.width
   have:=hf.weight
   have:=hv.2.1
   have:=hv.2.2.2
   simp only[region,if_true,Extent19.has]
   omega
 · intro i hi
   obtain⟨ha,hb,hc,hd,he⟩:=h.high i hi
   have hh:Gr.applies 2 (b i) (u i) B U (m i):=by
    simp only[applies,show ¬(2:ℕ)=0 by decide,show ¬(2:ℕ)=1 by decide,if_false]
    exact⟨ha,hd,he⟩
   refine test.sound h₃ hh ?_ hv hg.1 hr hu wide
   have:=ha.ux
   have:=ha.extent.2.2.2
   norm_num[region,Extent19.has,naD1] at this ⊢
   omega
 · intro i hi
   have ha:=h.extra i hi
   have hh:Gr.applies 1 (b i) (u i) B U (m i):=by
    simp only[applies,show ¬(1:ℕ)=0 by decide,if_false,if_true]
    exact ha
   exact test.sound h₂ hh ha.1.extent hv hg.1 hr hu wide
end RearPlan19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
universe l
def naa1(Gr:RearGrid19)(L:List Anchor19)(V:Extent19):Prop:=
 ∀A∈L,Gr.admits A→na9e.{l} Gr.k A V
def nag7(k:ℕ)(L:List Anchor19):Prop:=
 ∀A∈L,na9e.{l} k A ⟨0,0,335-A.r,145-A.w⟩
namespace naa1
variable{Gr:RearGrid19}{L:List Anchor19}{V V₀ V₁:Extent19}
def good(Gr:RearGrid19)(L:List Anchor19)(V:Extent19)(G:RearPlan19)
  (s q p:Grade19):=
 (L.all (fun A=>decide (G.funded Gr V A))) &&
 G.test Gr V (Gr.region V 0) 0 s &&
 G.test Gr V (Gr.region V 1) 1 q &&
 G.test Gr V (Gr.region V 2) 2 p
theorem audit(G:RearPlan19)(s q p:Grade19)
  (hg:good Gr L (Gr.tighten V) G s q p=true):naa1.{l} Gr L V:=by
 intro A ha hz α I H S b u m B U R W F h hv
 simp only[good,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hg
 obtain⟨⟨⟨hf,hm⟩,hs⟩,hh⟩:=hg
 exact RearPlan19.finish hz (hf A ha) hm hs hh h (h.tighten hz hv)
theorem empty(hg:(Gr.tighten V).b1<(Gr.tighten V).b0 ∨
  (Gr.tighten V).u1<(Gr.tighten V).u0):naa1.{l} Gr L V:=by
 intro A ha hz α I H S b u m B U R W F h hv
 obtain⟨_,_,_,_⟩:=h.tighten hz hv
 omega
theorem join(a:naa1.{l} Gr L V₀)(b:naa1.{l} Gr L V₁)
  (h:∀x y,V.has x y→V₀.has x y∨V₁.has x y):naa1.{l} Gr L V:=by
 intro A ha hz α I H S b' u m B U R W F hp hv
 rcases h _ _ hv with hv|hv
 · exact a A ha hz hp hv
 exact b A ha hz hp hv
theorem batch(a:naa1.{l} Gr L V)
  (h:  (L.all (fun A=>decide (Gr.admits A∧V.b0=0∧V.u0=0 ∧
    335-A.r≤V.b1∧145-A.w≤V.u1)))=true):
  nag7.{l} Gr.k L:=by
 intro A ha α I H S b u m B U R W F hp hv
 simp only[List.all_eq_true,decide_eq_true_eq] at h
 obtain⟨hz,hb,hu,h₁,h₂⟩:=h A ha
 exact a A ha hz hp ⟨by omega,hv.2.1.trans h₁,by omega,hv.2.2.2.trans h₂⟩
end naa1
end Aster71.Layers
end
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
universe l
namespace Anchor19
variable(A:Anchor19)
def owed(B U:ℕ):ℤ:=
 let t:=max (A.δ+(if 36≤B+A.r then 630 else 0)+114*B+979*U) (A.η+20*B+1400*U)
 if 36≤B+A.r then max t (A.β+3051*B) else t
theorem owed_le{α:Type l}{H:Finset α}{M e:ℚ}{B U R W:ℕ}
  (hw:A.accept R W M e H.Nonempty)(hb:B+R≤335)(hu:U+W≤145):
  A.owed B U+A.Q R W≤nae2 (B+R) (U+W) 0:=by
 have h₁:=hw.second
 have h₂:=hw.third
 have h₃:=hw.small
 unfold owed nae2
 dsimp only
 have h₄:A.Q R W=84164+114*(R:ℤ)+979*(W:ℤ)-A.δ:=rfl
 split_ifs<;>omega
end Anchor19
namespace RearPlan19
open RearGrid19
variable(G:RearPlan19)(Gr:RearGrid19)(V:Extent19)(A:Anchor19)
def checkShape:Prop:=
 0<V.b0∧0<V.u0∧G.shift V V.b0 V.u0≤0 ∧
  (G.bonus<0→Gr.h=1)∧(0<G.bonus→Gr.k=2)
instance:Decidable (G.checkShape Gr V):=by unfold checkShape;infer_instance
def rateTotal(B U:ℕ):ℤ:=
 (G.s:ℤ)*B+G.t*U+Gr.k*G.shift V B U+G.bonus+G.net A-G.d*A.owed B U
def enough(B U:ℕ):Prop:=
 (nae3 144500 63000 (B+A.r) (U+A.w) 0 0 0:ℤ) +
   naa8*G.rateTotal Gr V A B U≤nag5
variable{G Gr V A}{α:Type l}{I H S:Finset α}{b u:α→ℕ}{m:α→ℚ}
 {B U R W:ℕ}{F:ℚ}{wide:Bool}{s q p:Grade19}
theorem cash(G:RearPlan19)(h:Rear19 I H S b u m Gr.k B U R W A F):
  F+G.d*(A.owed B U:ℚ)*naa8≤(G.net A:ℚ)*naa8+
    G.d*((∑i∈I,m i)+(∑i∈H,m i)+∑i∈S,m i):=by
 obtain⟨M,e,hw,hf,hm⟩:=h.front
 have hn:=A.owed_le hw h.hB h.hU
 have hn':=mul_le_mul_of_nonneg_left (Int.cast_le (R:=ℚ) |>.mpr hn) (Nat.cast_nonneg naa8)
 push_cast at hn' hm
 have h₁:(A.owed B U:ℚ)*naa8+e ≤
   (∑i∈I,m i)+(∑i∈H,m i)+∑i∈S,m i:=by linarith only[hn',hw.first,hm]
 linarith only[G.debit hw hf,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℚ) G.d)]
theorem discounts(hg:G.checkShape Gr V)(h:Rear19 I H S b u m Gr.k B U R W A F)
  (hz:Gr.admits A)(hv:V.has B U):
  (I.card:ℤ)*G.shift V B U≤Gr.k*G.shift V B U∧(H.card:ℤ)*G.bonus≤G.bonus:=by
 have hd:G.shift V B U≤0:=by
  refine le_trans ?_ hg.2.2.1
  unfold shift
  have h₁:=hv.1
  have h₂:=hv.2.2.1
  gcongr
 refine⟨mul_le_mul_of_nonpos_right (by exact_mod_cast h.many) hd,?_⟩
 rcases lt_trichotomy G.bonus 0 with ha|ha|ha
 · obtain⟨M,e,hw,_⟩:=h.front
   have he:=card_pos.mpr (hw.gate (hz.2.2.1 (hg.2.2.2.1 ha)))
   simpa only[one_mul] using mul_le_mul_of_nonpos_right (show(1:ℤ)≤H.card by omega) ha.le
 · simp[ha]
 · have ht:=hg.2.2.2.2 ha
   have hs:=h.size
   simpa only[one_mul] using mul_le_mul_of_nonneg_right (show(H.card:ℤ)≤1 by omega) ha.le
theorem balance(hg:G.checkShape Gr V)(h:Rear19 I H S b u m Gr.k B U R W A F)
  (hz:Gr.admits A)(hv:V.has B U)
  (h₆:G.enough Gr V A B U)
  (hp:∀i∈I,G.atPoint (G.main V) wide (b i) (u i) B U R W (m i))
  (hq:∀i∈H,G.atPoint G.high wide (b i) (u i) B U R W (m i))
  (hr:∀i∈S,G.atPoint G.low wide (b i) (u i) B U R W (m i)):
  ncV0 wide I H S b u m B U R W F:=by
 obtain⟨μ,hμ,h₁⟩:=grouped hp rfl rfl
 obtain⟨η,hη,h₂⟩:=grouped hq rfl rfl
 obtain⟨ν,hν,h₃⟩:=grouped hr rfl rfl
 refine⟨μ,η,ν,?_,h₁,h₂,h₃⟩
 have h₇:=G.cash h
 obtain⟨h₈,h₉⟩:=discounts hg h hz hv
 obtain⟨_,_,hh,_⟩:=h.front
 have hs:=Nat.add_le_add_left hh.small B
 have ht:=Nat.add_le_add_left hh.few U
 have ho:nae3 144500 63000 (B+R) (U+W) 0 0 0 ≤
   nae3 144500 63000 (B+A.r) (U+A.w) 0 0 0:=by
  have hB:=Nat.add_pos_left (hg.1.trans_le hv.1) A.r
  have hU:=Nat.add_pos_left (hg.2.1.trans_le hv.2.2.1) A.w
  rw[nal6 (hB.trans_le hs) (hU.trans_le ht),nal6 hB hU]
  exact naR7 _ _ _ _ _ _ hs ht
 have hb:=Nat.cast_le (α:=ℚ) |>.mpr ho
 have hl:=mul_le_mul_of_nonneg_left (Int.cast_le (R:=ℚ) |>.mpr h₈) (Nat.cast_nonneg naa8)
 have hh':=mul_le_mul_of_nonneg_left (Int.cast_le (R:=ℚ) |>.mpr h₉) (Nat.cast_nonneg naa8)
 unfold enough rateTotal shift at h₆
 have ht':=Int.cast_le (R:=ℚ) |>.mpr h₆
 have he:=congrArg (fun n:ℕ=>(naa8:ℚ)*G.s*n) h.width
 have hf:=congrArg (fun n:ℕ=>(naa8:ℚ)*G.t*n) h.weight
 dsimp only[main,high,low,shift] at hμ hη hν hl
 push_cast at hμ hη hν hb hl hh' ht' he hf
 linarith only[hμ,hη,hν,hb,hl,hh',ht',he,hf,h₇]
theorem charge{A:Anchor19}{q p:Grade19}
  (hz:Gr.admits A)(hg:G.checkShape Gr V)
  (h₀:∀B U,V.has B U→B+A.r≤335→U+A.w≤145→G.enough Gr V A B U)
  (h₁:G.test Gr V (Gr.region V 0) 0 s=true)
  (h₂:G.test Gr V (Gr.region V 1) 1 q=true)
  (h₃:G.test Gr V (Gr.region V 2) 2 p=true):na9e.{l} Gr.k A V:=by
 intro α I H S b u m B U R W F h hv wide
 obtain⟨_,_,hw,_⟩:=h.front
 have hr:=hz.2.2.2.1.trans hw.small
 have hu:=hz.2.2.2.2.trans hw.few
 have hd:=h₀ B U hv ((Nat.add_le_add_left hw.small _).trans h.hB) ((Nat.add_le_add_left hw.few _).trans h.hU)
 refine balance hg h hz hv hd ?_ ?_ ?_
 · intro i hi
   have hf:=h.selection hz hi
   have ha:Gr.applies 0 (b i) (u i) B U (m i):=hf
   refine test.sound h₁ ha ?_ hv hg.1 hr hu wide
   have:=hf.item.large
   have:=hf.item.us
   have:=hf.width
   have:=hf.weight
   have:=hv.2.1
   have:=hv.2.2.2
   simp only[region,if_true,Extent19.has]
   omega
 · intro i hi
   obtain⟨ha,hb,hc,hd,he⟩:=h.high i hi
   have hh:Gr.applies 2 (b i) (u i) B U (m i):=by
    simp only[applies,show ¬(2:ℕ)=0 by decide,show ¬(2:ℕ)=1 by decide,if_false]
    exact⟨ha,hd,he⟩
   refine test.sound h₃ hh ?_ hv hg.1 hr hu wide
   have:=ha.ux
   have:=ha.extent.2.2.2
   norm_num[region,Extent19.has,naD1] at this ⊢
   omega
 · intro i hi
   have ha:=h.extra i hi
   have hh:Gr.applies 1 (b i) (u i) B U (m i):=by
    simp only[applies,show ¬(1:ℕ)=0 by decide,if_false,if_true]
    exact ha
   exact test.sound h₂ hh ha.1.extent hv hg.1 hr hu wide
end RearPlan19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
universe l
namespace RearPlan19
variable(G:RearPlan19)(Gr:RearGrid19)(V:Extent19)(A:Anchor19)
def extreme(a:ℤ)(x y:ℕ):=a*(if 0≤a then (y:ℤ) else x)
def peak(E:Extent19)(s t:ℕ)(offset:ℤ):ℤ:=
 let a:=(G.s:ℤ)-Gr.k*G.gx-G.d*s
 let b:=(G.t:ℤ)-Gr.k*G.gy-G.d*t
 extreme a E.b0 E.b1+extreme b E.u0 E.u1 +
  Gr.k*G.shift V 0 0+G.bonus+G.net A-G.d*offset
def allowanceAt(E:Extent19):ℤ:=
 let v:=min (G.peak Gr V A E 114 979 (A.δ+if 36≤E.b0+A.r then 630 else 0))
  (G.peak Gr V A E 20 1400 A.η)
 if 36≤E.b0+A.r then min v (G.peak Gr V A E 3051 0 A.β) else v
def cell(E:Extent19):Prop:=
  (nae3 144500 63000 (E.b0+A.r) (E.u0+A.w) 0 0 0:ℤ) +
   naa8*G.allowanceAt Gr V A E≤nag5
instance (E:Extent19):Decidable (G.cell Gr V A E):=by unfold cell;infer_instance
def rising(E:Extent19):=decide (E.b1-E.b0<3*(E.u1-E.u0))
def splitCheck(G:RearPlan19)(Gr:RearGrid19)(V:Extent19)(A:Anchor19):ℕ→Extent19→Bool
 | 0,E=>decide (G.cell Gr V A E)
 | n+1,E=>
   decide (G.cell Gr V A E) ||
   (G.splitCheck Gr V A n (E.chop (rising E) false) &&
    G.splitCheck Gr V A n (E.chop (rising E) true))
def adjusted(V:Extent19)(A:Anchor19):Extent19:=
  ⟨V.b0,V.u0,min V.b1 (335-A.r),min V.u1 (145-A.w)⟩
def checkRange:Bool:=
 decide (335<V.b0+A.r∨145<V.u0+A.w) || G.splitCheck Gr V A 20 (adjusted V A)
variable{G Gr V A}{E:Extent19}{B U n:ℕ}
theorem extreme_le(a:ℤ){x y t:ℕ}(hx:x≤t)(hy:t≤y):
  a*t≤extreme a x y:=by
 unfold extreme
 split
 · exact mul_le_mul_of_nonneg_left (by omega) (by omega)
 exact mul_le_mul_of_nonpos_left (by omega) (by omega)
theorem price_peak(G:RearPlan19)(Gr:RearGrid19)(V:Extent19)(A:Anchor19)
  (h:E.has B U)(s t:ℕ)(q:ℤ)(hq:q+(s:ℤ)*B+(t:ℤ)*U≤A.owed B U):
  G.rateTotal Gr V A B U≤G.peak Gr V A E s t q:=by
 obtain⟨hx,hx',hy,hy'⟩:=h
 unfold rateTotal peak shift
 dsimp only
 have h₁:=extreme_le ((G.s:ℤ)-Gr.k*G.gx-G.d*s) hx hx'
 have h₂:=extreme_le ((G.t:ℤ)-Gr.k*G.gy-G.d*t) hy hy'
 have h₃:=mul_le_mul_of_nonneg_left hq (Int.ofNat_nonneg G.d)
 simp only[Nat.cast_zero]
 linarith only[h₁,h₂,h₃]
theorem price_le(G:RearPlan19)(Gr:RearGrid19)(V:Extent19)(A:Anchor19)
  (h:E.has B U):G.rateTotal Gr V A B U≤G.allowanceAt Gr V A E:=by
 have hx:=h.1
 have hp:=G.price_peak Gr V A h
 have h₁:=hp 114 979 (A.δ+if 36≤E.b0+A.r then 630 else 0)
  (by unfold Anchor19.owed;dsimp only;split_ifs<;>omega)
 have h₂:=hp 20 1400 A.η (by unfold Anchor19.owed;dsimp only;split_ifs<;>omega)
 unfold allowanceAt
 dsimp only
 split
 · rename_i hq
   rw[if_pos hq] at h₁
   refine le_min (le_min h₁ h₂) (hp 3051 0 _ ?_)
   unfold Anchor19.owed
   dsimp only
   split_ifs<;>omega
 rename_i hq
 rw[if_neg hq] at h₁
 exact le_min h₁ h₂
theorem cell.sound(h:G.cell Gr V A E)(he:E.has B U)
  (hx:0<E.b0)(hy:0<E.u0):G.enough Gr V A B U:=by
 have hb:=Nat.add_le_add_right he.1 A.r
 have hu:=Nat.add_le_add_right he.2.2.1 A.w
 have hp:=Nat.add_pos_left hx A.r
 have hq:=Nat.add_pos_left hy A.w
 have ho:nae3 144500 63000 (B+A.r) (U+A.w) 0 0 0 ≤
   nae3 144500 63000 (E.b0+A.r) (E.u0+A.w) 0 0 0:=by
  rw[nal6 (hp.trans_le hb) (hq.trans_le hu),nal6 hp hq]
  exact naR7 _ _ _ _ _ _ hb hu
 exact le_trans (add_le_add (Int.ofNat_le.mpr ho)
  (mul_le_mul_of_nonneg_left (G.price_le Gr V A he) (by positivity))) h
theorem forward{i d:Bool}(he:E.has B U)(hx:0<E.b0)(hy:0<E.u0):
  0<(E.chop i d).b0∧0<(E.chop i d).u0:=by
 cases i<;>cases d<;>simp[Extent19.chop,hx,hy]
theorem splitCheck.sound(h:G.splitCheck Gr V A n E=true)(he:E.has B U)
  (hx:0<E.b0)(hy:0<E.u0):G.enough Gr V A B U:=by
 induction n generalizing E with
 | zero=>
  exact cell.sound (of_decide_eq_true h) he hx hy
 | succ n ih=>
  simp only[splitCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h|⟨l,r⟩
  · exact h.sound he hx hy
  rcases he.chop (rising E) with hs|hs
  · exact ih l hs (forward he hx hy).1 (forward he hx hy).2
  exact ih r hs (forward he hx hy).1 (forward he hx hy).2
theorem checkRange.sound(h:G.checkRange Gr V A=true)(hg:G.checkShape Gr V)
  (he:V.has B U)(hb:B+A.r≤335)(hu:U+A.w≤145):
  G.enough Gr V A B U:=by
 simp only[checkRange,Bool.or_eq_true,decide_eq_true_eq] at h
 obtain⟨h₀,h₁,h₂,h₃⟩:=he
 rcases h with h|h
 · omega
 apply splitCheck.sound h _ hg.1 hg.2.1
 dsimp only[adjusted,Extent19.has]
 clear * - hb hu h₀ h₁ h₂ h₃; omega
end RearPlan19
namespace naa1
variable{Gr:RearGrid19}{L:List Anchor19}{V:Extent19}
def verified(Gr:RearGrid19)(L:List Anchor19)(V:Extent19)(G:RearPlan19)
  (s q p:Grade19):=
 decide (G.checkShape Gr V) && (L.all (G.checkRange Gr V)) &&
 G.test Gr V (Gr.region V 0) 0 s &&
 G.test Gr V (Gr.region V 1) 1 q &&
 G.test Gr V (Gr.region V 2) 2 p
theorem settle(G:RearPlan19)(s q p:Grade19)
  (hg:verified Gr L (Gr.tighten V) G s q p=true):naa1.{l} Gr L V:=by
 intro A ha hz α I H S b u m B U R W F h hv
 simp only[verified,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hg
 obtain⟨⟨⟨⟨hc,hf⟩,hm⟩,hs⟩,hh⟩:=hg
 refine RearPlan19.charge hz hc ?_ hm hs hh h (h.tighten hz hv)
 intro B U hv
 exact RearPlan19.checkRange.sound (hf A ha) hc hv
end naa1
end Aster71.Layers
end
end
end
