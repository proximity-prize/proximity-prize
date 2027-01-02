import ProximityPrize.SubmissionLower.RouteFixed20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
section
namespace ahk.hJ4.kvQ.kBO.kBP
/-- Use a corner of the rectangle as well as its midpoint to keep the
    denominator of the third-power bound away from zero. -/
def kDk(p:kvQ)(a b l m:ℕ):Vector:=
 let j:=l+1+m
 let H:=(a+b+430000-2*p.z)*672
 let aNw:=gbp p j H
 let q:=aNw (aNw (aNw 0).next).next
 let w:=min q.w (H*scale/(p.T*j))
 let f:=max 1 (scale-w*w/scale)
 let u:=min scale (max 1 ((p.a*m-(a+215000-p.z)*672)*scale*scale /
  max 1 (m*(p.a*scale-w*p.T))))
 ⟨f,max 1 (f*scale/(f+min (3*scale*scale/q.u) (8*scale*scale/u))),w,0⟩
/-- Twelve-bit abscissas, in order of increasing time and radial index. -/
def ordinate(p:kvQ)(v:Vector)(t j w d:ℕ):Point:=
 (form p v t j).vertex (w%4096*32768) d
def active(p:kvQ)(a b l m w:ℕ):aB3:=
 let v:=vector p a b l m (w%64)
 let x:=ordinate p v a (l+1) (w >>> 6) 0
 let y:=ordinate p v a m (w >>> 18) x.D
 let z:=ordinate p v b (l+1) (w >>> 30) 0
 let t:=ordinate p v b m (w >>> 42) z.D
 ⟨v.f,scale,v.c,v.w,v.ρ,x,y,z,t⟩
/-- The next low bit selects the free bound or four certified points.
    The checker recomputes and tests every inequality on the actual grid. -/
def dOq(p:kvQ)(a b n f:ℕ):ℕ→ℕ→ List (ℕ×aB3)
 | 0,_=>[]
 | i+1,w=>
  let l:=f+(672-f)*i/n
  let m:=f+(672-f)*(i+1)/n
  if w%2=0 then
   (l,kDm p (kDk p a b l m) a b l m) :: dOq p a b n f i (w >>> 1)
  else
   (l,active p a b l m (w >>> 1)) :: dOq p a b n f i (w >>> 55)
def upper(w:ℕ):=w%268435456
def aha(p:kvQ)(a w:ℕ):hOb:=
 let n:=(w >>> 28)%64
 let xs:=dOq p a (upper w) n (fsv p a) n (w >>> 34)
 let s:=kDZ xs 672
 .band (max s.1 s.2) s.2 xs
def tail(p:kvQ):List ℕ→ℕ→ℕ→Bool
 | [],x,_=>decide (0<x∧p.Zero x 672)
 | w::ws,x,b=>
  let y:=upper w
  let f:=aha p x w
  let a:=f.cost x y
  decide (x<y∧a≤b) && f.test p x y && tail p ws y (b-a)
structure aAv where
 split:ℕ
 count:ℕ
 hints:List ℕ
def edge(g:aAv)(i:ℕ):=
 300000+(g.split-300000)*i/g.count
def initial(p:kvQ)(t:ℕ):hOb:=
 let A:=p.lo*t*t*min t p.δ*(t+170000)/(200*p.δ*scale)
 let aAL:=fun h=>A*scale*scale /
  ((2*t+510000)*scale*scale+170000*h*h-(t+510000)*h*scale)
 let h:=aAL (aAL (aAL 0))
 let x:=scale-(h-1)
 let r:=kcV (x^3) (scale*scale)
 .pre (x*x/scale) r (Root.radical (Root.radical (r*scale^3)))
def bfx(p:kvQ)(g:aAv):ℕ→ℕ→ℕ→Bool
 | i,0,b=>tail p g.hints (edge g i) b
 | i,k+1,b=>
  let x:=edge g i
  let y:=edge g (i+1)
  let f:=initial p x
  let a:=f.cost x y
  decide (x<y∧a≤b) && f.test p x y && bfx p g (i+1) k (b-a)
def test(p:kvQ)(g:aAv)(M:ℕ):Bool:=
 let x:=edge g 0
 let b:=M*den-((215000+x)*den+1)
 decide ((215000+x)*den+b<M*den) && bfx p g 0 g.count b
def bGX(p:kvQ)(x b:ℕ):Prop:=
 ∃y,0<y∧p.Zero y 672∧p.Block x y b
theorem step{p:kvQ}{x y b:ℕ}{f:hOb}
  (h:x<y∧f.cost x y≤b)(hf:f.test p x y=true)
  (hr:bGX p y (b-f.cost x y)):bGX p x b:=by
 obtain⟨z,hz,h0,hb⟩:=hr
 refine⟨z,hz,h0,?_⟩
 intro m tab c hp hs ht hpay
 have hq:=hOb.sound hp hs ht h.1 hf (hb hp hs ht hpay)
 rwa[←add_assoc,Nat.add_sub_of_le h.2] at hq
theorem kD0{p:kvQ}{ws:List ℕ}{x b:ℕ}
  (h:tail p ws x b=true):bGX p x b:=by
 induction ws generalizing x b with
 | nil=>
  simp only[tail,decide_eq_true_eq] at h
  refine⟨x,h.1,h.2,?_⟩
  intro m tab c hp hs ht hpay
  exact hpay.mono (by unfold integral;gcongr;omega)
 | cons w ws ih=>
  simp only[tail,Bool.and_eq_true,decide_eq_true_eq] at h
  exact step h.1.1 h.1.2 (ih h.2)
theorem kD1{p:kvQ}{g:aAv}{i k b:ℕ}
  (h:bfx p g i k b=true):bGX p (edge g i) b:=by
 induction k generalizing i b with
 | zero=>exact kD0 h
 | succ k ih=>
  simp only[bfx,Bool.and_eq_true,decide_eq_true_eq] at h
  exact step h.1.1 h.1.2 (ih h.2)
theorem aPM{p:kvQ}{g:aAv}{M:ℕ}
  (tab:aeP (kvO M))(hs:p.aCO tab)(hb:p.kBM tab)(hp:p.amg)
  (h:test p g M=true):False:=by
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨y,hy,hz,hb'⟩:=kD1 h.2
 exact Block.aPM tab hb' hs hb hp hy hz h.1
end ahk.hJ4.kvQ.kBO.kBP
end
section
set_option backward.isDefEq.respectTransparency false
namespace ahk.hJ4.kvQ.kBO.kBN
open kBP
private theorem kDq(x u d:ℕ)(h:0<d):x≤((x+d-1-u)/d)*d+u:=by
 have hd:=Nat.mod_add_div (x+d-1-u) d
 have ht:=Nat.mod_lt (x+d-1-u) h
 rw[Nat.mul_comm d] at hd
 omega
private theorem upper_div'(x d:ℕ)(h:0<d):x≤d*kcV x d:=by
 simpa only[Nat.sub_zero,Nat.add_zero,kcV,Nat.mul_comm d] using kDq x 0 d h
private theorem kDp(n:ℕ):(Root.radical n)^2≤n:=by
 suffices ∀z:ℕ,(min z (n/z))^2≤n by
  unfold Root.radical
  exact this _
 intro z
 rw[sq]
 exact(Nat.mul_le_mul (min_le_right _ _) (min_le_left _ _)).trans (Nat.div_mul_le_self n z)
/-- The intercept in form uses the nonnegative part of the coefficient
    of k. Its single rounded quotient covers every k from zero to j. -/
private theorem kDj(x y A B k j U d:ℕ)(hd:0<d)(hk:k≤j):
  x+y+A*k≤((x+(y+(A-B)*j+d-1)-U)/d)*d+U+B*k:=by
 have h:=kDq (x+y+(A-B)*j) U d hd
 rw[show x+y+(A-B)*j+d-1-U=x+(y+(A-B)*j+d-1)-U by omega] at h
 have ha:=Nat.mul_le_mul_right k (show A≤B+(A-B) by omega)
 rw[Nat.add_mul] at ha
 have hb:=Nat.mul_le_mul_left (A-B) hk
 omega
variable{p:kvQ}{v:Vector}{t j k:ℕ}{P Q R:Point}
def Admissible(v:Vector):Prop:=0<v.f∧0<v.c∧v.ρ≤ scale
private theorem plane(ht:0<p.T)(hk:k≤j)
  (hp:P.d=(form p v t j).value P.x):
  Segment.kDo ⟨v.f,scale,v.c,v.w,v.ρ,Q,R⟩ P t p.z p.a p.T j k=true:=by
 let xx:=12*v.c*672*v.ρ*p.T*P.x
 let yy:=(scale+v.c)*(2*v.w*scale*(p.a*j+672*p.z))+3*v.c*(scale-v.ρ)*j*scale*p.T
 let aa:=v.f*scale*scale*p.T+(scale+v.c)*((scale*scale+v.w*v.w)*p.T)
 let bb:=(scale+v.c)*(2*v.w*scale*p.a)+9*v.c*v.ρ*scale*p.T
 let uu:=(scale+v.c)*2*v.w*scale*672*(t+215000)
 let d:=672*scale*scale*p.T
 have hd:0<d:=Nat.mul_pos (by decide) ht
 have h:xx+yy+aa*k≤P.d*d+uu+bb*k:=by
  rw[hp]
  exact kDj xx yy aa bb k j uu d hd hk
 unfold Segment.kDo
 apply decide_eq_true
 refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
 · dsimp only[xx,yy,aa,scale]
   ring
 · dsimp only[d,uu,bb,scale]
   ring
private structure kDf(p:kvQ)(v:Vector)(t j:ℕ)(P:Point):Prop where
 value:P.d=(form p v t j).value P.x
 cost:kcV (P.d*P.d*P.d*scale) (108*v.f*scale*v.c)≤P.D
 square:P.y^2≤P.x*P.D
private theorem kDf.checked(h:kDf p v t j P)(ht:0<p.T)(hv:Admissible v):
  Segment.kvL ⟨v.f,scale,v.c,v.w,v.ρ,Q,R⟩ P t p.z p.a p.T j=true:=by
 simp only[Segment.kvL,Bool.and_eq_true,decide_eq_true_eq]
 refine⟨⟨⟨h.square,?_⟩,plane ht (Nat.zero_le _) h.value⟩,plane ht le_rfl h.value⟩
 have hc:0<108*v.f*scale*v.c:=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hv.1) (by decide)) hv.2.1
 rw[pow_succ,sq]
 exact(upper_div' _ _ hc).trans (Nat.mul_le_mul_left _ h.cost)
def cfx(f:aB3)(t u:ℕ)(p:kvQ)(l m:ℕ):Bool:=
 decide (f.free l m) ||
  (decide (((u≤p.s∧(u≤p.δ∨p.δ≤t))∨p.s≤t)∧f.ordered) &&
   aB3.kvw (aB3.atTime t u p.s p.δ p.lo (l+1) f.kvz f.kvA) &&
   aB3.kvw (aB3.atTime t u p.s p.δ p.lo m f.kvJ f.kvK))
private theorem checked{x y:Point}{a b l m:ℕ}
  (hp:p.amg)(hv:Admissible v)
  (h₀:kDf p v a (l+1) x)(h₁:kDf p v b (l+1) y)
  (h₂:kDf p v a m Q)(h₃:kDf p v b m R)
  (hc:cfx ⟨v.f,scale,v.c,v.w,v.ρ,x,Q,y,R⟩ a b p l m=true):
  aB3.good ⟨v.f,scale,v.c,v.w,v.ρ,x,Q,y,R⟩ a b p.s p.δ p.lo p.z p.a p.T l m=true:=by
 unfold aB3.good
 simp only[Bool.and_eq_true]
 exact⟨⟨⟨⟨⟨decide_eq_true ⟨hp.2.1,hv.1,by decide,hv.2.1,hv.2.2⟩,
  h₀.checked hp.2.2 hv⟩,h₁.checked hp.2.2 hv⟩,h₂.checked hp.2.2 hv⟩,h₃.checked hp.2.2 hv⟩,hc⟩
private theorem generated(p:kvQ)(v:Vector)(t j x d:ℕ):
  kDf p v t j (ordinate p v t j x d):=by
 exact⟨rfl,le_max_right _ _,kDp _⟩
private theorem positive(n:ℕ):0< max 1 n:=(show 0<1 by decide).trans_le (le_max_left 1 n)
private theorem admissible(p:kvQ)(a b l m z:ℕ):
  Admissible (vector p a b l m z):=by
 unfold vector
 dsimp only
 split
 · exact⟨positive _,positive _,Nat.zero_le _⟩
 · exact⟨positive _,positive _,min_le_left _ _⟩
theorem kDg{a b l m w:ℕ}(hp:p.amg)
  (h:cfx (active p a b l m w) a b p l m=true):
  (active p a b l m w).good a b p.s p.δ p.lo p.z p.a p.T l m=true:=by
 exact checked hp (admissible p a b l m (w%64))
  (generated _ _ _ _ _ _) (generated _ _ _ _ _ _)
  (generated _ _ _ _ _ _) (generated _ _ _ _ _ _) h
private def kDh(p:kvQ)(v:Vector)(t j:ℕ):Point:=
 let r:=form p v t j
 let x:=kcV (j*scale) 672
 let d:=r.value x
 ⟨x,0,kcV (d*d*d*scale) r.prod,d⟩
private theorem kDi(p:kvQ)(v:Vector)(t j:ℕ):
  kDf p v t j (kDh p v t j):=⟨rfl,le_rfl,Nat.zero_le _⟩
theorem kDn{a b l m:ℕ}(hp:p.amg)(hv:Admissible v):
  (kDm p v a b l m).good a b p.s p.δ p.lo p.z p.a p.T l m=true:=by
 apply checked hp hv (kDi p v a (l+1)) (kDi p v b (l+1))
  (kDi p v a m) (kDi p v b m)
 rw[cfx,Bool.or_eq_true]
 left
 apply decide_eq_true
 have h (j:ℕ):scale*j≤672*kcV (j*scale) 672:=by
  rw[mul_comm scale]
  exact upper_div' _ _ (by decide)
 exact⟨h _,h _,h _,h _⟩
theorem kDl{a b l m:ℕ}(hp:p.amg):
  (kDm p (kDk p a b l m) a b l m).good a b p.s p.δ p.lo p.z p.a p.T l m=true:=
 kDn hp ⟨positive _,positive _,Nat.zero_le _⟩
end ahk.hJ4.kvQ.kBO.kBN
end
section
set_option backward.isDefEq.respectTransparency false
namespace ahk.hJ4.kvQ.kBO.kBN
open kBP
private def review(p:kvQ)(a b n f:ℕ):ℕ→ℕ→ℕ→Bool
 | 0,_,m=>decide (m=0∨0<a∧p.Zero a m)
 | i+1,w,M=>
  let l:=f+(672-f)*i/n
  let m:=f+(672-f)*(i+1)/n
  decide (l<m∧m=M) &&
   (if w%2=0 then review p a b n f i (w >>> 1) l else
    cfx (active p a b l m (w >>> 1)) a b p l m && review p a b n f i (w >>> 55) l)
private theorem one{p:kvQ}{a b l m:ℕ}{g:aB3}{xs:List (ℕ×aB3)}
  (hl:l< m)(hg:g.good a b p.s p.δ p.lo p.z p.a p.T l m=true)
  (h:∀c d,(kDZ xs l).1≤c→(kDZ xs l).2≤d→fits p a b xs l c d=true)
  (c d:ℕ)(hc:(kDZ ((l,g)::xs) m).1≤c)(hd:(kDZ ((l,g)::xs) m).2≤d):
  fits p a b ((l,g)::xs) m c d=true:=by
 simp only[kDZ] at hc hd
 rw[fits,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
 exact⟨⟨⟨hl,(Nat.le_add_right _ _).trans hc,(Nat.le_add_right _ _).trans hd⟩,hg⟩,
  h _ _ (by omega) (by omega)⟩
private theorem kEm{p:kvQ}(hp:p.amg){a b n f i w M:ℕ}
  (h:review p a b n f i w M=true)(c d:ℕ)
  (hc:(kDZ (dOq p a b n f i w) M).1≤c)
  (hd:(kDZ (dOq p a b n f i w) M).2≤d):
  fits p a b (dOq p a b n f i w) M c d=true:=by
 induction i generalizing w M c d with
 | zero=>exact h
 | succ i ih=>
  simp only[review,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨hlt,rfl⟩,h⟩:=h
  by_cases hw:w%2=0
  · simp only[dOq,if_pos hw] at hc hd ⊢
    rw[if_pos hw] at h
    exact one hlt (kDl hp) (ih h) c d hc hd
  · simp only[dOq,if_neg hw] at hc hd ⊢
    rw[if_neg hw,Bool.and_eq_true] at h
    exact one hlt (kDg hp h.1) (ih h.2) c d hc hd
private theorem d3y{p:kvQ}(hp:p.amg){a w:ℕ}
  (h:review p a (kBP.upper w) ((w >>> 28)%64) (fsv p a) ((w >>> 28)%64) (w >>> 34) 672=true):
  hOb.test p a (kBP.upper w) (kBP.aha p a w)=true:=by
 simp only[kBP.aha,hOb.test,Bool.and_eq_true,decide_eq_true_eq]
 exact⟨le_max_right _ _,kEm hp h _ _ (le_max_left _ _) le_rfl⟩
private def finish(p:kvQ):List ℕ→ℕ→ℕ→Bool
 | [],x,_=>decide (0<x∧p.Zero x 672)
 | w::ws,x,b=>
  let y:=kBP.upper w
  let n:=(w >>> 28)%64
  let a:=hOb.cost x y (kBP.aha p x w)
  decide (x<y∧a≤b) && review p x y n (fsv p x) n (w >>> 34) 672 &&
   finish p ws y (b-a)
private theorem kEl{p:kvQ}(hp:p.amg){xs:List ℕ}{x b:ℕ}
  (h:finish p xs x b=true):kBP.tail p xs x b=true:=by
 induction xs generalizing x b with
 | nil=>exact h
 | cons w ws ih=>
  simp only[finish,Bool.and_eq_true] at h
  rw[kBP.tail,Bool.and_eq_true,Bool.and_eq_true]
  exact⟨⟨h.1.1,d3y hp h.1.2⟩,ih h.2⟩
private def hHU(p:kvQ)(g:kBP.aAv):ℕ→ℕ→ℕ→Bool
 | i,0,b=>finish p g.hints (kBP.edge g i) b
 | i,k+1,b=>
  let x:=kBP.edge g i
  let y:=kBP.edge g (i+1)
  let f:=kBP.initial p x
  let a:=hOb.cost x y f
  decide (x<y∧a≤b) && hOb.test p x y f && hHU p g (i+1) k (b-a)
def verify(p:kvQ)(g:kBP.aAv)(M:ℕ):Bool:=
 let x:=kBP.edge g 0
 let b:=M*den-((215000+x)*den+1)
 decide ((215000+x)*den+b<M*den) && hHU p g 0 g.count b
private theorem kEk{p:kvQ}(hp:p.amg){g:kBP.aAv}{i k b:ℕ}
  (h:hHU p g i k b=true):kBP.bfx p g i k b=true:=by
 induction k generalizing i b with
 | zero=>exact kEl hp h
 | succ k ih=>
  simp only[hHU,Bool.and_eq_true] at h
  simp only[kBP.bfx,Bool.and_eq_true]
  exact⟨h.1,ih h.2⟩
theorem kBT{p:kvQ}(hp:p.amg){g:kBP.aAv}{M:ℕ}
  (h:verify p g M=true):kBP.test p g M=true:=by
 simp only[verify,kBP.test,Bool.and_eq_true] at h ⊢
 exact⟨h.1,kEk hp h.2⟩
end ahk.hJ4.kvQ.kBO.kBN
end
