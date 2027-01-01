import ProximityPrize.SubmissionLower.JointRecipe
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace Iris71.JointStep.LensData.Rebuild.Quick
/-- Use a corner of the rectangle as well as its midpoint to keep the
    denominator of the third-power bound away from zero. -/
def freeVector(p:LensData)(a b l m:ℕ):Vector:=
 let j:=l+1+m
 let H:=(a+b+430000-2*p.z)*672
 let trial:=guess p j H
 let q:=trial (trial (trial 0).next).next
 let w:=min q.w (H*scale/(p.T*j))
 let f:=max 1 (scale-w*w/scale)
 let u:=min scale (max 1 ((p.a*m-(a+215000-p.z)*672)*scale*scale /
  max 1 (m*(p.a*scale-w*p.T))))
 ⟨f,max 1 (f*scale/(f+min (3*scale*scale/q.u) (8*scale*scale/u))),w,0⟩
/-- Twelve-bit abscissas, in order of increasing time and radial index. -/
def ordinate(p:LensData)(v:Vector)(t j w d:ℕ):Point:=
 (form p v t j).vertex (w%4096*32768) d
def active(p:LensData)(a b l m w:ℕ):Band:=
 let v:=vector p a b l m (w%64)
 let x:=ordinate p v a (l+1) (w >>> 6) 0
 let y:=ordinate p v a m (w >>> 18) x.D
 let z:=ordinate p v b (l+1) (w >>> 30) 0
 let t:=ordinate p v b m (w >>> 42) z.D
 ⟨v.f,scale,v.c,v.w,v.ρ,x,y,z,t⟩
/-- The next low bit selects the free bound or four certified points.
    The checker recomputes and tests every inequality on the actual grid. -/
def bands(p:LensData)(a b n f:ℕ):ℕ→ℕ→ List (ℕ×Band)
 | 0,_=>[]
 | i+1,w=>
  let l:=f+(672-f)*i/n
  let m:=f+(672-f)*(i+1)/n
  if w%2=0 then
   (l,loose p (freeVector p a b l m) a b l m) :: bands p a b n f i (w >>> 1)
  else
   (l,active p a b l m (w >>> 1)) :: bands p a b n f i (w >>> 55)
def upper(w:ℕ):=w%33554432
def strip(p:LensData)(a w:ℕ):Piece:=
 let n:=(w >>> 25)%64
 let xs:=bands p a (upper w) n (floorAt p a) n (w >>> 31)
 let s:=amounts xs 672
 .band (max s.1 s.2) s.2 xs
def tail(p:LensData):List ℕ→ℕ→ℕ→Bool
 | [],x,_=>decide (0<x∧p.Zero x 672)
 | w::ws,x,b=>
  let y:=upper w
  let f:=strip p x w
  let a:=f.cost x y
  decide (x<y∧a≤b) && f.test p x y && tail p ws y (b-a)
structure Grid where
 split:ℕ
 count:ℕ
 hints:List ℕ
def edge(g:Grid)(i:ℕ):=
 300000+(g.split-300000)*i/g.count
def initial(p:LensData)(t:ℕ):Piece:=
 let A:=p.lo*t*t*min t p.δ*(t+170000)/(200*p.δ*scale)
 let improve:=fun h=>A*scale*scale /
  ((2*t+510000)*scale*scale+170000*h*h-(t+510000)*h*scale)
 let h:=improve (improve (improve 0))
 let x:=scale-(h-1)
 let r:=divUp (x^3) (scale*scale)
 .pre (x*x/scale) r (Root.radical (Root.radical (r*scale^3)))
def walk(p:LensData)(g:Grid):ℕ→ℕ→ℕ→Bool
 | i,0,b=>tail p g.hints (edge g i) b
 | i,k+1,b=>
  let x:=edge g i
  let y:=edge g (i+1)
  let f:=initial p x
  let a:=f.cost x y
  decide (x<y∧a≤b) && f.test p x y && walk p g (i+1) k (b-a)
def test(p:LensData)(g:Grid)(M:ℕ):Bool:=
 let x:=edge g 0
 let b:=M*den-((215000+x)*den+1)
 decide ((215000+x)*den+b<M*den) && walk p g 0 g.count b
def Done(p:LensData)(x b:ℕ):Prop:=
 ∃y,0<y∧p.Zero y 672∧p.Block x y b
theorem step{p:LensData}{x y b:ℕ}{f:Piece}
  (h:x<y∧f.cost x y≤b)(hf:f.test p x y=true)
  (hr:Done p y (b-f.cost x y)):Done p x b:=by
 obtain⟨z,hz,h0,hb⟩:=hr
 refine⟨z,hz,h0,?_⟩
 intro m tab c hp hs ht hpay
 have hq:=Piece.sound hp hs ht h.1 hf (hb hp hs ht hpay)
 rwa[←add_assoc,Nat.add_sub_of_le h.2] at hq
theorem tail_ok{p:LensData}{ws:List ℕ}{x b:ℕ}
  (h:tail p ws x b=true):Done p x b:=by
 induction ws generalizing x b with
 | nil=>
  simp only[tail,decide_eq_true_eq] at h
  refine⟨x,h.1,h.2,?_⟩
  intro m tab c hp hs ht hpay
  exact hpay.mono (by unfold integral;gcongr;omega)
 | cons w ws ih=>
  simp only[tail,Bool.and_eq_true,decide_eq_true_eq] at h
  exact step h.1.1 h.1.2 (ih h.2)
theorem walk_ok{p:LensData}{g:Grid}{i k b:ℕ}
  (h:walk p g i k b=true):Done p (edge g i) b:=by
 induction k generalizing i b with
 | zero=>exact tail_ok h
 | succ k ih=>
  simp only[walk,Bool.and_eq_true,decide_eq_true_eq] at h
  exact step h.1.1 h.1.2 (ih h.2)
theorem reject{p:LensData}{g:Grid}{M:ℕ}
  (tab:Layers (unitR M))(hs:p.Supply tab)(hb:p.PreSupply tab)(hp:p.Good)
  (h:test p g M=true):False:=by
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨y,hy,hz,hb'⟩:=walk_ok h.2
 exact Block.reject tab hb' hs hb hp hy hz h.1
end Iris71.JointStep.LensData.Rebuild.Quick
