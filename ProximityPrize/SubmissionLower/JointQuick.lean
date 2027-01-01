import ProximityPrize.SubmissionLower.JointRecipe
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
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
/-- The first part of a grid depends only on the three clock parameters.
    The packed fields specify witnesses and every call to preGood still
    checks the original clock conditions. -/
structure Grid where
 split:ℕ
 count:ℕ
 data:ℕ

def edge(g:Grid)(i:ℕ):=
 Nat.add 300000 (Nat.div (Nat.mul (Nat.sub g.split 300000) i) g.count)

def initial(g:Grid)(i:ℕ):Piece:=
 let row:=Nat.shiftRight g.data (Nat.mul 37 i)
 let d:=Nat.land row 4194303
 let excess:=Nat.land (Nat.shiftRight row 22) 32767
 let x:=Nat.sub scale d
 let r:=divUp (Nat.mul (Nat.mul x x) x) (Nat.mul scale scale)
 let w4:=Nat.sub scale (Nat.add (Nat.div (Nat.mul 3 d) 4) excess)
 .pre (Nat.div (Nat.mul x x) scale) r w4

def opening(s δ lo:ℕ)(x y:ℕ):Piece→Bool
 | .pre w r w4=>decide (0<x∧x≤s*95/100) && preGood (s*95/100) δ lo x w r w4
 | .band ..=>false

def walk(s δ lo:ℕ)(g:Grid)(rest:ℕ):ℕ→ℕ→ℕ→Bool
 | _,0,b=>Nat.beq b rest
 | i,k+1,b=>
  let x:=edge g i
  let y:=edge g (i+1)
  let f:=initial g i
  let a:=f.cost x y
  decide (x<y∧a≤b) && opening s δ lo x y f && walk s δ lo g rest (i+1) k (b-a)

def test(s δ lo:ℕ)(g:Grid)(rest M:ℕ):Bool:=
 let x:=edge g 0
 let b:=M*den-((215000+x)*den+1)
 decide ((215000+x)*den+b<M*den) && walk s δ lo g rest 0 g.count b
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
theorem walk_ok{p:LensData}{g:Grid}{i k b rest:ℕ}
  (h:walk p.s p.δ p.lo g rest i k b=true)
  (last:Done p (edge g (i+k)) rest):Done p (edge g i) b:=by
 induction k generalizing i b with
 | zero=>
  simp only[walk,Nat.beq_eq] at h
  subst b
  exact last
 | succ k ih=>
  simp only[walk,Bool.and_eq_true,decide_eq_true_eq] at h
  have hfirst : (initial g i).test p (edge g i) (edge g (i+1))=true:=h.1.2
  apply step h.1.1 hfirst
  apply ih h.2
  rwa [show i+1+k=i+(k+1) by omega]

theorem reject{p:LensData}{g:Grid}{M rest:ℕ}{ws:List ℕ}
  (tab:Layers (unitR M))(hs:p.Supply tab)(hb:p.PreSupply tab)(hp:p.Good)
  (h:test p.s p.δ p.lo g rest M=true)
  (ht:tail p ws (edge g g.count) rest=true):False:=by
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
 have last:=tail_ok ht
 have first:=walk_ok (p:=p) h.2 (by rw [Nat.zero_add];exact last)
 obtain⟨y,hy,hz,hb'⟩:=first
 exact Block.reject tab hb' hs hb hp hy hz h.1
end Iris71.JointStep.LensData.Rebuild.Quick
