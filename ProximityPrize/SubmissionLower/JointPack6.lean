import ProximityPrize.SubmissionLower.JointCards
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
namespace Iris71.JointStep.LensData
namespace Rebuild
def scale:ℕ:=100000000
structure Vector where
 f:ℕ
 c:ℕ
 w:ℕ
 ρ:ℕ
def divUp(a b:ℕ):=(a+b-1)/b
structure Trial where
 w:ℕ
 f:ℕ
 u:ℕ
def guess(p:LensData)(j H k:ℕ):Trial:=
 let w:=(scale-k)*p.T/p.a
 let f:=max 1 (scale-(w*w)/scale)
 let u:=min scale (max 1 ((p.a*j-H)*scale*scale/max 1 (j*(p.a*scale-w*p.T))))
 ⟨w,f,u⟩
def Trial.next(q:Trial):=q.f*q.f/(4*q.f+6*scale*scale/q.u)
def vector(p:LensData)(t₀ t₁ l m code:ℕ):Vector:=
 let j:=l+1+m
 let H:=(t₀+t₁+430000-2*p.z)*672
 let approx:=guess p j H
 if code=0 then
  let q:=approx (approx (approx (approx 0).next).next).next
  let w:=min q.w (H*scale/(p.T*j))
  let f:=max 1 (scale-w*w/scale)
  ⟨f,max 1 (f*scale/(f+3*scale*scale/q.u)),w,0⟩
 else
  let k:=(code*scale)/63
  let q:=approx k
  let e:=min (scale*scale/q.u) (q.f*(9*scale+q.f-4*k)/(6*k))
  let c:=max 1 (q.f*scale/(q.f+3*e))
  let ρ:=min scale ((q.f*scale*scale+(scale+c)*(scale*scale+q.w*q.w) -
   (scale+c)*(2*scale*q.w*p.a/p.T))/(9*c*scale))
  ⟨q.f,c,q.w,ρ⟩
structure Root where
 c:ℕ
 b:ℕ
 u:ℕ
 den:ℕ
 prod:ℕ
 x:ℕ
 y:ℕ
 q:ℕ
 z:ℕ
def form(p:LensData)(v:Vector)(t j:ℕ)(post:Bool:=false):Root:=
 let A:=v.f
 let C:=v.c
 let m:=scale+C
 let ax:=12*C*672*v.ρ*p.T
 let den:=672*scale*scale*p.T
 let k:=A*scale*scale*p.T+m*((scale*scale+v.w*v.w)*p.T)-
  (m*(2*v.w*scale*p.a)+9*C*v.ρ*scale*p.T)
 let b:=m*(2*v.w*scale*(p.a*j+672*p.z))+3*C*(scale-v.ρ)*j*scale*p.T+k*j+den-1
 let u:=m*2*v.w*scale*672*(t+215000)
 let ω:=t+170000
 let α:=min t p.s+170000
 let β:=(if post then p.δ else t)+170000
 let d:=200*scale*scale*p.δ
 let cash:=p.lo*t*min t p.s*min t p.δ
 ⟨ax,b,u,den,108*A*scale*C,ω*ω*(672*ω-j*α)*d,α*ω*(672*ω-j*β)*d,
  α*β*(672*ω-j*170000)*d,scale*ω^3*(j*d-672*cash)⟩
def Root.value(r:Root)(x:ℕ):=(r.c*x+r.b-r.u)/r.den
def Root.ok(r:Root)(x:ℕ):Bool:=
 let a:=r.value x
 let h:=divUp (a*a*a*scale) r.prod
 let z:=r.z-r.x*x-r.q*h
 Nat.ble (z*z) (h*x*r.y*r.y)
def Root.find(r:Root):ℕ→ℕ→ℕ→ℕ
 | 0,_,hi=>hi
 | n+1,lo,hi=>
  let j:=(lo+hi)/2
  if r.ok j then r.find n lo j else r.find n (j+1) hi
def Root.radical(n:ℕ):=
 let h:=1 <<< (n.log2/2)
 let q:=(h+min (2*h) (n/h))/2
 let x:=(q+n/q)/2
 let y:=(x+n/x)/2
 let z:=(y+n/y)/2
 min z (n/z)
def Root.vertex(r:Root)(x d:ℕ):Point:=
 let a:=r.value x
 let D:=max d (divUp (a*a*a*scale) r.prod)
 ⟨x,radical (x*D),D,a⟩
end Rebuild
end Iris71.JointStep.LensData
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace Iris71.JointStep.LensData.Rebuild
def judge(p:LensData)(t j H k:ℕ):Bool:=
 let w:=min ((scale-k)*p.T/p.a) (H*scale/(p.T*j))
 let f:=max 1 (scale-w*w/scale)
 let u:=min scale (max 1 ((p.a*j-H)*scale*scale/max 1 (j*(p.a*scale-w*p.T))))
 let inv:=scale*scale/u
 if k*(4*f+6*inv)<f*f then true else
 let e:=if u=scale then inv else min inv (f*(9*scale+f-4*k)/(6*k))
 let x:=(3*scale+e)*u*j/(8*672*scale)
 let D:=(u*j)^3*f*(f+3*e)/(32*672^3*scale^4)
 let ω:=t+170000
 let α:=min t p.s+170000
 let β:=(if t≤p.s then t else p.δ)+170000
 let den:=200*scale*scale*p.δ
 let cash:=p.lo*t*min t p.s*min t p.δ
 let a:=j*(scale*ω^3+α*ω^2*x+α*β*170000*D)*den
 let b:=1344*((ω^3*x+α*β*ω*D)*den+scale*ω^3*cash)
 let y:=α*ω*(1344*ω-j*β)*den
 Nat.ble ((a-b)*(a-b)) (x*D*y*y)
def findCode(test:ℕ→Bool):ℕ→ℕ→ℕ→ℕ
 | 0,_,hi=>hi
 | n+1,lo,hi=>
  let m:=(lo+hi)/2
  if test m then findCode test n (m+1) hi else findCode test n lo m
def autoCode(p:LensData)(t₀ t₁ l m:ℕ):ℕ:=
 let j:=l+1+m
 let H:=(t₀+t₁+430000-2*p.z)*672
 if p.a*j≤H then 63 else
 let key:=fun i=>(2*i+1)*scale/126
 let a:=findCode (fun i=>judge p ((t₀+t₁)/2) j H (key i)) 6 0 63
 let k:=key (a-1)
 let w:=min ((scale-k)*p.T/p.a) (H*scale/(p.T*j))
 let f:=max 1 (scale-w*w/scale)
 let u:=min scale (max 1 ((p.a*j-H)*scale*scale/max 1 (j*(p.a*scale-w*p.T))))
 if k*(4*f+6*(scale*scale/u))<f*f then 0 else a
abbrev Diff:=ℕ×ℕ
def increment(a b:Diff):ℕ:=
 if a.2≤a.1 then 0 else
  divUp ((a.2-a.1)*1024) (max 1 (b.1+a.2-(b.2+a.1)))
def blendCross(a b c d e:Diff):Diff:=
 (13*a.1+120*c.1+13*e.1+64*(b.2+d.2),13*a.2+120*c.2+13*e.2+64*(b.1+d.1))
def blendEdge(a b c d e:Diff):Diff:=
 (48*b.1+16*d.1+13*a.2+36*c.2+3*e.2,48*b.2+16*d.2+13*a.1+36*c.1+3*e.1)
def correction(u v:ℕ→Diff):=
 let a:=u 0;let b:=u 1;let c:=u 2;let d:=u 3;let e:=u 4
 let p:=v 0;let q:=v 1;let r:=v 2;let s:=v 3;let t:=v 4
 max (max (increment a p) (increment e t))
  (max (increment (blendCross a b c d e) (blendCross p q r s t))
   (max (increment (blendEdge a b c d e) (blendEdge p q r s t))
    (increment (blendEdge e d c b a) (blendEdge t s r q p))))
def adapt(test:ℕ→ℕ→Diff):ℕ→ℕ→Option ℕ
 | 0,_=>none
 | n+1,j=>
  if Band.check4 (test (j+8)) then some (j+8) else adapt test n (j+j/8+16)
def pair(p:LensData)(v:Vector)(t₀ t₁ j:ℕ)
  (ref:Point×Point):Option (Point×Point):=
 let a:=form p v t₀ j (p.s<t₁)
 let b:=form p v t₁ j (p.s<t₁)
 let z:=divUp (j*scale) 672
 let x:=a.find 17 0 z
 let y:=b.find 17 0 z
 let at0:=fun k=>a.vertex (max (x+k) ref.1.x) ref.1.D
 let at1:=fun k=>b.vertex (max (y+k) ref.2.x) ref.2.D
 let test:=fun k=>Band.atTime t₀ t₁ p.s p.δ p.lo j (at0 k) (at1 k)
 if Band.check4 (test 0) then some (at0 0,at1 0)
 else
  match adapt test 3 (correction (test 0) (test 1024)) with
  | some n=>some (at0 n,at1 n)
  | none=>none
def loose(p:LensData)(v:Vector)(t₀ t₁ l m:ℕ):Band:=
 let pt:=fun (t j:ℕ)=>
  let r:=form p v t j
  let x:=divUp (j*scale) 672
  let d:=r.value x
  (⟨x,0,divUp (d*d*d*scale) r.prod,d⟩:Point)
 ⟨v.f,scale,v.c,v.w,v.ρ,pt t₀ (l+1),pt t₀ m,pt t₁ (l+1),pt t₁ m⟩
def combined(f:Band):=
 f.left0.D+f.right0.D+f.left1.D+f.right1.D
def recover(p:LensData)(t₀ t₁ l m:ℕ):Band:=
 let v:=vector p t₀ t₁ l m (autoCode p t₀ t₁ l m)
 let old:=loose p v t₀ t₁ l m
 if v.ρ=0 then old else
 match pair p v t₀ t₁ (l+1) (⟨0,0,0,0⟩,⟨0,0,0,0⟩) with
 | none=>old
 | some aa=>
  match pair p v t₀ t₁ m aa with
  | none=>old
  | some bb=>
   let newBand:Band:=⟨v.f,scale,v.c,v.w,v.ρ,aa.1,bb.1,aa.2,bb.2⟩
   if aa.1.y>bb.1.y∨aa.2.y>bb.2.y then old else
   if (bb.1.x*672>scale*m∨bb.2.x*672>scale*m)∧combined old<combined newBand
   then old else newBand
def floorAt(p:LensData)(t:ℕ):ℕ:=
 min 672 (max (p.lo*t*min t p.s*min t p.δ*672/(200*scale*scale*p.δ))
  (672*(t+215000-p.z)/p.a))
def layers(p:LensData)(t₀ t₁ n f:ℕ):ℕ→ List (ℕ×Band)
 | 0=>[]
 | i+1=>
  let l:=f+(672-f)*i/n
  let m:=f+(672-f)*(i+1)/n
  if l=m then layers p t₀ t₁ n f i
  else (l,recover p t₀ t₁ l m) :: layers p t₀ t₁ n f i
def amounts:List (ℕ×Band)→ℕ→ℕ×ℕ
 | [],_=>(0,0)
 | (l,f)::fs,m=>
  let c:=amounts fs l
  (fee f l m+c.1,fee' f l m+c.2)
def restore(p:LensData)(t₀ t₁ n:ℕ):Piece:=
 let xs:=layers p t₀ t₁ n (floorAt p t₀) n
 let s:=amounts xs 672
 .band (max s.1 s.2) s.2 xs
def lower(p:LensData)(t:ℕ)(x:ℕ):=
 let w:=x*x/scale
 let r:=divUp (x^3) (scale*scale)
 Nat.ble (200*p.δ*scale*(t*(scale-w)+170000*(scale-r)))
  (p.lo*t*t*min t p.δ*(t+170000))
def initial(p:LensData)(t:ℕ):Piece:=
 let x:=findCode (fun j=> !(lower p t j)) 17 0 (scale-1)
 let r:=divUp (x^3) (scale*scale)
 .pre (x*x/scale) r (Root.radical (Root.radical (r*scale^3)))
structure Recipe where
 nr:ℕ
 nt:ℕ
 start:ℕ
 early:ℕ
 init:ℕ
def limit(p:LensData):ℕ:=
 min (p.z+p.a-215000) (divUp (200*scale*scale) (p.lo*p.s))
def edge(p:LensData)(r:Recipe)(k:ℕ):ℕ:=
 let a:=min p.δ (limit p)
 let b:=min p.s (limit p)
 if k≤r.nt then a*k/r.nt
 else if k≤r.nt+r.nt/2 then a+(b-a)*(k-r.nt)/(r.nt/2)
 else b+(limit p-b)*(k-r.nt-r.nt/2)/(3*r.nt)
def time (p : LensData) (r : Recipe) (i : ℕ) :=
  if i < r.early then r.init+(edge p r r.start-r.init)*i/r.early
  else edge p r (r.start+(i-r.early))
def count(p:LensData)(r:Recipe):=
 let n:=if limit p≤p.δ then r.nt else if limit p≤p.s then r.nt+r.nt/2
  else 4*r.nt+r.nt/2
 r.early+(n-r.start)
def pieceAt(p:LensData)(r:Recipe)(i:ℕ):=
 if i<r.early then initial p (time p r i)
 else restore p (time p r i) (time p r (i+1)) r.nr
def run(p:LensData)(r:Recipe):ℕ→ℕ→ℕ→Bool
 | _,0,_=>true
 | j,k+1,b=>
  let x:=time p r j
  let y:=time p r (j+1)
  let f:=pieceAt p r j
  let a:=f.cost x y
  decide (x<y∧a≤b) && f.test p x y && run p r (j+1) k (b-a)
theorem checked{p:LensData}{r:Recipe}{j k b:ℕ}
  (h:run p r j k b=true):p.Block (time p r j) (time p r (j+k)) b:=by
 induction k generalizing j b with
 | zero=>
  intro m tab c hp hs hb hpay
  exact hpay.mono (by unfold integral;gcongr;omega)
 | succ k ih=>
  simp only[run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hx,hn⟩,hw⟩,hr⟩:=h
  intro m tab c hp hs hb hpay
  rw[show j+(k+1)=j+1+k by omega] at hpay
  have hq:=Piece.sound hp hs hb hx hw (ih hr hp hs hb hpay)
  rwa[←add_assoc,Nat.add_sub_of_le hn] at hq
def test(p:LensData)(r:Recipe)(M:ℕ):Bool:=
 let x:=time p r 0
 let y:=time p r (count p r)
 let n:=M*den-((215000+x)*den+1)
 decide (0<y∧p.Zero y 672∧(215000+x)*den+n<M*den) &&
  run p r 0 (count p r) n
theorem reject{p:LensData}{r:Recipe}{M:ℕ}
  (tab:Layers (unitR M))(hs:p.Supply tab)(hb:p.PreSupply tab)(hp:p.Good)
  (h:test p r M=true):False:=by
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hy,hz,hn⟩,hr⟩:=h
 refine Block.reject tab ?_ hs hb hp hy hz hn
 rw[←Nat.zero_add (count p r)]
 exact checked hr
end Iris71.JointStep.LensData.Rebuild
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace Iris71.JointStep.LensData.Rebuild.Quick
/-- Use a corner of the rectangle as well as its midpoint to keep the
    denominator of the third-power bound away from zero. -/
def freeVector (p : LensData) (a b l m : ℕ) : Vector :=
  let j := l+1+m
  let H := (a+b+430000-2*p.z)*672
  let trial := guess p j H
  let q := trial (trial (trial 0).next).next
  let w := min q.w (H*scale/(p.T*j))
  let f := max 1 (scale-w*w/scale)
  let u := min scale (max 1 ((p.a*m-(a+215000-p.z)*672)*scale*scale /
    max 1 (m*(p.a*scale-w*p.T))))
  ⟨f,max 1 (f*scale/(f+min (3*scale*scale/q.u) (8*scale*scale/u))),w,0⟩
/-- Twelve-bit abscissas, in order of increasing time and radial index. -/
def ordinate (p : LensData) (v : Vector) (t j w d : ℕ) : Point :=
  (form p v t j).vertex (w%4096*32768) d
def active (p : LensData) (a b l m w : ℕ) : Band :=
  let v := vector p a b l m (w%64)
  let x := ordinate p v a (l+1) (w >>> 6) 0
  let y := ordinate p v a m (w >>> 18) x.D
  let z := ordinate p v b (l+1) (w >>> 30) 0
  let t := ordinate p v b m (w >>> 42) z.D
  ⟨v.f,scale,v.c,v.w,v.ρ,x,y,z,t⟩
/-- The next low bit selects the free bound or four certified points.
    The checker recomputes and tests every inequality on the actual grid. -/
def bands (p : LensData) (a b n f : ℕ) : ℕ → ℕ → List (ℕ × Band)
  | 0, _ => []
  | i+1, w =>
    let l := f+(672-f)*i/n
    let m := f+(672-f)*(i+1)/n
    if w%2 = 0 then
      (l,loose p (freeVector p a b l m) a b l m) :: bands p a b n f i (w >>> 1)
    else
      (l,active p a b l m (w >>> 1)) :: bands p a b n f i (w >>> 55)
def upper (w : ℕ) := w%33554432
def strip (p : LensData) (a w : ℕ) : Piece :=
  let n := (w >>> 25)%64
  let xs := bands p a (upper w) n (floorAt p a) n (w >>> 31)
  let s := amounts xs 672
  .band (max s.1 s.2) s.2 xs
def tail (p : LensData) : List ℕ → ℕ → ℕ → Bool
  | [], x, _ => decide (0 < x ∧ p.Zero x 672)
  | w::ws, x, b =>
    let y := upper w
    let f := strip p x w
    let a := f.cost x y
    decide (x < y ∧ a ≤ b) && f.test p x y && tail p ws y (b-a)
structure Grid where
  split : ℕ
  count : ℕ
  hints : List ℕ
def edge (g : Grid) (i : ℕ) :=
  300000 + (g.split-300000)*i/g.count
def initial (p : LensData) (t : ℕ) : Piece :=
  let A := p.lo*t*t*min t p.δ*(t+170000)/(200*p.δ*scale)
  let improve := fun h => A*scale*scale /
    ((2*t+510000)*scale*scale+170000*h*h-(t+510000)*h*scale)
  let h := improve (improve (improve 0))
  let x := scale-(h-1)
  let r := divUp (x^3) (scale*scale)
  .pre (x*x/scale) r (Root.radical (Root.radical (r*scale^3)))
def walk (p : LensData) (g : Grid) : ℕ → ℕ → ℕ → Bool
  | i, 0, b => tail p g.hints (edge g i) b
  | i, k+1, b =>
    let x := edge g i
    let y := edge g (i+1)
    let f := initial p x
    let a := f.cost x y
    decide (x < y ∧ a ≤ b) && f.test p x y && walk p g (i+1) k (b-a)
def test (p : LensData) (g : Grid) (M : ℕ) : Bool :=
  let x := edge g 0
  let b := M*den - ((215000+x)*den+1)
  decide ((215000+x)*den+b < M*den) && walk p g 0 g.count b
def Done (p : LensData) (x b : ℕ) : Prop :=
  ∃ y, 0 < y ∧ p.Zero y 672 ∧ p.Block x y b
theorem step {p : LensData} {x y b : ℕ} {f : Piece}
    (h : x < y ∧ f.cost x y ≤ b) (hf : f.test p x y = true)
    (hr : Done p y (b-f.cost x y)) : Done p x b := by
  obtain ⟨z,hz,h0,hb⟩ := hr
  refine ⟨z,hz,h0,?_⟩
  intro m tab c hp hs ht hpay
  have hq := Piece.sound hp hs ht h.1 hf (hb hp hs ht hpay)
  rwa [← add_assoc,Nat.add_sub_of_le h.2] at hq
theorem tail_ok {p : LensData} {ws : List ℕ} {x b : ℕ}
    (h : tail p ws x b = true) : Done p x b := by
  induction ws generalizing x b with
  | nil =>
    simp only [tail,decide_eq_true_eq] at h
    refine ⟨x,h.1,h.2,?_⟩
    intro m tab c hp hs ht hpay
    exact hpay.mono (by unfold integral; gcongr; omega)
  | cons w ws ih =>
    simp only [tail,Bool.and_eq_true,decide_eq_true_eq] at h
    exact step h.1.1 h.1.2 (ih h.2)
theorem walk_ok {p : LensData} {g : Grid} {i k b : ℕ}
    (h : walk p g i k b = true) : Done p (edge g i) b := by
  induction k generalizing i b with
  | zero => exact tail_ok h
  | succ k ih =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at h
    exact step h.1.1 h.1.2 (ih h.2)
theorem reject {p : LensData} {g : Grid} {M : ℕ}
    (tab : Layers (unitR M)) (hs : p.Supply tab) (hb : p.PreSupply tab) (hp : p.Good)
    (h : test p g M = true) : False := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨y,hy,hz,hb'⟩ := walk_ok h.2
  exact Block.reject tab hb' hs hb hp hy hz h.1
end Iris71.JointStep.LensData.Rebuild.Quick
end
section
namespace Iris71.JointStep.LensData
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc4k : LensData := ⟨6558501,4860000,6049,894913,26564136,20722798⟩
theorem npo7 (tab : Layers (unitR 11168834)) (hs : nc4k.Supply tab)
    (hb : nc4k.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨2545714,125,[0x26329d96,0x4923f54b14198ea5c92aa9496d3573d4c97a55428b382e9b442f75570c67472268daef5ee20f82e516c0243e62fb,0x35b2bd39c3055a7ee6be866742e5260fed3410e60a9a24e2b3a6ac75d453860356c96ce8bb2d40c133dc3d9e5cdda969bd7b8a3ea39ed584a7b386c7d9af1d309d2130e3666223b668243ad8244a2860,0x37b2df39f3085682c6fe86e74ad52d506934d0f5eaa7a5d2b526cc35ed5546065708ed0cbe4d3ac172dc91a2dcdda8a6bde3943e739ed18587c08697d3a71e10bb1ff0dd566323d266a412bd124c8d184cfd7ac0a28acba35b22452cbf7,0xe1cbc4ec4c853a129c5a261dbb14c342a4e645272ab698eaf69d8fd7e15818516061b49afe356b0d477296987416b392f88e5cfb2e8d36179f221c5f7a7c79431481c3b5198c8f799a908a344b3214653414eae28a6b128deada855e5ae56557245b6f8e,0x38d2f33be32b4a8547228ae788bd31d0bd3c1175aab1265ac427b3b5fd56761f58e7ed2ec04d6cc4b0dcb1a71d1daee2be23983eeba6c985b7c88727e2971e50c120d0ef366263de66a42e6d0fcc75174cfcfab4a23ac2a33a36935716ab58f4ef7ad3afa2d6a9a4641325,0x3842f03b832b3a83270c89e782a52bd0753911598aa2259abca75b75d954860c57f76ce6bbad4ac26fdc199ddcddaae1bccb853e439ec582b79d8597ce8f17b0611d50bf2653a30a5ea3c25cefca9d054c04da6f9e4a99a0f9f5ff4e965153f46e52c12ef2cb68a4731ae7,0x11a0f5527103d0a81a35a9c252ab5985065cd53f62c5cb38cc2ba8d5b1d8c5bed9a1dbae3663c7380bd7ef7608207948310efe716f04d0e46a2325222f62cd648f4ecca747a429b0a6f9df935a748f5ff4e92eda6b62e52c126a28222a9,0x1234ffd3050e4ca8ea47aa9a65235ae5215e455a52c7eb64ce8bd4bdb2990dbf99e99bacb673c6b82b77e975d81c793770f0fdb155044f641a1f24de2bdfcca485ce249ec1a22999a509ca8755f44d5b94ad16ceeaceda2b8a3a2912a6b,0x29c25aab72779b5bf53c5f457542c94b84d00bf69db41939c19a1d6bae36a3c8b86317e17608167976b0cefcd135038de3c61ae48e281ccbac7acd44953d9ff97aa309ad7f50740756746d06c2ea1eceeae61a2a0322d,0x5884ff5bc5382ac1cb14c86b8875a65845b3d9291b8fb4ebaab6b297ab7237e075c5b062f5f0ccfccc62f20d63c21b19ca0c604bac7b379cb9459fe97a734a139f505408eeb66952c2aa1dea0af39ef,0xc3eb42ca6bb455a81889b5596cdb90b51bab36e217a27257d775d4b046f4d0b0fbca629209e36617d6c92c544ad46fb19a59299d995f6744b3554b33bed6a968aab6297dba0be41b1,0x1ab18cdb859b0ab91357bac3741b7997267cf75f3f02af3b096faa8e23206630a1453c8144849c4642b97e9079b393e5b3e9305455374c69c27e6a928bd9a0cd4973,0x378b3c392b58917676f479c72c2efbced7026f466e155f8a22a068fc68c2cc83448a39478d597d90d4f37d2973e9306ae8ea70a9be7e969edc5135,0x7646f779872e1efaaecf014f4056105f661de044cc59c22c74c3f1d91f8b79568ef4332324938f2b88e80e6568e673539eeb58f7,0xf90ecaff8f38360bdf2e19200c9c4b419466435978fd8999338d2372c9203335272767325a280a68509efa60b9,0x432c00c4cc1c8f8c68688fc8a02725b1952c72045e6564ca72a5a4c9d09687c,0x8a584d8d98831720315326d1c03e57a41664e4f499d18703e,0x24a234257241859b277800,0x1b367fc2,0x19458784,0x19548f46,0x17639708,0x15729eca,0x1381a68c,0x1190ae4e,0xf9fb611]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc35 : LensData := ⟨6558501,4860000,6049,1310280,26332314,19527732⟩
theorem npn1 (tab : Layers (unitR 11168834)) (hs : nc35.Supply tab)
    (hb : nc35.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨4165714,215,[0x1eb19c2071bbbb4773da4ab41486a308f6a90961256e14717955366b2c2deb40af5516f965d71e686a6f30dfaf76e47560e1e76161f02bc6c41ec7b42ed99788dc9948fbb74372f946133374244a2860,0x1f79aa2091bdb948f3f44ae4177ea5c926a94969157314c97995424b352e8b40af5cd70866f71d6879ef4ae1af70e4546109eaa14def69c6fc23c7742c5597b8e39898f3af43130144931d5ead2872afe8a6cda855c5add62db2452cbf7,0x7f06b284070ccd25cff52ed099da9a24daaaa60bf5d15385ef55b8ace4baad18be91dc359d9c95a4a5bd43893df395cd8427ad8567c39f1b908f1db0b7465ee3866263ca8d0a4bfd10cc7d3aada18ab9a27ab68d5656a157d56f8ed2afb6d5aba45b6f8e,0x7f86bc856724c52650053110c5ba9d24f2b0a64bb5d653f5f85677eceabb4d2abfd0dc3d9e9cada6a2bd4389be0b98498457ac85b7c6971b90951e10c12e5e23866263d66d074bed0f4c7cfaa9a13ab7a23a367f55d69557946f66d0ef8ed429a4641325,0x7d069e84e726a51f8fad2f50b98a8ca412aba62375af51d5eb55d76c92b66d08be2fdb89935c6da260bbb3733d6b90c580e77a8447b38f1410251ab093264de2925aa36a5ce749e4ff4b7cba5f9d2a8ea049b5e94c76475293ee26be6edaca27a475c407,0x10f4ea51ecfb4ea6ca2028ba41a75744dc5b251e5ac14af0c8eb72cda95839b85939bb9d354bbab73bb7d473e80d77b7b0dafb1149026fe4021c64de2aa1ccc4824e6c9e45a2b99da5d9d28b58345f5e74c71ed62b1ae22be64a28774e9,0x27da3629ca579b58c4fe5ca54046c3ab1ecb6ba2a5aa5885b999896b9d356bbb376b17ca73e80677d6b0b4f9d129016de3a617a48e269dcbc4774d84943da0797da3e9b67f52b41759748706c8aa66d5eb421a29925cb,0x5a45205e15622ec56b4ecd2bd27dadd8bdbd59c11b9f35dbbe37e297c47428027825b096f9310f010be34613e4322359cab46acc8c89359dc95ba159976f4c33c1533436e6bae996c86a7dda2aad6ad,0x19f57e5ae98e8bb823403a0b609d78b7077c874843022f1d09ef9e9e2620563521554c8f44e4ad46dad9a49239df9605f4553514cb3ccceac28baba69adaa0bc878f,0x384347ba23679378470b7c274c33002f1107cf90761f60162ea1150c7d440c9bc60a59768fe9b293d4f3e52f545d372ae9ce7daaba8d16a0ce3871,0xfe0f0305cf845619dfd22960d0cc6d435c8bc561d94b8dd98991e4337d2a13f731e8e8d670a9c68052a0dfe953,0x20cdf161c20147c5041bc6ec3b939128a494f8e42f30922d3852ac6e7da6228ce720e9ef19a35,0x8e88849258c41f2a11d9319256466e25527d264ca9f034b17,0x1d14fbf9,0x1d26acdb,0x1b385dbd,0x194a0e9f,0x195bbf81,0x176d7063,0x157f2145,0x1390d227,0xfa2830a]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc4d : LensData := ⟨6558501,4860000,6049,1711195,26049300,18452108⟩
theorem npn9 (tab : Layers (unitR 11168834)) (hs : nc4d.Supply tab)
    (hb : nc4d.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨4628571,241,[0x5b25165c4529a2ca6b6ecc6b934dbb9961bf59a2abc7379bce3815782e79383b7a1b319d0671b50816e5ba34e5e637edd074b9d0ccbf5daafa13ab8a1dba244a2860,0x1df9919f19a63f4643c44843e88aa068d0a409152569941d70549a6b24ad5b30ae34f6e764e6fd666a2f12dd8f3ae054e099e3a0e1e8aac64415c6c41ed79658cc9738ddb340d2d34272f166a8e82eabe862dda2553da7d59db2452cbf7,0x79865a7ea6b6e51bcf41254fedfa8923a29a24d435ae5165cd5398eca0b66cd6ba725bc1951c259c66bc5b7abd13874f82b79083f7a7a31950611b7089465a633e5e23869d014b6d084bed5aa0a07aaca15ab67d54b6935655ef72d0ef96d3aba45b6f8e,0x79c6607fc6ccd51c0f4d271011da8923aa9d2513f5b25175d753f86ca4b6ece6bb915bc595dc399e23bc7b7b3d4b89c982d7948437ae971950651bd0933659a33e5de38e6d014b5d08cbe4fa9da06aaaa16a367154568755f46f4acf2f72d229a4641325,0x7766447f46ccad15cef92590099a7922d29824e3958d4f65c95367ac5ab22cceb9efdb198c5bfd9b61bafb65bcb382c57f876482d79c8f11eff91870652649e2525663265cdf4964f6caf4ba549c2a829f39b5d34b162f5113ee12bbaec2c727a475dd9d,0x25920c27822e2754e4b558b4f75abd4aa4c4cb24c5a297b9b118b1ab92b473af365b97be7287f77647b0b0f8711effafe3c617249a2520cc4c7acdec9643a2198da539c38b57144b5d34b31ed56af6e0ebba3a287a815,0x56c4dd5a951f42bfaadec76b609da51805b419055b9334c3b0b6baf7b67297f176767098f75108fecd637214244e229bcb5c704d148cbb9ff96fa349a87b51d407585474fec86a4ed4eb1dfa299728d,0xc24b1ac9eb9e6da7d859b69958fb933513b1371257b272a7ee7695307cf6d0f2fe8b631610a3fa1fd7ca8464cc4482319d6954a0e98f6b4c13b552f428debaa992c82a75ca2ab3d05,0x3793373973571777a6f67b57353b00cefb084f788623602a3221212c8a448ca7c67a99a09199da9555744f34b4bf3c0b6aca8aabaa9998a0bd077d,0x77b6fb7b673b26ff0efd066f7a5e1e9fee2d60e8dc7bc3f49945e1f9798fb9b4939473ed2fb45f374969de7e6ac68d94a0ced1f5,0x2185fca2720c08c6cc32c8a4519594c8dd98791b3338729f3ff31a768ee7229d6814fa0e09c6d,0x9148a594f8e31f30f2313852ac4e7fa62a8ea724b9ef266e5,0x1f04315e,0x1d15fbd6,0x1d27c64e,0x1b3990c6,0x194b5b3e,0x195d25b6,0x176ef02e,0x1580baa6,0x1392851e,0xfa44f97]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc3W : LensData := ⟨6558501,4860000,6049,470574,28804671,20501758⟩
theorem npm3 (tab : Layers (unitR 11168834)) (hs : nc3W.Supply tab)
    (hb : nc3W.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨1388571,61,[0x261fc828,0x262a6036,0x2434f844,0x4b941b4d443c66aaa978ade9b6ed7cd5658295d60b48afb351b07c700243f9052,0x8307008a077c952d50713a11557aa8a5cac0277375f255561d5867ad1cbeed6ac4705ca9a49d39aee2be53973f5ba9c98687ce8817f0960244a2860,0x85272289476e8d3290b539d1416ab22672bf276b360456961b58472d3ac10d64c40f5cdda89d25ade0beab9dbf23a74386d7d987b7ea8f2150e322d1012668a43e6b646e582452cbf7,0x2199cc22d1e29f4d24384f54604ead89aeb189f8bd8295c18956459b53b07360315b973e6ab7546c57afb4e86fdaeb2fe1d5f7a215fca0c8543cc8cc45c59a490f9b191e8f47d35349336d24245b6f8e,0x86472e8c279a753410d93ed19d2ab726aaca280ab60b57262d59a62d4cc1ed8ac64d5d05aadd6db29bbedba33f93b0bb8747e08887f87b21b0f323b11cfe6924466ca48e0d1dcd4d23cdc43ad2a40adca4d8a24641325,0x8307088a878c5d2d106d3c11710aa5a5c2c327ba75e154f61b58d5acecbcad5ec44c5c2d9edd0dad9abcfb87beb3a4b98387a486c7db771970791fd0e6fe57633e63e4120cf7cb15104cac3a819f4aafa258762550b67f56b16e9ec5af52d163a4746cbc,0x1194f2d2850388a7e23429ca551b5935005cf54042c5eb2ecd4bac9db158c9c019c56bafb64bccb83317f576482c79f67112ff3181066de48a23655e319ccdac934f4caebba4d9baa7f9ef7b5bf4a562150afeddab92e9ac5a0a284c654,0x288240aa6261915a25135de55432c66b4cce0bcc7db158ddc059dd2bab364bc8b84297e775a8217985b0eefd716304ec641e1ee4fe2d99ccb485ce6ca2b5a2599aa5b9d3735674535d34c2eed06adedd6bb9ea2951feb,0x5b05275ed56822c70b68ceabea65b118f1c059f0eba5b643c4384237d774f81478f4f0bcfb7135034ae3aa18a4922816cb84774d4c952f9fa974a339af674ff3ff571472d6c26a12d06af5ba2a57983,0x1a017ddaf58e09b86341ba5362197937107d17513f040f2f0bafb08e29e09239218d3c99c55cb7474a99b99379f49755b48937b4ff3f4beb3e926c22a118a0b5d31b,0x3833443a1b641178870a7c674b2f016f19090f9a6e23603e32a13cfc87448ca5c68239909139cd9524f42532b49d3a6a6a4e85ab3a94d5a0c62cb2,0x7786ff7b573f1efdeef905cf78561b1fd22aa0d0cc72438c914589d9618e999e9283f3b32cb42d34a8e956776a4a8712a0d6864a,0xf6ce84fe4f042e0b5ee61adfe88c55418c74439159228ae9608ef3333524d3b12cc7685e67a952778f9ee6dfe1,0x442c0bc6142b8d8f28899308c9232cb1ed34726e5675e5a68566a4c9ef73979,0x8c88649068a4172611992dd2183e6624d275a5d089f079311,0x25663d665e4d459d17eca8,0x1d284640,0x1b389fd8,0x1b48f96f,0x19595307,0x1969ac9e,0x177a0636,0x158a5fce,0x139ab965,0x11ab12fd,0xfbb6c95]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc4I : LensData := ⟨6654464,4874000,6237,775743,26723615,21506408⟩
theorem npr2 (tab : Layers (unitR 11168834)) (hs : nc4I.Supply tab)
    (hb : nc4I.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨2320952,113,[0x262d276e,0x29924b2a1a55d35d15365e1548ae002436e4a4,0x8086d484e724fd2850213090b23a9f252aae263cd5db5425f7561a2cfabc0d2cbf955c69a09cc5a6ebbdbb8f3e6b9bdb8567bc8687d2ba02440a1da,0xd94b30e7cc358a039b4a1e9d2bb4a340b4d544286a7e950adc9b72576d5118195ce6b3e2f0351b05d171768073c6a8a6f64e36fa8e835e135eda1b5f66cc74429482c39599878ec9a390bb745131947735174244a5f10,0xde4b88e84c3d7a0a1bea1c9d3b94b44194d643f82a9c972ada9b9157a154d8155ce5b43af6b503054d71f68b7376a5a2f70e48f9ae794e155ef21a1f4aac7642cc7f436d79848f1994903b344331345f33366ae2896b1a8d6dda855edae565db24536d60,0x3852e93b431f5a83c712894774d52f508d395141eaab2612bd275c15f355a6145808ed14beed50c3525c99a3dd05aba6bde3953eaba3cf8567c086d7daa31d70b72010e54e6163c2662416ad0ccc55154ce55ab2a1eac1a2faf68b56d6a958f66f7ad2afaed66ca45c7bb0,0x3842ef3bc32d568447128ac784cd30109d3bd171caaba62ac1a7abf5f355c61b58986d1cbf0d64c411dc8da4dd0dade4bde3943ecba4cb8547c186f7df9b1cf0b31ff0e93e5fa3ae64e4128d0a4c15144ccd3aa5a19ab6a2da767555569557956f42cfef7ad3eaa4658a00,0x73e6007b26829d0ece8d1d8f898a6e21fa8b23eb95774e05b051d7ac2eaf8c9cb6d05ac586db9d9562ba7b5abc1b76c77e775381b78997108fd716d0413646e2225322ee7cdb48fcf34a8d1a4c9bba7a9eba35cd4a36295014ee02baeeb6c66aa2748767,0x77e6567f46d67d158f092450094a76a2d29424cb15844f15be52f6ec34b10ca6b88edad1879bb5965fba4b5cbc0b79c37de74e8147868b0e2fc514d0331e4161da4e22b24ccbc84ce4c9f4ba2999ca5a9cf9b57745d5d74c13ed46b02e02bc27a28384cf,0x7ca6ae83c72c551dcfa12c509d0a81a3d29f25ca95955075d05455ec4cb32cc2bacd5ac98adbb199dcba1b5b3be3793d7d374780a7817f0bafaf1290230e3b218648a26a2cbdc78cd849447a0497fa389b59352541358947b26c7ea5ad42b2a5a2928237,0x1249039331134ca8f24aaad26a235a65225e156152c5ab54cd0bd0bdad18c5bbd9bd9b9db5c3bab7ab77c173f7fb77b77098f8d10b002f634a14642a22dfcabc6bcc7488419dc95ca12994874c33c352d43116baa996c7aa6e3a2a17f9f,0x26ea2ca8b24b955634df59f51e3ebd6acec4cb4c959dd7bdacd8b55b7fb3e39d35caf7867037c074067018f1508cf8cde262046346131cc8f44e4abc6bbd9a39229dc95c7f4533514c13c306ace8b6ba699a1a0b07d07,0x5754f65af5352ebecaf0c64b6e7d9e57e9ad18e52b7b33eb98b5da97786fa7b37385aff4ef906af72c61edffa2da0edac7bc40498c5e379798fc9b2937733f32fb465370ee9ea7faaca8e1ea0bf7a6f,0x58c5135c555022c04b1cc7cb9a659e9819ad9914fb7933f396b5e2376a6f67a57344efccedd044f58ae179fae2660a17c6ac31c8844fb194d8da9879166b3892a33fd31ade9027229e6811ca0ce77d7,0x190d73d9f5834ab5d32337ab421b7326be76d6fc3ef52e6cfcaee896085eb6175fb14c4cc1346a431ab91089d94c8db5f31122b3872a4c68126328fe725a9edd753f,0x192d775a0d8646b5bb26b79345957296bb7646f832f2ce5afa4ed67e021e6a115f611c3b406c59425a78e887a9248b8532ab1db325254b672256a80e65d79eec72a7,0x35d32b3793498d7216bd75b6fa26f10e48f88ec465fade3209df28ec29bf7c47c16a18bb8578f78954724717f2bf1fa9e62e4a271e59549efb700f,0xea4de8f16e603dee5d55fd1e4cac0dbdec2bbfd1988381f8bf85d3b1cd10f24518a8653a3ae62a4a119d0a6d76,0x1e89d25f6de146bfcbd2c1a3f1138567fd89183a2b1690b71df130664462e25363d8e9d196ade,0x8207cc85a8091f0f10491670c24e3561f24422e4a9b286846,0x108effd1030742e26612e35221c79b3765ae,0x19466316,0x1955607e,0x17645de6,0x15735b4e,0x138258b6,0x1191561e,0xfa05386]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc4Q : LensData := ⟨6654464,4874000,6237,1406150,26353154,19638140⟩
theorem npr9 (tab : Layers (unitR 11168834)) (hs : nc4Q.Supply tab)
    (hb : nc4Q.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨4409809,229,[0x11d0f5d27100e3a8b23ca9d250cd5b651a5d853fa2caeb76cecbbb4dbcd971c419eeabc9b7bbd738ad783379884c7b3b31a70711d50a36e5ba3626123beed074b9d11cc4ddaafa13ac2a28be244a5f10,0x7a266a7f06c2f51d8f59268ffa2a8b23da9ba50495b551b5d353c9aca6b74cdcbb13dbc5961c299d29bc7b7b3d2b87d58327948457aaab19f06d1c30955e5ae34e5f239acd044b850bcc0d9aa5a0dab3a1cb768355569d56f6ef96d1afbed4eea4536d60,0x7be68881a6eee51f8f8d2a1049fa8e2412a1256c55be5205e154892cb6b86cf6bcf2dbdd981c51a026bcc37e3d8b8ccf83379c84a7b7a319b06f1c509f4e59e34a5ea39ead034b650b4bfd5a9fa0aaaea1caf67154968d5675ef5acf6f8ed2eca45c7bb0,0x7c268482e6fadd1fcf992c1071ea90a422a725b415be5265e75548acbcb84d06bd91dbe598dc69a264bc937f3d838fcb83079784b7b69b19306b1c30a33e59633a5ea39a7cfe4b5507cc051a98a01aa9a15a765d53b67b55d4ef22ccaf5ad0aaa4658a00,0x78e65a81a6f0c5178f2d28d051ba7da31a9f2553b5914ff5d35447ec58b2acd8bb30db198c5c159ca2badb65bcbb85477f475f82e79d9310eff11810692e47e22e55a31a6cdb491cf64ae4fa489baa7c9f19f5bb49962350346dceb8ae9ac5a9a4773f62,0x105cdf5170f1d2a57a0d279a322d54b4b258f4fa66bd0a9ec54b2cdd9f97b1b018c5db8cb413ad3633f7b471e7f275f83092f7110cff10e38a1364762322cbdc734dac91c7a0e97fa479bb9354b4255bb4992ecf6aaadcab8a5a288f4c5,0x26822028aa45235634d45a751c52beaaccc72b5cbda097e5b159019b89b433ab366377a57187e675c7306cf530eafd8ee31a0ea4161f1fcaac654c9c85c19e595aa21999874e93d555d44f0ec0a9e6cf2ad22a29aaa28,0x5754f05b95393ebfaaf0c84b8295a29805b399214b893473aab6aad79a7167dc75c63042f3d0c6fc6d62a20963a61a5bc974564b7477b99b49339f3974774753734f13f2f6b168fec069f9fa2ac5f8a,0xb82a78c0ab085d925715a35830eb68b26b8ab4a237596d579d71c4efc2ebb048f48ae1a5f962b20ad7c78436c99459319778f49b99386b3fd2f747d37cdea1280ab12911ca0be14ed,0x194975da5587cab67b2ab8a34e9b74d6d379171a3ef96ea301ef308e121f3e2320553c62c26484c492b9438ca98690f5b38128f405318be90a712a0e8218a0cfca50,0x7406d17857182ef68e88ff0f186e0b1ee21c1ffcfc4fc1847243ba39128a49568ea4b30b22d3932baa67f662a90673d5a0e17fb2,0xefce1cf82eaa45fc5e0a0d5f20ac2fbfac51c1e198d28639168aa3b28b1ad31523a866e252a7f264119ef33515,0x41cbecc3ec10118a183d8e68832b21514b29f1d8665ce43a6de554d9f04ea78,0x24ba3265ca43c99d169fda,0x1d28553d,0x1b3a0aa0,0x194bc002,0x195d7565,0x176f2ac8,0x1580e02a,0x1392958d,0xfa44af0]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc4E : LensData := ⟨6654464,4874000,6237,1777902,26151838,18544115⟩
theorem npq6 (tab : Layers (unitR 11168834)) (hs : nc4E.Supply tab)
    (hb : nc4E.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨4641904,242,[0x5a55095b751da6c8cb54caeb7955b9992dbd9972bbc3b75bcab7dd982778b83479ab718f0591a90737659e3325ce366ed03cb6509cbc5faa8a0cab2a17be244a5f10,0x7626207b467b0d144ed91d8f7e4a7b22b28c23e4d5954fb5b451d9ec72b34caab734db718f5bd596aabbcb703c837d5781c77e830795af17304119906d6656e2fa5b2346ccfecb05064b8dba9aa02aa8a11b767753d69155b76f76d02fa6d36ea4536d60,0x7686327c669afd15cee120cfa21a7da2e2912444759e5005c152896c7eb44cc0b8f35b71911be59967bbe3703cbb7f5181c78183479ca71790431a30734e55a3065aa35eacfacadd034b755a949faaa3a0caf6655336815515ef42cdef76d16ca45c7bb0,0x76862a7d66a4ed160ee5228fc60a7d22ea942484359c4ff5c652e8ec7ab42cc6b9725b71905bfd9a25bbe370bcd3824b81a78183579f9b17103f1a10773e5562f65aa3567cf8cacd024b7d1a8d9f5a9ea09a765152566f5474ef0ecb6f42cf29a4658a00,0x7366027c2698cd0e0e7d1f4fa1ca6a21e28c2423d5704d95b251e82c22aeaca2b710daad855ba995e3ba2b57bc1377c97de74a819787930eefc716103f2e43e1ee51a2d66cd3c8a4ee4a5cda3e9aba719e19f5a948560f4ef46dbeb66e82c328a477645f,0x2469f9a6921ead52a49156f4d966b8ea5cc14aeadd9a172daa9841db82336ba23583d79f7087dd74a83072f470ecfc70e34e0f643a1f22cb646c4d2c8a45a05971a3d9ab8f53b4135a748526ceaa8adbab664a2893ebe,0x257a0ca7a231a15424b25874fb4ebaaa8cc32b1ab59b5765ac187d8b7fb38ba035b337917037d17476f04ef2b0ccfaee62e20b23da1b1dca445ecc2c7e3d9dd94da1898a7f4db3c554d43d06c069c6ce6ab21a29b191e,0x55a4d559e51d36bd0abcc58b4a859c17b1ad18cd3b7f33a3a0b5dab7867027c87475b026f150aaf9ec626e06236e16d9c93c4fcb3470b59ae92c9eb96c6f4733654ed3e2e6b128fac029f1da2acf37d,0x18d56c19e57e0cb5f31cb813401f74c6c278f70846fa8ea102ef2c9e171f6227e0795c75430c95c52ad9728ee9b19315f3f32ed471370c6a167f6b128f9aa0becddc,0x7416c178470732f7ee8b004f1676109f0e2160250c60423481c46259438c59859094f38328f405316ae90e716a128216a0d0a83c,0xf5ee74fe2efe4e08dece195fe0bc4e413c6f4361b90f89f9528e53f3112273952b08680263290e7412a0e2829b,0x42e3f644fc19118d08609138a62b2891a930f232666f65227fe634d9ef45cfa,0x25e643a6ee54c99f06375a,0x1d1811b9,0x1d29ec18,0x1b3bc678,0x194da0d7,0x195f7b36,0x17715596,0x15832ff5,0x13950a54,0xfa6e4b4]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc4r : LensData := ⟨6654464,4874000,6237,411697,29200424,20726720⟩
theorem npp4 (tab : Layers (unitR 11168834)) (hs : nc4r.Supply tab)
    (hb : nc4r.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨1392571,61,[0x2e228790,0x2c2fcf65,0x2c3d173a,0x8f47f2978884b53e51fd4dd30daabea7f2dba9eb95fc5816325bc7ed00c04d64c7105c11a11cc9ade2bc13843d6b9bc780778682c7b39711501914d0633402c4a5f10,0x248a0ba59a1f2b5134955334b962b2aa30b66a72dd8496698b56e1db4a30bb563193d71569872b6b182f22e32f48e610e045e5608deaa2c4940b450c144790d89691b8a79331b2233352412e83264686267e682c536d60,0x930836984894a54652755013216acca8eadeaa2b361959e63a5c26ed30c3cd6cc7ee5c5da75cc9af1ebcb38e3d739c3f81479a8297b38312303114b05f0e43a25a4822aa2cc5c89ccdc92c7a0898fa169a093509419521437242c5c7bb0,0x4bd4374ef46e4ea84984ae09eab572d5197d55d58b29ae833d2fdb56d66586f867f6eebadb6ef8dfce5f8dd89ffde09ec323f443ec02bf8e98688ff882832d11dd2f9209067b25b67f66061d384f8d3fd01c5aeda74afba848e2a658a00,0x2031c322a9ed1d48940a4d845d46a1891aab49bea563d4417715857b08ac9b2e2f1316936166dd6636ae2ad30eb8dc6dde55c65f71d8ddc0b3cd42dbf13d89581a8d98617f22b1352af1bf0665246a7525720d09ccc528ced43a91a17acea578b61d52b6975a91ee32c4ef1ad423aa78d178,0x4a04254f047a36a32948ad29ee8565d4757995c12b082cdb2f2f6a968d6146da6645ae0ad22ea2dc2c5e09c25f31d5d9bff3c3423be9358758038bd84d6f1e10f326f186e659e3d66b24f5dcf0cb5d134d93da579e6a9aa2b7f5a14b762753f06d2eb56e2ec620aa8c18f1,0x15553816954cccae72acb0f2d61f64c5d269b62446d88ca0e26d449dcf5b25e2dc695bdaba0c013c8ad8327b987e8086315306d1eb108ce4822ba5ae3e9acce492cf2cb837a139a1a5b9eb7351342f5a14c2eec12a3ad26b55da89f606a,0x2e82b03102da176435d469362736d6ec90e0ed347dcadaedde9c391bcf397bf6bc0a780c7a285a7f3530ff02119b0c2b63c620e4fe34d7cb247b4d84a2319d6968a229b6674913b552744ed6aea936c0ea61aa8b2a7e3,0x6405d569062926d52c88df2d2e5dc49ab5d8dc00dbc0b8bbe8bb49f7ea78583a7d7470b0fdd14f080963021724422b94c94c62cbc48b2b99792e9e597e5b3ff33749b3d6be9b2812ae69498a8c5ef5c,0x1b559c1c99b0c9b9f36cbc7b96977a77427f879637022f590c2ffe761ea05632a1a10c71c3f499c682394c8e799b9394b3692a14073429e8766e69ae8254a6d936d5,0x78472a7d677d26fd0f11074fb85e11dfb6262100cc52c25c7bc4f1d9098aa95a8fd3f2d121d3732c0867325b68726fd1a6ec7e4e,0x1ffdeaa141ff48c2f402457c2b138bc86290e8b52f2371832d9228665ea48272e5ccea4ffc5c7,0x87a82a8cb87d1f19d0ff23f1a24649e34a5e6498aa5130d40,0x235621649e3646a32654b9,0x21399c32,0x214ce3ab,0x1f602b24,0x1d73729d,0x1b86ba16,0x199a018f,0x17ad4908,0x13c09081]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
end Iris71.JointStep.LensData
end
section
namespace Iris71.JointStep.LensData
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc43 : LensData := ⟨6944999,4903000,6339,824118,26808657,21912817⟩
theorem npt7 (tab : Layers (unitR 11168834)) (hs : nc43.Supply tab)
    (hb : nc43.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨2801714,139,[0x290242a9924cd75bf5245d0537b6002435703e,0x7e86b683470d0d258fe12e507e5a99a4d2a9a5f4f5d05375ee558aace2ba8d1abe75dc399d9ca1a4adbd5b89be2396dd84e7b08637c9be02440204b,0xd60afce64c1da9fa9ae2191cfbf4973f94cf4378ea66936ad09a93573d4dd8015b68b382ea34e302d370b6747356a2aef4ce1ef9ae7566119eae1a9f4adc70c25481c37dd97c8e699c908bb43f3034733437c244ad058,0x3632ca3943026a7fe6ce858734f527d00d3250ca1a9d2522b0a67c95da53f5fd5669ace6bbcd28c0545c359e1cada669bd5b893e3398558437af85c7cbaf1c30911ef0c3665e63966363f2cd08cbed124c9dbaada15abfa29bb68b5656ab58976f96d26fc6d6efa4553332,0x3672d03a3312628106d887e752e528d0313591160aa1253ab8a6dc55dc54760657692cf2bc0d40c1735c459f9cd1a967bd438abe439d518437ac8617cda71b30911e90cd565d237a6323e6ad04cbc50fcc8d7aa2a0dab7a24b366f54f69357966f3eceef86d3eda45f960c,0x3682cb3af3195e8066da88a76ae528d02138112dea9ea542baa73435db54260e57a8ace4bc0d42c2725c399ddce5a9e5bd2389be5b9f4d83e7a98617d09f1a50871e50cd465aa35a61e3de9cfecb7d0bcc653a94a02aaca1dab64d53367756356eeecaaf3ed06ba469f8e7,0x2de24231f289426fa5c277c650bd084e05184f19ba5f212a7f2343d55b4c359a50482beeac0c6ab4115a617f1b518ee4b9934e3b6b6ccb7cc7378057729b0cafa31390153e40e1aa4e228a8ccd483ce7c9f53a3299fa649d4a759146d5f54d556d8eb36e4ebfeaa278d915,0x7466187c86a69d0dce9d1e0fb17a6821da88a3fb75684d45a851776c00adac7eb5cfda49811b419161b9434bbb2b6b457be72d7fa76b930a6f8711afff2e38e16247224e6cbbc744d7490cda0a97ba409b39f53b41f5a548b46cbea8ad8ab5e8a287b943,0x77c6667fe6f27d134f0923d01d4a70a28a91a4b3156f4e55b05296abfaae6c7cb6eeda41809b3d911eb8eb4a3adb6ac17a97217e776187074f5d0ecfd91631a0fe4061f23ca84654c5483499e0955a19990974d53c954343d36be29bacbaa9e6a2969971,0x7be6b283e73e5d1a0f8d2a50a10a79236299a58a957b4f65bd53a5ec08afec8cb86d5a21825b25931cb883463a83673b7987157d77567f040f3b0bcfbb0629e09239218e1c96c55cb4c74c59b39329ef96f8f4733714e73e926afa8f6be29e65a2a5799f,0x1080e6d17cf7c9a54a11a752341d5324ad5744f24ab78a6cbfcaf6b5915701a1d8118b67325387b46b57576d279771572fbeeb703ef3aee19df8e29a095fc77435c96c56419758f39b3932873f92f547337116a0a802afa8fa3a0b459cd,0x26021fa802421753e4c35805083eb84a84c08b0e9d90571da0d82d5b60323380b44af7446c478570866f84e91006f16de115f1e216025cc61c25481c45bd9458c79849087f3852954033150691271ea0681a0a0c339fb,0x54a4d558b51932b86a9cc0cb26858f57219fd8312b5bb20b7cb432b7306bb7726ff5ef52e6afd6ef0c6089eba191fc5ac4dc13c6e435379148a09548e2733192333992b4ee81264690e749ea0d21a29,0xb0ca22b8caaa557fd625905738eb39b01b5ab24236ed67772f6bc4eeccde2f50e6aadf81dae089ebd7c2cbf244d414318d285e9138a16b2971af319232de712542812649c9ee0fa57,0xb26a52ba4ad83d805659909768bb37b02358b249d6de6747206b842ea4dc6f28e4e95f05d5e011e6d4c183e3439c052d89f8358e18785f21d1492a11cece60a44a70e555a9eefda85,0x180d67990d7848b33b03354325176d066b7116af36e72da8ef6e307de79cf9f81e091c03bd14253f32786c80c8ae850571ab0e1231168b64fe36a60647979efebab3,0x6986386d967c26df8d38e7adc05dd95c01e9dd10ebe4bb4c063d72182e7ce8708124b1250651ab0ec9e3f225e4fa36d59d0d9ae2,0xdd2d28e52dae45d1dbb5e25cc0bbd0ba5bf1bc79b8007a58427e93f0b3009139090862e217a3ee28929d1c7b10,0x1c45af1d41bf86bb4b8a3d53ab937c276d8047b12f038f8d0bd0146e1d60822de190e9b2b5b3e,0x7907467d07881efbef29040fae4e0cdf8e1d2098b9b3a3b6c,0x1fc5e9e0c5fa4799491b9a,0x1957fbc8,0x1766dbf6,0x1575bc24,0x13849c52,0x11937c80,0xfa25caf]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc5f : LensData := ⟨6944999,4903000,6339,1713701,26264709,19165187⟩
theorem npu4 (tab : Layers (unitR 11168834)) (hs : nc5f.Supply tab)
    (hb : nc5f.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨4669523,243,[0x5a55095b851eaac8cb54cb0b7b5db9d92dbdd976cbc3b763cbb7e5b82878c83679bbb1870591a10777658e3225c2356fd024b4507cbadfaa4a08aafa14c2244ad058,0x7526187b46851513ceb91ecf7e5a77a29a8c240cf5944f45b951da2c66b30caab7d4db5d8e1bd596aabbab6dbc8b7dd7818779831796b316b03919b06f6e5622ea5b634adcfacae504cb95da979f9aa9a0ebb66953968955d76f56ce2f96d2afa4553332,0x75661c7ca69d05140ebd218faa3a77a2aa90a45c95934f45c05269ac6eb30cbeb8d3db518edbe59968bbb36cbcbb7f5381277b83079ca716502f19d06b5653a2de59a34eacf6ca9501cb5d7a889f2a9ba08af64d51967354366f16caef56cfaca45f960c,0x75060e7da6a4fd124eb5220fce1a76a26a942474758c4f25c152d92c5cb22cbeb8f2db418cdbf19926bb636abca3814d80c7718307999f14d02318d06b465122ae5863328cf14a4cfe4b3d3a7a9e7a91a01a762f4ff65752d4eecac6ef16cc2aa469f8e7,0x7225ec7be690ed0ace591dcf99fa64a17a8a23f435614ce5aa51a8abfcaccc8ab611da6980db7d92e4b9834fbb9b72cb7cb73580c7799b0c0fa113f023363e61924da2927cc8c7ece6c9e51a25996a5e9d3a357b4555e94c946d4eb06e2abea9a47b9ec9,0xf6ccfd0a4e457a3a9f02612183551447a5604c972b66a32bfaaccf592d6dda5180dfb7432839834d437856ed7ca7358b038f150befa1162de0823e21923ca8c5dcc8c7f499e6956a24997974ff3d75774532ec62a12d4eb066a28d44ab,0x2489ffa6f228295264955724e55eb74a54c0caf2cd9256fda51831bb6eb26b9334d3b7706e17b872c7b006ee9092f7cfe25601e36a13e0c9344ccb5470439b892b9f996f874913795113ff16b62936c5ea3a3a29eea8e,0x253a1027a2389f5324ab57e4fb4ab78a6cc12b0aad92d701a5d83d7b6ab2839034eb175f6da7a97266afd0ec7062f5ede1c5fb62e20ddcc7cc3ac9fc5f3b9818fe9c69457b41130d499398fea56836b6294a0a2b09070,0xaf09e2b8aa847580d5f193d7311b46b03b6cb2b277186927636e056f44e38fd8ed2be0ade9a1d5fc98c5a41847f43db593d8b99859036f38d28541b316e693a72aa5284dda0c23652,0x1815625945760cb42b04b68b2c1f7056897516d846f0ae12fa0eae9e011e2613df594c41c04c6742aad90388894c8d45f30520f3952a4c681661a9367419a0d3dc35,0x33eb05b6432d156f268073e6d036ecedecf66e8a7df89dae0b9ee91c2bbf345141a258cc85c9178a84f2831a131723aae6ee5168166456a0e58217,0xe54d72eeae0e4de7dcb9faddf4cc07bd1c2dbf91d8858148d08613f1f511328b1ae8e5be3fa6ea52d29ef727fa,0x3f13c0c173e79384d7e78988342f16f0a320713e6e48a2f25b6424e9f08cddc,0x10d701516d0ae463561be4862f4a9d1a73be,0x1d2c19a1,0x1b3dbf83,0x194f6566,0x19610b48,0x1772b12a,0x1584570d,0x1395fcef,0xfa7a2d2]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc4S : LensData := ⟨6944999,4903000,6339,324376,29319234,21380349⟩
theorem nps1 (tab : Layers (unitR 11168834)) (hs : nc4S.Supply tab)
    (hb : nc4S.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨1167380,49,[0x261d3688,0x26289cfc,0x24340370,0x2091bc21b1d1ad4b54164d543c6eaa2970ade9b6fd7b95558295d62b462f9351b07c900243f69e4,0xdb0b4cec8c84da079b82281dca94ac4134e945666a92962b029dce579d539869619fb43af5b5b30fc372368c74e6bb8ef7ee50fceea92e16df121fdfb26c7e43048ac424f0244ad058,0x37b2dc3ac315368306fc88a764a52d507137912d8aa8a5cabba72375f155561357c7ad18becd56c3305c9da45d09ac21be3395bef3a44785f7ca8757e4931f10c92190f52e6463f668e4466d17ccb51f4d44facda33ad5a44a224553332,0xde4b80ed8c94da0b1bea279dea54b841a4eb4555aaa6978b049e2cd7cd561879621cb472fc35a3123d7276927496b97ef88e56fc6e9f0e171f261e1fa62c7cc30c88c3ec798f8fd9a59169344b3274713552eb028aab428f65dac5625b1d6b4d245f960c,0x3712d33bc3253681e6ec8a8784952c50513c11695aa6a5b2c3a7b315ed55262158c6ad0ebe4d6cc4ee5c95a31d3daf1dbde394bf1baabf8597c187b7e8831dd0bb2191010e6223ce68e44a2d0e4c6d1a4d447ab5a21ac9a398f6915756b559f26f82d32fbad7e5a469f8e7,0x6ee5b47826546d05cded184f252a5da0da82a342d55a4bf5a250b66beeabcc7cb50dda697f1b7d911db9b34f3bcb72bd7d173b81377f7f0e2fad1610310642e1da5262da1cd24884f04a745a429a9a7c9e68f5b548d62550526ddab7aeb6c625a27a4f1f,0x71e5f07b268e4d0a4e491d0f88fa62216a8723e2755e4c85a85155abeeac4c80b5cc5a297f1b49919ab91b47bb4b6c377ba7277ff76f770a2f7f12900af639e15a4a6269fcbec764dec97c1a12981a509c38754d42d5c74ad16ceaaaedd6ba62a28aa557,0x10dce95208fd0ba6321da892449f55b4ca5a75194ebd6ac0c6ab5aad9fd7bdb258f17b873423ab367b37a17127e875c6b05cf4b0eafdce63020ce41a1e9dca6c62cc8c85bd9de951a209967f4d33c555744d06be69bace6ac20a29afb8f,0x1124f092510447a6a226a8fa4e1955e4d85aa52642bd2ac6c68b60959cd7b5af98e95b7eb3bba33622d7867017cf74d6301ef170aefaace25e05237e175bc9044e4b3472b99a79249ed96c7745f3594e73e4eeada8d2be69e5ea2ab51c7,0x50647f5524ce2ab22a14bb8ab26d8856559b178d0b55b12b7b339a77356af7806fd56f7ee75012f0cb6121f0e24a03d8c68c26c8d44c3395a8d69a29206b3c52bf45334ede9be79ead68bdca0bba7ff,0x50e48d5594dc1ab1ca24bb2ac25584d64997d784db4c30bb723332171869d7646eb4af3ae3afd0ed4a6071e8a19dfb95c50c10c75c36af9208a69698f1633472493d92dece89e6a29be7c9aa0cbfe37,0xb16a2abaeac63d81963d945778ab4030536632c1b6fb6857476d33eeeadfef82e9a8dfc1dea0edf1d3c353fac5ac20a98e486f92f8bb5b2bd1d335126abe77658a89a6b98a0dc5470,0x31c2e1342308136b363c6ff68b2ee5ad6eef4e0c75ea1cc9fd1e010c113d6c373fd2389d8278e98754f22f1452c51dca66464727725a169eecaaa8,0x3132dd338b040b69b62a6e667822e14d3eeaedda5dde9c3df1dd74dbf83bfc1e3e69f8607f58ac8424319f0c92391649651635264248939efd00e0,0x68361d6ce66b16dd0d0ee68daa3dd49bb1e7dce8abdebabc053d2998227c286f8103711b04f1b30ea7e3de24a51237d09f0d5718,0x1c29aa9d59be06bbab87be0bae917da7798277c82b07efbf11905a662aa1123da248d9d1dad50,0x79d7477e97951effaf43092fde461720062a613ca9d2e0388,0xf6aebf002f5a2e03dee617201c79b3e59c0,0x1b4eaff9,0x195f0631,0x196f5c69,0x177fb2a1,0x159008d9,0x13a05f11,0x11b0b549,0xfc10b82]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc4Z : LensData := ⟨6944999,4903000,6339,732302,28607847,20431593⟩
theorem nps8 (tab : Layers (unitR 11168834)) (hs : nc4Z.Supply tab)
    (hb : nc4Z.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨1867809,88,[0x2628142e,0x2633a83c,0x1f91aa20b9bfb348f3f64b141d76a62926aa096f0d7394d57ad55a4b37ae93452f84d71167372a68fa2f64e2cf86e5d4c0243f3c4a,0x7da69e860730bd22cfc93210d9ba96a47ab32673f5ca5325fe56b86cd6b9cd36c071dc319bdce1a825bd43883e839ecd8487ac86e7d6a31c909920f0e74e62a3a668a42e98244ad058,0x7f66b8852722b525cffd3090bdaa9c24e2afa63bb5d453d5f75647ece8bb2d26bf90dc519e5cc1a663bd738c3e3b9ac984c7b28627cc971cb0a31f30d13660e3aa6563fe7d10cc4518ccd51ab9a25ac8a36a624553332,0x7f06b6862734a5268ff53390dd8a9da4f2b526a375d653f60157076ceabb4d38c0cfdc519e9cd9a860bd638c3e5b9e458497b18657d08f1cb09d1fd0d5266063aa65e40e5d0bcc35154ce4bab2a1cac3a309b69956f6b95913efb6d46fced867a45f960c,0x7d869c862734a5238fc53350dd7a97a492b4a69b55cf53460456f72cdcba8d3cc12edc1d9cdcc9a8debd2385be539bc18407a98627d0871b708b1f30cf0e5d63826423fe2d07cbd5134cac7aa7a13abca2b936815596a358326f5ed12f9ad5e5a469f8e7,0x3372a03802ed3a7a46768347109d1b0f592d10857a832382a625d3359e50a5e35526ec6eb46cf4bd4edb398edc41a01ebb2b69bd2b8b3f7fb76a8397ab8312100119b07f0e49625658234a2cdcc954f94b2c7a4c9bda849f8935c14a362b51326dcab92e9ec6e5a47a16ac,0x1044dd5168f090a5620aa7a230a95464b058d4fb5abbea94c4cb28cd9f9791b0d8b1ab8b3413ad364b97ad71a7f07607708af6510afecf638212647e22dfcbb472cd9c92c1a0b97aa479b98753f41f5b549916ce2a92dc6b7e2a28a3472,0x1084e511a4f84ba5b21227fa38a154b4ba5945064ebc0aa0c50b36ad9bd795ad98b97b81b3a3a4b5eb37977087db74f6b052f370dafc4e62de0ba3e61cddca445dcc547fbd9da94da1a98f7f4d73bf55343efebee9bece2aba0a29a5237,0x26021ca85243195504c45995113ebb6aaac48b409599577dab98a94b77b3539bb5a2d77e6f47c573d6300ef0709af96ce24203235614dac8f44acb146db79a69239e99677345b3574df3dceeaea8cabea9d5ea2aa6ffd,0x5004745494c026b16a08ba8aa06d86d63d99176d0b52b0fb77335a57306aa7786f552f7ee6900eefcb6125f122420357c69426c8c44ab19608d69a591e6b3d12cb45b356de9da7b6ae68c9ba0ba8dc3,0xb14a12ba6aaa4d84163996576ccb4ab0a36fb301f71b69a7646e546f34e3efc6ed49e07de7e19dfa54c524124764372d9288a996f8f25f35925b3e52eac68c26c69d67e19a0caab88,0x18156399397689b3fb04b64b2a997006847496d03aef4e08f88ea085fd5dfe0f9f292c3abfd45f422278ef87a9378c4532d31e936327ab67a25ba8be6dd7a0dac94e,0x31d2e1b41b078f6b563e6ff68a2ae6ad72efee0a65ec1ce5fe5e14ec153da43a400218a582f8ee87a4723f1552d11e89e67e49279e5b949eeae713,0xe28d46ebcdde4de15c65f3dd94bbfd3c4c223ea9b86a7fe8b484a3f1c10df2531748655639267a4bd19efb04d9,0x1d7dbe5ea1d107be53b1c0a3d7958357ce87e81a2f13f0731d310a6e42a2925523bce9f0b229f,0x7ef7888397d4230a8fe713d07e4e2fe166426294b9d1b4064,0x1028f710bd008361d20622fa19089d2b5e2a,0x1b3b7bf0,0x1b4b99b5,0x195bb77b,0x196bd540,0x177bf306,0x158c10cc,0x139c2e91,0x11ac4c57,0xfbc6a1d]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc5y : LensData := ⟨7100000,4944000,6883,2059622,26622079,21010886⟩
theorem npw3 (tab : Layers (unitR 11168834)) (hs : nc5y.Supply tab)
    (hb : nc5y.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨4708571,245,[0x10b8e3111ce9f1a68219a74226655714d55884eccac2eaecc58b199dae1871b318c73bacb5ebb5b68e77ff75e810770d313f00715f02ba650229253e2d34cf2ca24f9caa69a859eaa939f8d364d515667531aef32caef62ce35a44b7080,0x2bb2182fe260be6c458074060785024d9d108e971a57a07272223e35544b45864e9c6bf2ab2c4eb1795a757f9b218b32ba0b513b4366e57e474680976dcf10efd315301d9e4aa23252a2bb3ce6497cf54a767a6e9d1a8a9efcf6234e765751f9eecac56f32cc34a45667ca,0x1058b39300e1532b4210302265b66b657274860f7d004d81114ea70a53a032732256154b4ac5864ebc2bdeaa0c4cb1785a4d7d1b158af0b9ab4bbb1b65637d773a802769c70f0fb914100f8e4621f64f62971cdcc8ecedca163a589bda789e0cb5ef4bb62d4fb96e5abf2ecec6b2a4615f15,0xfb8a912d0de532a11fc2fd260b269254c73e60574fc0d390fce930a4a9faa6fa22e153a49a57f4e5bebbaa7ec3ab097da01789aed88afb91342bac3605f7c27277f575dbf0c4f8f122ff57e40619e4b225b0ccfc834e449961a3d9a4a629cdc35b54855f94cf86ddeb7ee5ac070a46c5660,0xee89e9208d2cb2801e22e3247a664450a7065d364f0cc9d088e26ea311e425fa13df50146755b4c4beb3ea0cbeeac37d8f1691a497f2fb6c320b9634bdf7736dd7c5731bf01cef10bcf977e2a604e3da18efca1456cc747ddf9db947a25993c34e73c157745586c2e9e2d46b030a47e733e,0x21b17b27f1e28257c43e64250b2cd84b0cf08c9e8a011b2a311e4574a2407500468b2a8494eb3ca0d6578551d8ed692cb3faf336c320db71c6847736ddb6f72e4301cef16e155efa2a204edc78c2d4a0c56db98b8f69da947b744b3214e73c176afe8aac2e9e2ea290901d,0x2381a329c20a6a5a247a66854704dbcb58f44cee4a031ba2339ebcf49d40b4fd46da6a66944b22a054d7394e18a965eab312e9b5f318556f76677506c3aaf14df6fc4ead5e089e3e1e5fa2bc5ac13c8543f579478ba99a90faf3b1299455341669ba776afe8c2ca2a2acfc,0x5d44c069a58ce4df4bb8f7cd520a051c12361f34749c40f4fd4729aa50942b10a07356e54b586163a7b222df35130ed16d46497306a7a2ebcdb2f72e6d45fb5d8e11defe9c3b3f9467c265390487b95b8d4a731b2133c52c35686a64a9ba7a2aa2b4c9db,0xca4a64e30c0199db996a0c9c9bd4443bb4a6420869a2892a649591d58d35970d4e24af7ab43272e4cb67a5f46d965496e0ccfeec6dbf35e59c2dfc9da66c103cdc3dbfc4f8aa8259048819f26715f3192154670a4e686a64a8a0c6e6ba,0xcf4af8e7cc8d59e01a0a111d3354483c44aa42976994898a58960fd54933d6cd4ca0aea2abb1a2dcc56555d86b563a8edb8cb4e76d771dd71b85eedd024beebb0c1d3e04b8637e28bf840971c50cf27d18b3659e39e70a50e6a0d90399,0x1e71ad2189e02d44b3d34ae437669868a0a4a968dd5013216894b1dadc2a2b0cad43d6345bd69561f82d56c72e18d370dc9dac1e1dc461bcf3963febc6c58197a38788028f11f03d1db0fb1e42a25259e3ca4a0eb2078,0x40338f4653f44a8f68109ba8d8ad3cd2015553918ab5a7c2e6aadb55e25706445d372cb4bced76c94edb4597dcc9b05eba436b3d439bbf7bf74d81e7ae8306af891290490e2ae0ea42a26a29efd3d57,0x8f48229b88ec8d39d1f952538d4aaa2762db2a7ad5c15596235bc62c5ab8cd1ec52d5a698c9bf1a55bb83b4fbb43813b77370c7d476e7afbeef107efb4f612df922ae115f9f0f5a36,0x286251ab7284235735105d657452bb6af0c7abb8b5909781a9190d7b57b23b88b55337166b47787176aefce36fbeefcddfa9e0e12df95c9d217715,0x5585005b95633eb68ab8c2cb80958456e59cd8714b36b0ab67b3cab6ca67272c6d55ee4cd9ef10e64c5e21cadfa9e3999d3393f4,0xadaa34b9cafc657115c5895754eb0dae4b3e316216726206d46834ad92ceee56db4a5c99b39e1dcc559b45b0d3,0x6205d368163636ce4c4ada6d107db0d9d9c95b6519957cdb2,0x198587db09a08c9969ea91,0x177c0770,0x158e244f,0x13a0412e,0xfb25e0d]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc5v : LensData := ⟨7100000,4944000,6883,2820540,25845095,18379641⟩
theorem npv9 (tab : Layers (unitR 11168834)) (hs : nc5v.Supply tab)
    (hb : nc5v.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨4944000,258,[0x2701c82b5212d66384ea6b8575b4f1cc8500cd877a391e6254a046f51b47754f4aedeb8aa40be8aa9b59b5729a697e76b8b33939fb4fed7be71b7e4744d70ccf87112fd3ae4361ae4ba23b5cdac894e9c99eba5c9b9a799d8d76074c363d4fdaeeaac22f12c8f5a45667ca,0x2651bd2b7214d26244d66ba579a4ef4c5d00cd8b5a341e1254a046b51146d54d4aed6b74a2cbe2aa5a59856fda557db4b84b3339cb4d677af70e7dc73ecf0aaf690fcfc39e3ee16a48620f3cd04804e1c9367a459a5a669c8cf5d34956114d79ee3abbeeaac332a4615f15,0x2551ac2b4212ce6044b46b65739cebcc21004d834a2d1da252a036950345f5494abd2b58a10bdaa9d9d9396c5a297cb3b7a329b96347e579a6f97ce731c707ef3f0defa78e38e11243e1d31cc3c744d7c8a63a2a98ca4f9b4c759945f5dd4a986dbab46e3abcf0a46c5660,0xc60740f90a85d2351912991f8c25b847467c53d8ce08b84f88d131a139c42429f4654cc42d52648acaadc9a2b8ea599d82d5cd9857332b56308380b33e574d6b279f706c6fdaea507af498e235fca36a10b0c964494bb46fe19ca931a1397cc34d139f55d43186c169b2d2aacf0a47e6fc2,0xd988c90c8c0c92521b82b621fa65de4ae6a45795ce44bd0fc8d62da169cb2461fc5d4c7432525491beac2998b7aa55857e959995170afb49b0037532cdd7306987866f0baf90e6b036f177617df362c2086ec7ac324a2c5adb98b8fa9d994ab74433214d93bd6eaee89ac129c6da4908924,0x52c3f85f24c51cccca68e58bfe79e819c2191ce5346d3d64cc437aaa108e4acc9a56568d4357fd5b2cb1ead434c302d76d764273069eaeee0db8f90e6d5e025dd617df36bc50c0747ac32579398a698b8faaf3a127d4413215e9b2756aea89aba2a2a287,0x55c43e62450af4d1caccea8c6229ed1a621e1d84b46c3df4cd4429e9fc8e2aba9a74565140d7cd58e8b12acd3412fc516b662a711688a2e8ad76f3ee2f45f69d2e0cde968c34befc6041c518f886e94d8c6a330d1fb3b52a74686662e9b277e8a2b4bbe9,0xbcc990d58b29a9c397c1f49aebd41a38c47c3f08695a83ea1a9051d4fd2c967d44e4ae8aa23182d2c96625d66c063592de6cceea0d8d25e11be1f7dd565c0a3c4c373f2cb8a48198fd874972691533172052e70e4e68666466a0c6d54b,0x1cb1889fc1bbb541e39b4803ff7694e846a1090ef54bd2b163d439fadba9a30b2cac163e5bc69d61c86d8ac86e46d470dd31b29ea5ca62be9ba8c17bd7c58597d88b48348b1bf0bd2731751e5aa39270e4fa3a0d8eeae,0x4233a44854095e942850a06918cd47d299601425aace2922feac3396195a167960376d38c3cdf6cfeedc61a85dddc05ebcab8ebf9bbebf81179a86e7f87f11b02d1d30e90643a24a5a63be0a0eb0810,0x8b47c0976888953491794cd3094aa826bad8a9d2d5ce55562e5b762c8cba6d4cc68cdb0d92dc8dab1aba03643cfb94b77b87458167a57306af7b125038ee2c60ea43a261d9efd2173,0x29da692ce29aa35ae53f60e5a24ec42b66d02c2aada39899bb9a1d6b80b49bb037a2f76e7067cd76662fc0ee707efa6ce149f962c6115a9f0f3ad5,0xba0acec60b927d8f5751a798dd1b55b21385b52277186b077871152f0ce3afcaefcadfcde2e149fad69d215437,0x33830936833a1d6cd67572d6d63ee60da4f20e688de49cd5fc9e5929d336d9a,0xdaacf8e6adbc65cc9b65e45cecd9b4586fc,0x1b57a05f,0x1969b9c1,0x177bd323,0x158dec86,0x13a005e8,0xfb21f4b]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc5o : LensData := ⟨7100000,4944000,6883,1137399,29213610,20800276⟩
theorem npv3 (tab : Layers (unitR 11168834)) (hs : nc5o.Supply tab)
    (hb : nc5o.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨4473142,232,[0xc4c9d0d2cac1d9db18b9f59a84345a3bb48a3f0929f08bca4a91f356693f17114aa8b1e2cfb322e4d36de641703669aaf00dc6f44e115e085e12105e9ecc5ec1346dc235995f8c297a8e0b74012c74352ff76a86816aea87eeda25535acd5fdd244b7080,0x12a0da94d900b12f825933a2a07a7405fa7ba67f0d10ce951f0f8e4a72a2428d240cd5874ea5b751f9ec5ab18cb2b7945b398c9bd997a9bb7369bc9b7dd580d77382f798ab1590251970695e5422c65b6346ccf7caad04cb959a8d9f4aa5a0eb36575256855556ef3acc2f8ed1eda45667ca,0x1238d394d901372f024c33f2a17e7285ea7ba689150dce651ecf8e4a6ca1da8c2404b57f4de5b951d9ac40b08caab7f3db01895bc596e7bb23623c8b7b5180276882b796a714100f18b0614e4f229257e32aacef4a0cfecb255a7a9e3a97a02ab62b4ff6615395eedac6af3acd6ba4615f15,0x1170c41480f9432d223332f2968e6ec5ae79a66b2507cded1c0f4e5a60a12286a3acb5684c65ae5129ac10adac92b6735aa1835b8d93a6ba6356bc1374cf7e975181b7889f116fdd1730413e49e2425462fa8ce14964f44ab51a619c7a849eda75f74cd6375134ee66c02edac829a46c5660,0x1028b29390eabd2a320a30e2788e68a55075e62934f88d29124ed66a411f3274227cd51d4875814ee9eb78a44c3cb0f3d959705ad58927b7732dba635dcf78b6f37e7751a3046f210f8fd9462fe0a24562068caa461cd4c8dd39ef959a419aea75093e95a948d4ec76a26daeb669a47fdd82,0x2351952a12056a5a647467e55304dd8b60f84d163a099bda3e1f3c74b541851d48292aa0974b6ea45257c55559556f25b45afb37732dcb72a69078b6f396f86e5f044f2336185f222fa0a26c7cc334aa461cd9958fe9ee9599f4593355073e93eb1e8c6c72a227a29364a4,0x24a1b42b62255a5c649c69e57ce4dd8b9cf88d59fa071bda3c9f4414a641350f47f86a7a956b4aa2b157395098d96ae3b322e9b6531dc76fa66975f6d08ef1edfefe4ec92607de52201fe24c59c11c89c434b9468b89a4918973b329746d3552e9b277ab1e8ee6a2a6ebc6,0x2641d92d024a4a5e44d06be5b0c4e00bdcfb4d99ca071c2a3d1f9bb49b4135064807ea50940b24a18fd6d54b58796620b20add355312436cd6467346af86eb2da4f7ee7515f91d7a121f122c373f4c69427478f987395b8d88f3051fd3c72c12683261e9ae7a64a2ba72e9,0xc74a48e28c0959d5990a0c1c8b14343b04a041e6e982870a5a94ce553d3196e94cddaee2aa3232e03d6695e16d264c7ede0cdceb0db105df1bd5f8dd7a0c03bc0c373f4c389380c8f88748723d1313051fd166a248e82e6222a0cdfa0b,0xc9ca9ce4cc5d09d5195a0b9cda942e3af49a41e5e962864a3a942cd4d12d968148dbadb29cb112d3396395bb6a462876d76c7ce4ad52f5cf5b01e99cadebdf3a1413bd63f8407c38a882d8318308b25115b0650a31a6a24b60a0e1812d,0x1a91691df1a1193d53564423c5468a67b4980892a535916150d31d7aaa26dae0aa4b35d75596435c76acb4bb8d8ac92ddb5d97dd09b2dcbacb6e3e1ba43b7d675e83f7c97b0aefb718108af6366172506319f9ef5084f,0x3d43604413d03688e7b29688908d3011314b52ed3a99a62ad0299ad5ab5386185a65ec46b60d20c3ccda598a1c09a59ab8734dbbcb84377807137eb77f6efeef0b0c4fe2e61b9ff23661a1d9f088f72,0x8787a4950884652911014452bd0a88a542bf28ba557f5165ec58552bceb08ca8be4b59517b1b059697b60b2cb97363b17296c679573466f2ce5d004f36d600de6e1ba021b9f1c1694,0x25f22da962651b5264c359453242b1ea56bf8b34957dd64d9918094b2fafe3663352b6c76647336d25ae5cd98f36e72bde59cce009e8589d2f9db6,0x4fa4a75675162eaae9feb8aadc756d157188972d0b08adcb3fb142566f6166dc6854ed98ce8e72dc4a5ca5b45e59cfd59d4324d9,0x15714257255e0bada2b0b10ae81b60b5b96796273ecc6c20da2cfe8daed9a1ca1b5d29b56abfb,0x5a855b6155ca2abf4b5acd0c38659357fdae99b8e996a331d,0x177d67193182c8997dba3f,0x17914162,0x15a4c884,0x13b84fa6,0xfcbd6c9]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
end Iris71.JointStep.LensData
end
section
namespace Iris71.JointStep.LensData
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc3i : LensData := ⟨6335271,4820000,5483,1023899,26347817,19609921⟩
theorem npi3 (tab : Layers (unitR 11168834)) (hs : nc3i.Supply tab)
    (hb : nc3i.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨2313600,144,[0x262cdd28,0x24366cd0,0x12810212dd08dfaa0a522ab25ec55dd5455f155c96cfebc4d20bed3dc6da0dcada56980243ffc78,0x2071bb21b9d2b14ae4124d443d72a92964ad89b2fd7a15358215c62b43af6352306c972168b73c6aa9af80e4cfb0e833e169f161c5f7a9c7e42fc86c3b55024498c20,0x85c72888875eb53310c9381129aab2a682bb272bb60156961157c82d3cc0cd56c2d15cd5a89d05ac64be8b9d3edba34b86d7d68757e09b2070e32170f53e67e4226964428824514122,0x2201d422d1e3a74dc4444f24605eaee9c0b169f0d58455ed88d645db55b0b35d314bf7456b07526c086fbae92fd2eaf1e1d9f8a201fba4c8743d48b442cb9a69139ad91c9b47d3554873653c2458f624,0x22a1dca389ee214ee45850847856b0e9e4b3ca1cc587d62d8d1691bb5e311b66b1cbb7536c07626d37efd2eaefeaecf061f9fb6225fee2c89c41c8ec47c79ad9189b49229348336348f3752c2460ab27,0x89076c8da7c6653811294151d91ab92712cc286ab60957562f59f62d40c1ad88c6ad5cc9a91d55b2dcbe439abf53adbd8587cc8797f07f1db0b921b0ff0e5f23c667244e2d084c0517cd0c7a9fa14abda349366554769f5852ef16cdaf8ad566a46fcc30,0x29fa54ab226a9b5d75425fd56d46cdebb4d28c08a5c059c9c99a6d7bcc3823de3963382e79b8527c26f1890651cd0aee65563225da3b5ecf54acd054be3fa7e9eea9da10836275076635470ee9ec5ef12cde2a27eed39,0x5fb56a62059532d10bfad5cc5085c59a2dcedad52bd1b8cbe43a12b8357a685a7cf5f1850711cd0c0ce53a31a5c63b1acefca95014bbb9a6a9e3a8ca07775ed4df62d524f6e1abeae96c71fa28e0e43,0x61a59363d5bd1ed44c36d8ec8c5dca9a91d41b3cebd9b96becbaba383b7b68617df4f17d07f1c90ceae51e30a5aa3a56ce74a54f94b8b1a559d2a789f8675b94b35ff4fcded8eb82e16c15ca29d2f4c,0x1c0d9f5c9da988bc3382bd5b979780f7898347b33b12f0251790768648226e51230d2cd4491ce64a5a9a2f9aba549d35b56f4695b74b4becfeaeed86b858a0ac5055,0x3cb38dbddba20f81a79983f7c22b13103b17b08c6645e2724ee310eccd48d4dfca121a1899ea3d9c64b52d437577488a6c66a6acf6b055a0bb715f,0x8207aa8447d31b13304717b0984644a2724e2314bcc348acd6c9f9ba0098aa259b33b4f340953d45886bca9f6c62a952a0ca9268,0x23b21d64422786cb2c77cc4c8b919d99689fd9902b4a53b94ef40a66b2e95abc69f8e9ed9b372,0x9c695a9eb9831f46b3934b73e44ea928e6b26984a9ee8d47b,0x29fa862a868fc69ef7f584,0x1d07168e,0x1d163797,0x1b2558a0,0x1b3479aa,0x19439ab3,0x1952bbbd,0x1761dcc6,0x1570fdcf,0x13801ed9,0x118f3fe2,0xf9e60ec]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc29 : LensData := ⟨6335271,4820000,5483,1421021,26149650,18531869⟩
theorem nph3 (tab : Layers (unitR 11168834)) (hs : nc29.Supply tab)
    (hb : nc29.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨3442857,175,[0x32f29134d2b55e79e6647d66a6ed1d4f4d23cfc62a8b23ca96a4a4b5b751a5cc5329ecb0b76cd6ba34dbe5971c2d9c2bbcd37ebd53885984379e84e7afb60243f0a64,0x33e2a13712da4e7bc68481a6eccd20cf892b9049ea91a43aa5259c35c25275e654f8ecc4b8ed04bd72dc05999c7da227bd03833ddb92518447a485d7c1ab1c70911f50c55e61a3a265a3feb824498c20,0xd7cb10de0b8d1a011b1a0c9bfaf4a04064b541f6ea7a948aa0974f576d5097ad55a1b3e2efb45af84771968172569092f6ae3af80e5536145ee6169f167c7642ac7a42fd198d8f19948faa745332545d3334c24514122,0x8246f485a734a52d105d32d0cd8aa7a5c2b2268b75ef55360156a7ad12be6d32c0f05ca1a35cd5a7a1be0b963e6b9dc785f7c58687d2931ef0c71ff0dd2e6523f266e4166d164ccd194d04fac9a31acea37a22458f624,0x84071287e75c8d2fd09136d1155aaf2622bb270b15fc56261157c6ed32c00d56c2eedcc1a75d01ac5fbe639abecba2c18677d08727de872030d72170ef1e65a41a67a4424d184cdd1acd1c9ac9a35acda3b962460ab27,0x8327028867685d2c50693711350aa4a59abaa72a95e154c60c57c5ecf2bcad44c26cdc419f5ce1aa5bbd3b8a3e6b9fbb83c7aa8637d47f1a50811ed0d10659e35a62a3f21cfe4b5d0f4c845a90a00ab1a248f64952968956f26ef2c9ef72d2a5a4727cdf,0x28da41aa2a5a955b451d5de54e3ac98b6cceabcc8db9193dc359f54bbe3743d238a2d81378083a7ab6315502f1a1082d65022b659a35dcceb4a24fd4b63ba6c9daa8ea007b6034e164752afee6ec16eeeca20a2844e97,0x5e255060a5801ece0bc8d34c265dbfd9cdca1a88ebc6b80bdb398238207908487bd4f15b0471ab09eae4ea2c258a3717ce6c9f4f94b431a599d0a7f9f96b5cb4b9613508deddaba6e66c3dca296204f,0x1c69a61d09b188bd1b8e3e5ba5178267a58507d33b15f0531b30ae864ce2ca5723812cde49bcf1cb127a3f9bfa669ea5758f4875db4dab6d3eb2edd2bcd7a2a7f207,0x80677e82d7ac1f11300f16506c5643a2324da2e4cccbc884dfc9e9da1a99aa439c64353d43d58b4928ec9ea86d3ab313a0b9c3bf,0x111b02d1670842642e23e4ce2f07cc2c874d6c9d93a04988a2c9b52f4fd40f54d4686ebf6a0ac92ab4ea0cb9577,0x4bd4844d0c9a099e997ca119a81b4bd3d950d43046b4e98abeaa309a0dd672f,0x2aaa8e2b3e98849eef38e7,0x1f010a9f,0x1d12dc57,0x1d24ae0f,0x1b367fc7,0x1948517f,0x195a2337,0x176bf4ef,0x157dc6a7,0x138f985f,0xfa16a17]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc21 : LensData := ⟨6335271,4820000,5483,373250,28527765,20402976⟩
theorem npg6 (tab : Layers (unitR 11168834)) (hs : nc21.Supply tab)
    (hb : nc21.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨1156800,62,[0x2e1cd4a0,0x2e280280,0x2c333060,0x2c3e5e40,0x2d6a972e8aabb562b5b164c5d772d5ac5cd96ca2f4002c498c20,0x54a4d355b4e756b94a9ebb2ac2bd91573994977dab62b24b6832c397446c974e6d57af7ce90f8cea6fe0f5f0a10df2e0802c514122,0x55d4e45714fc4abb6ac2bd8aeead96177d99d7c97b6a32e370b36337506d875c6e76ef98ea8facec2ee11df42141f6de802c58f624,0x2cda8cad929aa362059f6345b852d3ec48d62c74b5c8da8dcc9ad98bd33943d939bb38247ab82e7b86f14d05115d068e402a60ab27,0x4f64785294b32aaec9f2b4ea626d7d15e18956bd0b392fbb52316a76f66767266ab56ee8df2f46e5abdfc5dde07dea99c373fac4dc12b58ea8719178a2732cf1dd32523aee78e5ae836661ed2f4f3d44509bfadaa62b02a8d836b35bb6f76110ef86d7afe6e021aa739d93,0x184d66d919754bb46b0ab603271d7026907346c742ef6e0af5ae7695fd1dfa099ed14c36bfbc4f4162d8e18719108a45f2b31c931122ece7465767fe639ad224ead38d02b7abba48ae8a777366557f6bd5daeeea6cdaf52d91eaa868fff,0x332af9b4c3160f6df6677136a12aea8dc4f0ee3465f21d59ff1e3cfc213e5c3ac01a38b68468e887c4b25f1752c31dea66924ce75259d5d0bcd3d244edafa8fa1babfa4e6360552766358acedeac1aea2cddaa899826b,0xebede2f26e5645f39d8a00de68ac1f3e8c39405198ae8418e28793b23b1632a31d28663648670255d1cfdcc8517ce327a6b9ffa9da35535b54df617546aed22b7ade6c456a8ac74d7,0x41cbebc37c08118a483c8d98762b21515127d1c05e5d24366a6514dced4bc5074d79da449dda78a15435554915bb4fe8ec52abad1eb8d2a8bf6743,0x11bb0f72231663650e3865de4648cd44a34eecbf15a0e9aca429e32f4e74235514926eb7a9dec4aab8ea6d259af,0x4c5c9a4dfcb58b9eb98ea209c61f48d3dd4f944e4ea9e92ab72a08aa6e54c1b,0x29c2862a969406a4f83e87,0x250b30f3,0x231e235f,0x213115cb,0x21440837,0x1f56faa3,0x1d69ed0f,0x1b7cdf7b,0x198fd1e7,0x17a2c453,0x13b5b6bf]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc3J : LensData := ⟨6434884,4840000,5752,804744,26521118,20506299⟩
theorem npl1 (tab : Layers (unitR 11168834)) (hs : nc3J.Supply tab)
    (hb : nc3J.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨2074285,99,[0x262a3391,0x2434c076,0x12a90353110b20aa32572af265475e354a5f95649ad08bced30bfd45c81a21cc9a76a80243f4d5b,0x20a9bf2231dab34b64194e344c76aa2974af69d10d7b15558496023b45af835730bcb7266907466b49ef80e54fbce9746181f161edf8e9c7e432488c405502449da40,0x2189cda259dd2f4d04354e74516ead29a8afc9daf58195b58656121b4f305357b0fc77366a27456b596fa4e74fbee95361a5f5e1d5f967c82c37487c3d5199c90a9a5915a7467343477357542451f6ec,0x89075e8cc7a6ad37d1313ed1b59abda722ca280b961157f62859a7ed58c2cd80c5b0dd19ac5d5db162bedba5bf53aec98747df8817f0972110f122710f366824326aa4667d1c4d2520cd851acba3cad3a46a6245a1398,0x2281dca3a1f1a74eb45450c47a5eb0a9e0b46a24d587d6298e56a1db5bb11b67b1f3f74a6bc75e6d482fc2e9cfe6ec9161ddf9a21dfe23c86c3e48dc46499a29129ae9209746f34f48336936b328f2b5291e7db15685b356ccf24623044,0x88e7688e87d08536d1254211f14ab726f2ce287b160257262e5a26ad32c0ad8ac68edcb1a79d55b2debdeb983f33ae4184f7c28767ec871bf0a520d0f91e5be38e6564324cffcb9d124cdcba8ea03ab2a299763b52768156f36ec6c86f4ed1a7a471363e,0x126d02531d0f0ca9a24eab0a68235c85375f656956cb8b98d10bf8bdbd197dc81a3dabc3b7c3d93933981978b8437b87716103b1b3092fe5062d25a637e0ce94a2cfccb7c3a679d6a8d9ff8b5ef4d96395271ee32bf2ec2c8a4a2803c38,0x131d0e93cd1b48aab264ac1a7e1b5e555961258a42ce6bd0d40c329dbf59ddca9aa16bc5b80bdc3983181978f8457be6b14d03b1a5096e64d22ae57a361dce0c9c4f4cb23da4d9c5a759ef7f5b14a36034f70ed92b76e2ac1a1a28f4233,0x2b9a78acf291115fc5756295a732d00bfed5ec6285c29a11ce1ad52bc7b873deb9fab8187928467c35f139039191096c649628254633dacd4494ce9cabb7a309aca5b9d9775674695bb4c2f6ceaaded92b8dfa29e482d,0xc98b94cf2bf855b5993dc0da00dbafb6cbc6b85217e47638117944b0dcfd1135030a63ca1c647a2856cbdc7b4d3c92b19ff97fa2a9ad6750f405565460dec3ea2eceaae1ca0ad4e27,0xcd4bdad2ac3c35ba19b1c59a74abb43763cab8e997e776b81579c3f0cefd71290388e39a1ae45226d3cb2c754c9c8d2b9e596aa119995b4c73d1521430c6b8a9a2c3aa599a0bc5422,0x1bdda15c8dad46bb5b7cbccb95137e676f81379f2f0b6fd31130347635617a40e23d0ca546ccbcc85259c594f9f297f4f4753934d13f2aead28fab869b56a0cb5a1c,0x7bc7457e87761f062f7f0bafde4e29a0d2352194cc90454ca746d1d9959249c4955434173334713948ea1683aace8fd39eda6017,0x1056f890aefe83626a0ba31e1788c8544f49bc671597590e9a393e333cb2f3427354769567a6a1286909ee96611,0x22420ba2f21745c7ac49c914618f95a8f8988929273812bd3dd31e5e89a7129527d0c9ef86c0b,0x92c8d09598ff1732526137f2be3e7de65689671499d077206,0x27265ca7d668459d167800,0x1b257dfa,0x1b3483f5,0x194389ef,0x19528fea,0x176195e4,0x15709bde,0x137fa1d9,0x118ea7d3,0xf9dadce]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc3R : LensData := ⟨6434884,4840000,5752,1343747,26236007,19009182⟩
theorem npl8 (tab : Layers (unitR 11168834)) (hs : nc3R.Supply tab)
    (hb : nc3R.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨3687619,189,[0xa44908a769432d6fd4997595027b30ae1b3aaedd370266571567aaaf40e0ef62e355c024410f81,0x121cfa92c1061fa93a45aa6a5ac55c752c5ea55292cceb98d0ebdf35c099b1c7da328bd1383bde392538417a685a7c1ab1c308d1ef0bf5e6023966563f2c82449da40,0x12710052d507dda9d2502a8a5dc15d853e5ec5568aceabb8d0ebe325c499e9c89a325bd7b8b3deb93cf84b7b38587c2a31cf09f1e50bb4e60e3b26363e2ad0fcc45144c955abba24ac3a2dae2451f6ec,0x12a90353210bdaaa3257ab0a66bb5e254b5fa5667ed04bced2ebff0dc75a1dcbda723bdbb90be3b9a498557bb8637cc971dd0b51f50d13661e3ce64a4027d12cc65174cbd1abda29ac5a33a6245a1398,0x4b54184d744062a9e972adc9badd7b95518295d1db46af9b52b07bf72569173a6aa82f84e54fa8e8116165f1a1a5f6a3c7a42ec814374998a8f99969079744931d45d33736aea8a6b068ce6da9d5f5ad563cf24623044,0x129903d34d1054a9da552b3a6d2f5d453e5ff56e6acd8baed2cc0ae5c119c1cb5a75ebcdb843e1b99bf83279f8597c98718706d1d30bd1656631e5f63ba3cf74aed08cc1c9a839f2aa5a17976315116715552eeaec72f32cfa6a4716578,0x280a35296a4d9f59b5045c75354ec68b3ccc0b9cb5b398e1be199d8bb3368bc7b7f357fe76a8277967312b00517b05af64b226654e30dfce1c98cf44acc1a599c7a7d9ee875dd4bb62550716e22bcaeaec5e3a2809aac,0x5b95275e55583ac92b78ce8bd88db75931c259f14bb6370bcbb87ad80077082a79e6312700717b060d648625e52630dbcda492ced4a7b9a419b8a669e0775a54895f14dafed8eb5ae22bf60a28fcfe1,0xcc4bb6d1ac1665bb5995c61a54fbbbb783d1b8fa580177a82c7a95311700916d066b645223e4fa2ed7ccec8c4e3ca233a269a1a4e9cc6b55f4555ad4a8decf2aced8ab71ca29f0515,0x1bf19fdca1abcbbc13803d6b979b80178582e7b44310f00b1650689641e22e4c62e13cc5c854db49c2ba0b990a349bb5b51d41d571474c6c4aa4eceeaf99a2ae3a4a,0x7d47578007872f0b2faf10b00e6e36a176416230fcafc6ecc5486239df963a099904b4c73c751d420a6ba29a2c46a4d5a0bd6f7e,0x10aafbb1030184e3421663f221cbca5c6a4bbc811b9c694f9f297d3f4833954d93f086af2916b9e9cd2a0cca4b3,0x499c634af47a139a99369d49652f43335948b3b66ea3e876aea92cea0dbd9e7,0x97c90e9a793d1f3db30142f35c4698e7c6a3a878a9eeb0f1c,0x28de73e9867f069efa4450,0x1d097985,0x1d18aeb9,0x1b27e3ee,0x1b371922,0x19464e57,0x1955838b,0x1764b8c0,0x1573edf4,0x13832329,0x1192585d,0xfa18d92]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc3F : LensData := ⟨6434884,4840000,5752,1555825,26076783,18461839⟩
theorem npk5 (tab : Layers (unitR 11168834)) (hs : nc3F.Supply tab)
    (hb : nc3F.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨4148571,214,[0x1e29949fd1b1b946b3ca49b40082a168dea6e9411d6ad4417514f66b282d833aaeccf6f065471267aa6f1ede8f5ee2f560d1e52141ed2bc69c1c47742b599738d898b8f3b34372ef4593216c2449da40,0x7c86928026d6d5220fa128901dea9324629f253c35c452b5d95438ecccb90cf2bbd2dc0d9adc519fa6bd03843d7b8ccf8427a584e7b4a31bd08d1d30a74e5ea38a6123baad0dcbf5124c4d7ab7a20abfa29ae2451f6ec,0x1fa1ab20a9be2f4913f84af41b6ea6492aa9a968f57394dd79954e0b372e9341af64570e6737206898ef50e24f70e4d26119eb2155efa6c70425c7642d4f97e8e49888f19f43730544931b46ad2882af28aa9da8d5c5abd60d3245a1398,0x4a04034c342b66a74948ab4990dd7694fd7d557ddb3c2ef3482fdbf71667c72b69686f66e34f8ae631613dede17df2e3c72c29c79c32499808ea98c8f89743730b44b32336ad6882af68aa6da7d5d5ab561cf24623044,0x7de6ae84a72685228fc92f90b54a92246aaba632f5bd5275f055e6acacb82d0ebece5bb9969c79a39ebc33793da3923f81e78a8497ba831690431bf0a11652a2e25d23963cf04a7d03cbcc7a759e4a9ca0d936154f36615452ee8ec36f22cd66a473f9ce,0x276a2a290a479d5874f05ba52846c42b16ca6b84a5aed891bb196d7baa35f3c2379b37ec75781c78b6f10afe3165044e64762265222e1dcd9c904efca7bfa4a9b7a749e5835c149d6134f50edeab92e8ac3e2a285c359,0x5ae51b5e05532ec7cb62ce0bd075b39905c019e11baf368bc7383a77f276182279657102fed161052be43e2124fa2dd9cd1c89ce84a235a309a7a5c9d66f57d46b5d14c4e6d42b0ade6bb9da2978ce4,0x1b85979c49a54bbb63723cf38d1d7f276f8237a5430f8feb15b054964061fe4c62cd4cc5c82cdd49baba0f98fa3e9c15f53342758d488c6c8aa76d3ab319a2a9566f,0x7c87407f97762b09cf970fd0006634e142416218fcaf46bcc7485a19e3961a139954b4cf3cd531434a6bca9aec82a795a0bb1ffa,0x1092fa10f300a3e32612e3ea204aca24664bb480999c59489f597c374813914e13f87eb02912bbe9dd0a0cce985,0x49845ecb0c790f9a19339d29682743134b4913b256a3a86eafa93cca0deb310,0x29727a6a2e87079ef07c9b,0x1f024626,0x1d140fb0,0x1d25d93b,0x1b37a2c6,0x19496c51,0x195b35dc,0x176cff67,0x157ec8f2,0x1390927d,0xfa25c08]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc3q : LensData := ⟨6434884,4840000,5752,270615,29172672,20632305⟩
theorem npj1 (tab : Layers (unitR 11168834)) (hs : nc3q.Supply tab)
    (hb : nc3q.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨936774,64,[0x3218386f,0x32222599,0x302c12c3,0x3035ffec,0x303fed16,0x2311f8a48a12214d746750349752a989b8aeaa10bd70554179d5e9ab1b2e2b2caf6396aa63a6cb65e7ae3ed5ee78da0fc003049da40,0x23ba04247a129f4ee47b5044954aac09e4aeaa14ad75d5917a95e98b24aedb2d2f7b56bf64d6ce65f72e60d88e7ada6ede85cd1eb5d0dfc0bbd3410bd94188881b891827871fb11920912d1403051f6ec,0x12a10c9315150ea9125629ea65a359c5265b454352c2ab40c56b72b5a39869a858c18b80b49389353b57797067887186efe2efcffcf1cee1a1fd61d200dec6fc36c74c3cbf9568e495e8ee8202e5a1398,0xa54962a949ac7d6854b96fd5412b0c2d3319ae22969461d6ab6385ae14d30e3ed62c5e11c3de5dc919bfcbc4c053ce3786e7fe87c80f731cf0e51e7102ee56a3ae5923e1ece9cafced4b53f02e623044,0x124907931d1649a81a4aa9ca679b5795065ae54042bdeafac46b6a959957cda618a94b6d33438634f2d74e6dd78071262f86ea6fe6f0cce0ddf1e199fe5ac5341dc6a436399198aa9478da7731923b373298f67fe6468aa6f9ed3950254dd183fae4a76b0daa1836ad5d16fd6270ef26d6afbee122ae72c01c,0x291259aaba77115935255c855f2ebfeb2cc6aba0759c1809a958ed0b70339b8ab55a57516e478571b52f78eaafdef16ae0b1f02179fd57c4dc18466c323190b8a093b8d3672f521f353282d678e5fa84a6bdbd294f453fd0c39ac0a56aeda857765d5896b55e6f6e72ccef1ad7deae834ff4,0xba0acec0eb444590574d9e1838bb59322b7433f9b71e6b67546ef3ef1ee44f88eb68dfe9e4e0c1f2d3c35bffc4fc1aa98db86f90e8a55728d1bf2f3228be6d652a79e5f98d12cdd52b4f6b3a8fa29abfa5c6b5fb52765b58adedb2c06e6eccdcac93dfcc,0x19457a1a1d8887b5c32a377347137246bb75a6f52ef14e4ef80ec06dfd9e3a0b1f1cfc2e3fd449c19a38c88618fd8984b25d19b2c72069e6664ca73a5a55cffccf519cea2da6aa03a9da395f59f4dd605546c6ceab52db2c219aca46fa4,0x7246c675a6ff1ef0ae4ef78ec255fb1e26089f08bc26bf84424149b8af8518e688b3f22d1672991d8865de46a6b65491cec4be506cd9a5a3e9dca74a145353f4855a94f2aec16a8ece6b696acb4ff7c,0x1ef5d81fd1e647c0fbe0c2b3fd938818238b885d2f1c710b23317c6651239a5ee480ecd34a44ee4c09fa079aaa3d9e2434d341953d4868eb3e9b6c12a912aac58f54,0x4083dbc233f88b86c8148a384d1f1930e12011544e496336572418acc1494cdccb1999de986a159bf374773c74e543676a5e8feb3a9e0faad61f2d,0x23ca27e4a63606ca747b4c3497919a69539dd98c274053534753c65e97e81aa5a900ca8e6af05,0x97c92e9b49681b39f30340d3743e89a74e9768308a8f73edd,0x27b667e8967645a707ceb5,0x27185e8d,0x2528ee65,0x25397e3d,0x234a0e16,0x215a9dee,0x216b2dc6,0x1f7bbd9e,0x1d8c4d76,0x199cdd4e,0x17ad6d26,0x13bdfcff]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
section
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
def nc3S : LensData := ⟨6558501,4860000,6049,900002,25443965,21540674⟩
theorem npl9 (tab : Layers (unitR 11168834)) (hs : nc3S.Supply tab)
    (hb : nc3S.PreSupply tab) : False :=
  Rebuild.Quick.reject (g:=⟨3008571,151,[0x4913f54a340ba2a60928a829515d73d4d177d51adb372e9b3eaf25d00243752f2,0x36c2d238f2fa768126e085272b152990353110be5aa1a552af264d15e05475f9564aacf8bc8d28bfd65c65a05cbda66dbdb38f3e5b9a5d8547bb8667d0be02440bda9,0xdc0b5ce94c49ba061ba21e9d5c14ad4104da4438ea90962ae69c13578d5358295e28b3f2f4351b085571968373b6a8aef68e3cfa6e816614dee21c1f62dc76c2bc84c3add9888f29a290ebf44d31b47334d7c244a2860,0x5dc4ae6285069ce24bc8eb0c69aa141c6a241d93d4c242c4e044e8aab698caec9cb257d15818355f26b48afc3543095172969673d6ada6f82e5cfa6e8756161f1a1a5f66bc77c2ec7fc375998b8f499a904b744532146133f76ae689eb168d2eda855edadd65df2452cbf7,0x18113399694d2339a3053c33346286673e8b0794e53410dd3cd17e0ab3a6a2c3a7c4560356c62058c92d32c0ed66c4b35cb9a79d19ae27be4399bef3a65385d7cd8707e3ab1ed0c320f0eb566263ea666436bd0ecc75164cfd9ab5a21ac3a31b76915756a95916ef82d32fb2d6aea45b6f8e,0x18513b19e958213a630e3d63445a87c7568d47b8dd3651094091c1eab7a6f2ca283c360957362b5998ed44c1cd80c6125cd5a99d45b1a6be6b9d3f33ab4f85f7d18757eba31eb0c72130f54e61a3ea66243a9d0dcc5515cced5aaaa1fabaa31af67f55f69957f5ef4ed12f82d4aca4641325,0x32b28d3592c53678a6587ec6c8ad190f21258ff99a7f233a97a4ebb5975025c853682c6ab36ccab9d15b358e9bf19ae3bb53693cbb814b80176e82d79d9b12f00b1850653e4ca26e56e31e8ce3c9b4f84b0d3a609cba889f5ab5eb4cb63751b56e3abe6ed2c86ba2724b7b,0x35e2cb38b302267e46be84472c8521cfd12e50ad6a8e2452a7260335b15205e255572c8ab6acecbd2f5b65925c259f20bb636ebcdb87c57ff77182d7a18f12300717d0672e48e25653e3126cda493cefcaa4fa459b9a6e9e49f5ab4935fd4e946d96b6ae36c129a28083d2,0x8407248a07926d2a90893711612a9d256ab6271ad5c553d5f757366ca8b92d0cbfaddb7d965c3da31dbb7371bcf38b3f7f77728277a48710aff7169059164362264ee2e63ccd4894e3ca0c9a2299fa4e9cd9755d44d5b54a936ceaaced96b7e7a28ebc29,0x89278c8ee7f84d33912d3f9204eaa9a682c2a83255d855660b58c5acbcbb8d20c24c5ba5989c69a5dabb7376bcfb90b97f37728247a57b0eefef14f052fe3ee1ee4ae2b61cbfc804d7498c5a02983a319b38f50b40f56746d26c36a2ace6ae24a29cf480,0x125d05130d1247a8d24c2a5266995a551d5d655342c54b50cbabbca5ac18b9b8998d6b9ab59bb4374b37bb7397ed76e6f08af7f0ecfe6e632a1263ee1f1eca74674bf4803f9d2953a02984834ad3af50b40f0eb7e96ec32a2a2a0ab2cd7,0x2a2263ab927e135be5465ef57b36c7cb82ce0bee8dafd909bc59dd3b9d3613b6b7c2d7ba73e7ed7736306af7d0d0fe6d62da0ea39e1b9bc9ac5d4b3c76bb9b093a9e196d7b45f3694bf3ccfeaba8d2b7a9960a0b9652e,0x2b22792c8a928d5d856660859a2ac9abb6cfcc206db21945be9a190b9f3663b8b80a77b57427e777757056f730bcfdcbe2860be34e18d8c8bc52ca4c6cb598d91b9be94f6f405323467388e69f681aaba8e5ea0c79d85,0xc4cb68ca8bce45a698a1b2d974cb8834eba13699f7867147b874946ff8f1505cf7e9e1ca0022960d55c74c3bc8dc55af95f8ed991921633a92c740f32ed692a7669f2831b9ed5d5dc,0xc82baccdac0e2daad90db699dc9b8ab56ba3b71197867197b774d3afe2f13048f7c8e175fda2420a92c67431480c4b2993a8d396d9075b34d27f3b32e6be85e6ae92677d89ee40e33,0x1af1969ba9a306b8db5f3a63791378171f7b27522efcef09032f7276139fae2020810c57c29471443239168b39498e84f2fb23535f29ea678e60685a6d969ef2468a,0x37db50393b680975a6fe7897301ef7eebafe0f2056081f0e145fdccc40c12459c2c1d8e788591a8ba432931d92f72408e6c253678e60939d007ee1,0xf6eecafcaf2c36049eea109fb49c36c0ac4f424978c48718f68a5372411912a51f8765f24926be56109d0eb738,0x1fb1e6a069f2c5c20bf7c384108f8978458c7877271db13523f19c5e5263c65ee494d9b1cef8f,0x87b8338aa8651b18f0ff1eb1603e45e32a5223f499b2b27e6,0x23a228245634059939603d,0x19479894,0x1755d0eb,0x15640942,0x13724199,0x118079f0,0xf8eb247]⟩) tab hs hb (by unfold Good; decide +kernel)
    Kq
end
end Iris71.JointStep.LensData
end
section

end
