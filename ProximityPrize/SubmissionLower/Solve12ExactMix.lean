import ProximityPrize.SubmissionLower.Solve12Mono

/-!
An exact chamber evaluator for the mixed cost. The finite differences
are additive in five slots. Two slots lie in a three-dimensional face
and the last three in the full cone. The 576 elementary values
determine the entire form. The coefficient grouping follows Sol's
arithmetic calculation in sol_1_fast.py.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Koala6979.Solve12.ExactMix
noncomputable section
open K1_13 (Shape)
open Koala6978.Jet4.Subcase2bCore
open Contact83Low48Price (BentCap)
open Contact83Low48BentLattice (Chamber)
open Polar (V Fn Ad five vec axes axes_map)

def decode (a:V):V:=
  (a.1-a.2.1,a.2.1-3*a.2.2.1,a.2.2.1-2*a.2.2.2,a.2.2.2)

def encode (a:V):V:=
  let h:=a.2.2.2
  let t:=a.2.2.1+2*h
  let j:=a.2.1+3*t
  (a.1+j,j,t,h)

theorem encode_decode {x:BentCap} (h:Chamber x):encode (decode (vec x)) = vec x:=by
  obtain ⟨⟨a,b,c⟩,d⟩:=x
  have ha:b ≤ a:=h.1
  have hb:3*c ≤ b:=h.2.1
  have hc:2*d ≤ c:=h.2.2
  change ((a-b)+(b-3*c+3*(c-2*d+2*d)),b-3*c+3*(c-2*d+2*d),c-2*d+2*d,d) = (a,b,c,d)
  rw [Nat.sub_add_cancel hc,Nat.sub_add_cancel hb,Nat.sub_add_cancel ha]

theorem encode_add (x y:V):encode (x+y) = encode x + encode y:=by
  obtain ⟨a,b,c,d⟩:=x
  obtain ⟨e,f,g,h⟩:=y
  change (a+e+(b+f+3*(c+g+2*(d+h))),b+f+3*(c+g+2*(d+h)),c+g+2*(d+h),d+h) =
    (a+(b+3*(c+2*d))+(e+(f+3*(g+2*h))), b+3*(c+2*d)+(f+3*(g+2*h)),c+2*d+(g+2*h),d+h)
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> dsimp only <;> ring

/-- The four coefficients of the remaining bilinear form. -/
def coeff (c d e:V):V:=
  let C:=c.2.2.2
  let D:=d.2.2.2
  let E:=e.2.2.2
  let h3:=C*D*E
  let wh:=c.2.2.1*D*E+C*d.2.2.1*E+C*D*e.2.2.1
  let vh:=c.2.1*D*E+C*d.2.1*E+C*D*e.2.1
  let uh:=c.1*D*E+C*d.1*E+C*D*e.1
  let ww:=c.2.2.1*d.2.2.1*E+c.2.2.1*D*e.2.2.1+C*d.2.2.1*e.2.2.1
  let vv:=c.2.1*d.2.1*E+c.2.1*D*e.2.1+C*d.2.1*e.2.1
  let vwh:=c.2.1*(d.2.2.1*E+D*e.2.2.1)+c.2.2.1*(d.2.1*E+D*e.2.1)+C*(d.2.1*e.2.2.1+d.2.2.1*e.2.1)
  let uwh:=c.1*(d.2.2.1*E+D*e.2.2.1)+c.2.2.1*(d.1*E+D*e.1)+C*(d.1*e.2.2.1+d.2.2.1*e.1)
  let uvh:=c.1*(d.2.1*E+D*e.2.1)+c.2.1*(d.1*E+D*e.1)+C*(d.1*e.2.1+d.2.1*e.1)
  (15360*h3+7680*wh+2880*ww+1920*vh+960*vwh,
   3840*h3+1920*vh+960*vv,
   21120*h3+10560*wh+3360*ww+960*vh+480*vwh+1920*uh+960*uwh,
   21120*h3+3840*wh+7680*vh+1920*vwh+480*vv+1920*uh+960*uvh)

def pair (a b k:V):ℕ:=
  let i:=a.2.1+3*a.2.2.1
  let j:=b.2.1+3*b.2.2.1
  (a.1+i)*(k.1*j+k.2.1*b.2.2.1)+
    i*(k.1*b.1+k.2.2.1*j+k.2.2.2*b.2.2.1)+
    a.2.2.1*(k.2.1*b.1+(k.2.1+k.2.2.2)*b.2.1+2*k.2.1*b.2.2.1)

def cost (a b c d e:V):ℕ:=pair a b (coeff c d e)

private theorem pair₁ (a b k x:V):pair (a+x) b k = pair a b k + pair x b k:=by
  simp only [pair,Prod.fst_add,Prod.snd_add]
  ring
private theorem pair₂ (a b k x:V):pair a (b+x) k = pair a b k + pair a x k:=by
  simp only [pair,Prod.fst_add,Prod.snd_add]
  ring
private theorem pair₃ (a b k x:V):pair a b (k+x) = pair a b k + pair a b x:=by
  simp only [pair,Prod.fst_add,Prod.snd_add]
  ring
private theorem coeff₁ (c d e x:V):coeff (c+x) d e = coeff c d e + coeff x d e:=by
  simp only [coeff,Prod.mk_add_mk,Prod.mk.injEq,Prod.fst_add,Prod.snd_add]
  refine ⟨?_,?_,?_,?_⟩ <;> ring
private theorem coeff₂ (c d e x:V):coeff c (d+x) e = coeff c d e + coeff c x e:=by
  simp only [coeff,Prod.mk_add_mk,Prod.mk.injEq,Prod.fst_add,Prod.snd_add]
  refine ⟨?_,?_,?_,?_⟩ <;> ring
private theorem coeff₃ (c d e x:V):coeff c d (e+x) = coeff c d e + coeff c d x:=by
  simp only [coeff,Prod.mk_add_mk,Prod.mk.injEq,Prod.fst_add,Prod.snd_add]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

def gap (a b c d e:V):ℤ:=
  five (encode a) (encode b) (encode c) (encode d) (encode e) - cost a b c d e

private theorem gap₁ (b c d e:V):Ad (fun x => gap x b c d e):=by
  intro x y
  simp only [gap,cost,encode_add,Polar.add1,pair₁,Nat.cast_add]
  ring
private theorem gap₂ (a c d e:V):Ad (fun x => gap a x c d e):=by
  intro x y
  simp only [gap,cost,encode_add,Polar.add2,pair₂,Nat.cast_add]
  ring
private theorem gap₃ (a b d e:V):Ad (fun x => gap a b x d e):=by
  intro x y
  simp only [gap,cost,encode_add,Polar.add3,coeff₁,pair₃,Nat.cast_add]
  ring
private theorem gap₄ (a b c e:V):Ad (fun x => gap a b c x e):=by
  intro x y
  simp only [gap,cost,encode_add,Polar.add4,coeff₂,pair₃,Nat.cast_add]
  ring
private theorem gap₅ (a b c d:V):Ad (fun x => gap a b c d x):=by
  intro x y
  simp only [gap,cost,encode_add,Polar.add5,coeff₃,pair₃,Nat.cast_add]
  ring

private abbrev e₀:V:=(1,0,0,0)
private abbrev e₁:V:=(0,1,0,0)
private abbrev e₂:V:=(0,0,1,0)
private abbrev e₃:V:=(0,0,0,1)

private def firstThree (P:V → Prop):=P e₀ ∧ P e₁ ∧ P e₂
private theorem liftThree {P Q:V → Prop} (h:∀ x,P x → Q x) (k:firstThree P):
    firstThree Q:=⟨h _ k.1,h _ k.2.1,h _ k.2.2⟩

private theorem zero_nsmul {f:Fn} (h:Ad f) {x:V} (hx:f x = 0) (n:ℕ) :
    f (n • x) = 0:=by
  induction n with
  | zero =>
    rw [zero_smul]
    have he:=h 0 0
    rw [zero_add] at he
    omega
  | succ n ih => rw [succ_nsmul,h _ _,ih,hx,add_zero]

private theorem fromAxes {f:Fn} (h:Ad f) (x:V) (hz:axes (fun y => f y = 0)) :
    f x = 0:=by
  obtain ⟨a,b,c,d⟩:=x
  obtain ⟨h₁,h₂,h₃,h₄⟩:=hz
  have he:a • e₀ + b • e₁ + c • e₂ + d • e₃ = ((a,b,c,d):V):=by
    simp [e₀,e₁,e₂,e₃,Prod.smul_mk,Prod.mk_add_mk]
  rw [← he,h _ _,h _ _,h _ _,zero_nsmul h h₁,zero_nsmul h h₂,zero_nsmul h h₃,
    zero_nsmul h h₄]
  norm_num

private theorem fromFace {f:Fn} (h:Ad f) {x:V} (hx:x.2.2.2 = 0)
    (hz:firstThree (fun y => f y = 0)) : f x = 0:=by
  obtain ⟨a,b,c,d⟩:=x
  change d = 0 at hx
  subst d
  obtain ⟨h₁,h₂,h₃⟩:=hz
  have he:a • e₀ + b • e₁ + c • e₂ = ((a,b,c,0):V):=by
    simp [e₀,e₁,e₂,Prod.smul_mk,Prod.mk_add_mk]
  rw [← he,h _ _,h _ _,zero_nsmul h h₁,zero_nsmul h h₂,zero_nsmul h h₃]
  norm_num

private def test (a b c:V):Prop:=axes fun d => axes fun e => gap a b c d e = 0
private theorem ok000:test e₀ e₀ e₀:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok001:test e₀ e₀ e₁:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok002:test e₀ e₀ e₂:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok003:test e₀ e₀ e₃:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok010:test e₀ e₁ e₀:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok011:test e₀ e₁ e₁:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok012:test e₀ e₁ e₂:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok013:test e₀ e₁ e₃:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok020:test e₀ e₂ e₀:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok021:test e₀ e₂ e₁:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok022:test e₀ e₂ e₂:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok023:test e₀ e₂ e₃:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok100:test e₁ e₀ e₀:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok101:test e₁ e₀ e₁:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok102:test e₁ e₀ e₂:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok103:test e₁ e₀ e₃:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok110:test e₁ e₁ e₀:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok111:test e₁ e₁ e₁:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok112:test e₁ e₁ e₂:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok113:test e₁ e₁ e₃:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok120:test e₁ e₂ e₀:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok121:test e₁ e₂ e₁:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok122:test e₁ e₂ e₂:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok123:test e₁ e₂ e₃:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok200:test e₂ e₀ e₀:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok201:test e₂ e₀ e₁:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok202:test e₂ e₀ e₂:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok203:test e₂ e₀ e₃:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok210:test e₂ e₁ e₀:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok211:test e₂ e₁ e₁:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok212:test e₂ e₁ e₂:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok213:test e₂ e₁ e₃:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok220:test e₂ e₂ e₀:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok221:test e₂ e₂ e₁:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok222:test e₂ e₂ e₂:=by
  unfold test Polar.axes
  decide +kernel
private theorem ok223:test e₂ e₂ e₃:=by
  unfold test Polar.axes
  decide +kernel

private theorem grid:firstThree (fun a => firstThree (fun b => axes (fun c => test a b c))):=
  ⟨⟨⟨ok000,ok001,ok002,ok003⟩,⟨ok010,ok011,ok012,ok013⟩,⟨ok020,ok021,ok022,ok023⟩⟩,⟨⟨ok100,ok101,ok102,ok103⟩,⟨ok110,ok111,ok112,ok113⟩,⟨ok120,ok121,ok122,ok123⟩⟩,⟨⟨ok200,ok201,ok202,ok203⟩,⟨ok210,ok211,ok212,ok213⟩,⟨ok220,ok221,ok222,ok223⟩⟩⟩

theorem identity {a b:V} (ha:a.2.2.2 = 0) (hb:b.2.2.2 = 0) (c d e:V):
    five (encode a) (encode b) (encode c) (encode d) (encode e) = cost a b c d e:=by
  apply sub_eq_zero.mp
  refine fromFace (gap₁ b c d e) ha (liftThree ?_ grid)
  intro x hx
  refine fromFace (gap₂ x c d e) hb (liftThree ?_ hx)
  intro y hy
  refine fromAxes (gap₃ x y d e) c (axes_map ?_ hy)
  intro z hz
  refine fromAxes (gap₄ x y z e) d (axes_map ?_ hz)
  intro u hu
  exact fromAxes (gap₅ x y z u) e hu

def evaluate (g p q:Shape):ℕ:=
  cost (decode (vec (p,0))) (decode (vec (q,0))) (decode (vec (bentGraph77 g)))
    (decode (vec (bentLift77 (K1_13.taylorLength-4) g)))
    (decode (vec (bentLift77 (K1_13.taylorLength-3) g)))

theorem evaluate_eq {g p q:Shape} (hg:Valid g) (hp:Ok p) (hq:Ok q):
    evaluate g p q = B_A g p q:=by
  have hp':Chamber (p,0):=by simp only [Chamber,Ok] at hp ⊢; omega
  have hq':Chamber (q,0):=by simp only [Chamber,Ok] at hq ⊢; omega
  have hc:Chamber (bentGraph77 g):=Contact83Low48BentSupport.graph_chamber hg.2.1 hg.2.2
  have hd:Chamber (bentLift77 (K1_13.taylorLength-4) g):=
    Contact83Low48BentSupport.lifted_chamber hg.1 hg.2.2 (by decide)
  have he:Chamber (bentLift77 (K1_13.taylorLength-3) g):=
    Contact83Low48BentSupport.lifted_chamber hg.1 hg.2.2 (by decide)
  have h:=identity (a:=decode (vec (p,0))) (b:=decode (vec (q,0))) rfl rfl
    (decode (vec (bentGraph77 g))) (decode (vec (bentLift77 (K1_13.taylorLength-4) g)))
    (decode (vec (bentLift77 (K1_13.taylorLength-3) g)))
  rw [encode_decode hp',encode_decode hq',encode_decode hc,encode_decode hd,encode_decode he] at h
  unfold B_A
  rw [ambientMix_eq_toNat,Polar.expand,h,Int.toNat_natCast]
  rfl

/-- Use the expansion on the chamber and the defining price elsewhere. -/
def naturalCost (g p q:Shape):ℕ:=
  if g.j ≤ g.b ∧ 1 ≤ g.t ∧ 3*g.t+3 ≤ g.j ∧ p.j ≤ p.b ∧ 3*p.t ≤ p.j ∧
      q.j ≤ q.b ∧ 3*q.t ≤ q.j then evaluate g p q else Proof08.naturalCost g p q

theorem naturalCost_eq (g p q:Shape):B_A g p q = naturalCost g p q:=by
  unfold naturalCost
  split
  · rename_i h
    obtain ⟨a,b,c,d,e,f,k⟩:=h
    exact (evaluate_eq (g:=g) (p:=p) (q:=q) ⟨a,b,c⟩ ⟨d,e⟩ ⟨f,k⟩).symm
  · exact Proof08.naturalCost_eq _ _ _

def fastPrice (s q:Shape):ℕ:=naturalCost (Part41.chart s) (Part41.ch s) q

theorem fastPrice_eq (s q:Shape):B_A (Part41.chart s) (Part41.ch s) q = fastPrice s q:=
  naturalCost_eq _ _ _

end
end Koala6979.Solve12.ExactMix

