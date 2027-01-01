import ProximityPrize.SubmissionLower.FundRoute103x0
section FundTaxSpeedScope
set_option maxHeartbeats 3000000
set_option maxRecDepth 56000
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Aster71.Tests.TaxSpeed
open Aster71.Tests Aster71.Layers Aster71.Census
variable {a b c d e u v l i j w f n n' m L₀ s t z h k r B A κ κ' g γ ε p q σ σ' mode:ℕ} {D:Window}
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
def atomN {α:Type} (x:ℕ)(f:ℕ→α):α:=Nat.casesOn (Nat.add x 1) (f 0) f
def jflipN(x:PairN):PairN:=(x.2,x.1)
def jplusN(x y:PairN):PairN:=(x.1 +ₙ y.1,x.2 +ₙ y.2)
def jtimesN(x y:PairN):PairN:=(x.1 *ₙ y.1 +ₙ x.2 *ₙ y.2,x.1 *ₙ y.2 +ₙ x.2 *ₙ y.1)
def jseries(n:ℕ)(f:ℕ→ PairN):PairN:=
 atomN n fun n=>
 if n=0 then (0,0) else
 let b:=((n -ₙ 1) *ₙ (n *ₙ 1)) /ₙ 2
 let c:=((n -ₙ 2) *ₙ ((n -ₙ 1) *ₙ (n *ₙ 1))) /ₙ 6
 let d:=((n -ₙ 3) *ₙ ((n -ₙ 2) *ₙ ((n -ₙ 1) *ₙ (n *ₙ 1)))) /ₙ 24
 let e:=((n -ₙ 4) *ₙ ((n -ₙ 3) *ₙ ((n -ₙ 2) *ₙ ((n -ₙ 1) *ₙ (n *ₙ 1))))) /ₙ 120
 jplusN (jtimesN (n +ₙ c +ₙ e,b +ₙ d) (f 0))
  (jplusN (jtimesN (b +ₙ 3 *ₙ d,2 *ₙ c +ₙ 4 *ₙ e) (f 1))
   (jplusN (jtimesN (c +ₙ 6 *ₙ e,3 *ₙ d) (f 2))
    (jplusN (jtimesN (d,4 *ₙ e) (f 3)) (jtimesN (e,0) (f 4)))))
def jlane(n m r:ℕ):=(n +ₙ m -ₙ 1 -ₙ r) /ₙ m
def jenter(a b p q:ℕ):=
 if q<p then (b -ₙ a +ₙ (p -ₙ q) -ₙ 1) /ₙ (p -ₙ q) else 0
def jleave(a b p q n:ℕ):=
 if p<q then min n ((a +ₙ (q -ₙ p) -ₙ b) /ₙ (q -ₙ p))
  else if p=q∧a<b then 0 else n
def jBase(a w:ℕ):PairN :=
 (a *ₙ (24 *ₙ w ^ₙ 3 +ₙ 252 *ₙ w ^ₙ 2 +ₙ 792 *ₙ w),
  11 *ₙ w ^ₙ 4 +ₙ 94 *ₙ w ^ₙ 3 +ₙ 132 *ₙ w ^ₙ 2)
def jGrade(a w b u n r:ℕ):PairN :=
 let i := jlane n 6 r
 let x := a -ₙ r *ₙ b
 let y := w -ₙ r *ₙ u
 let v := y %ₙ 6
 let g := b *ₙ gradeA v +ₙ u *ₙ gradeB v
 (i *ₙ (x *ₙ gradeA v +ₙ y *ₙ gradeB v +ₙ gradeC v +ₙ 3 *ₙ g),3 *ₙ i ^ₙ 2 *ₙ g)
def jBulk(a w b u n:ℕ) :=
 jplusN (jseries n (fun i=>jBase (a -ₙ i *ₙ b) (w -ₙ i *ₙ u)))
  (totalN (jGrade a w b u n) 6)
def jAOne(x:ℕ):PairN := (18 *ₙ x *ₙ (x +ₙ 2) ^ₙ 2 *ₙ (x +ₙ 4),0)
def jATwo(x:ℕ):PairN := (9 *ₙ x ^ₙ 2 *ₙ (x +ₙ 2) ^ₙ 2,18 *ₙ x *ₙ (x +ₙ 2) ^ₙ 2)
def jAThree(x:ℕ):PairN := (2 *ₙ x ^ₙ 4 +ₙ 72 *ₙ x,8 *ₙ x ^ₙ 3 +ₙ 12 *ₙ x ^ₙ 2)
def jROne(x p q n:ℕ):PairN := (n *ₙ 54 *ₙ (x %ₙ 2),0)
def jRTwo(x p q n:ℕ):PairN :=
 let r:=27 *ₙ (x %ₙ 2)
 (r *ₙ n *ₙ (1 +ₙ 2 *ₙ x +ₙ 2 *ₙ (p *ₙ n +ₙ q)), r *ₙ n *ₙ 2 *ₙ (q *ₙ n +ₙ p))
def jRThree(x p q n:ℕ):PairN :=
 let r:=32 *ₙ (x %ₙ 3)
 (n *ₙ (coefPlus (x %ₙ 6) +ₙ 3 *ₙ r *ₙ (q *ₙ n +ₙ p)),
  n *ₙ (54 +ₙ r *ₙ (x +ₙ 3 *ₙ (p *ₙ n +ₙ q))))
def jCut(f:ℕ→PairN)(g:ℕ→ℕ→ℕ→ℕ→PairN)(m a b p q n:ℕ): PairN :=
 let lo:=jenter a b p q
 let n0:=jleave a b p q n -ₙ lo
 if n0=0 then (0,0) else
 let x:=fun i=>a +ₙ (lo +ₙ i) *ₙ p -ₙ (b +ₙ (lo +ₙ i) *ₙ q)
 jplusN (jseries n0 (fun i=>f (x i))) (totalN (fun i=>g (x i) p q (jlane n0 m i)) m)
def jQuick(a w b u n:ℕ):PairN:=
 atomN a fun a => atomN w fun w => atomN b fun b => atomN u fun u => atomN n fun n =>
 jplusN (jplusN (jBulk a w b u n)
  (jCut jAOne jROne 2 w (a +ₙ 1) b u n))
  (jplusN (jflipN (jCut jATwo jRTwo 2 w (2 *ₙ (a +ₙ 1)) (2 *ₙ b) u n))
   (jCut jAThree jRThree 6 w (3 *ₙ (a +ₙ 1)) (3 *ₙ b) u n))
def jtailI(a w b u n:ℕ):=
 atomN a fun a=>atomN w fun w=>atomN b fun b=>atomN u fun u=>atomN n fun n=>
 jQuick (a -ₙ b) (w -ₙ u) b u (min n (min (a /ₙ b) (w /ₙ u)))
def jheadI(a w b u z:ℕ):PairN:=
 if b=0∨u=0 then headI a w b u z else jtailI a w b u z
def jfloorN(a w b u r t z:ℕ):PairN:=
 jplusN (jheadI a w b u z)
  (jtailI (a -ₙ z *ₙ b) (w -ₙ z *ₙ u) (b +ₙ r) (u +ₙ t) (a -ₙ z))
def joccI(a w b u r t z:ℕ):=
 match atomN b fun b => atomN u fun u => atomN r fun r => atomN t fun t => jfloorN a w b u r t z with
 | (x1, x2) => (x1 -ₙ x2) /ₙ 864
def jfourthPos(k x:ℕ):=6 *ₙ x ^ₙ 5 +ₙ 10 *ₙ k ^ₙ 2 *ₙ x ^ₙ 3
def jfourthNeg(k x:ℕ):=15 *ₙ k *ₙ x ^ₙ 4 +ₙ k ^ₙ 4 *ₙ x
def jthirdPos(k x:ℕ):=x ^ₙ 4 +ₙ k ^ₙ 2 *ₙ x ^ₙ 2
def jthirdNeg(k x:ℕ):=2 *ₙ k *ₙ x ^ₙ 3
def jpowerI(z k n m:ℕ):=
 atomN z fun z => atomN k fun k => atomN n fun n => atomN m fun m =>
 let x:=z +ₙ k
 let y:=x -ₙ (n -ₙ (n -ₙ (z /ₙ k +ₙ 1))) *ₙ k
 if m=4∧0<k then
  (jfourthPos k x +ₙ jfourthNeg k y -ₙ (jfourthNeg k x +ₙ jfourthPos k y)) /ₙ (30 *ₙ k)
 else if m=3∧0<k then
  (jthirdPos k x +ₙ jthirdNeg k y -ₙ (jthirdNeg k x +ₙ jthirdPos k y)) /ₙ (4 *ₙ k)
 else
  let g:=jseries (min n (z /ₙ k +ₙ 1)) (fun i=>((z -ₙ i *ₙ k) ^ₙ m,0))
  g.1 -ₙ g.2
def jnormI(h:ℕ):=24 *ₙ 720 *ₙ h ^ₙ 2
def jgrossI(h z k n:ℕ):=jpowerI z k n 4 /ₙ jnormI h
def jrawI(h z k f q n:ℕ):=
 atomN h fun h => atomN z fun z => atomN k fun k => atomN f fun f => atomN q fun q => atomN n fun n =>
 jpowerI z k n 4 *ₙ f /ₙ (jnormI h *ₙ q)
def jcenterI(h z k f q n:ℕ):=
 atomN h fun h => atomN z fun z => atomN k fun k => atomN f fun f => atomN q fun q => atomN n fun n =>
 jpowerI (z *ₙ (2 *ₙ f) -ₙ q) (k *ₙ (2 *ₙ f)) n 4 *ₙ f /ₙ (jnormI h *ₙ (2 *ₙ f) ^ₙ 4 *ₙ q)
def jpremI(h z k n:ℕ):=
 atomN h fun h => atomN z fun z => atomN k fun k => atomN n fun n =>
 (z *ₙ jpowerI z k n 3 -ₙ jpowerI z k n 4) /ₙ (6 *ₙ 720 *ₙ k *ₙ h ^ₙ 2) +ₙ 1
def jpremiumOK(b p t q d:ℕ):=
 p≤t∨p ^ₙ 2 *ₙ q≤4 *ₙ b *ₙ t *ₙ d
instance:Decidable (jpremiumOK b p t q d):=by unfold jpremiumOK;infer_instance
def jinsideI(a h k c z d f n t e:ℕ):=
 d *ₙ (a +ₙ 1)≤d *ₙ (e *ₙ jrawI h z (k +ₙ e *ₙ c) f (c *ₙ f +ₙ e *ₙ d) n) +ₙ t *ₙ c *ₙ e *ₙ (e -ₙ 1) *ₙ f
def joutsideI(h k c z d f n t e:ℕ):=
 d *ₙ (jgrossI h z (k +ₙ c) n +ₙ 1) ≤
  d *ₙ jgrossI h z (k +ₙ e *ₙ c) n +ₙ t *ₙ c *ₙ (c *ₙ f +ₙ d) *ₙ e *ₙ (e -ₙ 1)
instance:Decidable (jinsideI a h k c z d f n t e):=by unfold jinsideI;infer_instance
instance:Decidable (joutsideI h k c z d f n t e):=by unfold joutsideI;infer_instance
def jdepthBound(a r z L:ℕ):=(a +ₙ z *ₙ r) /ₙ (L +ₙ r) +ₙ 1
def jvRate(u:ℕ):=2 *ₙ u -ₙ 5
def jhv(b u s:ℕ):=
 atomN b fun b => atomN u fun u => atomN s fun s =>
 let v:=jvRate u
 (120 *ₙ b *ₙ v +ₙ 18 *ₙ u *ₙ s -ₙ 220 *ₙ u *ₙ v) *ₙ v ^ₙ 2
def jmv(b u s a w:ℕ):=
 atomN b fun b => atomN u fun u => atomN s fun s => atomN a fun a => atomN w fun w =>
 let v:=jvRate u
 v *ₙ (20 *ₙ v *ₙ (6 *ₙ u *ₙ a +ₙ 6 *ₙ w *ₙ b) +ₙ 12 *ₙ u *ₙ w *ₙ s -ₙ 220 *ₙ u *ₙ w *ₙ v)
variable {W:Trial} {foreign:Bool} {L:List Window} {M N:List (List Window)}
def jpay(A a κ d f:ℕ):=(budget -ₙ A -ₙ a -ₙ 2) *ₙ d /ₙ (κ *ₙ f)
def jcenteredI(A h k c z d f κ n:ℕ):=
 let g:=k +ₙ c
 let q:=c *ₙ f +ₙ d
 let b:=jcenterI h z g f q n
 A +ₙ b +ₙ 2≤budget∧jpremiumOK b (jpremI h z g n) (jpay A b κ d f) q d
instance:Decidable (jcenteredI A h k c z d f κ n):=by unfold jcenteredI;(try dsimp only) <;> infer_instance
def jsplitI(A h k c z d f κ n m l:ℕ):=
 let b:=jrawI h z (k +ₙ c) f (c *ₙ f +ₙ d) n
 let t:=jpay A b κ d f
 0<c∧2≤ m∧A +ₙ b +ₙ 2≤budget ∧
  check (fun i=>decide (jinsideI b h k c z d f n t (i +ₙ 2))) (m -ₙ 2)=true ∧
  (m≤l→ joutsideI h k c z d f n t m)
instance:Decidable (jsplitI A h k c z d f κ n m l):=by unfold jsplitI;(try dsimp only) <;> infer_instance
def jvalidI(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j≤2 then jcenteredI A h k c z d f κ n else jsplitI A h k c z d f κ n (j -ₙ 2) l)
instance:Decidable (jvalidI A h k c z d f κ n l j):=by unfold jvalidI;(try dsimp only) <;> infer_instance
def jgateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=jmv b u s b u
 let c:=jmv b u s r t
 let y:=jmv b u s 144503 63003
 0<b∧0<u∧z *ₙ b≤144500∧z *ₙ u≤63000 ∧
  33 *ₙ jvRate u≤ s∧40 *ₙ b≤ s +ₙ 40∧k≤κ ∧
  0<q∧144503 *ₙ 20 *ₙ q≤p *ₙ s∧63003 *ₙ q≤p *ₙ jvRate u ∧
  117673 *ₙ y *ₙ p *ₙ (2 *ₙ (720 *ₙ n) +ₙ κ *ₙ f)≤ε ^ₙ 2 *ₙ f *ₙ (q *ₙ 2 *ₙ f) ∧
  jvalidI (joccI 144500 63000 b u r t z) (jhv b u s) k c (y +ₙ ε +ₙ z *ₙ c) (720 *ₙ n) f κ (jdepthBound 144500 r z L₀) m j
instance:Decidable (jgateI b u r t z n m L₀ s f κ ε p q j):=by unfold jgateI;(try dsimp only) <;> infer_instance
def jwindowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (jmv D.lo u D.left D.lo u) (jmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=jvRate u
 let p:=max (144503 *ₙ 20 *ₙ v) (63003 *ₙ s)
 let q:=s *ₙ v
 D.hi≤251∧0<D.eps ∧
  jgateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  jgateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last
instance:Decidable (jwindowI D u r t z n f):=by unfold jwindowI;(try dsimp only) <;> infer_instance
def jlight(l u r t z:ℕ):=
 0<l∧0<u ∧
  (if z *ₙ l≤7619∧z *ₙ u≤3284 then joccI 7619 3284 l u r t z
   else joccI 7619 3284 l u 0 0 0) *ₙ 46272<0xd91ff41ee387d467
instance:Decidable (jlight l u r t z):=by unfold jlight;(try dsimp only) <;> infer_instance
def jtestI(W:Trial)(foreign:Bool)(u:ℕ)(D:Window):=
 let n:=prize W foreign u
 if foreign=true∧D.first=0 then Below D.hi u D.hi u n
 else if foreign=false∧(D.hi≤229∨229<D.lo)∧jlight D.lo u W.r W.t W.z then
  jwindowI D u W.r W.t W.z n (if D.hi≤229 then tierFee u else 7717500000)
 else jwindowI D u W.r W.t W.z n (117673 ^ₙ 2)
instance:Decidable (jtestI W foreign u D):=by unfold jtestI;(try dsimp only) <;> infer_instance
theorem atomN_eq {α:Type} (x:ℕ)(f:ℕ→α):atomN x f=f x:=rfl
theorem jflipN_eq : jflipN = flipN := rfl
theorem jplusN_eq : jplusN = plusN := rfl
theorem jtimesN_eq : jtimesN = timesN := rfl
theorem jseries_eq : jseries = series := by unfold jseries; simp only [atomN_eq, jplusN_eq, jtimesN_eq] <;> rfl
theorem jlane_eq : jlane = lane := rfl
theorem jenter_eq : jenter = enter := rfl
theorem jleave_eq : jleave = leave := rfl
open Finset
theorem affineLaneSum (c d:ℤ) (n:ℕ) :
 (∑i∈range n, (c+2*(i:ℤ)*d)) = n*(c+n*d-d) := by
 induction n with
 | zero => simp
 | succ n ih =>
  rw [sum_range_succ,ih]
  push_cast
  ring
theorem affineSplit {f g w:ℕ→PairN} (hm:0<m)
 (hg : Fourth n (fun i=> amt (g i)))
 (hr : ∀ r:ℕ, r<m → ∃ c d:ℤ,
  amt (w r)=(lane n m r:ℤ)*(c+lane n m r*d-d) ∧
  ∀ i:ℕ, r+m*i<n → amt (f (r+m*i))-amt (g (r+m*i))=c+2*i*d) :
 amt (plusN (series n g) (totalN w m)) = ∑i∈range n, amt (f i) := by
 rw [amt_plus,amt_series hg,amt_total,add_comm,←eq_sub_iff_add_eq,←sum_sub_distrib]
 rw [←by_lane hm (fun i=>amt (f i)-amt (g i)) n]
 refine sum_congr rfl fun r hr' => ?_
 obtain ⟨c,d,hw,h⟩:=hr r (mem_range.mp hr')
 rw [hw,←affineLaneSum]
 exact sum_congr rfl fun i hi => (h i ((lane_lt hm).mp (mem_range.mp hi))).symm
theorem affineMod {x y m:ℕ} {t:ℤ} (h : (y:ℤ)=x+(m:ℤ)*t) : y%m=x%m := by
 rw [lane_mod (m:=m) h,←Int.natCast_emod,Int.toNat_natCast]
theorem baseAmount (a w:ℕ) : amt (jBase a w)=
 (a:ℤ)*(24*(w:ℤ)^3+252*w^2+792*w)-(11*w^4+94*w^3+132*w^2) := by
 change amt (a*(24*w^3+252*w^2+792*w),11*w^4+94*w^3+132*w^2)=_
 simp only [amt]
 push_cast
 rfl
theorem baseFourth {x y:ℕ→ℕ} (a b w u:ℤ)
 (hx:∀i:ℕ,i<n→(x i:ℤ)=a+i*b)
 (hy:∀i:ℕ,i<n→(y i:ℤ)=w+i*u) :
 Fourth n (fun i=>amt (jBase (x i) (y i))) := by
 apply Fourth.transfer (g:=fun i=>
  let v:=w+i*u
  (a+i*b)*(24*v^3+252*v^2+792*v)-(11*v^4+94*v^3+132*v^2))
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 rw [baseAmount,hx i hi,hy i hi]
theorem bulkAmount (ha:∀i:ℕ,i<n→i*b≤a)(hw:∀i:ℕ,i<n→i*u≤w) :
 amt (jBulk a w b u n) =
 amt (grouped n 6 (fun i=>sourceN (a-i*b) (w-i*u))) := by
 let x:=fun i:ℕ=>a-i*b
 let y:=fun i:ℕ=>w-i*u
 have hx : ∀i:ℕ,i<n→(x i:ℤ)=(a:ℤ)+i*(-(b:ℤ)) := by
  intro i hi
  rw [show x i=a-i*b from rfl,Nat.cast_sub (ha _ hi)]
  push_cast
  ring
 have hy : ∀i:ℕ,i<n→(y i:ℤ)=(w:ℤ)+i*(-(u:ℤ)) := by
  intro i hi
  rw [show y i=w-i*u from rfl,Nat.cast_sub (hw _ hi)]
  push_cast
  ring
 change amt (jplusN (jseries n (fun i=>jBase (x i) (y i))) (totalN (jGrade a w b u n) 6)) =
  amt (grouped n 6 (fun i=>sourceN (x i) (y i)))
 rw [jplusN_eq,jseries_eq,grouped_source _ _ _ _ hx hy]
 apply affineSplit (by decide) (baseFourth _ _ _ _ hx hy)
 intro r _
 let v:=y r%6
 refine ⟨(x r:ℤ)*gradeA v+(y r:ℤ)*gradeB v+gradeC v,
  -3*((b:ℤ)*gradeA v+(u:ℤ)*gradeB v),?_,?_⟩
 · change amt (lane n 6 r*(x r*gradeA v+y r*gradeB v+gradeC v+3*(b*gradeA v+u*gradeB v)),
    3*lane n 6 r^2*(b*gradeA v+u*gradeB v))=_
   simp only [amt]
   push_cast
   ring
 intro i hi
 have hr:r<n:=by omega
 have he:(y (r+6*i):ℤ)=(y r:ℤ)+(↑(6:ℕ):ℤ)*(-((i:ℤ)*u)):=by
  rw [hy _ hi,hy _ hr]
  push_cast
  ring
 rw [amt_source,baseAmount,show y (r+6*i)%6=v from affineMod he,
    hx _ hi,hy _ hi,hx _ hr,hy _ hr]
 push_cast
 ring
theorem quickClip {F f:ℕ→PairN} {g:ℕ→ℕ→ℕ→ℕ→PairN}
 (hm:0<m) (hF:Regular m F)
 (hp:∀(l:ℕ) (x:ℕ→ℕ) (z t:ℤ), (∀i:ℕ,i<l→(x i:ℤ)=z+i*t) →
  Fourth l (fun i=>amt (f (x i))))
 (hr:∀x l:ℕ, ∃ c d:ℤ,
  amt (g x p q l)=l*(c+l*d-d) ∧
  ∀ i y:ℕ, (y:ℤ)=x+(m:ℤ)*i*((p:ℤ)-q) → amt (F y)-amt (f y)=c+2*i*d) :
 amt (jCut f g m a b p q n) = amt (clipped F m a b p q n) := by
 let lo:=enter a b p q
 let len:=leave a b p q n-lo
 let x:=fun i:ℕ=>a+(lo+i)*p-(b+(lo+i)*q)
 let z:ℤ:=a+(lo:ℤ)*p-(b+(lo:ℤ)*q)
 have hx : ∀i:ℕ,i<len→(x i:ℤ)=z+i*((p:ℤ)-q) := by
  intro i hi
  have h: b+(lo+i)*q≤a+(lo+i)*p :=
   ((Census.clip a b p q (lo+i) n).mp ⟨by omega,by unfold len at hi;omega⟩).2
  unfold x z
  rw [Nat.cast_sub h]
  push_cast
  ring
 simp only [jCut,jenter_eq,jleave_eq,jplusN_eq,jseries_eq,jlane_eq]
 change amt (if len=0 then (0,0) else
  plusN (series len (fun i=>f (x i))) (totalN (fun r=>g (x r) p q (lane len m r)) m))
   =amt (grouped len m (fun i=>F (x i)))
 by_cases he:len=0
 · rw [if_pos he,grouped,if_pos he]
 rw [if_neg he,hF.group hm z _ hx]
 apply affineSplit hm (hp len x z _ hx)
 intro r _
 obtain ⟨c,d,hw,h⟩:=hr (x r) (lane len m r)
 refine ⟨c,d,hw,fun i hi=>h i _ ?_⟩
 rw [hx _ hi,hx r (by omega)]
 push_cast
 ring
theorem partOne (a b p q n:ℕ) :
 amt (jCut jAOne jROne 2 a b p q n)=amt (clipped adjOne 2 a b p q n) := by
 apply quickClip (by decide) reg_one
 · intro l x z t hx
   apply Fourth.transfer (g:=fun i=>
    let y:ℤ:=z+i*t
    18*y*(y+2)^2*(y+4))
   · intro i _
     dsimp only
     push_cast
     ring
   intro i hi
   change amt (18*x i*(x i+2)^2*(x i+4),0) =_
   simp only [amt]
   push_cast
   rw [hx i hi]
   ring
 intro x l
 refine ⟨54*(x%2:ℕ),0,?_,?_⟩
 · change amt (l*54*(x%2),0)=_
   simp only [amt]
   push_cast
   ring
 intro i y hy
 have he:y%2=x%2:= affineMod (t:=(i:ℤ)*(p-q:ℤ)) (by rw[hy];ring)
 change amt (adjOne y)-amt (18*y*(y+2)^2*(y+4),0)=_
 rw [amt_one,he]
 simp only [amt]
 push_cast
 ring
theorem partTwo (a b p q n:ℕ) :
 amt (jCut jATwo jRTwo 2 a b p q n)=amt (clipped adjTwo 2 a b p q n) := by
 apply quickClip (by decide) reg_two
 · intro l x z t hx
   apply Fourth.transfer (g:=fun i=>
    let y:ℤ:=z+i*t
    9*y*(y-2)*(y+2)^2)
   · intro i _
     dsimp only
     push_cast
     ring
   intro i hi
   change amt (9*x i^2*(x i+2)^2,18*x i*(x i+2)^2)=_
   simp only [amt]
   push_cast
   rw [hx i hi]
   ring
 intro x l
 refine ⟨27*(x%2:ℕ)*(1+2*(x:ℤ)),54*(x%2:ℕ)*((p:ℤ)-q),?_,?_⟩
 · change amt ((27*(x%2))*l*(1+2*x+2*(p*l+q)),(27*(x%2))*l*2*(q*l+p))=_
   simp only [amt]
   push_cast
   ring
 intro i y hy
 have he:y%2=x%2:= affineMod (t:=(i:ℤ)*(p-q:ℤ)) (by rw[hy];ring)
 change amt (adjTwo y)-amt (9*y^2*(y+2)^2,18*y*(y+2)^2)=_
 rw [amt_two,he]
 simp only [amt]
 push_cast
 rw [hy]
 ring
theorem partThree (a b p q n:ℕ) :
 amt (jCut jAThree jRThree 6 a b p q n)=amt (clipped adjThree 6 a b p q n) := by
 apply quickClip (by decide) reg_three
 · intro l x z t hx
   apply Fourth.transfer (g:=fun i=>
    let y:ℤ:=z+i*t
    2*y^4-8*y^3-12*y^2+72*y)
   · intro i _
     dsimp only
     push_cast
     ring
   intro i hi
   change amt (2*x i^4+72*x i,8*x i^3+12*x i^2)=_
   simp only [amt]
   push_cast
   rw [hx i hi]
   ring
 intro x l
 refine ⟨(coefPlus (x%6):ℤ)-54-32*(x%3:ℕ)*x,-96*(x%3:ℕ)*((p:ℤ)-q),?_,?_⟩
 · change amt (l*(coefPlus (x%6)+3*(32*(x%3))*(q*l+p)),l*(54+(32*(x%3))*(x+3*(p*l+q))))=_
   simp only [amt]
   push_cast
   ring
 intro i y hy
 have he:y%6=x%6:= affineMod (t:=(i:ℤ)*(p-q:ℤ)) (by rw[hy];ring)
 have hd:y%3=x%3:= affineMod (t:=2*(i:ℤ)*(p-q:ℤ)) (by rw[hy];push_cast;ring)
 change amt (adjThree y)-amt (2*y^4+72*y,8*y^3+12*y^2)=_
 rw [amt_three,he,hd,←plus_eq]
 simp only [amt]
 push_cast
 rw [hy]
 ring
theorem quickAmount (ha:∀i:ℕ,i<n→i*b≤a)(hw:∀i:ℕ,i<n→i*u≤w) :
 amt (jQuick a w b u n)=amt (running a w b u n) := by
 simp only [jQuick,atomN_eq,jplusN_eq,jflipN_eq,running,amt_plus,amt_flip,
   bulkAmount ha hw,partOne,partTwo,partThree] <;> rfl
theorem jtailI_eq(a w b u n:ℕ) : amt (jtailI a w b u n)=amt (tailI a w b u n):=by
 simp only [jtailI,atomN_eq,tailI]
 refine quickAmount ?_ ?_
 · intro i hi
   have he:(i+1)*b≤a:=
    (Nat.mul_le_mul_right b (lt_min_iff.mp (lt_min_iff.mp hi).2).1).trans (Nat.div_mul_le_self ..)
   rw [Nat.succ_mul] at he
   change i*b≤a-b
   omega
 · intro i hi
   have he:(i+1)*u≤w:=
    (Nat.mul_le_mul_right u (lt_min_iff.mp (lt_min_iff.mp hi).2).2).trans (Nat.div_mul_le_self ..)
   rw [Nat.succ_mul] at he
   change i*u≤w-u
   omega
theorem jheadI_eq(a w b u z:ℕ) : amt (jheadI a w b u z)=amt (headI a w b u z):=by
 unfold jheadI
 split
 · rfl
 next h=>
  have hb:0<b:=by omega
  have hu:0<u:=by omega
  rw [jtailI_eq,tailI_eq hb hu,headI_eq hb hu,mul_sum]
  exact sum_congr rfl (fun _ _=>(debitI_eq ..).symm)
theorem jfloorN_eq(a w b u r t z:ℕ) :
 amt (jfloorN a w b u r t z)=amt (floorN a w b u r t z):=by
 simp only [jfloorN,jplusN_eq,floorN,amt_plus,jheadI_eq,jtailI_eq] <;> rfl
theorem joccI_eq : joccI=occI:=by
 funext a w b u r t z
 unfold joccI occI
 rw [atomN_eq, atomN_eq, atomN_eq, atomN_eq]
 cases hf : jfloorN a w b u r t z with | mk x1 x2 =>
 dsimp only
 apply congrArg (fun x:ℕ=>x/864)
 change x1 - x2 = (floorN a w b u r t z).1 - (floorN a w b u r t z).2
 have he := jfloorN_eq a w b u r t z
 rw [hf] at he; simp only [amt] at he
 omega
theorem jfourthPos_eq : jfourthPos = fourthPos := rfl
theorem jfourthNeg_eq : jfourthNeg = fourthNeg := rfl
theorem jthirdPos_eq : jthirdPos = thirdPos := rfl
theorem jthirdNeg_eq : jthirdNeg = thirdNeg := rfl
theorem jpowerI_eq : jpowerI = powerI := by unfold jpowerI; simp only [atomN_eq, jfourthNeg_eq, jfourthPos_eq, jseries_eq, jthirdNeg_eq, jthirdPos_eq] <;> rfl
theorem jnormI_eq : jnormI = normI := rfl
theorem jgrossI_eq : jgrossI = grossI := by unfold jgrossI; simp only [jnormI_eq, jpowerI_eq] <;> rfl
theorem jrawI_eq : jrawI = rawI := by unfold jrawI; simp only [atomN_eq, jnormI_eq, jpowerI_eq] <;> rfl
theorem jcenterI_eq : jcenterI = centerI := by unfold jcenterI; simp only [atomN_eq, jnormI_eq, jpowerI_eq] <;> rfl
theorem jpremI_eq : jpremI = premI := by unfold jpremI; simp only [atomN_eq, jpowerI_eq] <;> rfl
theorem jpremiumOK_eq : jpremiumOK = premiumOK := rfl
theorem jinsideI_eq : jinsideI = insideI := by unfold jinsideI; simp only [jrawI_eq] <;> rfl
theorem joutsideI_eq : joutsideI = outsideI := by unfold joutsideI; simp only [jgrossI_eq] <;> rfl
theorem jdepthBound_eq : jdepthBound = depthBound := rfl
theorem jvRate_eq : jvRate = vRate := rfl
theorem jhv_eq : jhv = hv := by unfold jhv; simp only [atomN_eq, jvRate_eq] <;> rfl
theorem jmv_eq : jmv = mv := by unfold jmv; simp only [atomN_eq, jvRate_eq] <;> rfl
theorem jpay_eq : jpay = pay := rfl
theorem jcenteredI_eq : jcenteredI = centeredI := by unfold jcenteredI;simp only [jpremiumOK_eq,jcenterI_eq,jpremI_eq,jpay_eq] <;> rfl
theorem jsplitI_eq : jsplitI = splitI := by unfold jsplitI;simp only [jinsideI_eq,joutsideI_eq,jrawI_eq,jpay_eq] <;> rfl
theorem jvalidI_eq : jvalidI = validI := by unfold jvalidI;simp only [jcenteredI_eq,jsplitI_eq] <;> rfl
theorem jgateI_eq : jgateI = gateI := by unfold jgateI;simp only [jmv_eq,jhv_eq,jdepthBound_eq,jvRate_eq,joccI_eq,jvalidI_eq] <;> rfl
theorem jwindowI_eq : jwindowI = windowI := by unfold jwindowI;simp only [jmv_eq,jvRate_eq,jgateI_eq] <;> rfl
theorem jlight_eq : jlight = light := by unfold jlight;simp only [joccI_eq] <;> rfl
theorem jtestI_eq : jtestI = testI := by unfold jtestI;simp only [jwindowI_eq,jlight_eq] <;> rfl
private def jpow4F (k x : ℕ) : ℕ × ℕ :=
 atomN (x *ₙ x) fun x2 => atomN (x2 *ₙ x) fun x3 => atomN (x2 *ₙ x2) fun x4 =>
 atomN (k *ₙ k) fun k2 =>
 (6 *ₙ (x4 *ₙ x) +ₙ 10 *ₙ k2 *ₙ x3, 15 *ₙ k *ₙ x4 +ₙ (k2 *ₙ k2) *ₙ x)
private def jpow3F (k x : ℕ) : ℕ × ℕ :=
 atomN (x *ₙ x) fun x2 =>
 (x2 *ₙ x2 +ₙ (k *ₙ k) *ₙ x2, 2 *ₙ k *ₙ (x2 *ₙ x))
private def jpowerF (z k n m : ℕ) : ℕ :=
 atomN z fun z => atomN k fun k => atomN n fun n => atomN m fun m =>
 bif Nat.beq m 4 && Nat.blt 0 k then
  atomN (z +ₙ k) fun x =>
  atomN (x -ₙ (n -ₙ (n -ₙ (z /ₙ k +ₙ 1))) *ₙ k) fun y =>
  match jpow4F k x with
  | (px, nx) =>
    match jpow4F k y with
    | (py, ny) => (px +ₙ ny -ₙ (nx +ₙ py)) /ₙ (30 *ₙ k)
 else bif Nat.beq m 3 && Nat.blt 0 k then
  atomN (z +ₙ k) fun x =>
  atomN (x -ₙ (n -ₙ (n -ₙ (z /ₙ k +ₙ 1))) *ₙ k) fun y =>
  match jpow3F k x with
  | (px, nx) =>
    match jpow3F k y with
    | (py, ny) => (px +ₙ ny -ₙ (nx +ₙ py)) /ₙ (4 *ₙ k)
 else
  match jseries (min n (z /ₙ k +ₙ 1)) (fun i => ((z -ₙ i *ₙ k) ^ₙ m, 0)) with
  | (g1, g2) => g1 -ₙ g2
private def jnormF (h : ℕ) : ℕ := 17280 *ₙ (h *ₙ h)
private def jgrossF (h z k n : ℕ) : ℕ := jpowerF z k n 4 /ₙ jnormF h
private def jrawF (h z k f q n : ℕ) : ℕ :=
 atomN h fun h => atomN z fun z => atomN k fun k => atomN f fun f => atomN q fun q => atomN n fun n =>
 jpowerF z k n 4 *ₙ f /ₙ (jnormF h *ₙ q)
private def jcenterF (h z k f q n : ℕ) : ℕ :=
 atomN h fun h => atomN z fun z => atomN k fun k => atomN f fun f => atomN q fun q => atomN n fun n =>
 atomN (2 *ₙ f) fun f2 => atomN (f2 *ₙ f2) fun f4 =>
 jpowerF (z *ₙ f2 -ₙ q) (k *ₙ f2) n 4 *ₙ f /ₙ (jnormF h *ₙ (f4 *ₙ f4) *ₙ q)
private def jpremF (h z k n : ℕ) : ℕ :=
 atomN h fun h => atomN z fun z => atomN k fun k => atomN n fun n =>
 (z *ₙ jpowerF z k n 3 -ₙ jpowerF z k n 4) /ₙ (4320 *ₙ k *ₙ (h *ₙ h)) +ₙ 1
private def jpremiumF (b p t q d : ℕ) : Bool :=
 atomN p fun p => atomN t fun t =>
 Nat.ble p t || Nat.ble (p *ₙ p *ₙ q) (4 *ₙ b *ₙ t *ₙ d)
private def jinsideF (a h k c z d f n t e : ℕ) : Bool :=
 Nat.ble (d *ₙ (a +ₙ 1)) (d *ₙ (e *ₙ jrawF h z (k +ₙ e *ₙ c) f (c *ₙ f +ₙ e *ₙ d) n) +ₙ t *ₙ c *ₙ e *ₙ (e -ₙ 1) *ₙ f)
private def joutsideF (h k c z d f n t e : ℕ) : Bool :=
 Nat.ble (d *ₙ (jgrossF h z (k +ₙ c) n +ₙ 1))
  (d *ₙ jgrossF h z (k +ₙ e *ₙ c) n +ₙ t *ₙ c *ₙ (c *ₙ f +ₙ d) *ₙ e *ₙ (e -ₙ 1))
private def jcenteredF (A h k c z d f κ n : ℕ) : Bool :=
 atomN (k +ₙ c) fun g => atomN (c *ₙ f +ₙ d) fun q =>
 atomN (jcenterF h z g f q n) fun b =>
 Nat.ble (A +ₙ b +ₙ 2) budget && jpremiumF b (jpremF h z g n) (jpay A b κ d f) q d
private def jsplitF (A h k c z d f κ n m l : ℕ) : Bool :=
 Nat.blt 0 c && Nat.ble 2 m &&
 atomN (jrawF h z (k +ₙ c) f (c *ₙ f +ₙ d) n) fun b =>
 Nat.ble (A +ₙ b +ₙ 2) budget &&
 atomN (jpay A b κ d f) fun t =>
 check (fun i => jinsideF b h k c z d f n t (i +ₙ 2)) (m -ₙ 2) &&
 (Nat.blt l m || joutsideF h k c z d f n t m)
private def jvalidF (A h k c z d f κ n l j : ℕ) : Bool :=
 Nat.blt 0 h && Nat.blt 0 k && Nat.blt 0 d && Nat.blt 0 f &&
 (bif Nat.ble j 2 then jcenteredF A h k c z d f κ n else jsplitF A h k c z d f κ n (j -ₙ 2) l)
private def jgateF (b u r t z n m L₀ s f κ ε p q j : ℕ) : Bool :=
 Nat.blt 0 b && Nat.blt 0 u && Nat.ble (z *ₙ b) 144500 && Nat.ble (z *ₙ u) 63000 &&
 atomN (jvRate u) fun vu =>
 Nat.ble (33 *ₙ vu) s && Nat.ble (40 *ₙ b) (s +ₙ 40) &&
 atomN (jmv b u s b u) fun k =>
 Nat.ble k κ && Nat.blt 0 q && Nat.ble (2890060 *ₙ q) (p *ₙ s) && Nat.ble (63003 *ₙ q) (p *ₙ vu) &&
 atomN (jmv b u s 144503 63003) fun y =>
 atomN (720 *ₙ n) fun d720 =>
 Nat.ble (117673 *ₙ y *ₙ p *ₙ (2 *ₙ d720 +ₙ κ *ₙ f)) ((ε *ₙ ε) *ₙ f *ₙ (q *ₙ 2 *ₙ f)) &&
 atomN (jmv b u s r t) fun c =>
 atomN (joccI 144500 63000 b u r t z) fun A =>
 atomN (jhv b u s) fun h =>
 atomN (y +ₙ ε +ₙ z *ₙ c) fun z' =>
 atomN (jdepthBound 144500 r z L₀) fun nD =>
 jvalidF A h k c z' d720 f κ nD m j
private def jwindowF (D : Window) (u r t z n f : ℕ) : Bool :=
 Nat.ble D.hi 251 && Nat.blt 0 D.eps &&
 atomN (max (jmv D.lo u D.left D.lo u) (jmv D.hi u D.right D.hi u)) fun κ =>
 atomN (min D.left D.right) fun s =>
 atomN (jvRate u) fun v =>
 atomN (max (2890060 *ₙ v) (63003 *ₙ s)) fun p =>
 atomN (s *ₙ v) fun q =>
 jgateF D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first &&
 jgateF D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last
private def jlightF (l u r t z : ℕ) : Bool :=
 Nat.blt 0 l && Nat.blt 0 u &&
 Nat.blt (46272 *ₙ (bif Nat.ble (z *ₙ l) 7619 && Nat.ble (z *ₙ u) 3284 then joccI 7619 3284 l u r t z
   else joccI 7619 3284 l u 0 0 0)) 0xd91ff41ee387d467
private def jtestF (W : Trial) (foreign : Bool) (u : ℕ) (D : Window) : Bool :=
 atomN (prize W foreign u) fun n =>
 bif foreign && Nat.beq D.first 0 then decide (Below D.hi u D.hi u n)
 else bif !foreign && (Nat.ble D.hi 229 || Nat.blt 229 D.lo) && jlightF D.lo u W.r W.t W.z then
  jwindowF D u W.r W.t W.z n (bif Nat.ble D.hi 229 then tierFee u else 7717500000)
 else jwindowF D u W.r W.t W.z n 13846934929
private theorem jpow4F_eq (k x : ℕ) : jpow4F k x = (jfourthPos k x, jfourthNeg k x) := by
 unfold jpow4F jfourthPos jfourthNeg; rw [atomN_eq, atomN_eq, atomN_eq, atomN_eq]
 congr 1
 · change 6 * (x * x * (x * x) * x) + 10 * (k * k) * (x * x * x) = 6 * x ^ 5 + 10 * k ^ 2 * x ^ 3; ring
 · change 15 * k * (x * x * (x * x)) + k * k * (k * k) * x = 15 * k * x ^ 4 + k ^ 4 * x; ring
private theorem jpow3F_eq (k x : ℕ) : jpow3F k x = (jthirdPos k x, jthirdNeg k x) := by
 unfold jpow3F jthirdPos jthirdNeg; rw [atomN_eq]
 congr 1
 · change x * x * (x * x) + k * k * (x * x) = x ^ 4 + k ^ 2 * x ^ 2; ring
 · change 2 * k * (x * x * x) = 2 * k * x ^ 3; ring
private theorem jpowerF_eq (z k n m : ℕ) : jpowerF z k n m = jpowerI z k n m := by
 unfold jpowerF jpowerI
 simp only [atomN_eq]
 by_cases h4 : m = 4 ∧ 0 < k
 · have hb : (Nat.beq m 4 && Nat.blt 0 k) = true := by simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]; exact h4
   rw [hb]; simp only [cond_true, h4, if_true, atomN_eq, jpow4F_eq]; rfl
 · have hb : (Nat.beq m 4 && Nat.blt 0 k) = false := by
    rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h; exact h4 h
   simp only [hb, cond_false, h4, if_false]
   by_cases h3 : m = 3 ∧ 0 < k
   · have hb3 : (Nat.beq m 3 && Nat.blt 0 k) = true := by simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]; exact h3
     rw [hb3]; simp only [cond_true, h3, if_true, atomN_eq, jpow3F_eq]; rfl
   · have hb3 : (Nat.beq m 3 && Nat.blt 0 k) = false := by
      rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h; exact h3 h
     simp only [hb3, cond_false, h3, if_false]
private theorem jnormF_eq (h : ℕ) : jnormF h = jnormI h := by
 unfold jnormF jnormI; change 17280 * (h * h) = 24 * 720 * h ^ 2; ring
private theorem jgrossF_eq (h z k n : ℕ) : jgrossF h z k n = jgrossI h z k n := by
 unfold jgrossF jgrossI; rw [jpowerF_eq, jnormF_eq]
private theorem jrawF_eq (h z k f q n : ℕ) : jrawF h z k f q n = jrawI h z k f q n := by
 unfold jrawF jrawI; simp only [atomN_eq, jpowerF_eq, jnormF_eq]
private theorem jcenterF_eq (h z k f q n : ℕ) : jcenterF h z k f q n = jcenterI h z k f q n := by
 unfold jcenterF jcenterI; simp only [atomN_eq, jpowerF_eq, jnormF_eq]
 congr 1; congr 1; congr 1; change (2 * f * (2 * f)) * (2 * f * (2 * f)) = (2 * f) ^ 4; ring
private theorem jpremF_eq (h z k n : ℕ) : jpremF h z k n = jpremI h z k n := by
 unfold jpremF jpremI; simp only [atomN_eq, jpowerF_eq]
 congr 1; congr 1; change 4320 * k * (h * h) = 6 * 720 * k * h ^ 2; ring
private theorem jpremiumF_iff (b p t q d : ℕ) : jpremiumF b p t q d = true ↔ jpremiumOK b p t q d := by
 unfold jpremiumF jpremiumOK; simp only [atomN_eq, Bool.or_eq_true, Nat.ble_eq]
 change p ≤ t ∨ p * p * q ≤ 4 * b * t * d ↔ p ≤ t ∨ p ^ 2 * q ≤ 4 * b * t * d
 rw [show p * p = p ^ 2 by ring]
private theorem jinsideF_iff (a h k c z d f n t e : ℕ) : jinsideF a h k c z d f n t e = true ↔ jinsideI a h k c z d f n t e := by
 unfold jinsideF jinsideI; simp only [Nat.ble_eq, jrawF_eq]
private theorem joutsideF_iff (h k c z d f n t e : ℕ) : joutsideF h k c z d f n t e = true ↔ joutsideI h k c z d f n t e := by
 unfold joutsideF joutsideI; simp only [Nat.ble_eq, jgrossF_eq]
private theorem jcenteredF_iff (A h k c z d f κ n : ℕ) : jcenteredF A h k c z d f κ n = true ↔ jcenteredI A h k c z d f κ n := by
 unfold jcenteredF jcenteredI
 simp only [atomN_eq, Bool.and_eq_true, Nat.ble_eq, jpremiumF_iff, jcenterF_eq, jpremF_eq]
private theorem jsplitF_iff (A h k c z d f κ n m l : ℕ) : jsplitF A h k c z d f κ n m l = true ↔ jsplitI A h k c z d f κ n m l := by
 unfold jsplitF jsplitI
 set b := jrawF h z (k +ₙ c) f (c *ₙ f +ₙ d) n
 have hb : b = jrawI h z (k +ₙ c) f (c *ₙ f +ₙ d) n := jrawF_eq ..
 set t := jpay A b κ d f
 rw [atomN_eq, atomN_eq]
 simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, joutsideF_iff, and_assoc]
 have hchk : check (fun i => jinsideF b h k c z d f n t (i +ₙ 2)) (m -ₙ 2) =
   check (fun i => decide (jinsideI b h k c z d f n t (i +ₙ 2))) (m -ₙ 2) := by
  congr 1; funext i; apply Bool.eq_iff_iff.mpr; simp only [jinsideF_iff, decide_eq_true_eq]
 rw [hchk]; dsimp only [t]; simp only [hb]
 constructor
 · rintro ⟨hc, hm, hb', hck, ho⟩
   refine ⟨hc, hm, hb', hck, fun hml => ?_⟩
   cases ho with
   | inl hl => omega
   | inr ho => exact ho
 · rintro ⟨hc, hm, hb', hck, ho⟩
   refine ⟨hc, hm, hb', hck, ?_⟩
   by_cases hml : m ≤ l
   · exact Or.inr (ho hml)
   · exact Or.inl (by omega)
private theorem jvalidF_iff (A h k c z d f κ n l j : ℕ) : jvalidF A h k c z d f κ n l j = true ↔ jvalidI A h k c z d f κ n l j := by
 unfold jvalidF jvalidI
 simp only [Bool.and_eq_true, Nat.blt_eq, and_assoc]
 by_cases hj : j ≤ 2
 · simp [Nat.ble_eq.mpr hj, hj, jcenteredF_iff]
 · have hbf : Nat.ble j 2 = false := by rw [Bool.eq_false_iff]; intro hb; exact hj (Nat.ble_eq.mp hb)
   simp [hbf, hj, jsplitF_iff]
private theorem jgateF_iff (b u r t z n m L₀ s f κ ε p q j : ℕ) :
 jgateF b u r t z n m L₀ s f κ ε p q j = true ↔ jgateI b u r t z n m L₀ s f κ ε p q j := by
 unfold jgateF jgateI
 set vu := jvRate u
 set k := jmv b u s b u
 set y := jmv b u s 144503 63003
 set d720 := 720 *ₙ n
 set c := jmv b u s r t
 set A := joccI 144500 63000 b u r t z
 set h := jhv b u s
 set z' := y +ₙ ε +ₙ z *ₙ c
 set nD := jdepthBound 144500 r z L₀
 repeat rw [atomN_eq]
 simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, jvalidF_iff, and_assoc]
 have h289 : 2890060 *ₙ q = 144503 *ₙ 20 *ₙ q := by rw [show (2890060 : ℕ) = 144503 *ₙ 20 by decide]
 have he2 : ε *ₙ ε = ε ^ₙ 2 := by change ε * ε = ε ^ 2; ring
 rw [h289, he2]
private theorem jwindowF_iff (D : Window) (u r t z n f : ℕ) :
 jwindowF D u r t z n f = true ↔ jwindowI D u r t z n f := by
 unfold jwindowF jwindowI
 set κ := max (jmv D.lo u D.left D.lo u) (jmv D.hi u D.right D.hi u)
 set s := min D.left D.right
 set v := jvRate u
 set p := max (2890060 *ₙ v) (63003 *ₙ s)
 set q := s *ₙ v
 repeat rw [atomN_eq]
 simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, jgateF_iff, and_assoc]
private theorem jlightF_iff (l u r t z : ℕ) : jlightF l u r t z = true ↔ jlight l u r t z := by
 unfold jlightF jlight
 simp only [Bool.and_eq_true, Nat.blt_eq, and_assoc]
 by_cases h : z *ₙ l ≤ 7619 ∧ z *ₙ u ≤ 3284
 · have hb : (Nat.ble (z *ₙ l) 7619 && Nat.ble (z *ₙ u) 3284) = true := by simp only [Bool.and_eq_true, Nat.ble_eq]; exact h
   rw [hb, if_pos h]; simp only [cond_true]
   rw [show 46272 *ₙ joccI 7619 3284 l u r t z = joccI 7619 3284 l u r t z *ₙ 46272 from Nat.mul_comm _ _]
 · have hb : (Nat.ble (z *ₙ l) 7619 && Nat.ble (z *ₙ u) 3284) = false := by
    rw [Bool.eq_false_iff]; intro hb; simp only [Bool.and_eq_true, Nat.ble_eq] at hb; exact h hb
   rw [hb, if_neg h]; simp only [cond_false]
   rw [show 46272 *ₙ joccI 7619 3284 l u 0 0 0 = joccI 7619 3284 l u 0 0 0 *ₙ 46272 from Nat.mul_comm _ _]
private theorem jtestF_iff (W : Trial) (foreign : Bool) (u : ℕ) (D : Window) :
 jtestF W foreign u D = true ↔ jtestI W foreign u D := by
 unfold jtestF jtestI
 generalize prize W foreign u = n
 rw [atomN_eq]
 by_cases h1 : foreign = true ∧ D.first = 0
 · have hb1 : (foreign && Nat.beq D.first 0) = true := by simp only [Bool.and_eq_true, Nat.beq_eq]; exact h1
   rw [hb1, if_pos h1, cond_true, decide_eq_true_eq]
 · have hb1 : (foreign && Nat.beq D.first 0) = false := by
    rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, Nat.beq_eq] at h; exact h1 h
   rw [hb1, if_neg h1, cond_false]
   by_cases h2 : foreign = false ∧ (D.hi ≤ 229 ∨ 229 < D.lo) ∧ jlight D.lo u W.r W.t W.z
   · have hb2 : ((!foreign && (Nat.ble D.hi 229 || Nat.blt 229 D.lo)) && jlightF D.lo u W.r W.t W.z) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, jlightF_iff]
      exact ⟨⟨h2.1, h2.2.1⟩, h2.2.2⟩
     rw [hb2, if_pos h2, cond_true]
     by_cases hd : D.hi ≤ 229
     · rw [Nat.ble_eq.mpr hd, if_pos hd, cond_true]; exact jwindowF_iff D u W.r W.t W.z n (tierFee u)
     · have hbf : Nat.ble D.hi 229 = false := by rw [Bool.eq_false_iff]; intro hb; exact hd (Nat.ble_eq.mp hb)
       rw [hbf, if_neg hd, cond_false]; exact jwindowF_iff D u W.r W.t W.z n 7717500000
   · have hb2 : ((!foreign && (Nat.ble D.hi 229 || Nat.blt 229 D.lo)) && jlightF D.lo u W.r W.t W.z) = false := by
      rw [Bool.eq_false_iff]; intro h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, jlightF_iff] at h
      exact h2 ⟨h.1.1, h.1.2, h.2⟩
     have hsq : (117673 ^ₙ 2) = 13846934929 := by decide +kernel
     rw [hb2, if_neg h2, cond_false, hsq]
     exact jwindowF_iff D u W.r W.t W.z n 13846934929
def quickCover(W:Trial)(foreign:Bool)(u v:ℕ):ℕ→ List Window→Bool
 | l,[]=>Nat.blt v l
 | l,D::L=>(atomN D.lo fun lo=> atomN D.hi fun hi=> atomN D.left fun left=> atomN D.right fun right=> atomN D.eps fun eps=> atomN D.first fun first=> atomN D.last fun last=>
  Nat.ble lo l && jtestF W foreign u ⟨lo,hi,left,right,eps,first,last⟩) && quickCover W foreign u v (D.hi +ₙ 1) L
theorem quickCover_eq(l:ℕ) : quickCover W foreign u v l L=coverI W foreign u v l L := by
 induction L generalizing l with
 | nil=>unfold quickCover coverI; apply Bool.eq_iff_iff.mpr; simp [Nat.blt_eq]
 | cons d ds ih=>
  unfold quickCover coverI
  rw [atomN_eq, atomN_eq, atomN_eq, atomN_eq, atomN_eq, atomN_eq, atomN_eq, ih]
  congr 1; apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Nat.ble_eq, jtestF_iff, jtestI_eq, decide_eq_true_eq]
def quickI(W:Trial)(foreign:Bool):ℕ→ List (List Window)→Bool
 | i,[]=>decide (109<weightI foreign i+W.t)
 | i,L::M=>atomN i fun i=>quickCover W foreign i (upperI W foreign) (lowerI W foreign i) L &&
  quickI W foreign (i+1) M
def quickHere(W:Trial)(a v:ℕ):ℕ→ List (List Window)→Bool
 | i,[]=>decide (limitU W v< i)
 | i,L::M=>atomN i fun i=>quickCover W false i (limitA W a) (lowerI W false i) L &&
  quickHere W a v (i+1) M
theorem quickI_eq(i:ℕ) : quickI W foreign i M=scanI W foreign i M := by
 induction M generalizing i with
 | nil=>rfl
 | cons d ds ih=>simp only [quickI,scanI,atomN_eq,quickCover_eq,ih]
theorem quickHere_eq(i:ℕ) : quickHere W a v i M=scanHere W a v i M := by
 induction M generalizing i with
 | nil=>rfl
 | cons d ds ih=>simp only [quickHere,scanHere,atomN_eq,quickCover_eq,ih]
def quickTax(W:Trial)(a v:ℕ)(M N:List (List Window)):=
 decide (0<W.c) && checkProjection (shadowTrial W a v) && quickHere W a v 3 M && quickI W true 3 N
theorem sound(M N:List (List Window))(h:quickTax W a v M N=true) : Taxed W a v := by
 apply taxTest.sound (M:=M) (N:=N)
 simpa only [quickTax,taxTest,quickI_eq,quickHere_eq] using h
def quickCap(v:ℕ)(W:Trial)(foreign:Bool):ℕ→ List (List Window)→Bool
 | i,[]=>decide (limitU W v<weightI foreign i)
 | i,L::M=>atomN i fun i=>quickCover W foreign i (upperI W foreign) (lowerI W foreign i) L &&
  quickCap v W foreign (i+1) M
theorem quickCap_eq(i:ℕ) : quickCap v W foreign i M=scanCap v W foreign i M := by
 induction M generalizing i with
 | nil=>rfl
 | cons d ds ih=>simp only [quickCap,scanCap,atomN_eq,quickCover_eq,ih]
def quickTrim(W:Trial)(a v:ℕ)(M N:List (List Window)):=
 decide (0<W.c) && smallProjection W v && quickHere W a v 3 M && quickCap v W true 3 N
theorem trim(M N:List (List Window))(h:quickTrim W a v M N=true) : Trimmed W a v := by
 apply trimTest.sound (M:=M) (N:=N)
 simpa only [quickTrim,trimTest,quickCap_eq,quickHere_eq] using h
end Aster71.Tests.TaxSpeed
namespace Aster71.Tests
def wrData(h:ℕ):ℕ→ℕ→ℕ→ℕ→List Window
 | 0,l,a,y=>[⟨l,h,a,Nat.mul 40 (Nat.sub h 1),Nat.mod y 549755813888,Nat.mod (Nat.div y 549755813888) 64,Nat.mod (Nat.div y 35184372088832) 32⟩]
 | n+1,l,a,v=>
   TaxSpeed.atomN (Nat.mod v 256) fun b =>
   TaxSpeed.atomN (Nat.div v 256) fun y =>
   ⟨l,b,a,Nat.mul 40 (Nat.sub b 1),Nat.mod y 549755813888,Nat.mod (Nat.div y 549755813888) 64,Nat.mod (Nat.div y 35184372088832) 32⟩ ::
    wrData h n (Nat.add b 1) (Nat.mul 40 b) (Nat.div y 0x4000000000000)
def wrL(h:ℕ)(xs:List ℕ):List (List Window):=
 xs.map fun v=>
  if v%8=7 then r103 ((v/8)%8) (v/64)
  else wrData h (v%8) ((v/8)%256) ((v/2048)%16384) (v/33554432)
def wrB(h n i v:ℕ):=arcBlanks h (arcRows h n i v) i 0
def wrF(h n:ℕ):=firstRun h [] n 3
end Aster71.Tests
end
end FundTaxSpeedScope
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
noncomputable section
namespace Aster71.Tests
open Layers
section
def ndd7:Trial:=⟨1500,20,9,25,[6,3,1]⟩
theorem ni4D:Taxed ndd7 200 80:=TaxSpeed.sound (wrL 200 [0x10402ed583a2044003a14cd4a28078039,0x104075ac8c6404400b8b2ded2ae03c021,0x104097864d4384501628f41613c052811] ++ arcRows 200 75 3 0x244ebea8b62309133e8a2b228244b3a94f38709125ffcbb0cc23c7ca47e7f208f186664a00823c46debdcf708f0b1d1498e023c125aa116208efe247e66b823bdf1aaa73a08ef17d403924233ad2148e7508ce527f3471c2337c70d6bc008cd9252b612c2334d0b97a9708ccd75766f482331ef3b69d108cc2195bd638232f22b4318808cb7115bbff422ac6b42e0fc08aac5dee411822a9c90462fb08aa1ff82546422a73c1336b408a97f67ca3d422a4c4871ac608a8e433614e822a16959e9b808a811d114374229f2a786ec108a784bdf88fc229d00c4010608a6fcf77466c229aec4604d408a67a7f3ba9c2218ed027e490885fd558d608221702f71f2c08858578f132422152e1a230d088512e5e756022136e58eff60884a5968847c2211c396708308843d821159022102da91b0b0883da9c5ae2c220eac5898b90883440ad02c4220c653980480882efc89eb40220b1dd9a1120882a054338682209e97823720882558f78ca42208c78e47bd08820f54d68c42207b774c6990821cd75ebe682086b85e815d08218fba3130c2085c952f389082155dd939c0208486655111082108b818dd42083c28269290820d945ff74820830a69c5980820ac8f143c0808156d9268f2080496a408602200f6211a02) (wrB 115 20 28 0x8238515b9418208da4d6ee2408234dc42b8a4208ccb05fb910823182e1f920208bf829ad1b0822e456b2bd8208b2c4ce3ea0822b240327e8208a677711b0082281ec039b42089a9abce780822535a85b242088f2ea5e8b0882268af292c2208432d26e30881fb7b3903022079a690ea10881d227d2a542086f88ccc89) Kq
end
section
def nde8:Trial:=⟨400,30,10,45,[2,1,1]⟩
theorem ni5a:Taxed nde8 156 65:=TaxSpeed.sound (wrL 156 [0x1040265b44ea84400389df35c8a028019,0x104035ee8ae2144008d9a971134031811,0x104045e9980f14100adccc32f12052811,0x1040567e426794100cee645eafc073811,0x104067d5f39794100f21f5f30ee094819,0x10407a14e55d9410118c21b06e60b5819,0x10408d5b013b941014006300cde0d6819,0x5040a1c43e8a941016be8ceaada0f7821,0x1040b768e96f94103339aa3431e118821,0x5040ce5dec5498103947f182d1c139821,0x5040e6b51f9018403f9f8a1f51a15a829,0x6041007d9c879840469816cf31a17b829,0x504130d6f41d9840564013d512619c829,0x61414f4587979c405f36433bb281bd831,0x61416f50d9d29c40683785fa5281de831,0x71819100feb82040723deeba92a1ff831,0x7181b45c9e8424407cda748a92c220839,0x8181d969294b28607368ef7932ebb8039,0x81c2002b040da8409323f49472e262839,0x81c228a5afbe2c409f8a0fadd30283841,0x920252dbeaccb040ac95e819d322a4841,0x92027ecfcdcab4609e0246e7134bf4041,0x9242ac82e3ccb860aa353cec336c08049,0x9242dbf63f15b850d69289bef36307849] ++ sameEnd 156 39 0x4185020f42721838164b0ad3705c748fdb1648ddcb8606740f991546b86c10a2738f5715449ac09c10734f15154284d49838730ed3144076b3589e72ce91143e706813e072ce4f143c71fde316728e0d133a7b7fc12e728dcb13388cf88a20724d891336a672fa06724d471234c7f9ac1c724d051232f1971990720cc312312355982a720c81112e321fcec6720c3f112c7e1c26fe720bfd112ad22a931a720bbb10292e54a79671cb79102792a3ce3271cb371025ff21434c71caf50f2473d612ae71cab30f22f0cb140a71ca710f217608e6d0718a2f0e200397ed7c7189ed0e1e9980481a7189ab0e1d37c9cdf67189690d1bde7c065a8189270d1a8d9e20188188e50d194536e7c48188a30c18054cbc608148610c16cde5821481481f0c159f0692da8147dd0b1478b4ac7e81479b0b135af3dba08147590b1245c7632a8147170a104cec52a6d146d50a0f54525b7ee146930a0e63ff3afaf1465109) (wrB 110 33 14 0xa38abc33323928e296388b958a309f74ed62228c265df36058a309396fce1920c2374acf1b4830882b2908820c20a8247ed08287d332257d20a1df8c307a882872b07f77020a1b66eaa25082868a4b953820a18f2f55e088285f112604a20a169d33cc0422855f6f20fc08a1465eb10182204d5717828088124d5251e02204532522d708810538f59b82203d89100bb0880e78b21400220365b5c9ce0880cbcaea1c82202fa8c59fe0880b1f55869c22029703742608809a0496f6022023afcd965088083ef202902201e64991bf) Kq
end
section
def ndi1:Trial:=⟨2270,10,10,11,[9,4,1]⟩
theorem ni6J:Taxed ndi1 223 91:=TaxSpeed.sound (wrL 223 [0x11003cd5280184100458f70c0260b4051,0x104098c467eb04500da14acceb8050029,0x1040c485b98904401757f132cea052811] ++ arcRows 223 86 3 0x91cce38c8ee82470f6559575091bae50b83ec246c81b07732091a93e8eea0423e82321fe7408f97f0c21d5c246301750d2f08f83a705253423ded7a3087508f732c7d209823dac43af48208f630beb9ec423d6c763e94608f5345eab62423d2e143d4c208d43db0fa9a0234f11ff644708d34cbea8668234b59b9ea0b08d261905b2782347b8953e9108d17c2e5687423442eb19d1f08d09ca071e9c2340bc2d7a6d08cfc2ee0d48022bd6125549c08aeef1e043c422ba1db37b4608ae21369ee6422b6f1efce4008ad593d8051422b3ddef718508ac973791e4422b0e1c4745708abdb28eb5e022adfd7d696008ab2514b6c0422ab3124ed3908aa74fd0f77422a74907ac7508a97ff5e87fc22a4bc88a6ca08a8dfc68ca2c2222478b55d708884576ac9bc221fea0672f30887b10310788221da3e93fe4088722667e514221b751a5aa308869999692cc22195d765f1608861691928d022175cce5003088599419cef4221572e5c068088521988d8fc22139f70b6d50884af813c0282211e21145c40883fa5dab634220f235fc40b0883989be0570220da693d21b08833bee3906c220c3dc908550882e42b25030220ae849c15b0882912123e582089a53ea3c408224295ca6dc208873aab6310821f844caa94208752679b130821b1df0da282085c0143162082151695b3d02084ce59bc480821167e96c602083e84d2ea50880de452b5e822030c0fb0d70880a83e4369822013e1ae69f) (wrB 120 13 34 0x208f9be766fa0823c9349cbb4208eaf7e881308238efb0e7f4208dca1be34c0823568368bc8208cebc1595308231fcda94d8208c146ce0970822ead8c7510208b4418215a0822b7a298e48208a7ab80768) Kq
end
section
def nc9P:Trial:=⟨400,36,9,30,[2,1,1]⟩
theorem ni1M:Taxed nc9P 156 62:=TaxSpeed.sound (wrL 156 [0x1040265b44ea844003eee2d12aa028019,0x104035ee8ae2144008abb22d128031811,0x104045e9980f14100aa6ab88308052811,0x1040567e426794100cb4cd406f4073811,0x104067d5f39794100ed855832e6094819,0x10407a14e55d84101db316b3ade0b5819,0x10408d5b013b941027c62554d200d6819,0x1040a1c43e8a94102ce179e631a0f7821,0x1040b768e96f9410321e7bf9914118821,0x5040ce5dec54941037ff6ece112139821,0x6040e6b51f9018103e25653ad1015a829,0x8041007d9c87981044e86260b1017b829,0x604130d6f41d9840543c8d4711c19c829,0x60414f4587979c405cf1c363b1e1bd831,0x71416f50d9d29c40662f1044d201de831,0x81419100feb820406ff9a8569221ff831,0x9181b45c9e84246067c365fb724b54039,0xa181d969294b2860710d2c86126b68039,0xb1c2002b040da84090141149926262839,0xb1c228a5afbe2c409c2e6909928283841,0xc20252dbeaccac608f4514cd72ab90041,0xc2027ecfcdcab4609a9e6b5eb2cba4041,0xd202ac82e3ccb040c34038a732c2e6849,0xd242dbf63f15b440d1df939db2e307849,0xd2830d2a8a95bc40e12d36c7930328849,0xc283402018b3c050f12c378bd32349851,0xc2c374d6efcd485101df940333436a851] ++ arcRows 156 33 27 0xe4a35c3608513928935813820e4a1426a4c1c39080ed66b13ce41f383409f039078e3fbc62ce41d3dbfe09738e7119f11440e39b53397d0338e698ff35838e39978cb8cc838e6246ab3054e397190fe76338e58fc384dfce3956915498d38c525ca94f2ce313c951e71938c4bfe428698e31239eb095740c45e19628150310bb04736840c40072fdaf9030f4cc0240d40a3a6f939bed028def3e032d40a351b3c4031228ca29b73e248a300a9978c1228b66f2c10a48a2b3e0d25b5428a3c5a563f50a26b5e7b741428922e3b195) (wrB 107 34 14 0x20c2b5120a714830a72619b9220c28488d1a588309b390f92220a255ab9b5108288fb7f47dd20a22881c5e8082884a4953dd20a1fd1256c9c8287a00a71ca20a1d363effe88286fcdc4fce08a1ab7cc2b94228660d6b7b508a185627d9e02205cc0f3d9f0881611a3570422053e98d4f608813ea8465d42204b883436d08811e102b7cc220439da66de0880ff54495bc2203c2a53f9a0880e275a76c0220352e4ac4b0880c7739309c2202ea91bfb40880ae4b2588c2202899b939a088096f6a598022022fe478b90880816cbbd502081dd3e643a) Kq
end
section
def nc9Z:Trial:=⟨600,30,11,50,[3,1,1]⟩
theorem ni2g:Taxed nc9Z 210 90:=TaxSpeed.sound (wrL 210 [0x1040368827c30440058284ae6de03c021,0x10404c9c3e6610500baf7b5bb68031811,0x10406332858094100f1d3cc5f64052811,0x10407a8cbefa94101207b1b054a073811,0x104092e18d16941014fd3437b36094819,0x1040ac6111a994101833d5bb32a0b5819,0x1040c736264e14101b8901907200d6819,0x5040e386d16014101f2ba18411a0f7821,0x6041017492ab84103b69ac16f18118821,0x1041211cb00e94104da65f9c36a139821,0x504142988a6d141055cb5102b6615a829,0x704165fdf96698105e94af60f6417b829,0x5041a9299e0b9840731639a517219c829,0x6041d2dabf9198407e8fa4add741bd831,0x7041feb40b9d1c408aafc5871761de831,0x80422cc20f2a1c40977cf5ff9781ff831,0x91425d0f653320608bf056d7d7aeb0039,0xa1428fa4f84e24609800253af7cec4039,0xc182c48a3d262460a4b0ad5077eed8039,0x2490bef1597fac182f8e810cc68a860b205f807d80eec042,0x2890cd56e3eb8c1832f1910ad682c60c003cec3582f00042,0x2ca0dc543a26ad1836a800a44682c40f2aaf3ffd822c5842,0x30b0ebea34968e1c3a842dbf5e8304104aded1ef842e684a,0x34c0fc197fa46f1c3e8643853e830411782974f98630784a,0x38d10ce2a1eaef1c42ae63b056834412b2c8f4ab8832884a,0x3cd11e46017eaf2046fca7dc6e83c61104fe24638cf64052,0x3cf13043e86f52204bc10f39d68c0612286059d98ef78052,0x920554be97873c518baa3ada39c38b851,0x9245a50c4c6c48616645cd1e1a102c059,0x9245f7ddbf5cc8617c5f4a0eba3040059] ++ sameEnd 210 58 0xa88fc2f58c6260a81ea50b591bfa6220a81ea18f93fa006220a81e9e1c7dde4c6220a81d9ab22108286220a81d975087a7846220a81d92d3c7644a7260a81c8f8a104de07220a81c8c492a45127220a81c89111f2a507220a81b9dd933e1947613fb1b9a22aabdd07513b91b9676b4d55e7493771a92d55d847c7413351a8f3eb014f873d2f31a8bb2b7be187392b11988317fa47073926f1984bb12d9b273522d19814f7c5c867311eb187deec7184e7311a9187a98fde4e272d16718774e2b864e72d12517740e5aac807290e31770d995f2e67290a1176dafe7e00a72905f166a915ae52472501d16677df95d8c724fdb166475cd8e2e724f99156178e1a4e4724f57155e873fb7c0720f15155ba0f1c43a720ed31458c601ae46720e911455f6793f58720e4f145332622536720e0d135079c5f0b871cdcb134dccae145271cd89134b2b23e27a71cd47124895308bd471cd0512460add1d2071ccc312438c327cf681cc81113f7b580fd481cc3f113d21b3575481cbfd113ad39112f0818bbb103890f964dc918b79103659f43c3a918b3710342e8950a4918af50f320ec01d10918ab30f2ffa9fda06a18a710f2df22f76fea18a2f0e2bf57592d2a189ed0e2a047872feb189ab0e281f3df9bab149690d2645cb9a74c149270d2478264ca2c148e50d22b6527c8ed148a30c210053f9bcf148610c1f562de29d21481f0c1934cc5f6b21a0a80b) (wrB 110 30 17 0x8a2cdbc27e08228ad2cb654c08a29c17d17d0228a0faf912808a26c2fdead82289539218e308a23e0a98a1022889e8b2ce4088211adca5a02207f0b0e2dd0881e71eae9f422074a16e4930881be61d92b82206aace09670881977b19e64220612e3d5080881726d5898422058261d47b08814f3a6733c2204f94cd10408812de2c8600220477a3ceda08810e65678902203fd5ecbd60880f0bf3f58022038a6d312a0880d4eaeb42422031eb3eafe0820bae02112c2082ba0b1ace) Kq
end
section
def nda8:Trial:=⟨500,18,12,80,[3,1,1]⟩
theorem ni2H:Taxed nda8 182 75:=TaxSpeed.sound (wrL 182 [0x10402e5501af84400427585529803c021,0x1040411c7c80044008d4940aaf8031811,0x10405457cfca14400d469925d48052811,0x1040684059df94100fcd7d0012e073811,0x10407d05c3c614101281f5bb11e094819,0x104092d1ed781410155689de9120b5819,0x1040a9c9f8fd144018468f221080d6819,0x4040c20eb2be14401ba1035e5040f7821,0x5040dbbcd9bb18401f2120fd900118821,0x6040f6ed68d6184022f53bec4fe139821,0x141044ed79d44704110b90a3a59984027328fbc2fe15a82a,0x60413228be9c184054807a7c34a17b829,0x50416bb2a2b9184066c003e3f5619c829,0x51418f9653709c4071390c283581bd831,0x6141b5592cb21c407c50b6c7d5a1de831,0x6141dd057bc8a040877add5075a1ff831,0x718206a3e0d7a44093d1069e55c220839,0x7182323b88f724608869f31495ed98039,0x81825fd2619f2840adc71c6455e262839,0x81c28f6d45a8ac40bc2219adf60283841,0x91c2c1102460ac60ac5cbe0a362dc0041,0x9202f4be23353060b9c8fd38964dd4041,0x92032a79ba9db060c6ed5250564dd4049,0xa2436244cece3460d591fa6ad66de8049,0xa2439c20c4c7b860e4e018bc168dfc049,0xa283d80e9445bc60f4da72c716ae10051] ++ sameEnd 182 47 0x6579f18e68a71c481962f2870272a61c48196072abe3b2a49c48195dfa6a23d6a41c48185b89cba1e4939c48185920da2a2a935c481856bf9f7608931c48175466252bce92dc4817521474de8692dc48174fca980db6929c48164d88982522929c48164b4e7e7c70825c4816491c5456de825c481546f222e2d2825c481544cff33964821c481542b5ce5de6821c481440a3bd3d3e821c48143e99c8ad4e821c48143c97f96c28821c48133a9e581f4081dc481338aced527081dc481336c3c176e681dc481234e2dce1f681dc4812330a47cba681dc4812313a0a4d3081dc48112e4528f6e481dc48112c8f983b6881dc48112ae24896a081dc4810293d417e4281dc481027a08a408881dc4810260c2a012c819c480f248027b5e4819c480f22fc8a2262819c480f218157d3c6819c480e200e971b60819c480e1ea44e08a8819c480e1d42826258819c480d1be9399e70819c480d1a9878d904819c480d195044c9a6819c480c1810a1b70c919c480c16d99368e0919c480c15ab1d1732919c480b1485415746919c480b136802052c919c480b12536029c4919c480a10583b5be9219c480a) (wrB 116 31 15 0xa40b23ef98eb2902aefe1d358838a55e366b520e27c6cf0e4883898f6cc7cc20c24bc4656288308d0a532ed08c21d0aa2030230819a45ca008c1f045555b023076a7ff14008a1c579a165c2286c34b3ac308a19cac01e1c22862416ac2608a175e02b2d022858cef4aa908a15118df6302284fdddea9d08812e57b6d6c220476e632c008810d9cd841c2203f80555ce0880eee69c1b4220381306e420880d23115b102203125265320880b7757be942202ab494b6408809ea96b9a422024be30e03) Kq
end
section
def nda9:Trial:=⟨1000,18,10,40,[5,3,1]⟩
theorem ni2K:Taxed nda9 182 75:=TaxSpeed.sound (wrL 182 [0x10404178708584400499a10485e064031,0x10405bbc264a84400b3eaa1bcf603c021,0x440138be8d9a052810,0x104018215af06073810,0x10401ce5103a8094818,0x1040c9556d7e941021c5860096a0b5819,0x1040e69c5dee9410263cbf5ad5e0d6819,0x104104e103b3841049d61c433540f7821] ++ sameEnd 182 65 0x690861a37061dc481978d715e1ae63526f1975e180f3a663122d1972f4d9590062d1eb1870112a252462d1a9186d367e4caa629167186a64e0a47262912517679c5be0ca5250e31764dcfa94665250a1176226c72f4852505f165f79cbfd8652101d165cd61325f4120fdb165a3ba6a8a4120f991557aa905d52120f57155522d9f18a11cf151552a48ce6b411ced314502fb28fe611ce91144dc4540f7811ce4f144b627a546011ce0d13490a2e174411cdcb1346bb77d734118d891344765fd626118d4712423aee14f0118d051240092a4ef6118cc3123de11bf54a118c81113a2532a498118c3f11381cbbcc9c118bfd11361ddc0c90118bbb10342899906c118b7910323cfa1f8c118b3710305b03142e114af50f2e82b95212114ab30f2cb4213bf0114a710f2aef3ea7ce114a2f0e293414d1f61149ed0e2782a64e641149ab0e25daf4f89c1149690d243d01e1901149270d22a8cd3b681148e50d211e5643101148a30c1f9d9b27061148610c1e2698eb6611081f0c1cb94b4aa81107dd0b1b55ac92de11079b0b19fbb57efa1107590b18ab5d0bd41107170a15f9c1964a1106d50a14cba59bf61106930a13a6b6c68c11065109128ae584f811060f0911781f92d61105cd09106e4fabdc11058b080f6d5d37ba110549080e752bee5a110507080d859b74141104c5070c9e86ee56110483070bbfc490d8110441070ae92524681103ff060a1a7388541103bd06095374305811037b060893e4a14a1043390507412b11c64042f705069b4147f01042b50505fbba6b8e104273040562375f0210423104) (wrB 116 25 22 0x228cb1d4076808a3116ea4c94228bdb72046708a2dcbf35470228b0c5d57dc08a2a9e56d5a8220a44a7e9f2088278e57082022098460d758088249c2a34042208cb940ba008821c7f8f3c422081a49c70f0881f11dc1cf8220770860c390881c79da401c2206ce47f13208819ffe4adf422063388cfe808817a3d3f0702205a03b511e088156563a5582205144a4dd508813442dabb022048f9783fd) Kq
end
section
def ndb2:Trial:=⟨1600,18,9,15,[7,3,1]⟩
theorem ni2T:Taxed ndb2 200 80:=TaxSpeed.sound (wrL 200 [0x41015b3c08b411001bdc89fd2184100272d23941208c042,0x10407983189884400a498d1a48203c021,0x10409c6ec8850440156e121ef16052811] ++ arcRows 200 75 3 0x244f26128d180913584e654e4244ba14bcd1309127993a1b2c23c83047041008f19fce9d66423c4d32dfa9d08f0cb09a80dc23c18a2960c708effb4ec8d04233e5560ba6808cf30a7b8ff4233b34fa47df08ce6b1dddc402338291aeaa808cdaaba40ac4233531e604ed08ccef8586dd023324f7d534208cc3987e6a68232f8200bf4b08ab88c91b31822acc98e2a0f08aadd5055df422aa26412c4108aa37242cef422a79832ca9108a9964a86dc022a51f791ba208a8fac881cd022a1bde227e408a826ccb5e08229f7dc849a308a79968f53a8229d52c6828108a7114c41f98229b3ce3c02c08868e77a923422193c214450088610eaaef9822175079ab35088598a30abe4221579dfc1280885259c551242213b83d1da00884b7cfa687822120b707a0008844f3323bf82210734bb8f90883ebb974474220eef91934c088352e70ad80220c9f7fc4870882fe0c0d144220b55a03aa30882adf040134220a1e81f504088262742ade42208f998b3c608821b70dd1902207e638020c0821d8b6bdbd82086e38e49f808219a0c499042085f09fc45c08215f2cd15742084a64b927f082110325186c2083de5ad0220820dfb3524a0208321ea0aa90820b1dda546820826f346980088085cde8e142200fde4c839) (wrB 116 19 29 0x208e61f189e008237c38bf1f8208d819100dc082344ff513e0208ca82946db08230f8594818208bd5c57c9f0822dbcde91e4208b0a6d6bdb0822a9d9cd840208a462523bd082279a9c3bbc208988ec86f408224b3d32f882208d2bec9e108821e924509422082391dfa20881f3a5bf5dc20877b55d506) Kq
end
section
def ndb4:Trial:=⟨2400,4,11,25,[9,4,1]⟩
theorem ni2Z:Taxed ndb4 180 71:=TaxSpeed.sound (wrL 180 [0x104038296e85041004b5b09422a0b4051,0x10408d03e26704400eb072e1eca050029,0x1040b55030198440145a8655aea910011] ++ arcRows 180 66 3 0x8cf36786fcc822bb6aabea3f08ae7ff45633822b89956165f08adcdcf8311c22b5d98d002c08ad2011a497c22b32b6e3c1e08ac76c1d36bc22b08f14ec5d08abd1e68413822ae0499822e08ab3185762d822ab8c1175fd08aa95a3a127c22a9258ef4a808a9fe451e13c2226d120806d08896b6d0e2ec22248ed083c40888dd1d7da6022214bfba4240888105e8a8b4221f3b6dd87808878e7587474221d3cb20281088711000a40c221b4fbec040088697fadff9c22197483a00508862360f439c2217aae832600885b32b12a642215f2cafc450885474f9f12822144c0046d60884dfc244f542212b650cadb08847c739d9c42211317836d108841d50cd068220fbd238ffb08837fd7b4f54220d592db2f908832db4b23e4220c183eb03c0822df582cca0208ae626bad50822949f4f7042089c24f2eab08224d617af2c2088ac092e9a0822096fbf1982087a28b97e80821c8945d0482086a4f1284208218a92597cc20853bf1adef082133c7106542084648aa4330820ff0518a402083958ee19e0820cc3351850208193f654ea088056f47f2a8220124d3cc46) (wrB 123 13 34 0x209024aa13eb0823ea7aefda0208f30fbad530823ae768f238208e448791a808237440e504c208d5f4deb3708833bd97ed6c220c814ae26c0883053edd24c220baa7638ac0882d06e59230208adac2d925) Kq
end
section
def ndb8:Trial:=⟨318,20,13,93,[2,1,1]⟩
theorem ni3b:Taxed ndb8 113 43:=TaxSpeed.sound (wrL 113 [0x10401d12c8c48440034530d4c94028019,0x44006bf59f78031810,0x101008cd50308052810,0x10100afa16748073810,0x10100d4d0a992094818,0x14100fcc60d900b5818,0x10406a7327339440126324d4ee00d6819,0x1040799808d898401524f5830de0f7821,0x10408997b173184018134dc4edc118821,0x10409a80cbbc9c401b87a8796de139821,0x1040ac5fe63b9c401f1343ecede15a829,0x1040bf3fa7de104037e52d604e017b829] ++ arcRows 113 29 12 0xa48c8d0e05c7290301fc80d1ca40b859bd72d28e2c18411a34a38a8953f1d920e283dad48408309985ab56e20c249098ee788308b2d1d14c20c211184ac008307d8d7bf2820a1dc0e2fc9c82870a870f3d20a1a9f14f47c8285f002eb5a20a165d1d0f508285416533ac20a13b977343c82849e31905a20a11438158ac8204066935932080efb29978082037a011b302080ce025748c8202f8ddd6be2080af1de7af4820282cdf786208092f581844820217827f5b) (firstRun 115 (sameEnd 115 34 0x11fe007a6251d1d01011507bdd1a5191d01010a625b81e5191d0100fff044a1e5191d00f121acebcd0528ab30f115d67452c524a710f10a3dcac60524a2f0e0fee35b87c5209ed0e0f3c79041a5209ab0e0e8eacfb5051c9690d0de4d7d82051c9270d0d3eff9e4a51c8e50d0c9d2a16865188a30c0bff5cc8e05188610c0b659cf63051881f0c0acfef90724187dd0b0a3e5931da41879b0b09b0de126c4147590b092781fbbe4147170a08a2483aa44146d50a0821338e6c4146930a07a446151c41465109072b81344e41460f0906b6e57df64145cd09064672906e41458b0805da26f0ec410549080571ffdf8241050708050df923984104c50704ae0ccfcc41048307045232fc004104410703fa6174584103ff0603a68b5c2a4103bd060356a0c3b641037b06030a8e304a41033905) 12 3) Kq
end
section
def ndb9:Trial:=⟨2250,22,8,25,[9,4,1]⟩
theorem ni3e:Taxed ndb9 220 95:=TaxSpeed.sound (wrL 220 [0x10406bf953a38440065ab3a36500b4051,0x1040970febc0844009c47a49c60050029,0x1040c253ecde0440161bf85a8d4052811] ++ arcRows 220 90 3 0x8feae15a68a823f86948802508fd87e12af1423f3db10cf2508fc66fca3bd823ef622f823c08fb4b734c818236afed1191b08da355028ea82366b1212eeb08d9249e022f42361a2bd69d008d7e4c3c3ed8235d88dc8e0708d6e10abada0235984ff1d0a08d5e2d7818682355974c771c08d4ea33cb5042351bfead1ab08d3f728fe294234dfeff20c908b309c02c87022ca54acfd0e08b222020e5c422c6c116855108b13ff6f8f0022c3445c3b7d08b063a6d563822bfde9cdbb108af8d1915ae422bc8ff52cbd08aebc54a7cbc22b9587fc8c308adf15fe6cb822b63854dcb908ad2c408966822b32f89dd2408ac6cfb8dab422b03e312e3e08abb395213ec222d6459bd42088b0010859c4222aa20e8864088a526fefa082226c7413b5d088960a9df368222443d6faa10888c2b3cefe02221d78f61f208882a8587f68221f8261b3000887981bf675c221d443dca6008870b7209f3c221b1d0af75e088684806511022190ca6a2b70886033d007fc221712e2bd780885879abf22422152f83f17608851188f1c342213623f8d280884a0f2c8fc42211aab926000883ee0bf67f0220ef4ae720e08838d8fd4b6c220d7cd0ae8008833213bfaf4208c18a4e7770822db6ec61b8208ac7782e6a08228970250ec2089887663d308223bde5200420885aa65f350821f27607f6020873ce63eb70821ace96602c2085af46990e08214d92ef0fc2084c067763f08211358f79102083dd07c3680820db195e4d08081b38ceab408805d90298e422013a8a2a85) (wrB 114 13 35 0x208f6d1309270823be92b600c208e8921484208238665d3270208dabada2c708234fd934458208cd4bd23ec08231aedaac58208c045136f70822e7a315668208b3a674f970822b5f849358208a76f8892a) Kq
end
section
def ndc0:Trial:=⟨329,25,12,113,[2,1,1]⟩
theorem ni3h:Taxed ndc0 99 39:=TaxSpeed.sound (wrL 99 [0x10401ba895548440032fb957488028019] ++ arcRows 99 36 1 0x20c25632628608308ef25defc20c221f8dd16083082306868e20a1f024c65ec8287608cf35020a1c0bde5a4c8286a7d63b4120a193caf1b608285f8fac32c20a154f2ee56882850642d4a920a12ec884b208204726a70bf20810b0715e282203e83787e30880e9aec0b7c220367a4eeed0880cabc9e3242202f09fafcc0880ae29d751c22028302d653088093ea71f5c22021e91fc9208807bebc74b0c20102d7e8bf308039dd1aab0a200cdbfbd6628802d6b37858a2009f2b74f120202289d04bc808076877da12020190b915c0808052f7fe8f082010aeaf92c2200334551b8) (wrB 113 34 12 0x29629cc1c0d80a50a0eb51cd229226b0ddfed0a4894b91dc6629023b31f4434a4088fdce8b229020d35268e0a387dbb2472c28e1e11e4e970a3872f2ca63f28c1b6f3e8c50a3068a652cba28c18ebc080aca305ed73388f28c1687c42f60a285586c06cc28a144399a1b8a284cb623c9728a121f8556e0a2844665458120a101bbd51508283c980773f20a0e38651100820354b9e4942080c758812988202e810c1592080ad312487c8202837b2f8e2080950c5d724820226e3425720807ee2d335c8201d222fa1b20806aa88a554820184fefb2b) Kq
end
section
def ndc1:Trial:=⟨300,4,15,45,[2,1,1]⟩
theorem ni3k:Taxed ndc1 156 62:=TaxSpeed.sound (wrL 156 [0x1040213ca2b2844003687a21aaa690019,0x10402ed4bf4f04400768c48c31e031811,0x10403ce78b27144009eec0cf32a052811,0x10404baabbb394400c003605916073811,0x10405b4b156c14400e438450d0a094819,0x10406bef2099944010b9b4e27020b5819,0x40407db7f8449840137ae5cd8fe0d6819,0x404090c1c49b844025489ea4efc0f7821,0x144030acf7660118820,0x1440371a7be50139820,0x18403df8277e215a828,0x18404549de62a17b828,0x1440528a5606619c828,0x14505b3db16ec1bd830,0x14505530d769ec1c030,0x18505d6c2dbeec1c030,0x18506616935b8c1c038,0x18506f30f8e4cc1c038,0x185078bc1516ec1c038,0x185082b86e97cc1c040,0x18508d266415ac1c040,0x1850980632f8ac1c040,0x1850a357fce3ec1c048,0x1850af1bcc3c8c1c048,0x1850bb5197e36c1c048,0x1850c7f946458c1c050,0x1850d512afe22c1c050,0x1450eebf5c906c1c050,0x1450fd5b751a0c1c058,0x14510c6d33b0ac1c058,0x14511bf44e4a4c1c058,0x14512bf073486c1c060,0x14513c614a6dcc1c060,0x14614d4675ac4c1c060,0x14615e9f91d2ac1c068,0x1861706c371f0c1c068,0x186182abf9bb6c1c068,0x1861955e6a26ec1c070,0x1861a883158f2c1c070,0x1861bc19861cac1c070,0x1861d02143342c1c078,0x1871e499d1adac1c078,0x1871f982b4050c1c078,0x18720edb6a81cc1c080,0x187224a3735b4c1c080,0x18723ada4ad60c1c080,0x1882517f6b5e2c1c088,0x188268924d9d8c1c088,0x18828fc789970c1c088,0x1882a83e13e74c1c090,0x1892c123236eec1c090,0x18a2da7627c74c1c090,0x18a2f4368efdec1c098,0x1cb30e63c59f8c1c098,0x1cd328fd36c06c1c098,0x1cf344024c03ac1c0a0,0x1d435f726da26c1c0a0,0x1e237b4d02708c1c0a0,0x42879e3d908d5aa46a927054f,0x4387db4a577c1aa46a927054f]) (firstRun 123 (sameEnd 123 34 0x126fda24dc5213101011b84e16d051d31010110445ce9051d3100f1053c753f251d3100f0fa6d8932e5193100f0efd7f5b665193100e0e57c15ce85193100e0db5a427285193100e0d172d26665153100d0c7c61a0ee5153100d0be546b3d85153100d0b51e14f585153100c0ac23632444153100c0a3649e4fe4153100c09ae20b3604153100b0929bea59e4153100b08a92777ea4153100b082c5e90964113100a07b366f46e4113100a073e4338e64113100a06ccf573d641131009065f7f28184113100905f5e12e944113100905901b9b0e41131008052e2d9bc04113100804d0155304411310080475cfa9ca4113100704dc41afd241448307047ac4e28e41444107041db395d64103ff0603c50168fa4103bd0603709ec89241037b0603207864cc4103390502d47695024102f705) 11 3) Kq
end
section
def ndc2:Trial:=⟨500,26,12,60,[3,1,1]⟩
theorem ni3n:Taxed ndc2 200 85:=TaxSpeed.sound (wrL 200 [0x104030963c9004400513ad91ae203c021,0x10404450ce3590400a99474d362031811,0x1040589215e394100d7cf0ddd52052811,0x10406d9aca0794101015bff8f38073811,0x104083a0e5d4941012cbd2c7d26094819,0x10409ad3b593941015c93b18f1c0b5819,0x4040b35cebdc941018ee59ec3140d6819,0x5040cd6116ef94101c4887bb90e0f7821,0x4103a3ffef6c6040e6cf0fcce29810200edb3570c118822,0x41041953db7a7041005fec48e084103bbad9fed0a139822,0x7041257764bd98404e0628b835615a829,0x1860519ec43a68041455bd72563984056899967d5617b82a,0x60418423380c98406996317196419c829,0x7101ab2938ef1c40746a567c3661bd831,0x8141d449c71c20407fe3eb4d7681de831,0x9141ff8fa3b820408c08e099f6a1ff831,0xb1422d03bd4ca46081a8f835f6ce24039,0x2490972b5ccb4b1825a53619863a4608d26396356ee3803a,0x28a0a3a4b40f8d1828bfb6572e3a8609941cce5d70e4c03a,0x2ca0b0ae2f6c4c182bd08546ce32c60a5ff715b572e60042,0x30b0be48cb9f0d1c2f2eaa1f3633060b362aafd574e74042,0x34b0cc7551180d1c32b0ddba7e33060c16ecb61976e88042,0x34c0db345bd56e203657472cbe33460d026f84a178e9c04a,0x38e0ea86620750203a61cf31c63b860df8e3193f7aeb004a,0x38e0fa6bb9ab8f203e560d13c63bc511a8d910737c32884a,0x122442b92752240512e5d7117b7e349851,0x102446fc4bfa5c8611339442ff82f00051] ++ sameEnd 200 56 0x8eff91855e629f181d8ac333801c72df181c87a763fcba72df181c8493d2b19c729f181c818889bf68729f181b7e859336de729f181b7b8af918de725f181b7898c5565e725f181a75af01d068725f181a72cdb8580c725f181a6ff4f2ae56721f18196d24ba843c721f18196a5d197a90721f1819679e1921e6721f181864e7c2fa72721f1818623a2073f2721f18185f953aed7e71df18175cf91bb56671df18176a944e8bca7490a117679567c65a74105f1664a0f9da0273901d1661b70f6d88734fdb165ed7b31256734f99155c02ef4404730f57155938ce67d072cf151556795acc1672ced31453c49ea79a728e9114511aa418d8728e4f144e7b75252a728e0d134be71bb7d2724dcb13495da1a0f0724d891346df10944c724d4712446b7227f6720d05124202cfd2c0720cc3123fa532ea78720c81113bd1be741e820c3f11399726af3a820bfd113767728fa881cbbb103542aab85681cb79103328d7a17c81cb3710311a01952481caf50f2f1630ab4081cab30f2d1d6cc51481ca710f2b2fbd8814918a2f0e294d2a57e49189ed0e2775ba4f769189ab0e1ff19d939e919f180d1e74b6d640919f180d1d0152b812a19f180d1b9775fa8ea19f180c1a3724f370b19f180c18e0637e9ab19f180c179334ed90c19f180b1a4e04d4a4e1479b0b18dbce0558f147590b13e531fa17219f180a) (wrB 112 30 16 0x8c2b16a5a39c230a61af393308c27fdff1c3422899f1e73b908a25023a1c982288e3d32e6408a2223bde76422882fe65b3a08a1f62ea8d2c2287836eff3a08a1cc017d6e82286de81e3a108a1a3b93e09022864131308308817d5a14c9c2205ab8bea14088158e74f25422051d9d4816088136632e0002204976bdc7c088115cea7ffc220418f87b740880f7291a3582203a23cd4180880da6fe289022033329a5d00880bf9ddea302202cba47cb40880a6aac9d6c22026b84df8b) Kq
end
section
def ndc4:Trial:=⟨1000,25,13,150,[5,3,1]⟩
theorem ni3t:Taxed ndc4 205 88:=TaxSpeed.sound (wrL 205 [0x104045824f80844007f685c6d16064031,0x4400e9323cae03c020,0x104014c9748e2052810,0x101019b235eee073810,0x1040b811f00494101ea805a7196094819,0x1040d689a620141022ffcb3bb820b5819,0x1040f60c79aa941027b696caf760d6819,0x104116bbf4db14102c9a97e7f6c0f7821,0x104138b6d407941031baf7d0d64118821,0x10415c1925381410375b3506b60139821,0x104180fc631c98103d3240e4f5c15a829,0x1041a777925118404382062375a17b829,0x1041f50f370b841084d357f035a19c829] ++ sameEnd 205 73 0xa075308a6a51dfe01e9d186a587251dfe01db54a734b765395871db167809b305355451dac2d06092e6415031ca86561426c53d4c11ca4a7c7615c53947f1ca0f443eba853543d1b9d4ae250ce5313fb1b99abade9e252d3b91b9616b1f92652d3771a928bf9a9c252d3351a8f0b900f4a5292f31a8b9580255c5292b1198829d4cf1452526f1984c898d68c52522d198171d6ec385251eb187e2599a6485251a9187ae3eb7fe05211671877acd6d85c52112517748065f25a5210e317715ea2f2d05210a1176e4797dff052105f166b3b4ea00251d01d166839d0f80c51cfdb166543288a6c51cf991562575ed53a51cf57155f767d309451cf15155ca08ccca451ced31459d596af8c51ce91145715a3b2fe518e4f145460bc81b0518e0d1351b6e99474518dcb134f18332f0c518d89134c84a15ca0518d471249fc3bebdc518d0512477f0a6a94518cc312450d1420f6518c811140e1e398cc518c3f113e940e9c3e518bfd113c514d7876518bbb103a19a642bc514b791037ed1eb05a514b371035cbbc0e00514af50f33b5833638514ab30f31aa7886ae514a710f2faa9fd42e514a2f0e2db5fc5d345149ed0e2bcc90bade5149ab0e29ee5ed0025149690d281b67b6385149270d2653aba8925148e50d249729ebaa5148a30c22e5e0b2cc5108610c213fcd01ce51081f0c1fa4ea8b245107dd0b1e153389de51079b0b1c90a096f85107590b1b172879865107170a182310578e5106d50a16d048344e5106930a158819034a51065109144a72a73a51060f091317421b3e5105cd0911ee71198251058b0810cfe5b7d6510549080fbb81f9ba510507080eb12357805104c5070db0a23a1c410483070cb9d16c0c410441070bcc7d7fb04103ff060ae86c2c5c4103bd060a0d5ba40040437b06) (wrB 113 24 22 0x882ffb0fe204220b976ade080882cc74e89e0220ace00a22608829afd03dac220a0bafeff708826b4d8676c22095088304b08823d69e805822089c959bc608821154c5d802207efe0c3c30881e70fc266022074a6e03d30881be9b5e6b02206ac3cd81e088197f6cab482206154714730881731fb199c2205857ff7e708815011f71942204fcd3195308212ec76ecc4208478fff6c7) Kq
end
section
def ndc8:Trial:=⟨2278,11,10,13,[9,4,1]⟩
theorem ni3F:Taxed ndc8 226 90:=TaxSpeed.sound (wrL 226 [0x10406e1f1362044006798ccc8520b4051,0x10409a115c5784400eaa5325cd4050029,0x1040c63309768440184718dfafc052811] ++ arcRows 226 85 3 0x24727dd6ebf2091c0e079d974246df80071b9091aef608e0e423e988a9155e08f9d65e9164024645405553508f88d15c3ec423e01a5813f608f781835611023dbf77bc1a008f67baa08cf823d7eb973ddc08f57b936fc442353f6d0409308d48148d1dac2350194b431708d38cd323280234c532b659d08d29e3afdc742348a492508208d1b5889991423450da0109608d0d2c3c27d423418e72ed9908aff5f3cd70c22be272739ee08af1f1f8b36022bad7d71a5e08ae4e4d394dc22b7a09a447408ad83827035422b48185b1e608acbec40eb5422b17aab471808ac001621ae822ae8c196a6c08ab477bc7cd022abb5da89cc08aa94f71066822a7c12a1ad208a99cdde6c7422a52bbe9de30888fa7fa4e042222ae3684a608885e1942a302220488846920887c7a776478221dfaa2d7c408873724f0a88221bc46c78df0886ac8a0b1242219a5c153f1088627cc6774022179e71df4d0885a8de812b42215ae40ff4b08852faf2ca9c2213d4e1e02f0884bc290470c221211f582f808840509601a8220f4b9db3880883a2149a3f4220dca31560c088344499a98c220c5d1bb1450882eb7e4c798220b03a4cf270882978089c402089bcf272690822481519378208888040e3f0821fcf6af530208763aee4bf0821b5d500bbc2085cd767e15082154731aa282084d95398f8082118f5164ac2083f11391d80880e034aa0ec220312cf51660880a9b0cab58220140d972d2) (wrB 120 13 34 0x208f9fa677d80823ca21624c8208eb325685308238fe1a9a68208dcda99c6808235763999a4208cef34e2ae082320a72b6a8208c17c51ef80822ebab5181c208b4753e68f0822b86ddd39c208a7dd61229) Kq
end
section
def ndc9:Trial:=⟨2303,17,9,17,[9,4,1]⟩
theorem ni3I:Taxed ndc9 224 94:=TaxSpeed.sound (wrL 224 [0x10406e3af15e044006589a0fe4e0b4051,0x10409a374a4384400d6c8a284b0050029,0x1040c66170150440181d10386f6052811] ++ arcRows 224 89 3 0x247acfd1accb08fe1e75ed70823f6295078fa08fcf79062ca823f198b0736b08fbd628aaba823ed1e1d9c9808faba49a934823e8b9c3110008d9a3fe07cc023e390f64ecc08f85d9fd5bbc235f61a61e4d08d7549be6f28235b48e0b4c408d6513f8f1ec235746ccf36a08d5539461a6423535b908ed708d45ba3a3fc8234f874ff7d308d3697647650234bca2e407c08d27d14e1ba822c8244cfd2708b19687a50b022c495cc203f08b0b5d655dfc22c11ec9d05308afdb083fec822bdbf62375208af062428ea022ba77af49c808ae37304145422b747c884c008ad6e321246c22b42fc2a0a908acab2e693fc22b12faf375808abee293f3a822ae479c5aee08ab37259c93c222b77941b08088a862577c7422278968d1b708898fa15bb582224f989a7d40888ee9d3767c2222814608d70888537eec85c22202093e9900887be430f7fc221dd761b2e208872ee42d7b0221ba595139e0886a55a7ac0c22198b09a0780886219b73ddc2217878f3b5e0885a3996fc5022159ae83b9308852b432153c2213c4c750590884b88306d78221204cd19680884021311c5c220f410836ae08839fbb96adc220dc1ec6aa60883427b97780220c56de4de40822ea2915e8c208aff267c6308229692209b82089b9ebd5ef0822477bda9b82088862f9d6d0821fca186a6c208762c9c2350821b5b3a47f02085cd21d1e00821546edbfd02084d978a93408211908a50902083f17ef4ff0820e054095bc22031354e56708805f813899822014114d679) (wrB 117 13 35 0x208fd533dc3a0823d7c96ca50208eeac5cb9c08239e053e7c4208e0713da4f082365f0b4454208d2a2207a508232f8c5a6a0208c53f0a2250822fad7c61d8208b847bed180822c7d17d948208abbbbbcb7) Kq
end
section
def ndd0:Trial:=⟨2453,9,10,12,[10,4,1]⟩
theorem ni3L:Taxed ndd0 168 69:=TaxSpeed.sound (wrL 168 [0x110036d76dad04100464af3ce240c8059,0x104089b216ce04400c299715888050029,0x1040b1059f8504401713da6aed4052811] ++ arcRows 168 64 3 0x82dae54087a420b56c2c4fb9082d08c088b8c20b2ddd5742f082c672a7d70820b05f833163082bc99921abc20adf151291d082b3013077b0222b935839e4082a9a9e07bb820a945ae398b088a093f2f85422270865a5cf08897bfaaaf2c2224db8d49930888f2d3ace502222bf2fd55a08886dcc535e0221fa9861fbe0887ac0eae64c221dbafe11c408873273e8748221bdcae81960886bce6585c8221a0e8e842508864b62ee0e02218508e510c0885dde4c7dd42216a29669ec08857464f913422150486a72208850eda499e022137635283b0884ad38ee88c2211f76d272008844f723b188221087edade80823f5744aabc208f2768308408235e6aeca10208cdc1fda1908231083714c0208bab6703320822c606fd014208a881bb9d408227ed50abe8208971b1c42208223ac7e6b642088678750a80821f9b441bd4208768e353c20821bb68cdde0208674f413da08217fade9044208517493e4f08212b8a2266c20844710fc710820f8778622c20837e697eed0820c722b5b842082bc179b9608809738ac50022011db7e8be) (wrB 121 12 35 0x824028e9f4d8208f911b77690823c66f788ec208ea4221ab508238c1210f6c208dbe3043fc0823537670770208cdf4421c108231c9ba0954208c0757b9650822e77f941e4208b3660814c) Kq
end
section
def ndd1:Trial:=⟨2000,20,9,50,[8,4,1]⟩
theorem ni3O:Taxed ndd1 230 95:=TaxSpeed.sound (wrL 230 [0x10403a0029e9044005c1cbd7e4a0a0049,0x410246bc95c81040915d6513f284400dcf5943ad605002a,0x4102edf638761040bb13ce65f2844017a94c1e910052812,0x44025ffa2c58073810,0x10402d459cfee094818,0x104034c4b165a0b5818,0x10103c85f7a020d6818,0x14104491c81820f7820,0x410714e6b5521041c4277c60f294104bc7f9365c0118822,0x4107d4f054a81041f407e022f284108fbd497bbb8139822,0x1042269b51a50410a1e545ca5ca15a829,0x104259702de68410b0d5802cfca17b829,0x10428dd1cf6f0410d09ad180bca19c829,0x1042c3d5c04a8410e1a01a917ca1bd831,0x1042fb8ffafa8410f3279d499ca1de831,0x10433512f8510411053705cabca1ff831,0x1043706fbf13041117d395b81ca220839,0x1043adb5f50804112b0228819ca241839,0x1043ecf3f11b84413ec73805bca262839,0x10442e36ce2804415326e173dca283841,0x1044718a7e0d84416824ea543ca2a4841,0x1044b6f9dcc884417dc4c5a23ca2c5841,0x1044fe8ec33e8441940998e25ca2e6849,0x10454852198c8441aaf641265ca307849,0x1045944be8ae0441c28d57efbca328849,0x1045e2836b588441dad137e85ca349851,0x104632ff1df80441f3c40167bca36a851,0x104685c4cdc38442318607817ca38b851,0x1046dad9a6d884424d40a73f7ca3ac859,0x104732424169044269b4873b3ca3cd859,0x10478c02adf5844286e3358d1ca3ee859,0x1047e81e809e8442a4ce16aa1ca40f861,0x10484698db968442c3766883fca430861,0x1048a77478bd8442e2dd4574dca451861,0x10490ab3b27504430303a6f73ca472869,0x104970588bb4044323ea682bbca493869,0x1049d864b76e84434592482f3ca4b4869,0x104a42d99f55044367fbec44bca4d5871,0x104aafb86a0184438b27e1d43ca4f6871,0x104b1f0200960443af16a0419ca517871,0x104b90b713dd0443d3c88a9e5ca538879,0x104c04d820f10443f93df1395ca559879,0x104c7b65757f84441f77130d3ca57a879,0x104cf45f33a3044446741f119ca59b881,0x104d6fc5556804546e3535707ca5bc881,0x104ded97b000045496ba68a2dca5dd881,0x104e6dd5f6a90454c003be747ca5fe889,0x104ef07fbd550454ea1130f3bca61f889,0x104f75947b0f84553b63705cbca640889,0x104ffd138c3184556802794fdca661891,0x105086fc345f0455956928e1bca682891,0x1051134da0578455c3975797bca6a3891,0x1051a206e79f8455f28cd5541ca6c4899,0x105233270e020456224969eb7ca6e5899,0x1052c6ad04ee845652ccd5af5ca706899,0x10535c97acbe84568416d1ec3ca7278a1,0x1053f4e5d5d68456b627115dfca7488a1,0x10548f9641b40456e8fd409b7ca7698a1,0x10552ca7a3e104571c9906789ca78a8a9,0x1055cc18a2d4845750fa04619ca7ab8a9,0x10566de7d8bd0457861fd6ad9ca7cc8a9,0x10571213d43d0457bc0a14ec7ca7ed8b1,0x1057b89b19158467f2b8522d1ca80e8b1,0x1058617c20c284682a2a1d3e5ca82f8b1,0x10590cb55b0b0468625f00ebfca8508b9,0x1059ba452e8404689b5684357ca8718b9,0x105a6a29f9098468d5102a815ca8928b9,0x105b1c62102e84690f8b73cc9ca8b38c1,0x105bd0ebc1a004694ac7dcd5fca8d48c1,0x105c87c55385046986c4df461ca8f58c1,0x105d40ed04d20469c381f1d4fca9168c9,0x105dfc610d9a846a00fe886c9ca9378c9,0x105eba1f9f56846a3f3a14479ca9588c9,0x105f7a26e528046a7e34040fdca9798d1,0x10603c750416847abdebc3f8fca99a8d1,0x106101081b48847afe60bdd97ca9bb8d1,0x1061c7de4437047b3f925941fca9dc8d9,0x106290f592dd047b817ffb935ca9fd8d9,0x10635c4c15e4847bc42908115caa1e8d9,0x106429dfd6ce847c078cdff6bcaa3f8e1,0x1064f9aeda19847c4baae284bcaa608e1,0x1065cbb71f61847c90826d13fcaa818e1,0x10669ff6a182847cf1b4ce1a5caaa28e9,0x61a7766b56b3847d3884c430bcaac38e9,0x61a84f1330a4047d800da2085caae48e9,0x61a929ec1c91848dc84ebcf91cab058f1,0x61aa06f40360848e114768a9dcab268f1,0x61aae628c9b1848e5af6f71afcab478f1,0x71ebc7884ff3048ea55cb8afbcab688f9,0x71ecab107275048ef077fc371cab898f9,0x71ed90bf0976848f3c480ef43cabaa8f9,0x71ee7891e937849f88cc3ca55cabcb901,0x71ef6286e204849fd603cf8b7cabec901]) (wrB 115 16 32 0x823c3ee54450208e9d67b16d08238b3053b5c208dbdc75ae00823541eb4d90208ce4dc800208231ebb3bdd4208c12ac74be0822eb06c9090208b4738d0090822b9014163c208a827f0912082288a9749c42089c4780926082259fd000c0208908c67485) Kq
end
section
def ndd2:Trial:=⟨210,37,9,27,[2,1,1]⟩
theorem ni3R:Taxed ndd2 85 41:=TaxSpeed.sound (wrL 85 [0x44002daaa992028018,0x41004c28ccf2031810,0x1010063942e9a052810,0x101007c86eec4073810,0x10403797657a9410095469a64a6094819] ++ arcRows 85 34 5 0x28c218de8cad4a30807643b6920c1eb4d1c63c828754f0680220a1bfa762bac8286aa411d8320a195f80dde48286077fc1d020a16e491ccec82856cd2cbc620a148a3c3ee08284da5d419220a1154084520828414022cc32080f5429a6148203981d96ad2080d74f86bd88203246de5c42080bb6b975548202b90049962080a198eebf4820255d7ecb9208089d6c85a88201faea79962080742070ba08201a81b3f702080606bd90448201448bd830202048fb2328880810518bf18202039fff2c902080cc8d7efc08202caa69bc820809a3799e7) (wrB 107 38 10 0x3122965ec589cc489f83f62693102662ba41e0c4093accb3f8310237a77491cc3888425e23c30e20ada32f54c387d46a67d430e1dfcb9fd0cc3872bb8cae930c1b6833ca60c3068a2e8c6430c18f0846e9cc305efe80fe130c16961b0d78c3055d00799330c14596174e4c284d1917dff30a123abb374cc2844db31da030a103a8465a0c283d17b439f30a0e590fbe30c2835cfd3a9530a0c96a41080c282f048e3cf3880af37876c0e2028b6993ed388096faed610e2022e646948388080b4bd1e4e201d935dc0638806c62afd88e2018bce2bcd388059fed9ab0c201460c2dbf3080497e1af3cc20107b5e100) Kq
end
section
def ndd4:Trial:=⟨210,30,11,29,[2,1,1]⟩
theorem ni3X:Taxed ndd4 115 50:=TaxSpeed.sound (wrL 115 [0x104017db235384400315820d2c6028019,0x1010059205ef0031810,0x10402bc85c05141006efd76d8d0052811,0x10403672811c1410086137e54c2073811,0x104041c27b56941009f84f9d2ba094819] ++ arcRows 115 43 5 0xc6905ae034d43183f0184bb58c58f289682b43143a4e17b9d8a50e01351cb729235c6a690c0a48ce4e90731290316be2cbd0a40bd3ddfedf2902d3e78ae44a38ace3e61d128e293f0ec4eca389d4330ebf28e256e454b30a308e5e3372828c21ccb55194a30803741ed828c1e5aef8bf4a3072d08c13228a1b197aa244a28662c150d830a16cde745bcc2855a069b4b30a140e2c6ce0c284b009fe3d30a117e164560c28411ffb10630a0f1de6d48cc2037ff4586b3080cedbe6a00c202f9ea9b3e3080aed8db7dcc2027fd6e2b7308091d010e88c20211990409308077b617b3ce20191e15ad3388059cb512f8c2013f20ddd530804669ce71ca080f6a635c22820357f639a48080b785ea3d) (wrB 110 37 10 0xc60a424a07bb298277e82b384a5897eb7e4db294247e4ea094a488c237e13f292219aa1b168a4080ce916f32901ed3f67d6ca4075ee9b42c28e1c2ac3ce58a386b856ea9728e199f7c5020a386194cd77928c17328e1f60a30581e661da28c14e4622840a304f23d0aa728c12b55b42aca2846a68a8d028a10a5d4ee3ca283ea7f088028a0eb6218308a2837293604328a0ce687967ca28302b5884f28a0b373e3314a2029af0d60728809a86750aca2023b4a6f16288083a07b2bca201e3bed17f28806ebfaeadca201943e304528805bde1b654a2014ca71f8d28804af085944a2010cbee9b8) Kq
end
section
def ndd5:Trial:=⟨271,20,13,36,[2,1,1]⟩
theorem ni30:Taxed ndd5 147 61:=TaxSpeed.sound (wrL 147 [0x10401ea9b2a10440035102f2eb2028019,0x10402b38c90a9440071b3644322031811,0x1040383e47ca141008d72a85106052811,0x104045ed43d294100aaa2d8a8f4073811,0x1040547042d614100caef7a52ea094819,0x104063ebba2a94100ee72bce4e40b5819,0x4040747ed3c104101d1ae2344e00d6819,0x10408643e95a944026e42af151e0f7821,0x41009950fdf218402c2d5bb2f1c118821,0x5100adb83e68184032040454b1c139821,0x5140c38884169c4038875e8fb1e15a829,0x6140dacdd2431c403f37fa89b1e17b829] ++ sameEnd 147 47 0x35d26bd08e6296d015342bc4ae826256d014328b37547a6256d01430f0cdb2e06216d0142f5c91a3086216d0132dce8ce6ec6216d0132c46c928f261d6d0132ac54ffba061d6d012294a2ad93461d6d01227d563233e61d6d012266702221061d6d011241c19beee61d6d01122c269511a61d6d011216f16e1d26196d01020222b25166196d0101edbaeb2ec6196d0101d9baa063a6196d00f1c62257b5a6196d00f200ce3c80c628a710f1eaab12b94628a2f0e1d50453a1c6249ed0e1bfda928786249ab0e1ab2e5fa186209690d1970047cd46209270d18350d43fc6208e50d170208a28e61c8a30c15d6fea45a61c8610c118f48bfb66156d00c109f422be86156d00b0fb612de4c6156d00b0ed3c065f86156d00b0df84fe3e66156d00a0c780edf8a6156d00a0bb343818c6156d00a0af52186366156d0090a3dac0f506156d009098ce575867156d00908e2cf23d07156d00809b95dbeaa7145490809009a415671450708084fb5b7cc7144c50707a6aadfba71448307070571c82271044107066bff434e7103ff0605da4439fe7103bd0605502cd9fe71037b0604cd9f99f671033905) (firstRun 115 (sameEnd 115 35 0x11cb22dcd85191d010111de14bb25191d0101365bf7592534b371012a1056f12530af50f11e01c1816528ab30f11230ab42c528a710f1069d864ce524a2f0e0fb48c279e5209ed0e0f032cd4585209ab0e0e55c11a605209690d0dac4f7dee51c9270d0d06de54ba51c8e50d0c6573c21641c8a30c0bc815b2564188610c0b2ec9d56e41881f0c0a9995989c4187dd0b0a087e1eee41879b0b097b88386e4187590b08f2b857b64147170a086e1285984146d50a07ed9a52804146930a077152c50a4146510906f93e456041460f0906855e84b04145cd090615b45fe041458b0805aa3fbcbe410549080542ff608a4105070804dff0be944104c50704810fbd9c4104830704265672564104410703cfbccd4e4103ff06037d383a804103bd06032ebb30aa41037b0602e434af1841033905029d8fa8904102f705) 11 3) Kq
end
section
def ndd8:Trial:=⟨278,29,11,27,[2,1,1]⟩
theorem ni39:Taxed ndd8 116 50:=TaxSpeed.sound (wrL 116 [0x10401b8d53a68440036598c30b6028019,0x440066829272031810,0x10100861424a6052810,0x10403e4a093b94100a557e9aee2073811,0x10404adcb3720410150c28f3cd6094819] ++ arcRows 116 43 5 0xa490c555770829240a3ec1e2ca40f8f5c40aa2903be1fae574a40e6467f24a28e374c7553e8a38d44a432e828e32e407118ca38c303b274e28c2ea955766ca30b27554b8e28c2a9cfed6eca30a2a193ea028c26bf998fa4a30938ab7b3328a2311b2b918a288532df6b228a1f93cc6270a28779bf9cb628a1c465b2464a286ac7b98eb28a17d275ecdca28599ce72e628a1507d9adb8a284ed170d80288126cc603d0a2044c465826288100155dd6ca203b75df77a2880dc5780caca2032e52ad6c2880bb8df01d8a202b10783b820809dae9de8882023f470604208082a84978ca201b7937fba208062bf907f8808160f0434f20204e54458f080811403629420203c39105e48080cfca9c2c) (wrB 111 36 11 0x2922a1cd1a048a40a234c23642902704a5e934a40960d049eb28e2409117d60a388a589771a28e212a8cf1c4a387f195489128c1e698c86d0a30745103a0028c1bc67fb920a306a015848a28c1941d0a8dca30602bef22828a16dbe348fca2856d24a09828a1495144114a284df5cad7120a126db763708284597ac27e20a1066158cf88283db8f757f20a0e7e69b14c820365a7690f2080cb6dcbbec8202f7ca14b02080b0f7fcb34820291f80f74208098844185482023428aaca2080820efa2c88201de469a7720806d90d71308201902b56ab20805afd8051882014998dde8) Kq
end
section
def nde0:Trial:=⟨310,26,12,30,[2,1,1]⟩
theorem ni4f:Taxed nde0 159 68:=TaxSpeed.sound (wrL 159 [0x1040221c374f8440039609948b6028019,0x1040300e32b4944007b7766952c031811,0x10403e7c3edf941009901bfe50e052811,0x10404d9ceefb14100b8684c3cfc073811,0x10405d9dc47a94100d9eb8326f0094819,0x10406ea5f66494101fc5fd8e5300b5819,0x104080d743ca1410245fcab8d280d6819,0x4040944e6df5141029731e02d240f7821,0x5040a923addf98102ec39b5c320118821,0x6100bf6b31c4184034ce26ba920139821,0x7140d7359e9e98403b3d219192015a829,0x8140f0908ea19c404267222792217b829,0x61411e8b6b31a040515d219ad2e19c829,0x61413cad9263a0405a4592653301bd831,0x71815c88de7b244063c47d26b321de831,0x71817e23b98528406ddeba433341ff831,0x71c1a1833587ac407898c22cb36220839,0x71c1c6ab461fb04083f6bba8d38241839,0x81c1ed9ef0c5b0408ffc884113a262839] ++ sameEnd 159 47 0x480ec5572a6258b01746123407586258b017441c26a8166218b016422ca75f006218b0164043c03d0c6218b0163e617b3e806218b0153c85e24acc6218b0153ab0ff347c61d8b01538e2dbb90861d8b014371b8180aa61d8b014355afa1e2461d8b0143cdf47c086648e0d133adeaedc9263cdcb1338e642c10a634d891336f60e4e68634d4712350e1c49a8630d0512332e775b8862ccc31231572a0fc6628c81112e63a0b882628c3f112ca7230a88628bfd112af2ed3bc2624bbb102947092ddc624b791027a380a12c624b371026085d32fa620af50f2475a85b7a620ab30f22eb6b6b7c620a710f2169af89b061ca2f0e1ff07daf8861c9ed0e1e7fdea58461c9ab0e1d17dafeec61c9690d1bb87b14d261c9270d1a61c700326188e50d1913c693147188a30c17ce8150767188610c1691fe62c871881f0c155e4490b07187dd0b14335a2fbc71879b0b13114514a27147590b11f80a80807147170a10093949ba9146d50a0f0d16427a9146930a0e198176ba914651090d2e7d8adea1460f090c4c0c13b8b145cd090b722d654ac1458b080aa0e0572ad1454908085981d3e4e198b008) (wrB 112 34 12 0x290293d73000ca409ec1cd2e628e262aaebd7883892b0d118520e2335128f3c83887155fe3e20c205d1295a48307bf14096a20c1da31e124c8307146259f020c1b079ece4c8306715aa08a20a188af84a408285d614db4b20a162d86a498828542a7039620a13ef9d1b1c8284b7249e8820a11d18401788284339e248a20a0fd375f7788203b820302e2080df59c140c820344b25e672080c38089d688202d955c1902080a9aafc03c82027602be25208091d5d88a822021aa61b8008807bfa82ce82201c71d06d30880680dd922c22017b2fc124) Kq
end
section
def nde1:Trial:=⟨1000,25,9,50,[5,3,1]⟩
theorem ni4i:Taxed nde1 205 88:=TaxSpeed.sound (wrL 205 [0x104045824f808440054079e327a064031,0x1040616c2daf84400bd519a8b1003c021,0x10407dae0160104014ae81d9b96052811,0x10409a80c656944018e395cd382073811,0x1040b811f00494101ccf191ef6a094819,0x1040d689a620141020d4efcc3580b5819,0x1040f60c79aa9410251bdafaf4c0d6819,0x104116bbf4db14102984e7e29420f7821,0x104138b6d40794102e4bb5d593c118821,0x1410669a39144139820,0x14107179a1ad215a828,0x1041a777925114107c11188dd9617b829] ++ sameEnd 205 74 0xa075308a6a725fe01e9d186a5872725fe01d99c41096ac721fe01d96782d6550721fe01d9208eaa05e825fe01c8ed43015a0825fe01ca4a7c7615c84147f1ca0f443eba883d43d1b9d4ae250ce8393fb1b99abade9e27353b91b9616b1f9267313771a928bf9a9c27313351a8f0b900f4a72d2f31a8b9580255c72d2b1198829d4cf1472926f1984c898d68c72922d198171d6ec387291eb187e2599a6487251a9187ae3eb7fe07251671877acd6d85c72512517748065f25a7210e317715ea2f2d07210a1176e4797dff072105f166b3b4ea00272101d166839d0f80c720fdb166543288a6c71cf991562575ed53a71cf57155f767d309471cf15155ca08ccca461ced31459d596af8c61ce91145715a3b2fe61ce4f145460bc81b061ce0d1351b6e99474618dcb134f18332f0c618d89134c84a15ca0618d471249fc3bebdc618d0512477f0a6a94618cc312450d1420f6618c811140e1e398cc718c3f113e940e9c3e718bfd113c514d7876718bbb103a19a642bc718b791037ed1eb05a614b371035cbbc0e00614af50f33b5833638614ab30f31aa7886ae614a710f2faa9fd42e614a2f0e2db5fc5d346149ed0e2bcc90bade6149ab0e29ee5ed0026149690d281b67b6386149270d2653aba8926148e50d249729ebaa6148a30c22e5e0b2cc6148610c213fcd01ce61081f0c1fa4ea8b246107dd0b1e153389de61079b0b1c90a096f86107590b1b172879866107170a182310578e7106d50a16d048344e7106930a158819034a71065109144a72a73a71060f091317421b3e7105cd0911ee71198261058b0810cfe5b7d6610549080fbb81f9ba610507080eb12357806104c5070db0a23a1c610483070cb9d16c0c610441070bcc7d7fb05103ff060ae86c2c5c5103bd060a0d5ba40051037b06093b01e42251033905) (wrB 113 26 22 0x8a334ac655dc228c67dc6e0808a2ffb0fe204220b976ade080882cc74e89e0220ace00a22608829afd03dac220a0bafeff708826b4d8676c22095088304b08823d69e805822089c959bc608821154c5d802207efe0c3c30881e70fc266022074a6e03d30881be9b5e6b02206ac3cd81e088197f6cab482206154714730881731fb199c2205857ff7e708815011f71942204fcd3195308812ec76ecc4208478fff6c7) Kq
end
section
def nde2:Trial:=⟨322,23,12,20,[2,1,1]⟩
theorem ni4l:Taxed nde2 167 68:=TaxSpeed.sound (wrL 167 [0x104023a221c1844003825b862a8028019,0x104032343f0b144007f7b236534031811,0x10404149757a941009d95587914052811,0x1040511b5715841014aa0902100073811,0x104061d9eb8b14101c5af0c8144094819,0x104073ae948b941020c6d42a3380b5819,0x104086bce98d941025879add7300d6819,0x50409b23391814102a970ab352a0f7821,0x6040b0fb06199840300ae079326118821,0x7100c8598e141840363ac2ccf26139821,0x1c60385414d488140df6de8ef5298403cd0d57c32615a82a,0x20703efb68e7a9140f8ab8fb6d21c404423fe4cf2817b82a,0x71412c1d97662040536d265ef3419c829,0x81414bc25724a0405c14e1cb3341bd831,0x91816d387aa9246056b1dec7538c1c031,0xa1819086c4b728605f6ff4b793ac30031,0xb1c1b5b290112c6068b79281d3cc44039,0xb1c1dcc00c373060728c4bd393ec58039,0xc20205b2702db4607cf177eff40c6c039,0xc202308c24b0b46087ea3af1d42c80041,0xb2425d4ee718b86093798db8744c94041,0xb2428bfbe61bc050bc358e6d7462c5841,0xb242bc93d97c4050cb4381ce7482e6849,0xa282ef171582c860bac83275b4cce4049] ++ sameEnd 167 42 0x4bf74ddf3c7299f01749dd571c467299f01747ca5a2ac47259f01645be60f67e7259f01643b97557d67259f01641bba113ae7219f0153fc4eddb4c7219f0153dd5654c367219f0153bed10f0087219f0143a0bfa3c3e7219f01438322a91f071d9f014365fab3d9471d9f013349485769a71d9f01332d0c25f1071d9f01331146b032661d9f0122f5f8858a661d9f01235e02b4970734cc31233eec82600730c811130d2d570dc730c3f112efddbee1472cbfd112d31ae555472cbbb102b6e565ace728b791029b3dd922e728b371028024d6cc2724af50f2659af3766724ab30f24ba0c181a720a710f23236d0b2c720a2f0e2195dadffc7209ed0e20115e352471c9ab0e1e95ff741471c9690d1d23c6cbd271c9270d1bbabc2af271c8e50d165a898ec27199f00c1537f581428199f00c141d3d536c8199f00c130a669cbc8199f00b11ff7692e28199f00b10fc71fbe68199f00b10015d1da49199f00a0e488cc4acd199f00a0d677c9206e199f00a0c8e166c032199f009) (wrB 114 34 12 0x2922a18c18b20a48a20e3c4c829026f5c59120a4095bdcf15128e23f0a8289483889e5c3a6820e2109dbe8608387e87dac6c20c1e41ce79d483073a5c059020c1b98e7f6608306941086c520c190f8a0cfc8305f5b2b44120a16a60edb1c82855f57ffb320a145cc75d108284d11353d620a1233f94ecc82844af475dc20a102bdc46508283cd072c772080e4495bb6c82035752162a2080c7e3393a08202e9d50ffb2080ad8a4a2dc82028487034b2080953ae63b022022752e53b08807eedef9482201d213a6fa08806a97a6a2c2201848ed253) Kq
end
section
def nde3:Trial:=⟨325,34,10,27,[2,1,1]⟩
theorem ni4o:Taxed nde3 91 45:=TaxSpeed.sound (wrL 91 [0x44003abe28d8028018] ++ arcRows 91 42 1 0x20a2c38c6efb4828aa1a3343c20a28dc4ea9488289ce889bbf08a25a01d79c0228903951e9408a2284db7094228840f1681408a1f8b25842c228786c32fa90881cb38c08d42206d52cc7a108819fe90a76422062c4c872c088176ca3aafc22058c3c03dc08813cad70d242204aba79353088119b07b18022042405f07a0880f8dd0c3c82203a50c9ba10880da339959422032eb7f1730880bdb1ad4702202c0f717ae0880a3511386022025ba831f508208b06c4f702081fe9388e4082074c18cde4208189ffb82c0820592a78fb420814115a071082047cba53282080fedd33a6082038019ddf02080c28ba290082029725390820804ed26bb508200fdde58bc208030ce4819) (wrB 108 34 13 0x28c296de9f0a0a309fa7e2b8728c266cd48d0ca3093da339e420c238730cee8830887b3c21e20c20bd760a2c8307d8ccfda120a1e101697c08287310ad69e20a1b7f7f472c82869087bebf20a190c169f188285f75c77b320a16b63bdc048285659fc87f20a147e4595a48284db6618e720812647feb20820458c0e95f20810692a09848203ddbe1a892080e8c72cf8082036a66f2582080cce743a508202febec6652080b2f2d2b3482029ac12b0308809ae78f08422023e5f7d01088084c03d7402201e97d92f208807073beb0820819bed5df7) Kq
end
section
def nde5:Trial:=⟨340,26,12,52,[2,1,1]⟩
theorem ni4u:Taxed nde5 169 68:=TaxSpeed.sound (wrL 169 [0x104024d4f7f5844003a094068aa028019,0x104033dfd6ab944008350bde336031811,0x1040436c343394100a242f26d16052811,0x104053b3b1ca14100c2b5fe4d02073811,0x104064e6687f14100e4d6c896f4094819,0x4040772de990141010a85b4ceec0b5819,0x60408aae1cfa1410134745ed6e80d6819,0x41027e16f4f460409c909b2ed2181016086e584e40f7822,0x14402d73b314c6040b0353db2d0841029bd4f3d0e4118822,0x18603367c455c8040ccce1fcbd418403702f40b924139822,0x1c6039c226d188100e33d7a05d298403d9d741cb2415a82a,0x28704086907c69140fca47bb5d21c4044f37d21d2617b82a,0x9141335d6dc99c40545ded3ab3219c829,0x1c7054e13033a914152075675d420405d762b403341bd832,0x20805d601480ca18173d2ab80d424406724f0237361de832,0x28906655d3dc8a1819594a70053a46060364c89938c1c032,0x2ca06fc3dd2b4b1c1badee4a453a860697886e3b3ac3003a,0x30b079ab51f4cc1c1e2081490d3ac6073464737f3cc4403a,0x34b0840d133d6c1c20b13bb14d3b0607da2f74db3ec5803a,0x34d08ee9cc42ef20238d5eb39d434608891cc6d540c6c042,0x38e09a41fb6a2e20265f23d85543850ae97e011b422a4842,0x122429857e6993c50bcdee176d442c5841,0xf242c998025b3c50cbdc6c9a5462e6849,0xe282fcc8be59c860bb3b011e14acd0049,0xd2c331ea3fa14860c943d8af54cce4049,0xc2c368fc60acd050fe977d5ad4e349851] ++ sameEnd 169 40 0x4d0d323728725a40174aebd17cee725a401748d187d3f6725a401646be5f1796721a401644b2610fc8721a401642ad977116721a401540b00bdc6e721a40153eb9c7defc721a40153ccad4f1f271da40143ae33c7a4e71da4014390307c88a71da4014372a40185471da40133ee5992b4e73cdcb133cc9d2ff08734d89133ab6ee2ebc730d471238acf53596730d051236abf2731a72ccc31234b3f02a30728c8111318bdb66a0728c3f112fb0aa475a728bfd112dde657034724bbb102c15167d04724b79102a54c6e7ea724b3710289d800754720af50f26ef4b0bb2720ab30f254a30fcce720a710f23ae3ab6c671ca2f0e221b70e67271c9ed0e2091dc054c81c9ab0e1f1184549881c9690d1d9a71d7ca81c9270d1c2cac4df88188e50d1ac83b2a2e8188a30c196d258a628188610c181b722ce091881f0c135c0086b8919a400b124d8d98d6919a400b145ee25f74a147590b1048b8b1e2a19a400a0e87faf34b819a400a) (wrB 112 33 13 0xa40a6264240728e27fc249240a3899d7c650b20e24f706519c8388dfdc4ebb20c220f407160830829a070b320c1f4542a48c83077ae40b6c20c1c997710408306d3c0e45b20a1a0c4180908286344f0b2d20a179dfe587482859ca48afb20a154f01246882850cd5005720a131f92ae54828484f10a4e20a110fee64548204050588da2080f203ed2e482038d1a961d2080d5098db7c82031d3221292080ba0f532902202b54608ac0880a11278bd8220255458a5808808a0d2b4882201fd11d2a0088074f58bd8c2201ac79740b) Kq
end
section
def nde6:Trial:=⟨342,34,10,41,[2,1,1]⟩
theorem ni4x:Taxed nde6 142 65:=TaxSpeed.sound (wrL 142 [0x104021d53943044003b940ae2b2028019,0x144007dd93116031810,0x10403dbd3a25141009b10fe3afe052811,0x10404c72738194100b9e0cbdeec073811,0x10405bde03ac94100da7f4a82e0094819,0x10406c21331e14100fc235fc8d60b5819,0x10407d5926d89410122ca38bed20d6819,0x40408f9f3aaf841022dfb5f1ece0f7821,0x1040a3094a2794102e575da090c118821,0x1040b7a9fcd6941033e4039d30a139821,0x5040cd91182218103a002ee790a15a829,0x5140e4cbd31d984040cd16f2b0c17b829,0x5141100bc9a11c404f651c0111819c829,0x51412b7fc59a1c4057625823f181bd831,0x5141486d9692a040604d876451a1de831] ++ arcRows 142 48 15 0x31c8b210c0c28c6a1cb0b68403188344a0eac0c59fda9f99fa3167b9dde5b4cc51df7b632eb314742d85832cc49c227f03a73126cf453bcacc49a5b28e73c31065f3027ed4c418a1e1bc0d3105f2a473bd4c416f6d659ec30e589ad332d0c394d3f53cce30e503e23dc7cc3934eb2635d30e4a45da3c7cc391d7da737f30e44878bcff8c3106f94dd4030c3f03d38e80c30f1607a17a30c39bb4654f8c30dcb571f3230c34ae71fb60c30c8fa5cfe830a2fdddc1b40c28b6313ec9f30a2b4a006910c28a45bef30130a26f34e77b8c28937c0fe6030a22da26abf8c288392fe34c38a1d592a06c90286e5d3975140a19e4653af10206101c68cc40816ab742f310205495aa9cb40813ae4f883d220491865caa48810ecba7d052203e887d9a14880e662ea3c922034e31cfdf) (wrB 108 34 13 0x28c2999494b28a30a05461c6728c2697b39258a309484a7aca20c23b18a6e7083089238efff20c20e74431308307e32e6f2720a1e395200f882873b468ecc20a1ba81f3fa882869a9b5c9820a193410bdd482860145222420a16dd83a8f082856f5a15c820a14a4cc1cb48284e4edf06f208128a3336d4820462115ee2208108df480a88203e6d141722080eb03a712482037335a83d2080cf119b53422030740742b0880b508ad0042202a2eb7d4d08809ce61860c220246261702088086a4163f42201f0d1c2ef08807238e9d602081a2bde191) Kq
end
section
def ndf0:Trial:=⟨354,34,10,33,[2,1,1]⟩
theorem ni4J:Taxed ndf0 147 65:=TaxSpeed.sound (wrL 147 [0x104023068ce7844003d4be984b6028019,0x104031454cc39440081d2921124031811,0x10403fe9a462941009f9200a904052811,0x10404f2336ae94100bf6ca234f2073811,0x10405f19a0ac14100e008d12ae4094819,0x10406fef699c1410103f51972dc0b5819,0x104081c2d12f141025a2276131e0d6819,0x104094ae2c6194102a8c08329180f7821,0x1040a8c8307c14102fd1bce6b14118821,0x1040be2441d91810358c904bd12139821,0x5040d4d2c85698103b8f75a3f1015a829,0x5100ece1861298404285863c51217b829,0x514119aa0d799c40516ff6a391e19c829,0x514136199bbf9c405a0faf343201bd831,0x514154112f8c204062ba8bdc7201de831,0x61817397e2bca4605c6c2fc8524b54031,0x618194b37ca9a44076a99894b24220839] ++ arcRows 147 46 17 0x3189078da644cc5a3169e32fd316884a182a2cc52111f423f63148053b9d484c51f1b7ae57431278967d36ecc49d336177ed31271131c7be8c41b59d5ee8431069ca4e0a48c4198f05673631062bcc46094c397d31c003b30e5beb2de3d4c3959b1b90dd30e533c05495cc39406a644f830e4d083d874cc39281418da230c4711065ea0c3110b14385f30c4156f83fccc30fa443a48230c3bdaa58074c30e4cf38e6930c369c9967d0c30d0545c90e30a319d56e88cc28bcd59df8330a2cdd56e9c4c28aa54c955e30a285d05f4cce2898d37396638a241cc10b14e288852eb89240a1e6830f6610287256cb39440a1ad2bef201220647d5f02b488177b7d1ba1220579cafef248814625df2dd4204bb42251950811871cc26142040c217605) (wrB 108 34 13 0x28c29b7cbce54830a0cdb577120c26b5da0f2483094fc842f220c23cf512fe88308999e41cd20a2104a6c8d08287ea7a14ad20a1e564b246882874277163120a1bc4a89ef08286a1af0c8c20a195022d06482860839ebcc20a16f9156f508285762d838520a14bfd2d4788204eb9d10e920812a4a1fe4082046898ab9408810a7bbe6c42203ed2c800e0880ec947f0142203795fc64a0880d095714c022030d335cc20880b67dd71982202a89fe9ab08809e4a99fa422024b935c5b088087f5939142201f5eda2e2088073749d3702081a77c671c) Kq
end
section
def ndf1:Trial:=⟨356,27,12,55,[2,1,1]⟩
theorem ni4M:Taxed ndf1 152 61:=TaxSpeed.sound (wrL 152 [0x104023b8ceaf844003bbbd4daac028019,0x1040084eb07f6031810,0x10404136336814100a7b0f7f71c052811,0x104050c6ac8b14100c9510bdf08073811,0x1040611ce48d14100ecab6d96fa094819,0x1040725cdb9f1410113a57936f20b5819,0x104084a60d14141013d4a4346ec0d6819,0x10409813d0c0181016c75509aea0f7821,0x4040acbdabdb84102af43b808e8118821,0x1040c2b7a6a3184038a6db4592a139821,0x4040da12a7dc18403f6b9fa0d2a15a829,0x5140f2dcd2551c4046edd618f2c17b829] ++ arcRows 152 47 12 0xc921376c2cea32080d14af244c71f34fc96f031a78e5bdc438c61d41b0f18331671371ac0e4c51b5db6361e29469c613f320a51989386e0a2926293578e08a497c462a6043125961c8c6e8c41584b5889231052d386c068c413e8fb936e3104c842027c8c3925d0bd62e30e46742e9218c390e10c09b130e40a44603f8c38f75206a5230c3b14f41f58c30e196b7b4130c35c6bf0aecc30cce0db53830c30ba23f8e8c30b932518e630a2bef9528e0c28a68cc9a4830a276777316cc2894f1b559630a23221d4830c287d62ceec430a1d75e3c1e4c286e8cecccc30a19e0bc674cc2860b99cdda30a168c389124c2053e8a7d57388137830ddece204818f817238810a43c8df0e203d4843e483080e0f97f7c0c20337293f2b3080bb900943cc202a9199dcb) (wrB 112 33 13 0x838a6c7c031520e282448c2588389a776501a20e251eb025288308e9b6f05820c22366a13e88308335a313f20c1f6be520ec8307847b047920c1cbf8a18c08286dd32d13720a1a31bb2a7c82863d9935f620a17c2d2c8448285a5c3b56520a15732226ec828515c5473e20a1342ef3afc82848dadc306208113272045482040d8917292080f41d0e8fc2203955e39f10880d711bc9502203252dbb910880bc0455bbc2202bcefd8d00880a2f1a3d7022025c91e55c08808bd350394220203f2dd6d0880769ee83f02201b2deec56) Kq
end
section
def ndf3:Trial:=⟨382,25,12,108,[2,1,1]⟩
theorem ni4S:Taxed ndf3 102 42:=TaxSpeed.sound (wrL 102 [0x10401e40258a0440036831bd086028019] ++ arcRows 102 39 1 0x830b242d60f920c2abd3c325c830a3cdac3d020c2733540db082895f42169208a23d0984b4822888b84d3a308a209587d4b82287c1c0ce6208a1d8291a8b42287020f7fb408a1a9811a5bc22864c851b0008a1677abd60422054d68225f08813fd7725042204b3cc2b4508811aacb94d422042410da180880f7f906af422039e29c9c70880d7b77efdc220321fb94420880b9df06db02202af5792e808809e6110b58220245f683350820852820250a2011433aaa128803de3b7e34a200dc9c37b4208030d34b9cc8080ab8fe46420202553a70408080806f341020201b34a931820805a548390082012329e1d0220038034016) (wrB 113 33 13 0xa48a9463b4ff29028bf8348b0a409cd3132ff28e25b161bec8a3890d5a0c2528e22c0e5dafca38854fa072928c1fee7bf348a307a42b7d3f20c1d3a8a48608306fb0726e720c1aa5701a20828659a3d82920a182f846f8c8285c01626c120a15d91478c482852e6ff2bd20a13a26167d48284a4bfc76020a118b9d916082842310069c2080f94e895908203a965ccc62080dbe4a3c8c820337bf74522080c07ab98f42202ce129a970880a70cde54822026c497f7508808f93e780c2202123f949c08807a0471ec42201bfbd122c) Kq
end
section
def ndf6:Trial:=⟨450,14,14,50,[3,1,1]⟩
theorem ni41:Taxed ndf6 168 71:=TaxSpeed.sound (wrL 168 [0x10402a394dcb844004dc379b2e603c021,0x10403b59a7d88440099eb68f944031811,0x10400ccb4ac68052810,0x10405f15bd1a14100fb4d42a746073811,0x10407212d68314101280069cb36094819,0x10408604c8c89410157354af52a0b5819,0x10409b0dd957944018c06667d240d6819,0x1040b14c35c598401c5335349200f7821,0x1040c8da3a248410357f235b91e118821] ++ sameEnd 168 60 0x53e2fb584062da181851afd8cfd0629a18184f839fb876625a18174d5e5a1898625a18174b4011e1d6625a18174928d0f0ee621a18164718a10d7c621a1816450f8be9c4621a1816430d9b226c61da18154112d83e2851da18153f1f4cad5e51da18153d3301c9b451da18143b4e00d59e51da1814397052fbca519a1814379a014e7e519a181335cb14c6e8519a18133403964448519a181332438e8b08519a1812308b0643a8519a18122eda05f998519a18122d309619d2519a18112a7ac7c040519a181128e9a50244519a18112760015c46515a181025dde49776515a18102463565720515a181022f05e15f8515a180f2185032306515a180f20214c9e28515a180f1ec54173fa515a180e1d70e85940515a180e1c2447c586515a180e1adf65ecfa515a180d19a248b964515a180d186cf5c1e4515a180d173f724188515a180c1619c30c48515a180c14fbec8254515a180c13e5f28140515a180b12d7d852ca515a180b11d1a098cc515a180b10d34d35c0515a180a0f01fe19f6515a180a0e1deee078515a180a0d4179d4da515a18090c6c9db28e515a18090db3f239ec5145cd090ccadad0ca51458b080beaa9846a514549080b1354d9bc510507080a44d0714e5104c507097f0c8a385104830708c1f56ff851044107080d72d03c5103ff06076166f62e5103bd0606bdade8b651037b0606221c6a4e4103390505297dfe565102f70504a5910d725102b5050428e9c87041027304) (wrB 118 31 14 0x840acab2e9fe210298b765df08389fcfa952620e266434d3d083893718b12920e235c80ab2883087926a7c608c2074bc43a02307c33c2f7e08c1dad42aa942307156f043408a1b066654dc22866fd289e608a18806f74142285d277529b08a161b99c77c22853d6a7e3f08a13d811bdac2284b0b4e82708811b5f0af3822042c5a124b0880fb537e93c2203b056b9940880dd5ca2b7822033c9ef9850880c176328b82202d11be0840880a798c867022026da852d708808fb8fd4642202120d1c52) Kq
end
section
def ndg0:Trial:=⟨600,24,11,25,[3,1,1]⟩
theorem ni5d:Taxed ndg0 210 90:=TaxSpeed.sound (wrL 210 [0x1040368827c304400502d3a18b803c021,0x10404c9c3e6604400aae327652e031811,0x10406332858094400f3f5ede36a052811,0x10407a8cbefa94101225cba7b4e073811,0x104092e18d16841024eb17b253a094819,0x1040ac6111a9941031724a631900b5819,0x1040c736264e141037f1c8c71820d6819,0x1040e386d16014103f04fc33d7a0f7821,0x1041017492ab94104641d400372118821,0x1041211cb00e94104dea428d96c139821,0x504142988a6d14105667114ed6a15a829,0x604165fdf96698405f460f2c76817b829,0x5041a9299e0b984073e9b0d237619c829,0x6041d2dabf9198407f7d1361f781bd831,0x7041feb40b9d1c408bb91736b7a1de831,0x70422cc20f2a204098a41ca6b7c1ff831,0x81425d0f653320608d05a58977eed8039,0x91428fa4f84e2440b3ea0828d7e241839,0xb182c48a3d262440c2f1f24df80262839,0xc182fbc565fea860b2be2615d82f00041,0x28a0cd56e3eb8c183323a65f668ac60c0ccd7c1384f14042,0x2cb0dc543a26ae1c36de88dca68ac60cf887fdaf86f28042,0x30b0ebea34968d1c3a842dbf5e83060def47eee188f3c04a,0x34c0fc197fa46e1c3e8643853e8344118b1455d98830784a,0x38c10ce2a1eaee2042ae63b056834512c731a45f8a32884a,0x3cd11e46017eaf2046fca7dc6e83851410eb27638c349852,0x3cf13043e86f52244bc10f39d68bc5156876239d8e36a852,0x920554be978740518d50633139e38b851,0x9245a50c4c6c4851a667cba81a03ac859,0x9245f7ddbf5cc851c07601593a23cd859] ++ sameEnd 210 58 0xa88fc2f58c7320a81ea50b591bfa72e0a81ea18f93fa0072e0a81e9e1c7dde4c72a0a81d9ab221082872a0a81d975087a78472a0a81d92d3c7644a82e0a81c8f8a104de082e0a81c8c492a451282a0a81c89111f2a5082a0a81b85e1f8ceac82a0a81b82bbc0f3d68260a81b7f9e814c068260a81a7c8a4379ee8260a81a797f11109c8260a81a767cf393668220a8197383f475c48220a81970941d1b308220a8196dad76d6f68220a8186ad00aec108220a81867fbe28ce28220a818774e2b864e84112517740e5aac8083d0e31770d995f2e68390a1176dafe7e00a83505f166a915ae52483101d16677df95d8c830fdb166475cd8e2e82cf99156178e1a4e482cf57155e873fb7c0828f15155ba0f1c43a828ed31458c601ae46824e911455f6793f58824e4f145332622536824e0d135079c5f0b8824dcb134dccae1452820d89134b2b23e27a820d47124895308bd4820d0512460add1d20820cc312438c327cf681cc81113f7b580fd491cc3f113d21b3575491cbfd113ad39112f091cbbb103890f964dc91cb79103659f43c3a91cb3710342e8950a4a1caf50f320ec01d10a18ab30f2ffa9fda06a18a710f26f85c88f6a1a0a80e2548dfbceea1a0a80e23a3578066b1a0a80e2207c8d0e4b1a0a80d2076384dfac1a0a80d1eeeaa2e12c1a0a80d1d7122318ed1a0a80c1bfda393d4e1a0a80c1a9430fa1cf1a0a80c1934cc5f6b21a0a80b) (wrB 113 30 17 0x8c2e02c49cf4228b197fa01508a2ad0633890228a507ff70708a27bae113e822898ec4c52608a24c2a196e82288d465f3cc08a21e80063b822882179587d08a1f2b50326c2287761262c20881c8cd95fb82206d241b44e0881a0cd819ac220636149db108817ab7a11442205a194785f0881568db906c220514c5d544088134503cdac22048fa77515088113fe04e9822041230fddf0880f593f239822039c515fb20880d90c7c30c22032decda0d0880be5f24c502202c6da9531) Kq
end
section
def ndg3:Trial:=⟨750,27,11,80,[4,1,1]⟩
theorem ni5m:Taxed ndg3 182 75:=TaxSpeed.sound (wrL 182 [0x104038b6e1890440062fb2fcce0050029,0x10404f8b7e4804400ba2626b720031811,0x1040110330c6c052810,0x10407e731f6e141014f421e0b68073811,0x104096e49b111410185612ebd52094819,0x1040b032a7c914101bf46ba81440b5819,0x1040ca7f182394101fa9a69c9380d6819,0x1040e5e8a72d141023c9412b5320f7821,0x1041028b2b2894102808497e72c118821,0x1041207fb88914102c96a057928139821,0x10413fdcc4a718403188c4a372615a829] ++ arcRows 182 62 11 0x31af382ee9d0cc63b62558a35316e7a18b37f0c5b872e9314f314dc07b99834c5359578110d314d0b62f2770a4b2ca2f1a76292c5ad9dfc00a4b0113a656a290baeeb4b448a42d6ac5265c290b07a1e48dca42ad6f9a19828ea65081d3a8a3a856011b6828e9c72824998a3a5e803c48528e92e0be2350a3a38d28a1d028e899bcef134a32145956e3d28c80a448d544a31f116e757628c77fab9dc78a31c30572bb128c6cb5669df8a31a2f31bb1b28c64d78cb770a3184171a23e28c5d47824b28a29667334e9028a5605b3d4aca294a090725228a4f1281e30ca292ed9f7c9928a486e3eb348a2914e72ec0d28a42192b2104a28fc318716828a3c1372bb74a28e4b97d35728a365d26bd04a20ce7f1813728830f63791b8a20b981cbcbd2882955aca310a209c0f64fea28824c4f9ecbca208a63ec1a0288207fc42feca2079e4deca22881c8531c944a206a8e1f52028818d40774e4a205c59d6303288156a8d216ca204f3ff8ad128812466c3c60a204335b46252020f6487343ca0833fb2f4b8) (wrB 112 28 19 0x8a2f0365be90228b59fdb44608a2bd38b3074228a918bb64a08a28bfed45702289d034594908825c8e594802209160ce48808822eec473b022086328265a0882031cfa0302207b796148b0881d9240959422071363566b0881b104281b822067698b36308818abefbfa82205e13a602a08816654ebf942205534723c1088143c4e3ec82204ccb74c6d0881230c0af8c22044d7b6ca2088104256b0982203d57ad7fb0880e709876fc20836491d9fe) Kq
end
section
def ndg5:Trial:=⟨1250,24,9,40,[5,3,1]⟩
theorem ni5s:Taxed ndg5 190 80:=TaxSpeed.sound (wrL 190 [0x10404ac96b5e84400584d9d786c064031,0x104068bbf2d404400cd0febf90003c021,0x44016463e7fa052810,0x10401b728d6a8073810,0x101020cb4f538094818,0x101026596b6ec0b5818,0x10410599d24794102be20e7af780d6819,0x10412760c7ce941030fafc40d6c0f7821] ++ arcRows 190 70 8 0x932749c9923c24c82827c6f20911a09d481542444e16013570910d13b8cf942441ad2506e6091006828076c23be8ba28a7608ef407cfd8a423bb7d0389a708ee7f359e17823b88171e3df08edc2b6b6cf423b599165a5708cd0b0a524542332c4187a9408cc583a2b0e82330029e84b208cbaa4fa4b6c232d54cd4c8d08cb0153c3528232abac814cd08ca5d4f215e0232834b0629008a9be49e397022a5c2a5c80d08a9244baa5b822a364c5a46308a88f5b8008022a11b2ad61c08a7c6ad42e70229e0910f59f08a73f1be48d0229bf4d33b8008a6bc8f835fc2299f4b1e0da08a63f0c114e8229808ba7af808a5c6945b0ac221630f5a4fa08855329d2c7822146d66147e0884e4cc4f34c2212be077a3308847b79bc1b0221122cd23110884172db9860220f9ba04ce90883b7e125efc220e285e1f2d08835d898f6cc220bfcc790550882d72649fd4220ac11b131208828a90c210c22099805438d08824295185c822088121372f0881ff16aa08422077bed78800881bff1076b8208687c68c72082184f6816e02085a3e0e26c08214dee97de02084cf426ac3082104960f7b82083b760d4220820d7e3067dc20830aa8be27) (wrB 113 23 25 0x220d5c48c58708233c0a27654220c85bde2e908230742b5334208bb61188060822d434f9194208aed53a2200822a2e491bcc208a2b912305082273545360c208970d3a102082245862de102088bd20e63d0822197b0e3cc2208107a6d120821ef32bb14c20876adcc70e0881c6abab8502206cc3eec2e08819fe2d7c8022063491704808217ad3833102085a3bd9d2e) Kq
end
section
def ndg6:Trial:=⟨1400,6,11,15,[6,3,1]⟩
theorem ni5v:Taxed ndg6 170 65:=TaxSpeed.sound (wrL 170 [0x41012b585138110025acffa6c5841002ad74b661807803a,0x104068c267f204400b2769a36ae03c021,0x104086dd5c1e044013d8469e310052811] ++ arcRows 170 60 3 0x8eb8f2623ac423ad0155ec9f08eaf2925845c23aa9777762908ea5a392606023a83e9513e108c9c6234566c2325f6d0a6b608c93658eb02c2323c049e3c808c8aae1b8c9023219b1e13e108c823c4ac64c229f8767c6a708a7a1080a498229cab4f71c708a6edad77b98229ac671386c08a676a0df79c2298f2ee694d08a603ecda6e0229730d39dae08a59593f33342295802860ee08a52b9757a8c2293e0ee5cfd08a4c5f69f248221253205db8088464af8574c2210d6b123b6088407bd98c00220f6b89fe530883af19d81d4220e1189242208835aba40a78220cc87fc0e30882d83ccf648220acec3d4ff08829024e94802209b658018508824c01390a02208ad8cd14108820bb82e6a42207b3efdbdb0881cf29e8f542206c8f38a1c0881962f3c9082205ebeb096608216098a948820851c06239908212e2d534c020840057996e0820ea5226230208354ccca1b0820c0ae77c442082b2e26695082099456db5c2202191fca46088073b23e96c2200dad2a130) (wrB 122 21 26 0x228e1eb0391508a36aa2c9dcc228d384d5e7908a331fe24d40220c598e4b330882fb43f620c220b827e579a0882c676aad6c220ab325798608829397c9acc2209eb87d209088262a7d425822092ba52859088233a622b94220873784fa608820690bb6f82207c2f675790881db642255422071a0e56980881b21b235e4220678a758de) Kq
end
section
def ndg7:Trial:=⟨1761,12,10,8,[7,4,1]⟩
theorem ni5y:Taxed ndg7 201 79:=TaxSpeed.sound (wrL 201 [0x11005b4ba16b84400422173202c08c041,0x10407fc4f85404400e5b4144906050029,0x1040a470f581844016a18a1cb1a052811,0x1040c9832f7c844038c7edadb70073811] ++ arcRows 201 73 4 0x244e6752e01409132914582ac244ae647056f08f24b4e3cd7423c7792c3d4308f1728978c7023c4202ad16508f09ecff819423c0db69d36208efd02b55f1c233dab0f043908cf06a4d5e54233a8f3eb7db08ce42455c4082337881bb3b008cd831564f68233495c7074108ccc91cf8f542331b85fddec08cc1463a196c22aef003485d08ab64f059d4022ac3ccbfc4008aabac97cce822a99ed2086008aa15f4b130c22a7162a7aee08a97676d0ca822a4a2e6f76908a89a80922c422a144d5140808a8093b33798229f0a4a59f308a77d3b91fc4229ce4d8cd3508a6f6826f658221ad48083ac0886750f061a42218d93af9eb0885f8dec85fc2216f2f9f8c7088581ed137a8221521a646c108851032d4bc82213651e1cde0884a3a61e5542211bd33560708843c39a9a2c221029a950060883d9dc44d70220db5bb9338088341bbdca50220c5ce23dcd0882ede16ac54220b16c9d7e808829ea74a5c82209e2ec2b8a088253e85b9f82208c0a563ea08820d778ec0c2087af2fbcb90821cb1eca0f42086ad9f108608218c9dcedbc2085badc832b082136dda7044208472772b060821031d3a6502083a93d72010820d226b99082082ea53d80c0880a38ac8594220233df917b) (wrB 119 17 30 0x208e8cd6f4ae0823866aa5218208da848caf808234e2cb3bc0208ccae9a28e082317bb84130208bf4c0a7ec0822e3186ecb4208b25d15a580822b043d4204220a5e1b1f9808827f3cff0e422099d98c9380882500204bd42208e4400a620882228f9ff4c22083200dd7b) Kq
end
section
def ndg9:Trial:=⟨1933,11,10,7,[8,4,1]⟩
theorem ni5E:Taxed ndg9 201 79:=TaxSpeed.sound (wrL 201 [0x10405fa54f9f844004a076e9c320a0049,0x104085d5df7184400e24761e2e8050029,0x1040ac33d9db044016d411b0506052811,0x1040d2f28260044039f2a2f635e073811] ++ arcRows 201 73 4 0x23cf15e4f85608f3548fa862823cb938d1ed908f276755e1a423c8251ca2c508f19d59df8a423c4cabad5bc08d0c946d7b1c2341848db7ce08cffa4599e74233e52b9dc4108cf305f1a7b0233b356249c008ce6b9be620023382ca8552e08cdac0417df4233538ab763008acf19f4d55022b25989144b08ac3c7498eec22af8f5c4b4708ab8c8a71c7022acda3da54908aae1e6a0b8422aa3a42c8d408aa3c8e2a25422a7af7e186a08a99c8533dd422a539fe416108a8bddab71a022a1d122542e08a82c05782d4229f9445eea408a79f6ca41f0221d6c5b77dd0887180ffb8b4221b595ecca9088695ed9cf1c22195b44c1df08861901c2428221771fa04340885a14672d1422159d61c65a08852eb3280082213dd5436660884c13c62d682212319cb34b088458d330bc0221099f7bbcd0883f5649ddcc220e172536e208835992bf8a8220cba1986aa088304a066f48220b6f7273930882b43664614220a36a2a91a0882682ddfc1c22090effca3208222058452042087f7be9be50821dc7e4d0b42086efef2a1008219c5f0a0282085f6791d830821439f6ed902084a23a9f0408210e36740f82083d229d1f10820db7d7d96420830c0648170880ab07d830822024e020f38) (wrB 120 16 31 0x823beb10437c208e85a2b7f1082384931ba98208da0c22d6208234c412d7b8208cc3149091082315bc8243c208bec9d2b640822e10570174208b1d5b49ef0882ae1b3fd84220a5549c93b08827cfc0f3ec2209945e989608824da4af6f42088da8a2ce6) Kq
end
section
def ndh2:Trial:=⟨2188,11,10,8,[9,4,1]⟩
theorem ni5N:Taxed ndh2 190 76:=TaxSpeed.sound (wrL 190 [0x104062ea8f56044006f2e9586620b4051,0x10408a60c81a84400ed84eb40e2050029,0x1040b1f8f79f8440181543f8d02052811] ++ arcRows 190 71 3 0x2346fa0c14c908d1579f6f1702343c78f888208d08d518ae842340a7a63eec08cfc7ad1058c22bd9a7496bf08af06bae191c22baa01d399308ae4a836ecc422b7b8c0f53708ad930eabeb422b4e47e8ee708ace064046cc22b223728f6508ac328a4d70422af75b706bb08ab8987b580822acdb63466b08aae561b1c5022aa548b906408aa461ce82f422a7e140b8fa0889abbd162802225818fb9c908891644f32e82222235d2ebe088842ea0884c221ff8c668470887baadf5860221de17bdf90088737446459c221bdd7789da0886b8aafc4082219ecac709608863edd8ac3422180f05b2260885c9d5bf2f0221644655be50885598adbd6c22148ca3191c0884edf15c0fc2212e78ab2fc088486fa8df74221154da5e27088424941f57c220fd440d40f0883853526abc220d697775f60883309455fd8220c1f52b16f0882e01aa0280208ae5863b21082293a46dd8c2089bb77160c08224b07aadcc2088a06ee97b082206131288c208793993b1a0821c48d82a9c20869400d64b082186355ed0020852c817a0608212fe6455d82084553a33920820fb4e0c43420838763d76b0820c8e2d18342082c179c4ab0880983dd80b42202002cbb7d) (wrB 120 14 33 0x823dd53284bc208efeb22eaf0823a276caa68208e16c83f8f0823695e77ec8208d35f041e60823320ad7b80208c5c2aee0c0822fc7b9893c208b8974e6950822c8af568d8208abdc64d31082296a37f0c02089f9124c6d) Kq
end
section
def ndh3:Trial:=⟨2000,6,11,40,[8,4,1]⟩
theorem ni5Q:Taxed ndh3 182 75:=TaxSpeed.sound (wrL 182 [0x41017234feee110026e5dac2b40410033342e5c180a004a,0x1040817cbd7804400e3207c92e2050029,0x1040a68f51578440164cf4dfcf2052811] ++ arcRows 182 70 3 0x8f07a431d7fc23c065c48b8708efb9b7cf428233d6c6160fa08cefd93ed2ec233a84aedbad08ce45e0d78702337aed1a82008cd92a7821982334eaecaeda08cce3f06ad0823323920ebb108cc39c38eb8422af998d3e6908ab94285d35822ad0c4e339108aaf325a928c22aa917dc44c08aa56c19799822a829330b9308a9bf018b8d022a5d381ef1d08a92bea0e84822a3907ab9ef08a89d7eb522422a05e1451c808a7d4e2c6be0229e4d9c684308a7531224d04221c4f8f9b0f0886d5dc47810221a63ec52ec08865d40006e422188aaa7bab0885e93a64b502216c3ba9102088579c68b7dc22150f0484ed08850edd4257022136c667af60884a874b63602211dbb353dd088446801008822105cb1059c0883e8ef03f84220eef16bd010883524f96ee0220ca666a269088301e7d2fa0220b6cda09550882b581c943c220a43156c3108826cfc85e7822092888b4be08222830c38d420881c8914da0821e6f0324d820871e4e25ea0821a904c2d5020862cef2cc808216e2fffed42084dac2387d08211d091359c20840fff7e1c0820eb8a2f7f82081e1d99dc108206a9c182d4220174b1fb430880501b5fb5822010d6df3ae) (wrB 122 16 31 0x823d369ff264208ed6312ec308239823b6910208decc1d83608835eb2b288c220d0aaa171d08832717fa2a8220c2fec27750882f1539df7c220b5c8636450882bd649cc98220a9071ef0308828b48c58402209cba3fbaa08825afc9565422090e0b7703) Kq
end
section
def ndh4:Trial:=⟨1000,10,11,50,[5,3,1]⟩
theorem ni5T:Taxed ndh4 205 88:=TaxSpeed.sound (wrL 205 [0x410116093e0211001ab3f921b1041001ef8ea8412064032,0x1040616c2daf84400a2003c04c803c021,0x10407dae0160044011c129a5b2e052811,0x104019b235eee073810,0x1040b811f00494401e29188858a094819,0x1040d689a620144022638c0f9760b5819,0x1040f60c79aa944026db280c7680d6819,0x104116bbf4db14402b96745db5e0f7821,0x104138b6d4079440308a4c1e756118821,0x1040669a39144139820,0x10407179a1ad215a828,0x10407cd14823217b828,0x104093b01e42219c828,0x1040a0d5ba4001bd830,0x1040ae86c2c5c1de830,0x1440bcc7d7fb01ff830,0x1440cb9d16c0c220838,0x1440db0a23a1c241838,0x1440eb1235780262838,0x1440fbb81f9ba283840,0x14410cfe5b7d62a4840,0x14411ee7119822c5840,0x1441317421b3e2e6848,0x144144a72a73a307848,0x145158819034a328848,0x14516d048344e349850,0x1451478e960c8ff0050,0x1451b1728798638b850,0x1451c90a096f83ac858,0x1451983f25a92ff0058,0x1451ad6f94c8aff0058,0x1451c33798ee2ff0060,0x1451d99780648ff0060,0x1451f08f8590cff0060,0x1452081fd0f54ff0068,0x145220487afdeff0068,0x145239098d99eff0068,0x1452526305a7cff0070,0x14526c54d439cff0070,0x185286dedfb7cff0070,0x1852a20104df8ff0078,0x1852bdbb17aa8ff0078,0x1852da0ce41acff0078,0x1852f6f62ef0cff0080,0x18531476b64e0ff0080,0x1853328e32478ff0080,0x1853513c55664ff0088,0x18537080cd1ceff0088,0x1853a9135fb02ff0088,0x1853ca42276faff0090,0x1863ec095a114ff0090,0x18640e6894c28ff0090,0x1864315f71000ff0098,0x186454ed84d62ff0098,0x18647912631caff0098,0x18649dcd9bab2ff00a0,0x1864c31ebb88eff00a0,0x1864e9054d188ff00a0,0x18650f80d83eaff00a8,0x18653690e2854ff00a8,0x18655e34ef3b6ff00a8,0x1875866c7f928ff00b0,0x1c75af3712b84ff00b0,0x1c75d89425ee2ff00b0,0x1c760283349f4ff00b8,0x1c762d03b873cff00b8,0x1c76581529622ff00b8,0x1c8683b6fdc00ff00c0,0x1c86afe8aa4fcff00c0,0x1c86dca9a24eaff00c0,0x1c8709f9577feff00c8,0x209737d73a38aff00c8,0x20976642b968cff00c8,0x20a7953b42a4cff00d0,0x20a7c4c0422d4ff00d0,0x20b7f4d122f68ff00d0,0x24b8256d4eafaff00d8,0x24c856942dc7cff00d8,0x24d8884527742ff00d8,0x24e8ba7fa1b52ff00e0,0x2908ed43015a0ff00e0,0x2929208eaa05eff00e0,0x20e96782d6550ff00e8,0x24f99c41096acff00e8,0x51f4d0928fdde3108c433474f,0x52354327072e23108c433478f]) (wrB 120 25 22 0x230d146fb6a608a3291508ba0228c3620c97b08a2f27606140228b5f7c564308a2bdc3e8238228a9093e7f608a28b02bb6bc2289c9763ff708a25a35cd95422890a2eed8408822b5f90bc0220852c5cfc60881fe8178e442207a33e7e530881d39bd283c2206fb9793c20881aaad90ee822065bc9d543088183b4136802205c3c7324308815eaadf92c22053379972d08813b8b502642204aac18f89) Kq
end
section
def ndh7:Trial:=⟨2559,9,10,7,[10,5,1]⟩
theorem ni52:Taxed ndh7 188 76:=TaxSpeed.sound (wrL 188 [0x10406a1c1313041005a1685ee380c8059,0x1040946923c18440106f3b2caee064031,0x1040becfdcb4844017d852310da052811,0x4403a59962c2e9c010] ++ arcRows 188 70 4 0x8d1e8aa19aa422c60a3a269608b11d950e89422c2e6fb0fcc08b0570cbe5a822bfd6002b2408af9519ae8a022bcd76a9b5a08aed7c3e87b822b9eb597ddc08ae1f12ee91422b711e9bbb308ad6b0daf8f022b44b35d38008acbbba7821c22b197559b7008ac111ee240022aef65df9fb088b6b3fc214c222c68609420088aca21101902229ed6b6f8e088a2dc5cff242227858886fe0889962ff3a48222530bd4edc0888bb3d240b02221d598c7b2088830bb469a8221fb4f08e770887aae87062c221da6fee24b088729c29c224221babd2a04f0886ad4f4cb042219c3464b340886357a5d7142217ed219dc20885c23a40dfc22162939319f08855382bc6f82214775640890884e944904f82212d73530940884836d15c5422114883faed082421e5d44e4220eb30d47230823813b06264208d5acbb99b08232d26ee198208c124a46d50822dcf10a32c208ad8f4a2b8082290715a1242089ae1e8b87082247799b27420889101aa6f082201d4c513c208780bb9cf50821bf4693bc420867c4c429b08216041cd3cc20850eb962e5082127b17d52020843102a7580820f150bf94c20835b58300a0820bcc43bbf822028c38fa7a) (wrB 121 11 36 0x2090344a21ef0823eea82346c208f42b5d12b0823b3228d0c8208e581dc1e70823795c12424208d7481588e082341540f310208c97dbfc4308230b08d5300208bc224b7bf) Kq
end
section
def ndi0:Trial:=⟨338,25,12,110,[2,1,1]⟩
theorem ni6b:Taxed ndi0 100 38:=TaxSpeed.sound (wrL 100 [0x10401c2d12848440033ac52a888028019] ++ arcRows 100 35 1 0x83090cb5054020c2290f3e96082883e3234bc20a1f6a62931882877973fbf220a1c6b1e9b008286be96c5a208a199390936c22860db2331a20a1598da8598828517c7723f20a132f1c73f4820482367d0708810ec575ab02203f664c29f0880ed08858f42203744bc83d0880cdb7b45242202fbd708090880b0cbbe0d022028cdfb43908809638284a0220227273cc908807de9b77a0c20106bf2fcd28803ac168608a200d0fe215c28802e26d6f94a080a1cca2322020231f55d8880807894576c2020197cd7b088080547677d4082010fcd86e02200343896fd) (wrB 113 33 13 0xa58a78b8cfd929428517b2e74a489b1d8e6b62922544ab3618a408f25819db2902255914808a3883a52e7b128e1f849cdb24a38789e483e528e1cd237eab4a306e126abea28c1a3ec62d14a30640316cb028c17caa40594a305a71ad46228a1576251970a28515f6890320a134192661082848cd53a1620a112d27aa2482840bc3df8320a0f390fe148828392cab3072080d65607a38820321ebca772080bb212d0648202b921308c2080a1efb4c9c8202585a4ff620808abbd66a08201ff787a922080757bba0f88201ae4a515e) Kq
end
section
def ndi2:Trial:=⟨338,26,12,119,[2,1,1]⟩
theorem ni6h:Taxed ndi2 99 38:=TaxSpeed.sound (wrL 99 [0x10401c0885da04400340eb9b48a028019] ++ arcRows 99 35 1 0x8308f7633e5220a2240353e7882882b1c301f20a1f224f4fc482876877f01120a1c2b2fd1048286af9303fd08a195b3fb9a42286008524f720a1569c8569082850cd0fa7420813065adb2c820478c4287008810c96659582203ee569c410880eb2e84d2822036d81f6d40880cc2ad15f42202f631dda10880af84153e02202883fcae70880952ded50c2202236da76708807d1544ea4a20104d8e31e28803a57efed0a200cf93206628802dd9722cca080a0c72add202022e8b6268808077dfed8b202019581eb3080805400f835082010e5eb8b0220033f3beae) (wrB 112 33 13 0xa50a6120777929227f71d3680a4899c3c6d4129024f20e18b8a408dea0357828e220a58120ca388286867ed28e1f406af948a38779b04eda28c1c94b11e34a306d291bb6428c1a078e8028a3063324cb4628c17995fbfdca2859b7f9a9628a154a78b490a2850bb5da7420a131b2282b4828483d842e120a110b990660828403f3d22120a0f1c07518c82038c10c70f2080d4c82e72082031c313d0b2080b9d053db08202b44f47c52080a0d62efa88202545a6365208089d3fd7348201fc340434208074bff354c8201abab0c2e) Kq
end
section
def ndi4:Trial:=⟨283,19,13,91,[2,1,1]⟩
theorem ni6n:Taxed ndi4 106 37:=TaxSpeed.sound (wrL 106 [0x10401a8f3ec984400315f49bc94028019,0x440062b11d02031810,0x1010080dabfd8052810,0x10100a0dd9938073810,0x10100c3290bda094818,0x14100e81a4e940b5818,0x184010ffea83a0d6818,0x10406fa4ed4e1840139221b64d20f7821,0x10407e746c3f1840164e88f94d0118821,0x10408e21a0cb1c40198da3494d2139821,0x10409eb80a8c1c401ce18cf90d215a829] ++ arcRows 106 24 11 0x28e23ab757b4c83887ea7f65720c20546a7c248307ae3960d720c1d28202a048306e88a2b7920c1a270c32e082862db5a85820a160d5ac0748285309a0d1420a138210296082849316419120a11214721a8828400371c9d20a0eeb183190820377fd9aba2080cdf6f7a848202fa5ddcc52080afdfd69e08202873aa94e208094621a93882021e5f481320807b6ce9cb482019e95abda) (firstRun 116 (sameEnd 116 35 0x12003a4e7661d1f810115133a28c61d1f81010a56645c461d1f8100ffcd889ce51d1f80f0f5790a54c5191f80f0eb594b2b25191f80f0e16eaaee25191f80e0d7b98778e5191f80e0ce3a3c95a5191f80e0c4f123dac5151f80d0dd7fc6b925209270d0d30e2779a5208e50d0c8dd992bc51c8a30c0beee78cf051c8610c0b5411f75e51c81f0c091bf017225151f80b089fa319f25151f80b0826df6ffe5151f80b07b1a8b9705151f80a07400238ce5151f80a080a76de805146930a078ce8c9f651465109071396800251460f09069e8167825145cd09062daa0a9651458b0805c10ff2d8414549080558b17ed44105070804f48baf9c4104c507049499ed2a410483070438d5bfe64104410703e1367de44103ff06038db0e9f64103bd06033e36c33841037b0602f2b643904103390502ab198c724102f705) 11 3) Kq
end
section
def ndi8:Trial:=⟨550,16,10,25,[4]⟩
theorem ni6A:Taxed ndi8 162 64:=TaxSpeed.sound (wrL 162 [0x4100b7468716110018522d71c9841001855967c1405002a,0x10404052b4800440068de8e327e031811,0x14400dcd0d618052810,0x10406694465f944010556522528073811,0x10407aacd4ce1440130173eb516094819,0x10408f9acd10041025e538f250a0b5819,0x104030c74f6a80d6818,0x1040378b2ee120f7820,0x14403ea6e6ef8118820,0x1440462104682139820,0x1041089ecebb14404db119a234215a829,0x104124b5705798405594d589b4017b829] ++ sameEnd 162 50 0x433dfdf878a3192816415006e494a2d928153f68e3fd3ca2d928153d889eaed2929928153baf404b1c9259281439dcd208869259281438115d015892592814364cea32b682192813348f827ba68219281332d92e9bd4821928133129f7324281d928122f81e4bbc881d928122de0ff916481d928122c474fe64c71d92811299eee677e81d92811281c8f4ecc81d9281126a155f24681d92810252d49c6ae81d9281023c072108471992810225ad5e0667199280f20fc7c0eee7199280f1fa56b37fa7199280f1e55a9b55a7199280e1d0d3d98b87199280e1bcc2ca4aa7199280e1a927c44d27199280d19603184d07199280d18355105f47199280d1711def3767199280c15f5def4e47159280c14e1541ea87159280c13d440e03a7159280b12cea6efae6159280b11d08732346159280b10d9e1a10e6159280a0f0663f9ae8199280a0e291660d67199280a0d52f95286719928090c840908ae719928090dd607361a7145cd090cf2e1f9b471458b080c1818bba0714549080b459dd93a710507080a7b607d7a7104c50709b94c29346104830708ff482b0661044107084d3705e66103ff0607a2f5c5626103bd0607005b3f7661037b0606653744c251033905) (wrB 117 31 16 0xa48bc4d8af3a2902d672ca650a40af0a0f83c08e2a2575b2f0238a2403bfaf08e27025c3ca823895f1a5d0308c23fe4233402308a1fc61ac08c211981eeb42307ecbf550808c1e546cfb4c22873f765d5b08a1baf4a8ff822869a31d07808a192a55965c2285fcfea53208a16c5ba2588228567e5bcc808a14819247742284daeaf91d088125de1d7a42204560c1205088105a913e182203d93f18fd0880e7766bf2c2203647098590880cb3fe10c02202f78139ab0880b0fbde55c22029242e0dc) Kq
end
section
def nb2q:Trial:=⟨450,16,12,65,[]⟩
theorem ndj3:Taxed nb2q 180 72:=TaxSpeed.sound (wrL 180 [0x10402bb7d9260440032fa4698643d4009,0x10403d7961b10440083efaaa4f0031811,0x10404fb4498494400c57bde8d3a052811,0x104062a2a98714400ebb20aa122073811,0x10407674e9129410112dbae0310094819,0x10408b5565ce941013e3786db060b5819,0x4040a1696f5d144016bca3b2cfe0d6819,0x5040b8d1b2b2944019c612a2cf80f7821,0x410346aa35b26040cf79b519d898401d3643f50f6118822,0x14103b03195f86040e61757fdd6984020d744a08f4139822,0x7041080c0892984047b5c5ac73e15a829,0x1860496ec3e008141249bf390d998404f93f7f553e17b82a,0x61415d307669984060ed47a3f4a19c829,0x71418043e41a9c406af30f3634c1bd831,0x8141a53996afa04075947bee14e1de831,0x9181cc1b05732040804628f454e1ff831,0xa181f4f00499a4408c1f56ff950220839,0x249087efc06eea1c21d65420759a86081762f13b52d2003a,0x28a093234e236c1c249f6286b59a850a511179035226283a,0x30c09ed7b8184d1c2788722b3d9ac6097ba690e354d34042,0x34c0ab0dd4c72c202a5ff9aafd93060a40de0c9956d48042,0x3cd0b7c64b9b4d202d852aa2ed93060b025cc02b56d48042,0xf3c314066ff234d0c4161f16166d2430caa674c593460bda4c3dcd58d5c04b,0x4100d2c023431028347047a1dd9b860cbc65e74b5ad7004a,0x4920e10221be102837fbaf9de59bc60da8d64daf5cd8404a,0x4920efc7bef1902c3ba7c9a6859b860e8d3ce58b5cd84052,0x4920ff110d28b02c3f749a5a0d9c060f8d7a278f5ed98052,0x30611df009ae2dfc050,0x30612efd8ede2dfc058,0x30614093d52c8dfc058,0x2c6152b2bd15cdfc058,0x2c61655a1b574dfc060,0x2c617889ba694dfc060,0x28618c415bc1edfc060,0x2861a080b8e90dfc068,0x2861b54784644dfc068,0x2871ca956a816dfc068,0x2871e06a1204cdfc070,0x2871f6c51cbe6dfc070,0x28720da6280b6dfc070,0x2872250ccd450dfc078,0x24723cf8a2218dfc078,0x2472556939072dfc078,0x24726e5e2154edfc080,0x247287d6e7a12dfc080,0x2472a1d315f10dfc080,0x2482bc5233e7adfc088,0x2482d753c6f02dfc088,0x247305c4e15fadfc088,0x2483226bac30edfc090,0x24833f9644c8cdfc090,0x24835d4426e78dfc090,0x24837b74cc890dfc098,0x24839a27adf98dfc098,0x2493b95c41e84dfc098,0x2493d911fd77adfc0a0,0x2493f948544b2dfc0a0,0x24a419feb894adfc0a0,0x24a43b349b1eedfc0a8,0x28b45ce96b576dfc0a8,0x28b47f1c97570dfc0a8,0x28c4a1cd8be96dfc0b0,0x28d4c4fbb493adfc0b0,0x28e4e8a67b9a2dfc0b0,0x2cf50ccd4a05adfc0b8,0x2d25316f87a74dfc0b8,0x2d45568c9b1c8dfc0b8,0x31c57c23e9d2adfc0c0,0x838bf2bbc93ddec47b12d060f,0x1ae3602fd3d266fe1248b4766c4abcd56d021fb87ee1d4617]) (firstRun 117 (sameEnd 117 32 0x12d9eb51445192201012283269ea51922010149a890fb4524b371013d0ab2a1c520af50f130aacf31e520ab30f124894e46051ca710f118a6944a851ca2f0e10d030244641c9ed0e1019ef58f441c9ab0e0f67ac79204189690d0eb96cd6884189270d0e0f3578124188e50d0d690b12ca4188a30c0cc6f201ca4188610c0c28ee3d1041481f0c0b8f034ee41147dd0b0af93447c411479b0b0a6783b08a1147590b09d9f37a801147170a095084ed2e1146d50a08cb3891741146930a084a0e19a81146510907cd04463211060f09075418c64a1105cd0906df48145811058b08066e8d4d4e110549080601e202ae1105070805993e067a1104c50705349730b61104830704d3e11e081104410704770ce7241103ff06041e08d1121103bd06) 14 3) Kq
end
section
def ndj4:Trial:=⟨700,7,12,59,[1]⟩
theorem ni6T:Taxed ndj4 172 70:=TaxSpeed.sound (wrL 172 [0x8200ed7dc475ab80be2b05020801351079b0b402d013030820014e3f29802c00b00809f,0x10404ab45d84844007d99731c8e031811,0x1040607b4ea704500fa36df174a052811,0x104013cd9eea4073810,0x10408dc3a6f6144017aaf5e3754094819,0x1040a5906afe14401b20d475b440b5819,0x1040be4ea91294401ec2e7835380d6819,0x1040d81b626d144022ac3bc73300f7821,0x1040f310d33f944026d39701b2a118821,0x10410f4694de044048ebe1b0b28139821] ++ sameEnd 172 58 0x557e9eb3d6941ab8185341ed6482839ab817510c66ecca831ab8174ede14e08c82dab8174cb700bae8729ab8164a9733ddb2729ab816487eb790d6725ab816466d950196725ab8154463d541ce721ab8154261814704721ab8154066a1e976621ab8143e733fe2fa61dab8143c8763cdc861dab8143aa316231461dab81338c65f399461dab81336f14743be619ab8133523d64de4619ab812335e143c1a619ab81231a008c7cc619ab8122fe9bb7d18619ab8112d07dcaa00619ab8112b6a99b2a2619ab81129d500a4cc619ab8102847183502619ab81026c0e6dbe6619ab810254272d142515ab80f23cbc20686515ab80f225cda2086515ab80f20f5c07076515ab80e1f9679ebf6515ab80e1e3f0b2412515ab80e1cef783b14515ab80d1ba7c4d90c515ab80d1a67f41eba515ab80d19300896c0515ab80c18000424e0515ab80c16d7e7f2e4515ab80c15b7b45afc515ab80b149f68cf24515ab80b138f03bd32515ab80b1286826f20515ab80a10831553f6515ab80a0f95b2ef64515ab80a0eafe0cc5e515ab8090dd197b870515ab8090cface9fdc515ab8090e592a5f2651458b080d6d737e06514549080c8a63baf0510507080bafe4291c5104c5070addd9bd98510483070a1424c8e6410441070952a063044103ff06089921ca1c4103bd0607e777b4ce41037b06073d6999ee41033905061ca23ca64102f705058aabaf024102b505) (firstRun 122 (sameEnd 122 28 0x14a03940801152e81013e4549d841152e810132bd3cd9c1152e8101276bbacb21152e80f11c510e1101152e80f1116d7d7921152e80f106c14bf6e1052e80e0fc4cb85621052e80e0f20ffce781052e80e0e80b4f1fa1052e80d0de3edf2e01052e80d0d4aad78481052e80d0cb4f5c52e1052e80c0c22c8af101052e80c0da6c132c411481f0c0d02c78ef81147dd0b0c62fdc5ea11479b0b0bc76372a01147590b0b2ff761701147170a0a9cb77acc1106d50a0a0da0aba21106930a0982aecb301106510908fbdc7e1611060f09087923166a1105cd0907fa7a70b611058b08077fd8cd9411054908070932a80e1105070806967a887c1104c507) 18 3) Kq
end
section
def na7J:Trial:=⟨625,14,11,61,[2]⟩
theorem nb2u:Taxed na7J 174 71:=TaxSpeed.sound (wrL 174 [0x410070e3144c110009d9d7ce0b041000ca58dd80602801a,0x1040470c3c66844007941cb3694031811,0x10400f3a80458052810,0x10407130114d14401240ec65346073811,0x1040874514b59440153910a5132094819,0x10409e39f750144018590cbaf240b5819,0x1040b630217a94401ba8c5d9d1a0d6819,0x1040cf45aa9914401f2118c25120f7821,0x1040e9958ccf144022f9f03090e118821,0x10410537cf1e984026f89394b0a139821] ++ sameEnd 174 59 0x5844759234b49b081855f96d536ca3db081853b5a4de4ca39b0817517925e82ea35b08174f43fa0fde931b08174d162add4492db08164aefc1c0e0929b081648d0c81354829b081646b94714ca825b081544a947ec54825b081542a0d3a734821b0815409ff33810821b08143ea6af75fe821b08143cb5111b92721b08143acb20c5b071db081338e8e6f24671db0813370e6bfee671db0813353bb8272671db08123370d382da71db081231adc6040c71db08122ff29774be719b08112d10b36d5871db08112b6ee079dc719b081129d4d7feca719b08102842a10136719b081026b84251ae719b08102535c2880a719b080f23bb27fe8c719b080f224878cc74719b080f20ddbabfd2719b080e1f7af3567c719b080e1e2027b614719b080e1ccd5ca2fc619b080d1b829675fa615b080d1a3fd91070615b080d190527ceee615b080c17d28579d4615b080c16a7f433c8615b080c1585756598615b080b146b09a74e615b080b1358b0a5cc615b080b124e6904b0615b080a1051fffeea715b080a0f631c4f9a715b080a0e7bf74fc6715b08090d9c8b7cd6715b08090f0df48e5a7145cd090e18a483ca71458b080d2c4e775c610549080c48e1b49e610507080b6e4a01586104c5070a9c6f1df26104830709d33435ac610441070912773d926103ff06085a1041d65103bd0607a9d0a1cc51037b060701823baa5103390505e8c5beea6102f7050558db4e905102b505) (wrB 118 30 17 0x90302a5deea0240b9e36b98308e2ccef509d8238acb2e40d608e2992330dd82309ffdbbbdb08c267477f0f823093c56355108c23761bcebc230880b29d1008c20976db4442287cd0371a308a1dd8b21c1022872158533208a1b3a21036c22867dbd79a008a18bbe37ea82285e23b067308a165e10aaa822854ed429210881420a9d2842204c3860a8a0881203959888220440467273088100699ea442203c50218400880e295483082203519a8fd00880c6b31c2ac2202e5e3c532) Kq
end
section
def nb2v:Trial:=⟨775,18,9,26,[8,2]⟩
theorem ndj7:Taxed nb2v 177 73:=TaxSpeed.sound (wrL 177 [0x10401faf51420440028a6331e260a0049,0x10402c8fb13404400351a785e18031819,0x104066e7847704400e3aa6024fa052811,0x10407e9d080794401492f1ebd52073811,0x104096ffb494144017e44a5833e094819,0x1040b0332a5594401b4384c0b2e0b5819,0x1040ca57b67b04103550a27ed220d6819] ++ sameEnd 177 64 0x5fa82c7674a31b80195d421ffc24a2db80185ae369baeea29b8018588c135b5e929b8018563c266e46925b801753f3ac6c34925b801751b2aeb4f4925b80174f79368ee6821b80164d474d265a821b80164b1cfb8cc8821b801648fa4ab7fe821b801546df43812a81db801544cbeea3d681db801542c054bcba71db801440bc7e487c71db801449fc13d722724e4f1447ae52ba20724e0d134569d5e374724dcb13432ea6aa7a720d8913371ee13fc4719b80123ed4557a4e720d05123cb545341c71ccc3123a9fa5e6dc71cc81113717f9571e71cc3f112d0fe5fb06719b80112b6d1d6258719b801029d246a59c719b8010283f67d6ba719b801026b486c038719b800f2531a8df16719b800f23b6d35bc6719b800f22440b0264615b800e20d95439da615b800e1f76b2f9f6615b800e1e1c2ac02a615b800d1cc9be82f0615b800d1b7f70a376615b800d1a3d42dd84615b800c190336353a615b800c17d14ae278615b800c16a7803980615b800b19601ed73c61479b0b181428cb226147590b16d1bde7306147170a14561930ea7146d50a1334b45b3c7146930a121c728aae61465109110d4956da61060f0910072bf6c46105cd090f0a0af32461058b080e15d3cf18610549080d2a70a654610507080c47c7c0246104c5070b6dbb16b6610483070a9c27d2665104410709d2e5b9045103ff060911c691c25103bd060858957f1a51037b0607a71650a25103390506769f61065102f70505ddf1b0985102b505054bf2b1885102730404c0468e8441023104043a8694c04101ef04) (wrB 116 29 19 0x230c9ea154fb08c30c7247778230bc6c56c3e08c2d76651580230af6478f9808a2a434c4188228a2d3e6a3b08a272e30691022896bbe759e08a24375e99ec2288b1d9a8da08a215f191bb02287ff9f151008a1ea595b5602287551a6a9a0881c0afb8bcc2206b25361b0088198f60825c2206174d006f0881732c6033422058404b70008814f515106c2204f87149fa08812d6197d2422047481826908810d57c2cc42203f81a9b800880ef2bc3a70220383166761) Kq
end
section
def nb2w:Trial:=⟨550,23,10,64,[]⟩
theorem ndj8:Taxed nb2w 173 70:=TaxSpeed.sound (wrL 173 [0x4100bd716e1211000d805faf17041000bdd1ab20602800a,0x10404281885804400835085d4c4031811,0x1040560b3cc014400daa8c4053e052811,0x10406a2e050914401036e119124073811,0x10407f15352e941012da9610912094819,0x104094e70058141015a9434db060b5819,0x1040abc58f6f1410188e60c06fc0d6819,0x1040c3cf648d14101bb8b8536f60f7821,0x5040dd1f943d14401f1fda178f2118821,0x5040f7cdfa10184022d618b0ef0139821,0x104113ef71f894404cc5f04b93c15a829,0x504131961702984054e2883173c17b829,0x10416a9cd7ea9840672864fe94819c829,0x50418d69a80c184070f4bd9e5481bd831,0x5041b1ef18649c407bbfc0c6b4a1de831,0x6141d837d1ac9c408724ef3254c1ff831,0x6142004ce37320409285bb9674c220839,0x71822a35f5e620409e699e8914c241839,0x718255f976eba440ab99592854e262839,0x81c2839cc27728609d4cece0550d0c041,0x81c2b3244649a840c714319e5502a4841,0x81c2e493a153ac60b5b8d76a352d20041,0x920317edbf27ac50e50ba4641522e6849,0x92034d34efcfb060d04a61d6554d34049,0xa243846afc7134510591d11d354328849,0xa243bd913924b460ed0fcb69356d48051,0xa283f8a894513460fba9c8abd56d48051] ++ sameEnd 173 41 0x54ef4cccbca31ae01852afb1d11aa2dae017507752b85ca2dae0174e46393bf0a29ae0174c1c6eff8aa29ae01649f9fd90ce925ae01647deee66e8925ae01645cb4ae222925ae01543bf1c4b5c921ae01541ba6bd388921ae0153fbd4292f8921ae0143dc7a988b4921ae0143bd9a999a0921ae01439f34b8f9e91dae013421e81041892cdcb133ff330dbe6928d89133dd0fea484828d47123bb7f42d58824d051239a81b1e24824cc31237a17cf4c8820c8111344a1a5e36920c3f113261294fa0920bfd1130815bf9b0920bbb102eaabb04ca920b79102cdd4ee35891cb37102b191fcd9091caf50f295e35bca491cab30f21a68b4fb8919ae00f203ead31ce919ae00e1edebea62c919ae00e1d86c56512919ae00e1c36c6d2a0919ae00d1aeec7f5e0919ae00d19aecd6e6a919ae00d1876db688e919ae00c1746f58fbc919ae00c161f1efed8919ae00c14ff5a2e2e919ae00b13e7a8dea8919ae00b12d80c01d0919ae00b1500df14f69147170a) (wrB 114 31 16 0xa38b7b17825928e2c4c5f1448230aace9d51d08c29224434c42309e610ae9508c2615af7e60230926a5a9d108c232703e09022886ec0948c08a20569c96582287be772b8908a1da4cbf4d0228715dcc44708a1b11d9e50022867501dec608a189e01f1b02285dbf398c7088164970cae422054abaf9ea08814144118e42204c15c0e2408811fe776fa822043fd4c15e0881007fd28d82203c61b6cb10880e3099e1e02203541d03870880c77eb54402202e9bace240880add5b40b8220286c7a129) Kq
end
section
def nb2d:Trial:=⟨625,10,10,36,[11,4]⟩
theorem nc9R:Taxed nb2d 155 63:=TaxSpeed.sound (wrL 155 [0x10401a9f480e04400267644882a0dc061,0x10402577544484400420c21743e050029,0x1040568ade5704400ab23b9b6b0052811,0x144011c46b106073810,0x10407f3101d4944014aea0fc324094819,0x104094904f6e144017add4851160b5819,0x1040aac9b5e714401ad9624b90c0d6819,0x1040c1f730b48410339d4a3db040f7821] ++ sameEnd 155 53 0x3efc61598ab41810153d2c533a1ab39810153b62ba14eea3181015399f9f4218a2d8101437e30bfa5692981014362d09561292981014347da04c348258101332d4d9b0cc825810133132be33a4821810132f97565e92821810122e02aa93a671d810122c74c30b0e71d810122aeda7d0d271d810112859b3539671d8101126e8bf894e71d81011257e8a554471d81010241b1aed8a71d8101022be784f52719810102168a93aa07198100f2019b42d5c7198100f1ed19f5de26198100f1d9070b4bc6198100e1c562dc5a06198100e1b22dbc77e6198100e19f67f8b7a6158100d18d11d72b86158100d17b2b962ca6158100d169b56b88e6158100c158af8393e6158100c1481a001866158100c137f4f72385158100b1284071a6e5158100b118fc69ea45158100b10a28c9c6c5158100a0ed3f139b86158100a0dfef6e6be6158100a0d30bb845c615810090c69399a6a615810090ba86a00b4515810090aee43a5a2515810080c0f7fc5ea514549080b43916218510507080a7f4cb2565104c50709c29a9b8e51048307090d5fd6d651044107085f7c6bb25103ff0607b8cb1dfa5103bd06071920d03241037b0606804bdbd041033905057cedc2005102f70504f9bef58c4102b505047c883d98410273040404fb1ac841023104) (firstRun 120 (sameEnd 120 30 0x14c08bd74a5192981114054161a411929810134d454ede1192981012989cf4461192981011e74d78f61192980f11395bd2ce1152980f108eccc3101152980f0fe7a4d2821152980e0f43e84d2a1152980e0ea39b3d6e1152980e0e06c166a41152980d0d6d5e3ef21152980d0cd774e86a1152980d0c4508294e1052980c0bb61a634a1052980c0b2aad89b81052980c0aa2c316861052980b0a1e5bfdde1052980b0b5616922c1147590b0ac24554a81147170a0a32976d981146d50a09a70acc6a1146930a091f9c5a4c11465109089c47dd4a11060f09081d07d83e1105cd0907a1d5673c11058b08072aa818461105490806b775c01e110507080648324b181104c50705dccf89da11048307) 17 3) Kq
end
section
def nb2f:Trial:=⟨500,8,12,50,[]⟩
theorem nc9T:Taxed nb2f 162 65:=TaxSpeed.sound (wrL 162 [0x1040185c62b4841001cd657581e118009,0x10403d5df02f044007266f934a4031811,0x10400d30aa038052810,0x1040620903be14400fea807c932073811,0x10407561adbd944012947ddf720094819,0x10408998a41f1440155689de9120b5819,0x10409ecdf69a14401862a99d50a0d6819,0x1040b51e31be94401ba1035e5040f7821,0x1040cca2972f844034429707900118821,0x144043a0e82d2139820,0x14404b57da00215a828,0x1440537ac5f8a17b828,0x14406313d5c8019c828,0x14406ca20d0ce1bd830,0x144076aa3a9861de830,0x1440812f374841ff830,0x18408c336b1e6220838,0x185097b8db4b0241838,0x18508ae46b1bcc94038,0x18509589509acc94040,0x1850a09f65e6ac94040,0x1850ac2772354c94040,0x1850b822136bcc94048,0x1850c48fc3ac4c94048,0x1850d170de222c94048,0x1850dec5a3232c94050,0x1c50ec8e3bbb6c94050,0x18510943376eac94050,0x185118a0b1138c94058,0x1851287681756c94058,0x185138c49a162c94058,0x1851498adf052c94060,0x18515ac92874ac94060,0x18616c7f44170c94060,0x18617eacf64e4c94068,0x18619151fb322c94068,0x1861a46e07726c94068,0x1861b800c91d2c94070,0x1c61cc09e8494c94070,0x1c61e08907abec94070,0x1c61f57dc519cc94078,0x1c620ae7b9f8ec94078,0x1c7220c67ba2cc94078,0x1c7237199bbb2c94080,0x1c724de0a87bac94080,0x1c72651b2cf5ac94080,0x1c727cc8b14cec94088,0x1c8294e8baea8c94088,0x1c72bf1587332c94088,0x1c82d8aa617eac94090,0x1c82f2b2b86bec94090,0x20830d2e062bcc94090,0x2093281bc2c48c94098,0x2093437b642c4c94098,0x20a35f4c5e602c94098,0x24b37b8e2378ec940a0,0x24c3984023bccc940a0,0x24d3b561cdafcc940a0,0x28f3d2f28e21cc940a8,0x2923f0f1d03acc940a8,0x29840f5efd86cc940a8,0x6b88dbba68a85bac6eb28858f,0x187a26c05c07f64a1928a2406c46f88b3ce0dc3270c8fc597]) (firstRun 121 (sameEnd 121 31 0x13adc48d5051d2c01012f4f373665192c010123f856e365192c010118d800d9c5192c00f10dee8b8f45192c00f1033c4ac6c5152c00f0f8c18f5f65152c00e0ee7ea71ce5152c00e0e473dc6925152c00e0daa1760be5152c00d0d107b6d984152c00d0c7a6dd5624152c00d0be7f234be1152c00c0b590bd5281152c00c0acdbda4621112c00c0a460a2aa21112c00b09c1f37f721112c00b09417b3cf21112c00b08c4a2714a1112c00a084b698e221112c00a07d5d055ba1112c00a0763d5c5721052c00908345c897611460f0907b67c230e1145cd09073cd60d5e11458b0806c7642d5a1105490806561ec41c1105070805e8fc3a061104c507057ff0e3bc11048307051aeec0e41104410704b9e534521103ff06) 15 3) Kq
end
section
def nc9U:Trial:=⟨375,19,12,45,[]⟩
theorem ni1x:Taxed nc9U 169 67:=TaxSpeed.sound (wrL 169 [0x104026ac5c9d044003459833c7e4d8009,0x1040366d5a1e1040085fa0bc126031811,0x104046a8b7b014400adc0ed7922052811,0x104057969ff914100cfce194d0c073811,0x10406965eed594100f43c42f8fe094819,0x10407c3f61f8941011af4ed88f40b5819,0x504090467be194401456e83beee0d6819,0x6040a599f32d0410270a45b60ea0f7821,0x5040bc541422944033e96529530118821,0x6040d48b293f98403a3456f1f2e139821,0x7100ee51ea669840411be7a212e15a829,0x1c70426dfb5048141089d6fed541c40486d7a8112e17b82a,0x61413c2e721a1c4058def1edd3c19c829,0x71415ca64cc3a04061dff59d53c1bd831,0x81817eeb0f1220406bde5536b3e1de831,0x8181a3049f17a460647d41f9340c6c031,0x9181c8f96465244081190d05140220839,0xa1c1f0ce838928408ced0e66542241839,0xa1c21a8810e7b050996b1240944262839,0xb20246293bdab0608d4c078bf46ca8041,0xb20273b473093460990eb301f48cbc041,0xb242a32b82df3860a56b073094acd0041,0xb282d48faf0ebc60b263dda934cce4049,0xb28307e1c7d8c060bffbf23ed4ecf8049,0xb2c33d223bc94860ce35e759350d0c049] ++ sameEnd 169 40 0x4b2c8972ea935a40174912130672835a401646febd3264831a401644f291b6a482da401642ed9a3f08829a401540efe0632c829a40153ef96da632825a40153d0a4b7680825a40143b22832d6e825a401439421e0eea821a40143769254908821a40133597a1f38a821a401333cd9d0f50721a4013320b1f85b2721a401230503227c671da40122e9cddad8471da40122cf12ab4d471da40112a3fc44a6e81da401128ac84bcaa81da40112720d565ec81da4010259cbe4ffa81da4010242047653681da401022ab786eac81da400f213e5911ba81da400f1fd8f0cd78819a400f1e7b46f79e819a400e1d2562b904819a400e1bd74b0986819a400e1a9106ab4c819a400d19529c2546819a400d181c11bcbc819a400d16ed6d6dd8819a400c15c6b4e2ea819a400c14a7ed6a2a819a400c13911be9b0919a400b128244d162919a400b117b6c0a4a919a400b107c94e304919a400a0eb5b974cf019a400a0dd1449a25219a400a) (wrB 116 33 13 0xa58ad6c3421029429bd16c6f4a48a09ad03b02922697f32730a4094438826129023918e5c80a38886815bd328e20aa5433c8a387d0a1cdfa20e1de2aa9e18830722b2851920c1b3af0ca6c83067cca596920c18b37df3d88305defdf6e320a164c9fc9f08285495f677f20a140698502c8284bbfd759c20a11e19b0390828436e2d85b20a0fddc905008283ba1516e42080dfb2bef888203459309050880c39aee5ec2202d952d3f90880a991541ac2202753f39c20880918ee2df0220219340a8b08807b884653c2201c4f9867c) Kq
end
section
def nc9V:Trial:=⟨330,28,11,47,[]⟩
theorem ni1A:Taxed nc9V 157 64:=TaxSpeed.sound (wrL 157 [0x104022f6e2d28440031830272804ec009,0x1040313ade48104007d09052522031811,0x10403ff439a0141009a64f72304052811,0x10404f57c51f94100b971b040f2073811,0x10405f9189af14100d9534750e4094819,0x404070c7a8a114100fc8a831edc0b5819,0x5040831b2d7c9410123c36ec8d80d6819,0x41025aa1f220604094de44a6cd141014cd6b83cd40f7822,0x6040ab87b7d494102e9307dcf14118821,0x7040c1cd2b6f18403439d6b5512139821,0x1c6036626fb328140d6ad66664d18403a73c2ec51215a82a,0x24703cb2d96de8140ed4ead02cc1c40410e13a9f1217b82a,0x8141210547dc9c404fb71ed2f1e19c829,0x91413efb7a44a04058451b4b7201bd831,0x208057a7f9250a1815cf0f089ce204060e089ff7201de832,0x28a05ffe5626eb1817e16e575ce24605accd2ee524b54032,0x2ca068c352c7ab1c19eda7f2ccda84074b2fc7912422083a,0x30b071f802f3eb1c1c338d03f4dac407f810abe52624183a,0xd341ee74f4c530c07af8f531338c201e9528dc8cdb0408aed09c272826283b,0xe38216ce926430c084ff1f54538c202112a44af4db44096fab7df12a283843,0x3cf0903bb1308f2423dd85d8c4e3850a3ada14732c2a4842,0x3cf09b35b6de0e2426978c5c74e3c50b1092757f2e2c5842,0x122829a87acbf4050bf1086e17302e6849,0xf2c2ca01a8a34850cdc6dd84932307849,0xe2c2fb44e8ebc850dd2f2e45d34328849,0xd3032e513e51c850ed4c656e336349851,0xc30363263b775050fe215bd5f3836a851] ++ sameEnd 157 35 0x3f90dfbd44725860163db5604c84725860153be06f4d58721860153a12169a1e72186015384a5ff7567218601436895513687218601434ceff866271d860143c41698522740e0d133a47d8d73c738dcb1338565236fc734d8913366ce08642730d4712348b8e89fe72cd051232b266e960728cc31230e1742cee728c81112df4e1e25a728c3f112c3e5a19ba724bfd112a8ff8343c724bbb1028e9c60a1a724b7910274bcd4fe4720b371025b6179498720af50f2428ae3f56820ab30f22a39a8cc681ca710f2126e58c0c81ca2f0e1fb2981b4a81c9ed0e1e46bae38681c9ab0e1ce35653e481c9690d1b88729c288189270d1a3617a6348188e50d18ec4d0e808188a30c17ab1a1b369188610c167285b1d491881f0c1542964ae49187dd0b141b51e39a91879b0b12fcbdecc2a147590b11e6df3692a147170a) (wrB 111 35 12 0xa40aa88ce11e2902911dcaf48a409e226458228e260677dbc0a38922e1f70828e2317d7a868a3886add60f128c20466f5f2ca307ba34b52628c1d92ad2150a3071102c7e420c1afcf93eec83066f60deeb20a1885b554b08285d5666fee20a162d3b1bc082854328c84e20a13f3dacf848284b8ba95e420a11d9d902c48284362b45752080fdf6bae988203bb8627112080e04b630dc820348d142b72080c49c3d5c08202de0bc0022080aae80650c82027b2bba342080932ae04208202201b4fb208807d5d796242201ccb4b39c08806973ead68208180057c31) Kq
end
section
def nc90:Trial:=⟨750,25,9,15,[]⟩
theorem ni1P:Taxed nc90 176 74:=TaxSpeed.sound (wrL 176 [0x4100df0fc786110012f00beaa10410010ba814c0803c00a,0x10404e34a0e0044009912f0fac4031811,0x104010b7d3092052810,0x10407c43c1fd144014429ddc352073811] ++ arcRows 176 68 4 0x39ee587c2ee14e737f616677339ada3a043a8ce6352b3677c3396cf30f16f90e5b27198663b314c46d40cf80c52fc969537a312b9efa513b0c4ad32d578f6312afb8cd430cc42aae081d79310a5c9647ea8c4283b2b86c83109c2211c1e0c425da68e7de30e92c377933cc3a38be84aeb30e89ae33a278c3a14fd0760830e80e2de4efcc31f2646c96e30c78620a1134c31d0f6f156c30c6d3e65ec74c31a55b063fa30c6581acc05cc3186fcdaca030c5e0f6e04c0c3169c982caf30c56e81c0730c294dc2b230730a500c1df8dcc2932e9ec78630a497bcdcef8c2919407b1e030a4337758fa8c2900c7616a230a3d3f4be140c28e97f4ce4628a37936fa3f4a28d368816a02883233e24f4ca20be82bfa6d2882d2080b7d4c20a0e000e6a30825f96c9db0c208f343b16530821b2d32248c207eaa85f133081db45c5900c206f3f8131e28819fd0335a0a2060ee4d8e2288168b56a230a2053b024b97288135d5c8fe8a20477bd970128810706ee168a203c453f0a52880cb9465464a082e2df9b632020a6b1cc39c808255dacca3202084f9d90608081d4b418d6202066007b83820815d8b7ba7) (wrB 113 29 19 0x228c4313fd8608a2f65c83eb8228b7193b79408a2c2df03ec4228aa72e13e108a2912b27e5c2289e3fa6bc408a26146832502289280deee008a23336155702208737b5570088206fe34ee82207c652802b0881dca2746d8220720a001870881b425816c82206826c8b4a08818d88fbf8c2205ebbc3a4e088168cd44a9422055c8db977088145f13f8682204d4d933fc088124f209be42204548f0e96088105caa00682203db965f830880e87373d04220369cb1eca) Kq
end
section
def na7D:Trial:=⟨910,19,8,28,[12,7]⟩
theorem nb2g:Taxed na7D 181 75:=TaxSpeed.sound (wrL 181 [0x10403e497458044003e24d1e64a0f0069,0x1040574c792d044005989259e4e08c041,0x40403f2ca53c8440043ce12c614052811,0x10408a6943d890401546bcd3b38073811,0x1040a4dc913d14401a11421db46094819,0x1040c0189ba694401db70548b360b5819,0x1040dc3d2cbb944021a20e6832c0d6819] ++ sameEnd 181 66 0x67d203a876b2dc2019654c7af62cb2dc201962ce6deb52b29c20196057e62484a29c20185de8ed2612a25c20185b818c5b7ca25c20185921cd16d6925c201756c9b89024921c2017547957e49c921c20175230b415d4921c20164fefd608e8821c20165ba00cea2a828fdb16590a5e7562828f9915567df8903e824f571553fae5242a824f151551812df1d0824ed3144f10dc8f2e820e91144ca9fa6572720e4f144a4c90aeaa720e0d1347f8a87326720dcb1345ae4a869a71cd8913436d7f84ec71cd471241364fceae71cd05123f08c3853671ccc31233a60ffdb0719c20113088d28bae719c20112ed2bb59d4719c20112d24bede1a719c20102b7ee2c436719c201029e12c6a64719c2010284ba0dad8719c200f26be44c474715c200f25391c7294715c200f23bc2bc3e8615c200e2247762032615c200e20dafe6cd6615c200e1f76c6fffa615c200d1e1ad19222615c200d1cc71f2e08615c200d1b7bb01e8a615c200c1eea17a86e6148610c1d76cd7f4c61481f0c1c0d3c0fec6147dd0b1aad5f1b9061479b0b195730e8f66147590b180aaa1a166107170a156b86ead27146d50a1440f1560c6106930a131f948db461065109120762f26861060f0910f84c4c046105cd090ff23d7b9a61058b080ef52024f2610549080e00da4f26610507080d154dfc005104c5070c3258b604510483070b57d31558510441070a85903c0c5103ff0609bb5d4ae45103bd0608f900d04a51037b06083e3a33a45103390506f7cb43c45102f7050656761d405102b50505bbab97744102730405270d110041023104049831e04c4101ef04) (wrB 116 27 21 0x230cecb25adb08a31fce7a234228c13924ace08a2ea6f9241c228b41c087e108a2b6e6e1c74228a77519f3708a285393fb002289b457a77c08a2556adacc42288f8e1e82308a2277f214d8220844fc6da50881fb78a316c220798af86c30881d158edc982206f3ff26740881a920615d0220656ea255a088182cdfbe9c2205c1695d4c08815e5f1b4482205336e992908813bcf32f902204ace3539c08811b17756ac22042da7408f) Kq
end
section
def nc93:Trial:=⟨417,27,10,30,[]⟩
theorem ni10:Taxed nc93 160 69:=TaxSpeed.sound (wrL 160 [0x104027a9ddf5844003192d858663e8009,0x104037c346c0105008d92026328031811,0x104048460c1114100b3f8da951a052811,0x104059651e3d14100d67defd704073811,0x10406b4ad01f14100fb379020f6094819,0x10407e1c30b21410122061f62ec0b5819,0x104091f9f1cb941029ec8fea3320d6819,0x1040a700c77e14102f2b768a92a0f7821,0x1040bd49aea3141034f28b7c726118821,0x5040d4ea35a094103af16d59f22139821,0x5040edf4cb7e18404173c05432015a829,0x6041087912d518404898f0d8b2017b829,0x50413a4a44d69840589fe2f992c19c829,0x61415993b6421c4061c9d69f12e1bd831,0x61417a83cd19a0406b82b46f7301de831,0x71419d22fc38a040753eaaa9b301ff831,0x7181c1784068a440801514aa932220839,0x8181e78954d628408b885dc2f34241839,0x81c20f5ae10c28608097ff64936c08039,0x91c238f0a0e42c40a37f9dd1136283841,0x9202644d86e93040b0ce983dd382a4841,0x92029173d9c93060a1d1e87073ac30041,0xa242c0654d6eb860ae4202ca93cc44049,0xa242f12318523850dba3503413c307849,0xa28323ae058fbc50eb9df2f733e328849] ++ sameEnd 160 42 0x4b57c87d5282d8d8174950710aa88298d817474fa13ff48298d81745556338ac8258d8164361c0fa468258d8164174c473fa8258d8163f8e777ea08218d8153daee3dc568218d815468c186806840f15154466a8f66473ced314424948d7c8734e91144034031e48730e4f143e26e2bec8730e0d133c21f2902e72cdcb133a253d4aa0728d89133830cd867c728d47123644adbb46724d05123460e83e66724cc31232858741c0724c81112f7ea9d952824c3f112dbe54a674820bfd112c065321de820bbb102a56aebc56820b791028af70bb3e81cb37102710a235c481caf50f257a4c118e81cab30f23ec76fefa81ca710f22672b74c081ca2f0e20ea71aaf68189ed0e1f7651955c8189ab0e1e0ad2dcaa8189690d1ca7fcd6fe8189270d1b4dd67eec8188e50d19fc6669548188a30c18b3b2b9668188610c1773c112e281481f0c163c9689ee8147dd0b150e37906091479b0b13e8a7dfca9147590b12cbea5fe49147170a10c467583cf146d50a0d601a10d4f198d80a) (wrB 112 33 14 0xa38af80c5c0028e2a4a7a87c0a38a2ef9f6eb28c273487ea58a3096d1a37bb28c243b988cc4a308b2891a9620c2160198b988307ff6126d020c1ea271d35c828753bb3d2a20a1c03013ca88286afae569720a19821f61482286134f2ea408a17201a13e022857eafd2fa08a14dd335bb42284f1df0f3e08812b99ecc3822046ce7a9ac08810b57e03142203efcf61200880ed0dc06c422037a9598ca0880d0ba72c9022030d3198860880b65a916f82202a790439f08809de7c4b3822024991241108808757ed41c2201f302a924) Kq
end
section
def nc94:Trial:=⟨1700,12,8,14,[18,13,7]⟩
theorem ni13:Taxed nc94 229 98:=TaxSpeed.sound (wrL 229 [0x1100355d955a04100456cd31632168099,0x104085a79a28844005f77ee1830104071,0x1040ac19afea0440075bbe6f22c08c041,0x1040d3b44cbe84400fc7011fe60073811,0x1040fb717f8290402602d22797e094819,0x10412402f9470440539fdc0adb40b5819] ++ sameEnd 229 90 0xe13eab5e6ea363a021dd0bdac610a323a021d8e272108c92e3a020d4c27b3d9292e3a020d0ac003b0492a3a020cc9f0ae4d082a3a01fc89ba504ac8263a01fc4a1d851da8263a01fc0b1ae70d88263a01ebccb30f3228223a01eb8ee6956d21223a01eb51b61064e1223a01db1522157e01223a01dad92b38d521223a01da87783719e8223a01ca4d2d28d788223a01ca137fc94608223a01c9da70a64fa8223a01b9a2004c72471e3a01b96a2f46b4c11e3a01b932fe1e9b611e3a01a8fc6d5c1ba11e3a01aa589fe0eda1292f31aa19c6b31e01252b1199dbac7663012526f1999e51c304012522d19961b72f14a1251eb18925dd4e5da1211a9188eac4b2424121167188b06de9a4a12112517876d980c801210e31783e08012ec11d0a117805f9f177011d05f167ceafd533811d01d167982a2cc1611cfdb166436532b3e1063a015616752db741063a0155ea2cfd8b41063a0155be8d027e41063a01459395993b01063a014569471a8bc1063a01453fa1db18c1063a013516a62b2021063a0134ee54562701063a0134c6aca2a341063a01249faf519de1063a0124795c9e4ba1063a012453b4bd9c81063a0114108b763e21063a0113ed1045ff81063a0113ca3d086401063a0103a811d96a81063a0103868ecc70e1063a010365b3eb7ae1063a00f345813665e1063a00f325f6a20861063a00f30714173c81063a00e2e8d971d181063a00e34b504a65c1149ab0e32937845e41149690d307e3c6ffc1149270d2e7549b0ac1148e50d2c7897192e1148a30c2a881a1d421108610c28a3c66d4e11081f0c26cb8dcd001107dd0b24ff5fe63011079b0b233f2a17d61107590b218ad740ca1107170a1ddcab65561106d50a1c547366761106930a1ad77ccbdc110651091965a9845011060f0917fed7dc661105cd0916a2e22ba611058b0815519e7c9411054908140ade2fec1105070812ce6d9b841104c507119c13a5b4110483071073915e42110441070f54a1963e1103ff060e3ef8785e4103bd060d324323d041037b060c2e274bc8410339050a514f36b04102f705096e139d824102b50508921db65c4102730407bcf62c464102310406ee1c8c1a4101ef0406250706ae1101ad03) (wrB 119 19 29 0x220ee2eb6f5e08839b930b70c220dfb77e8490883629c07358220d1b3617e508832b72bc764220c422f8c190882f61923800220b706a618e0882c2904bf98220aa5e8dd8d088290d8419a82209e2a8f98a088260efed258220926a3df11088232d4f151c220871cd52f708820683836e02207c4130f12) Kq
end
section
def nb2j:Trial:=⟨550,10,12,60,[]⟩
theorem nda0:Taxed nb2j 173 67:=TaxSpeed.sound (wrL 173 [0x10401a67c8400440026ac156c301cc009,0x104042818858044007c4f50acb0031811,0x14400e49450b0052810,0x10406a2e0509144011092de0f40073811,0x10407f15352e944013d3c236f2c094819,0x104094e70058144016dde4ba3200b5819,0x1040abc58f6f14401a058dcc1160d6819,0x1040c3cf648d14401d78d6075100f7821,0x1040dd1f943d14402107f3a4b0a118821,0x4040f7cdfa1004403dc2b2ee508139821,0x184051551302c15a828,0x104131961702984059ba8ae7d5817b829] ++ sameEnd 173 53 0x4e46393bf0a51ae0174c1c6eff8aa41ae01649f9fd90ce939ae01647deee66e8931ae01645cb4ae222931ae01543bf1c4b5c92dae01541ba6bd388829ae0153fbd4292f8829ae0143dc7a988b4825ae0143bd9a999a0825ae01439f34b8f9e821ae0133814981878821ae013363d97c4cc721ae013346e5306ac71dae01232a6d2303071dae01230e71d71d071dae0122f2f3cd88471dae0112c59b93e3471dae0112abb044c8271dae01129240fd78471dae0102794e3371a71dae010260d85955e719ae010248dfdeb0a719ae00f231652fb6c719ae00f21a68b4fb8719ae00f203ead31ce719ae00e1edebea62c719ae00e1d86c56512719ae00e1c36c6d2a0719ae00d1aeec7f5e0719ae00d19aecd6e6a619ae00d1876db688e619ae00c1746f58fbc615ae00c161f1efed8615ae00c14ff5a2e2e615ae00b13e7a8dea8615ae00b12d80c01d0615ae00b11d0839e18615ae00a0fe2a25144719ae00a0ef644e492719ae00a0e11abf1c4715ae0090d34d3bf3e715ae0090c5fb6fc9e715ae0090b924e854e715ae0080acc911926715ae0080bdb4a4180714507080b040f93ce6144c5070a35ab9abc61048307097005101a6104410708b2fda1d66103ff0607fe7133ae6103bd060752350a8a61037b0606ae16e1b651033905) (firstRun 120 (sameEnd 120 30 0x13b9293364519298101301b3681e51929810124d94ba5a51529810119cd2933c5152980f10ef722fba1152980f1045789d9a1152980f0f9eeab8141152980e0efbcd23f81152980e0e5c244b601152980e0dbff458ce1152980d0d274131981152980d0c920e6fa81112980d0c005f5a641112980c0b7236de941112980c0ae797854c1112980c0a6083698a1052980b09dcfc2c881052980b0b0a16f4461147590b0a7766b5ce1147170a09e8e7c6421146d50a095e9920621146930a08d878c98011465109085683b49411060f0907d8b5a1ae1105cd09075f08f97a11058b0806e976a468110549080677f5dd2e11050708060a7bfe641104c50705a0fc4aee11048307053b67b14811044107) 16 3) Kq
end
section
def na7F:Trial:=⟨550,21,10,30,[]⟩
theorem nb2m:Taxed na7F 180 73:=TaxSpeed.sound (wrL 180 [0x10401af0861a044001f4aecde2012c009,0x104043dc415d8440084ac5cf2c8031811,0x104057d2a72594400dcd0d61944052811,0x10406c6b814f14401064976b52a073811,0x104081d47d9f14101314cf87118094819,0x10409835dd51141015f151b910c0b5819,0x1040afb38ef104102ad282a9b020d6819,0x1040c86d94bc941039208c843540f7821,0x1040e280427a94403f932f34d4c118821,0x1040fe04782a944046a96355948139821,0x50411b0fe27514404dff494b14415a829,0x504139b540c9184055edd58454217b829,0x1041745d15a4984068d0fd95b5019c829,0x5041986071d4984072d18e4c1501bd831,0x6041be332a251c407dd430771521de831,0x6141e5e028ab20408974df7cb541ff831,0x71420f70ad2220409515755db54220839,0x71823aec825f2040a13d0c45354241839,0x8182685a2e712440aeb415f8f56262839,0x91c297bf1d6c2860a02edd45758d5c041,0x91c2c91fc721a840cac9ce655582a4841,0xa1c2fc7fd016ac60b924e854f5ad70041,0xb20331e2262c2c50e96c0d7015a2e6849,0xb2036949196bb450fa4f0e9cf5c307849,0xc243a2b67168b460e344ea44f5ed98049,0xd243de2b7fa4b8511cfda38975e349851,0xd2841ba92f5c3c6101ea6a99760dac051] ++ sameEnd 180 44 0x5fb4975182c3dbf8195d43f56a7ac39bf8185adad8e20cb35bf81858794b860ab31bf818561f571070b2dbf81753cd052728b2dbf81751825f5bc8a29bf8174f3f6f2b44a29bf8164d043dfd98a29bf8164ad0d52568a25bf81648a53ddf8ea25bf815468181529ca25bf8154465a88e50921bf8154251bc8af4921bf8144045c628a2921bf8143e41ce2e82921bf8143c45dd49e0921bf8133a51fc0d2a91dbf813386632eecc91dbf81336828a47e891dbf8123e13dcf9a6928d05123bece72cbe924cc31239cfa2e76a924c8111365663b290a24c3f11345830778aa20bfd112abd11a95ca1dbf810291ca1706ea1dbf8102e9745cb82a20b371025f45b1a02a1dbf80f246c92a0aca19bf80f22ed0f5af4a19bf80f2175d78acaa19bf80e2006f12e72a19bf80e1ea061f9aca19bf80e1d422f4de6a19bf80d1bec5e313ca19bf80d1a9ef34438a19bf80d1959f2b5f2a19bf80c181d60366aa19bf80c16e93ee6e0a19bf80c15bd9147a0b19bf80b149a592314b19bf80b137f977582b19bf80b126d4c5100b19bf80a) (wrB 115 31 16 0x238b93ad3ced08e2caaa39a58238ac37c36af08c2978aa132c2309fab70f3b08c266493e5f4230939774a8008c236ec3aa9823087fd4a18e08a2097944e342287cde4bed308a1ddf57e0d0228723bae78408a1b46560dec228681678d0b08a18ccca28702285e6f7bf9d08a1672e0ab0c2205547479750881438b406c02204c9e1b7d6088121e488f142204473d548508810238749d42203cc7d8fd00880e48375d5c2203598f39020880c8bf5d2782202ee5362260880aee2b5f7822028a9c8e16) Kq
end
section
def nda3:Trial:=⟨1100,12,11,36,[2]⟩
theorem ni2s:Taxed nda3 229 95:=TaxSpeed.sound (wrL 229 [0x41013445f0c21100256790da5704100243cbb08160c801a,0x10406c041f56044008af3eff29a5f0011,0x10408b59ca398440144c5118966052811,0x1040ab52729994401c19eaa33be073811,0x1040cc2142e79440209e404e5a4094819,0x1040edf37f1414402523e5bd98e0b5819,0x104110f2660b14402a0043cdb800d6819,0x10413543cf5a04105137fa52f760f7821] ++ sameEnd 229 85 0xd066584ba89423a020cc527146f293e3a020c84814966083a3a01fc4474c45108363a01fc050224ebc8323a01fbc62a09fa082e3a01eb87ed1145882e3a01eb4a4bd79c482a3a01eb0d46f8ce872a3a01dad0df0fac07263a01da9514b60127263a01da44e16c77282a3a01ca0ac2b190882a3a01c9d142252988263a01c998605beb88263a01b9601de96e28263a01b9287b603248263a01b8f179519ca8223a01a8bb184df027223a01a88558e447c7223a01a8503ba28ea7223a01981bc11579871e3a0197e7e9c87d671e3a0197b4b645c6871e3a01878227162e871e3a0187503cc130871e3a01871ef7ccddc71e3a0176ee58bdcf071e3a0176be601716e71e3a01768f0e5a30871a3a0166606406ee671a3a016632619b66271a3a0166050793db661a3a0155d8566aa7461a3a0155ac4e981e661a3a015580f09274261a3a0145563ccd99c61a3a01452c33bb1c661a3a014502d5c9fc861a3a0134da236684061a3a0134b21cfa15a61a3a01348ac2eaf8461a3a012464159c1cc6163a01243e156cdc26163a012418c2b8afc6163a0113d96178c626163a0113b63990fa86163a011393bc868cc6163a010371eaa42826163a010350c42f0bc6163a01033049668986163a00f3107a837686163a00f2f157b78a46163a00f2d2e12ca9a6163a00e2b517041da6163a00e297f955af86163a00e27b882eab46163a00d25fc390c0c6163a00d244ab70c326163a00d22a3fb53fa6163a00c2108034e786163a00c1f76cb4c826163a00c1df04e64986163a00b218c7eb11461479b0b1fd95132466147590b1e32aeb9fa6147170a1ae7e105086146d50a196cafa58e6146930a17fd73ffa061065109169a1b4ad861060f0915428f85526105cd0913f6b70f0861058b0812b67439d6610549081181a4cd82610507081058217f1c6104c5070f39bd5b90510483070e2645256e510441070d1d7ea6b25103ff060c1f27f7a05103bd060b2af6bd0a51037b060a409760f25103390508a9ebcb845102f70507dfdba7825102b505071e42cdce410273040664a6c75c41023104) (wrB 119 24 23 0x8a34ccd12478228cc399b9fb08a315779f078228bea04d1b508a2e003b4d1c228b17fe6d0208a2ac7556f64220a4d952a4b08827acfcb3bc22098ad47ea008824b157f15c2208cfc440a608821d47e7b1c22081c681d410881f1675c038220770bef24d0881c772e7d802206ccc20b8a08819f6816fa4220630643dde08817942b774822059b90dd51088154fc9220c22050e2a8b06) Kq
end
section
def nda4:Trial:=⟨750,7,12,57,[1]⟩
theorem ni2v:Taxed nda4 185 73:=TaxSpeed.sound (wrL 185 [0x4100e4bb668211001a42d0f6bf0410019217afc1008c012,0x10405034dcda0440081f9b57e8e031811,0x1040679611c004501044979b74e052811,0x104015435ae16073810,0x104098350c6f144018f66fb1d62094819,0x1040b1c437e614401c88f7a09500b5819,0x1040cc57cda01440205d72987440d6819,0x1040e80f2ec89440247b6f15d3c0f7821,0x10410506c152944028d9bd5c336118821,0x10412358143484404c8217c4f32139821] ++ sameEnd 185 61 0x63e1dbd276941cc019615c8a4bc8939cc0185edf04fc9a835cc0185c695567ba831cc01859fb84f9ea82dcc01757959d0956829cc0175537a6d524829cc01752e1ab84d8725cc0165093b427ba725cc0164e4dc9b416721cc0164c0ff50680721cc01549da3ee0ec721cc01547acafe9b671dcc015458750aa9071dcc014436a298f4a61dcc014415542e47e61dcc0143f48a4d61261dcc0133d44576d8e61dcc0133b4862903e619cc0133954cdfd26619cc0123769a14ab6619cc0123586e3e42e619cc01233ac9d06c8619cc011309004f604619cc0112ed0faefec619cc0112d1a4e66e0619cc0102b6c05bf56619cc01029c6271fe0619cc0102828b86be6615cc00f2693bf3db0615cc00f250740dfaa615cc00f23834244d6615cc00e2207c80034615cc00e2094d63b1c615cc00e1f2a70aa48515cc00d1dc89a816c515cc00d1c6f566526515cc00d1b1ea65b18515cc00c19d68bb7c6515cc00c1897070a10515cc00c17601803de515cc00b1631bd5fa4515cc00b150bf4c234515cc00b13eeba9898515cc00a11c4117ae2515cc00a10c4265aca515cc00a0fcc6d453c515cc0090edcdde320515cc0090df56dd938515cc0090f6dbe9dd051458b080e6fd83242514549080d7b4f0ba0510507080c9009d2505104c5070badeac09e510483070ad4cf118c510441070a048e60f05103ff06093cf9fd245103bd06087ddc2b5441037b0607c6f76070410339050690b04df85102f70505f3c120384102b505) (firstRun 122 (sameEnd 122 28 0x14d1a40d381152e81014155fd7901152e810135c7cf63c1152e81012a70018701052e80f11f4edb4ae1052e80f11464a04ae1052e80f109b1900f01052e80e0ff35e5bb41052e80e0f4f1d7b641052e80e0eae5974661052e80d0e111502221052e80d0fe0697aa21148e50d0f2f45d26c1148a30c0e8248e34a1148610c0dd973dc2011481f0c0d34c749ba1147dd0b0c9443073a11479b0b0bf7e62cd01147590b0b5faefc801107170a0acb9accf01106d50a0a3ba5f1e21106930a09afcba26211065109092805dc4811060f0908a44d45101105cd0908249907de11058b0807a8deb08c1105490807311203c21105070806bd24d42e1104c507) 18 3) Kq
end
end Aster71.Tests
end
