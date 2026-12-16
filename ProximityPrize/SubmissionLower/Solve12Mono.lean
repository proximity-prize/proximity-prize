import ProximityPrize.SubmissionLower.Proof08Pricing

/-!
The mixed price is monotone in the chart as well as in the equations.
We use the fifth difference of the public integral. Its additivity
reduces positivity to coordinate directions and four chamber rays.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

namespace Koala6979.Solve12
noncomputable section

open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Contact83Low48Price (BentCap bentIntegral)
open Contact83Low48BentLattice (Chamber)

namespace Polar
abbrev V:=ℕ × ℕ × ℕ × ℕ
abbrev Fn:=V → ℤ

def step (v:V) (f:Fn):Fn:=fun x => f (x+v) - f x

def Degree:ℕ → Fn → Prop
  | 0,f => ∀ x y,f x = f y
  | n+1,f => ∀ v,Degree n (step v f)

variable {m n:ℕ} {f g:Fn}

theorem Degree.plus (h:Degree m f) (k:Degree m g) :
    Degree m (fun x => f x + g x):=by
  induction m generalizing f g with
  | zero =>
    rw [Degree] at h k ⊢
    intro x y
    rw [h x y,k x y]
  | succ m ih =>
    rw [Degree] at h k ⊢
    intro v
    have he:step v (fun x => f x + g x) = fun x => step v f x + step v g x:=by
      funext x
      unfold step
      ring
    rw [he]
    exact ih (h v) (k v)

theorem Degree.minus (h:Degree m f) (k:Degree m g) :
    Degree m (fun x => f x - g x):=by
  induction m generalizing f g with
  | zero =>
    rw [Degree] at h k ⊢
    intro x y
    rw [h x y,k x y]
  | succ m ih =>
    rw [Degree] at h k ⊢
    intro v
    have he:step v (fun x => f x - g x) = fun x => step v f x - step v g x:=by
      funext x
      unfold step
      ring
    rw [he]
    exact ih (h v) (k v)

theorem Degree.shift (h:Degree m f) (a:V) :
    Degree m (fun x => f (x+a)):=by
  induction m generalizing f with
  | zero =>
    rw [Degree] at h ⊢
    exact fun x y => h _ _
  | succ m ih =>
    rw [Degree] at h ⊢
    intro v
    have he:step v (fun x => f (x+a)) = fun x => step v f (x+a):=by
      funext x
      simp only [step,add_right_comm x v a]
    rw [he]
    exact ih (h v)

theorem Degree.constMul (h:Degree 0 f) (k:Degree n g) :
    Degree n (fun x => f x * g x):=by
  rw [Degree] at h
  induction n generalizing g with
  | zero =>
    rw [Degree] at k ⊢
    intro x y
    rw [h x y,k x y]
  | succ n ih =>
    rw [Degree] at k ⊢
    intro v
    have he:step v (fun x => f x * g x) = fun x => f x * step v g x:=by
      funext x
      simp only [step,h (x+v) x,mul_sub]
    rw [he]
    exact ih (k v)

theorem Degree.times (h:Degree m f) (k:Degree n g) :
    Degree (m+n) (fun x => f x * g x):=by
  induction m generalizing f n g with
  | zero =>
    rw [zero_add]
    exact h.constMul k
  | succ m ih =>
    induction n generalizing f g with
    | zero =>
      rw [add_zero,show (fun x => f x * g x) = fun x => g x * f x from
        funext fun _ => mul_comm _ _]
      exact k.constMul h
    | succ n jh =>
      rw [Nat.add_succ,Degree]
      intro v
      have he:step v (fun x => f x * g x) =
          fun x => step v f x * g x + f (x+v) * step v g x:=by
        funext x
        unfold step
        ring
      rw [he]
      apply Degree.plus
      · rw [Nat.succ_add,← Nat.add_succ]
        have hf:Degree m (step v f):=by rw [Degree] at h; exact h v
        exact ih hf k
      · have hk:Degree n (step v g):=by rw [Degree] at k; exact k v
        exact jh (h.shift v) hk

theorem Degree.power (h:Degree 1 f) (n:ℕ):Degree n (fun x => f x ^ n):=by
  induction n with
  | zero =>
    rw [Degree]
    intro x y
    simp only [pow_zero]
  | succ n ih =>
    simp only [pow_succ]
    exact ih.times h

def F (x:V):=bentIntegral x.1 x.2.1 x.2.2.1 x.2.2.2

theorem integral:Degree 5 F:=by
  have hb:Degree 1 (fun x => (x.1:ℤ)):=by
    rw [Degree]
    intro v
    rw [Degree]
    intro x y
    simp only [step,Prod.fst_add,Nat.cast_add,add_sub_cancel_left]
  have hj:Degree 1 (fun x => (x.2.1:ℤ)):=by
    rw [Degree]
    intro v
    rw [Degree]
    intro x y
    simp only [step,Prod.snd_add,Prod.fst_add,Nat.cast_add,add_sub_cancel_left]
  have ht:Degree 1 (fun x => (x.2.2.1:ℤ)):=by
    rw [Degree]
    intro v
    rw [Degree]
    intro x y
    simp only [step,Prod.snd_add,Prod.fst_add,Nat.cast_add,add_sub_cancel_left]
  have hh:Degree 1 (fun x => (x.2.2.2:ℤ)):=by
    rw [Degree]
    intro v
    rw [Degree]
    intro x y
    simp only [step,Prod.snd_add,Nat.cast_add,add_sub_cancel_left]
  have c (z:ℤ):Degree 0 (fun _ => z):=by rw [Degree]; exact fun _ _ => rfl
  have h₀:= (c (-576)).times (hh.power 5)
  have h₁:=h₀.plus (((c 160).times (ht.power 2)).times (hh.power 3))
  have h₂:=h₁.minus (((c 480).times (ht.power 3)).times (hh.power 2))
  have h₃:=h₂.plus (((c 540).times (ht.power 4)).times hh)
  have h₄:=h₃.plus (((c 960).times hj).times (hh.power 4))
  have h₅:=h₄.minus ((((c 320).times hj).times ht).times (hh.power 3))
  have h₆:=h₅.plus ((((c 960).times hj).times (ht.power 2)).times (hh.power 2))
  have h₇:=h₆.minus ((((c 1200).times hj).times (ht.power 3)).times hh)
  have h₈:=h₇.minus (((c 480).times (hj.power 2)).times (hh.power 3))
  have h₉:=h₈.minus ((((c 480).times (hj.power 2)).times ht).times (hh.power 2))
  have h₁₀:=h₉.plus ((((c 840).times (hj.power 2)).times (ht.power 2)).times hh)
  have h₁₁:=h₁₀.plus (((c 240).times (hj.power 3)).times (hh.power 2))
  have h₁₂:=h₁₁.minus ((((c 240).times (hj.power 3)).times ht).times hh)
  have h₁₃:=h₁₂.minus (((c 960).times hb).times (hh.power 4))
  have h₁₄:=h₁₃.plus ((((c 640).times hb).times ht).times (hh.power 3))
  have h₁₅:=h₁₄.minus ((((c 1440).times hb).times (ht.power 2)).times (hh.power 2))
  have h₁₆:=h₁₅.plus ((((c 1440).times hb).times (ht.power 3)).times hh)
  have h₁₇:=h₁₆.plus ((((c 640).times hb).times hj).times (hh.power 3))
  have h₁₈:=h₁₇.plus (((((c 960).times hb).times hj).times ht).times (hh.power 2))
  have h₁₉:=h₁₈.minus (((((c 1440).times hb).times hj).times (ht.power 2)).times hh)
  have h₂₀:=h₁₉.minus ((((c 480).times hb).times (hj.power 2)).times (hh.power 2))
  exact h₂₀.plus (((((c 480).times hb).times (hj.power 2)).times ht).times hh)

def five (a b c d e:V):=step a (step b (step c (step d (step e F)))) 0

theorem swap (a b:V) (f:Fn):step a (step b f) = step b (step a f):=by
  funext x
  simp only [step,add_right_comm x a b]
  ring

theorem add1 (a a' b c d e:V) :
    five (a+a') b c d e = five a b c d e + five a' b c d e:=by
  have h:=integral
  change ∀ i j k l m x y:V,step m (step l (step k (step j (step i F)))) x =
    step m (step l (step k (step j (step i F)))) y at h
  have h' :=h e d c b a' a 0
  change step a' (step b (step c (step d (step e F)))) a = five a' b c d e at h'
  rw [← h']
  unfold five
  simp only [step,zero_add]
  ring

theorem add2 (a b b' c d e:V) :
    five a (b+b') c d e = five a b c d e + five a b' c d e:=by
  unfold five
  rw [swap a (b+b'),swap a b,swap a b']
  exact add1 b b' a c d e

theorem add3 (a b c c' d e:V) :
    five a b (c+c') d e = five a b c d e + five a b c' d e:=by
  unfold five
  rw [swap b (c+c'),swap b c,swap b c']
  exact add2 a c c' b d e

theorem add4 (a b c d d' e:V) :
    five a b c (d+d') e = five a b c d e + five a b c d' e:=by
  unfold five
  rw [swap c (d+d'),swap c d,swap c d']
  exact add3 a b d d' c e

theorem add5 (a b c d e e' :V) :
    five a b c d (e+e') = five a b c d e + five a b c d e' :=by
  unfold five
  rw [swap d (e+e'),swap d e,swap d e']
  exact add4 a b c e e' d

def vec (a:BentCap):V:= (a.1.b,a.1.j,a.1.t,a.2)

theorem expand (a b c d e:BentCap) :
    ambientMixZ a b c d e = five (vec a) (vec b) (vec c) (vec d) (vec e):=by
  have sub: [a,b,c,d,e].sublists =
      [[],[a],[b],[a,b],[c],[a,c],[b,c],[a,b,c],
       [d],[a,d],[b,d],[a,b,d],[c,d],[a,c,d],[b,c,d],[a,b,c,d],
       [e],[a,e],[b,e],[a,b,e],[c,e],[a,c,e],[b,c,e],[a,b,c,e],
       [d,e],[a,d,e],[b,d,e],[a,b,d,e],[c,d,e],[a,c,d,e],[b,c,d,e],[a,b,c,d,e]]:=rfl
  unfold ambientMixZ
  rw [sub]
  simp only [five,step,zero_add,F,vec,Prod.fst_add,Prod.snd_add,
    List.foldl,List.length,Contact83Low48Price.addBent,Shape.plus,show (0:V) = (0,0,0,0) by rfl]
  norm_num only
  ring

abbrev r0:V:= (1,0,0,0)
abbrev r1:V:= (1,1,0,0)
abbrev r2:V:= (3,3,1,0)
abbrev r3:V:= (6,6,2,1)

def plain (P:V → Prop):=P r0 ∧ P r1 ∧ P r2
def rays (P:V → Prop):=plain P ∧ P r3
def axes (P:V → Prop):=P r0 ∧ P (0,1,0,0) ∧ P (0,0,1,0) ∧ P (0,0,0,1)

def Ad (f:Fn):= ∀ x y,f (x+y) = f x + f y

/-- The same basis check provides the factor of 480 needed to undo
the floor in the prefix comparison. -/
def Good (z:ℤ):=0 ≤ z ∧ z % 480 = 0

theorem Good.add {x y:ℤ} (hx:Good x) (hy:Good y):Good (x+y):=by
  refine ⟨add_nonneg hx.1 hy.1,?_⟩
  rw [Int.add_emod,hx.2,hy.2] <;> decide

theorem nonneg_mul (h:Ad f) (x:V) (hx:Good (f x)) (n:ℕ) :
    Good (f (n • x)):=by
  induction n with
  | zero =>
    rw [zero_smul]
    have h₀:=h 0 0
    rw [zero_add] at h₀
    unfold Good
    omega
  | succ n ih =>
    rw [succ_nsmul,h _ _]
    exact Good.add ih hx

theorem four (h:Ad f) (a b c d:V)
    (ha:Good (f a)) (hb:Good (f b)) (hc:Good (f c)) (hd:Good (f d))
    (i j k l:ℕ):Good (f (i • a + j • b + k • c + l • d)):=by
  unfold Ad at h
  rw [h,h,h]
  exact Good.add (Good.add (Good.add (nonneg_mul h _ ha i)
    (nonneg_mul h _ hb j)) (nonneg_mul h _ hc k)) (nonneg_mul h _ hd l)

private theorem scaled (i x y z w:ℕ) :
    i • ((x,y,z,w):V) = (i*x,i*y,i*z,i*w):=by
  simp only [Prod.smul_mk] <;> simp only [nsmul_eq_mul,Nat.cast_id]

theorem cone (h:Ad f) {x:BentCap} (hx:Chamber x)
    (test:rays (fun y => Good (f y))):Good (f (vec x)):=by
  obtain ⟨⟨a,b,c⟩,d⟩:=test
  obtain ⟨⟨u,v,w⟩,z⟩:=x
  have he: (u-v) • r0 + (v-3*w) • r1 + (w-2*z) • r2 + z • r3 =
      vec (⟨u,v,w⟩,z):=by
    simp only [Chamber] at hx
    simp only [r0,r1,r2,r3,vec,scaled,Prod.mk_add_mk,Prod.mk.injEq]
    omega
  rw [← he]
  exact four h _ _ _ _ a b c d _ _ _ _

theorem face (h:Ad f) {x:Shape} (hx:x.j ≤ x.b ∧ 3*x.t ≤ x.j)
    (test:plain (fun y => Good (f y))):Good (f (vec (x,0))):=by
  obtain ⟨a,b,c⟩:=test
  have he: (x.b-x.j) • r0 + (x.j-3*x.t) • r1 + x.t • r2 + (0:ℕ) • r0 =
      vec (x,0):=by
    simp only [r0,r1,r2,vec,scaled,Prod.mk_add_mk,Prod.mk.injEq]
    omega
  rw [← he]
  exact four h _ _ _ _ a b c a _ _ _ _

theorem orthant (h:Ad f) (x:V) (test:axes (fun y => Good (f y))):Good (f x):=by
  obtain ⟨a,b,c,d⟩:=test
  obtain ⟨i,j,k,l⟩:=x
  have he:i • r0 + j • ((0,1,0,0):V) + k • ((0,0,1,0):V) +
      l • ((0,0,0,1):V) = (i,j,k,l):=by
    simp only [r0,scaled,Prod.mk_add_mk,Prod.mk.injEq]
    omega
  rw [← he]
  exact four h _ _ _ _ a b c d _ _ _ _

def row (a b c:V):Prop:=rays fun d => rays fun e => Good (five a b c d e)

private theorem test000:row r0 r0 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test001:row r0 r0 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test002:row r0 r0 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test003:row r0 r0 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test010:row r0 r1 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test011:row r0 r1 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test012:row r0 r1 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test013:row r0 r1 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test020:row r0 r2 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test021:row r0 r2 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test022:row r0 r2 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test023:row r0 r2 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test100:row r1 r0 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test101:row r1 r0 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test102:row r1 r0 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test103:row r1 r0 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test110:row r1 r1 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test111:row r1 r1 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test112:row r1 r1 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test113:row r1 r1 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test120:row r1 r2 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test121:row r1 r2 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test122:row r1 r2 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test123:row r1 r2 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test200:row r2 r0 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test201:row r2 r0 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test202:row r2 r0 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test203:row r2 r0 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test210:row r2 r1 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test211:row r2 r1 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test212:row r2 r1 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test213:row r2 r1 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test220:row r2 r2 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test221:row r2 r2 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test222:row r2 r2 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem test223:row r2 r2 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel

theorem grid:plain (fun a => plain (fun b => axes (fun c => row a b c))):=
  ⟨⟨⟨test000,test001,test002,test003⟩,
     ⟨test010,test011,test012,test013⟩,
     ⟨test020,test021,test022,test023⟩⟩,
   ⟨⟨test100,test101,test102,test103⟩,
     ⟨test110,test111,test112,test113⟩,
     ⟨test120,test121,test122,test123⟩⟩,
   ⟨⟨test200,test201,test202,test203⟩,
     ⟨test210,test211,test212,test213⟩,
     ⟨test220,test221,test222,test223⟩⟩⟩


theorem plain_map {P Q:V → Prop} (h: ∀ x,P x → Q x) (k:plain P):plain Q:=
  ⟨h _ k.1,h _ k.2.1,h _ k.2.2⟩
theorem rays_map {P Q:V → Prop} (h: ∀ x,P x → Q x) (k:rays P):rays Q:=
  ⟨plain_map h k.1,h _ k.2⟩
theorem axes_map {P Q:V → Prop} (h: ∀ x,P x → Q x) (k:axes P):axes Q:=
  ⟨h _ k.1,h _ k.2.1,h _ k.2.2.1,h _ k.2.2.2⟩

variable {p q:Shape} {c d e:BentCap}

def Wide (x:Shape) := x.j ≤ 2*x.b+x.t ∧ 3*x.t ≤ x.j
abbrev v2:V:=(1,2,0,0)
abbrev v3:V:=(1,3,1,0)
def wideP (P:V → Prop):= P r0 ∧ P r1 ∧ P v2 ∧ P v3

theorem wideMap {P Q:V → Prop} (h: ∀ x,P x → Q x) (k:wideP P):wideP Q:=
  ⟨h _ k.1,h _ k.2.1,h _ k.2.2.1,h _ k.2.2.2⟩

theorem wideFace (h:Ad f) {x:Shape} (hx:Wide x)
    (test:wideP (fun y => Good (f y))):Good (f (vec (x,0))):=by
  obtain ⟨a,b,c,d⟩:=test
  let k:=min (x.b-x.t) (x.j-3*x.t)
  have he: (x.b-x.t-k) • r0 + (2*k-(x.j-3*x.t)) • r1 +
      (x.j-3*x.t-k) • v2 + x.t • v3 = vec (x,0):=by
    simp only [k,r0,r1,v2,v3,vec,scaled,Prod.mk_add_mk,Prod.mk.injEq,Wide] at *
    omega
  rw [← he]
  exact four h _ _ _ _ a b c d _ _ _ _

private theorem wideTest030:row r0 r3 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest031:row r0 r3 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest032:row r0 r3 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest033:row r0 r3 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest130:row r1 r3 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest131:row r1 r3 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest132:row r1 r3 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest133:row r1 r3 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest200:row v2 r0 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest201:row v2 r0 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest202:row v2 r0 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest203:row v2 r0 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest210:row v2 r1 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest211:row v2 r1 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest212:row v2 r1 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest213:row v2 r1 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest220:row v2 r2 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest221:row v2 r2 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest222:row v2 r2 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest223:row v2 r2 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest230:row v2 r3 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest231:row v2 r3 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest232:row v2 r3 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest233:row v2 r3 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest300:row v3 r0 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest301:row v3 r0 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest302:row v3 r0 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest303:row v3 r0 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest310:row v3 r1 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest311:row v3 r1 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest312:row v3 r1 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest313:row v3 r1 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest320:row v3 r2 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest321:row v3 r2 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest322:row v3 r2 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest323:row v3 r2 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest330:row v3 r3 r0:=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest331:row v3 r3 (0,1,0,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest332:row v3 r3 (0,0,1,0):=by
  simp only [row,rays,plain,Good]
  decide +kernel
private theorem wideTest333:row v3 r3 (0,0,0,1):=by
  simp only [row,rays,plain,Good]
  decide +kernel

theorem wideGrid:wideP (fun a => rays (fun b => axes (fun c => row a b c))):=
  ⟨⟨⟨⟨test000,test001,test002,test003⟩,⟨test010,test011,test012,test013⟩,⟨test020,test021,test022,test023⟩⟩,⟨wideTest030,wideTest031,wideTest032,wideTest033⟩⟩,
    ⟨⟨⟨test100,test101,test102,test103⟩,⟨test110,test111,test112,test113⟩,⟨test120,test121,test122,test123⟩⟩,⟨wideTest130,wideTest131,wideTest132,wideTest133⟩⟩,
    ⟨⟨⟨wideTest200,wideTest201,wideTest202,wideTest203⟩,⟨wideTest210,wideTest211,wideTest212,wideTest213⟩,⟨wideTest220,wideTest221,wideTest222,wideTest223⟩⟩,⟨wideTest230,wideTest231,wideTest232,wideTest233⟩⟩,
    ⟨⟨⟨wideTest300,wideTest301,wideTest302,wideTest303⟩,⟨wideTest310,wideTest311,wideTest312,wideTest313⟩,⟨wideTest320,wideTest321,wideTest322,wideTest323⟩⟩,⟨wideTest330,wideTest331,wideTest332,wideTest333⟩⟩⟩

theorem widePos (hp:Wide p) {q:BentCap} (hq:Chamber q)
    (x:V) (hd:Chamber d) (he:Chamber e) :
    Good (five (vec (p,0)) (vec q) x (vec d) (vec e)):=by
  refine wideFace (f:=fun a => five a (vec q) x (vec d) (vec e))
    (fun _ _ => add1 _ _ _ _ _ _) hp (wideMap ?_ wideGrid)
  intro a ha
  refine cone (f:=fun b => five a b x (vec d) (vec e))
    (fun _ _ => add2 _ _ _ _ _ _) hq (rays_map ?_ ha)
  intro b hb
  refine orthant (f:=fun c => five a b c (vec d) (vec e))
    (fun _ _ => add3 _ _ _ _ _ _) x (axes_map ?_ hb)
  intro u hu
  refine cone (f:=fun t => five a b u t (vec e))
    (fun _ _ => add4 _ _ _ _ _ _) hd (rays_map ?_ hu)
  intro t ht
  exact cone (f:=fun y => five a b u t y) (fun _ _ => add5 _ _ _ _ _ _) he ht

theorem positive (hp:p.j ≤ p.b ∧ 3*p.t ≤ p.j) (hq:q.j ≤ q.b ∧ 3*q.t ≤ q.j)
    (x:V) (hd:Chamber d) (he:Chamber e) :
    Good (five (vec (p,0)) (vec (q,0)) x (vec d) (vec e)):=by
  refine face (f:=fun a => five a (vec (q,0)) x (vec d) (vec e))
    (fun _ _ => add1 _ _ _ _ _ _) hp (plain_map ?_ grid)
  intro a ha
  refine face (f:=fun b => five a b x (vec d) (vec e))
    (fun _ _ => add2 _ _ _ _ _ _) hq (plain_map ?_ ha)
  intro b hb
  refine orthant (f:=fun c => five a b c (vec d) (vec e))
    (fun _ _ => add3 _ _ _ _ _ _) x (axes_map ?_ hb)
  intro u hu
  refine cone (f:=fun t => five a b u t (vec e))
    (fun _ _ => add4 _ _ _ _ _ _) hd (rays_map ?_ hu)
  intro t ht
  exact cone (f:=fun y => five a b u t y) (fun _ _ => add5 _ _ _ _ _ _) he ht

def Below (x y:BentCap):Prop:=InBox x.1 y.1 ∧ x.2 ≤ y.2

theorem Below.gain {x y:BentCap} (h:Below x y): ∃ z:V,vec y = vec x + z:=by
  refine ⟨(y.1.b-x.1.b,y.1.j-x.1.j,y.1.t-x.1.t,y.2-x.2),?_⟩
  simp only [Below,InBox] at h
  simp only [vec,Prod.mk_add_mk,Prod.mk.injEq]
  omega

theorem mono {c' d' e' :BentCap}
    (hp:p.j ≤ p.b ∧ 3*p.t ≤ p.j) (hq:q.j ≤ q.b ∧ 3*q.t ≤ q.j)
    (hd:Chamber d) (he:Chamber e) (hc' :Chamber c') (hd' :Chamber d')
    (h₁:Below c c') (h₂:Below d d') (h₃:Below e e') :
    ambientMixZ (p,0) (q,0) c d e ≤ ambientMixZ (p,0) (q,0) c' d' e' :=by
  rw [expand,expand]
  let a:=vec (p,0)
  let b:=vec (q,0)
  calc
    _ ≤ five a b (vec c') (vec d) (vec e):=by
      obtain ⟨x,hx⟩:=h₁.gain
      rw [hx,add3]
      exact le_add_of_nonneg_right (positive hp hq x hd he).1
    _ ≤ five a b (vec c') (vec d') (vec e):=by
      obtain ⟨x,hx⟩:=h₂.gain
      rw [hx,add4]
      apply le_add_of_nonneg_right
      unfold five
      rw [swap (vec c') x]
      exact (positive hp hq x hc' he).1
    _ ≤ _:=by
      obtain ⟨x,hx⟩:=h₃.gain
      rw [hx,add5]
      apply le_add_of_nonneg_right
      unfold five
      rw [swap (vec d') x,swap (vec c') x]
      exact (positive hp hq x hc' hd').1

theorem mono89 {c' d' e' :BentCap}
    (hp:Wide p) (hq:q.j ≤ q.b ∧ 3*q.t ≤ q.j)
    (hd:Chamber d) (he:Chamber e) (hc' :Chamber c') (hd' :Chamber d')
    (h₁:Below c c') (h₂:Below d d') (h₃:Below e e') :
    ambientMixZ (p,0) (q,0) c d e ≤ ambientMixZ (p,0) (q,0) c' d' e' :=by
  rw [expand,expand]
  let a:=vec (p,0)
  let b:=vec (q,0)
  calc
    _ ≤ five a b (vec c') (vec d) (vec e):=by
      obtain ⟨x,hx⟩:=h₁.gain
      rw [hx,add3]
      exact le_add_of_nonneg_right (widePos hp (q:=(q,0)) ⟨hq.1,hq.2,Nat.zero_le _⟩ x hd he).1
    _ ≤ five a b (vec c') (vec d') (vec e):=by
      obtain ⟨x,hx⟩:=h₂.gain
      rw [hx,add4]
      apply le_add_of_nonneg_right
      unfold five
      rw [swap (vec c') x]
      exact (widePos hp (q:=(q,0)) ⟨hq.1,hq.2,Nat.zero_le _⟩ x hc' he).1
    _ ≤ _:=by
      obtain ⟨x,hx⟩:=h₃.gain
      rw [hx,add5]
      apply le_add_of_nonneg_right
      unfold five
      rw [swap (vec d') x,swap (vec c') x]
      exact (widePos hp (q:=(q,0)) ⟨hq.1,hq.2,Nat.zero_le _⟩ x hc' hd').1

theorem right89 {q' :Shape} (hp:Wide p) (hq:InBox q q')
    (hc:Chamber c) (hd:Chamber d) (he:Chamber e) :
    ambientMixZ (p,0) (q,0) c d e ≤ ambientMixZ (p,0) (q',0) c d e :=by
  rw [expand,expand]
  have hb:Below (q,0) (q',0):=⟨hq,le_rfl⟩
  obtain ⟨x,hx⟩:=hb.gain
  rw [hx,add2]
  apply le_add_of_nonneg_right
  unfold five
  rw [swap x (vec c)]
  exact (widePos hp hc x hd he).1

end Polar

def Valid (g:Shape):=g.j ≤ g.b ∧ 1 ≤ g.t ∧ 3*g.t+3 ≤ g.j
def Ok (s:Shape):=s.j ≤ s.b ∧ 3*s.t ≤ s.j

theorem chart_valid {s:Shape} (h:1 ≤ s.t):Valid (Part41.chart s):=
  ⟨le_max_right _ _,h,le_max_right _ _⟩

theorem chart_mono {s s' :Shape} (h:InBox s s') :
    InBox (Part41.chart s) (Part41.chart s'):=by
  have hj:=max_le_max h.2.1 (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h.2.2) 3)
  exact ⟨max_le_max h.1 hj,hj,h.2.2⟩

theorem price_mono {g g' p q:Shape} (hg:Valid g) (hg' :Valid g')
    (hp:Ok p) (hq:Ok q) (h:InBox g g'):B_A g p q ≤ B_A g' p q:=by
  have hgph:Polar.Below (bentGraph77 g) (bentGraph77 g'):=
    ⟨⟨max_le_max h.1 (Nat.succ_le_succ h.2.1),Nat.succ_le_succ h.2.1,
      Nat.succ_le_succ h.2.2⟩,le_rfl⟩
  have hl (k:ℕ):Polar.Below (bentLift77 k g) (bentLift77 k g'):=by
    have hb:=Nat.mul_le_mul_left k (Nat.sub_le_sub_right h.1 1)
    have hj:=Nat.mul_le_mul_left k (Nat.sub_le_sub_right h.2.1 2)
    have ht:=Nat.add_le_add_left (Nat.mul_le_mul_left k h.2.2) 2
    exact ⟨⟨Nat.add_le_add_left hb 1,Nat.add_le_add_left hj 4,ht⟩,
      min_le_min le_rfl (Nat.div_le_div_right ht)⟩
  unfold B_A
  rw [ambientMix_eq_toNat,ambientMix_eq_toNat]
  refine Int.toNat_le_toNat (Polar.mono hp hq ?_ ?_ ?_ ?_ hgph (hl _) (hl _))
  · exact Contact83Low48BentSupport.lifted_chamber hg.1 hg.2.2 (by decide)
  · exact Contact83Low48BentSupport.lifted_chamber hg.1 hg.2.2 (by decide)
  · exact Contact83Low48BentSupport.graph_chamber hg'.2.1 hg'.2.2
  · exact Contact83Low48BentSupport.lifted_chamber hg'.1 hg'.2.2 (by decide)

theorem price_multiple {g p q:Shape} (hg:Valid g) (hp:Ok p) (hq:Ok q) :
    B_A g p q % 480 = 0:=by
  have h:=Polar.positive (p:=p) (q:=q) hp hq (Polar.vec (bentGraph77 g))
    (d:=bentLift77 (K1_13.taylorLength-4) g)
    (e:=bentLift77 (K1_13.taylorLength-3) g)
    (Contact83Low48BentSupport.lifted_chamber hg.1 hg.2.2 (by decide))
    (Contact83Low48BentSupport.lifted_chamber hg.1 hg.2.2 (by decide))
  unfold B_A
  rw [ambientMix_eq_toNat,Polar.expand]
  unfold Polar.Good at h
  omega

theorem price_mono89 {g g' p q:Shape} (hg:Valid g) (hg' :Valid g')
    (hp:Polar.Wide p) (hq:Ok q) (h:InBox g g'):B_A g p q ≤ B_A g' p q:=by
  have hgph:Polar.Below (bentGraph77 g) (bentGraph77 g'):=
    ⟨⟨max_le_max h.1 (Nat.succ_le_succ h.2.1),Nat.succ_le_succ h.2.1,
      Nat.succ_le_succ h.2.2⟩,le_rfl⟩
  have hl (k:ℕ):Polar.Below (bentLift77 k g) (bentLift77 k g'):=by
    have hb:=Nat.mul_le_mul_left k (Nat.sub_le_sub_right h.1 1)
    have hj:=Nat.mul_le_mul_left k (Nat.sub_le_sub_right h.2.1 2)
    have ht:=Nat.add_le_add_left (Nat.mul_le_mul_left k h.2.2) 2
    exact ⟨⟨Nat.add_le_add_left hb 1,Nat.add_le_add_left hj 4,ht⟩,
      min_le_min le_rfl (Nat.div_le_div_right ht)⟩
  unfold B_A
  rw [ambientMix_eq_toNat,ambientMix_eq_toNat]
  refine Int.toNat_le_toNat (Polar.mono89 hp hq ?_ ?_ ?_ ?_ hgph (hl _) (hl _))
  · exact Contact83Low48BentSupport.lifted_chamber hg.1 hg.2.2 (by decide)
  · exact Contact83Low48BentSupport.lifted_chamber hg.1 hg.2.2 (by decide)
  · exact Contact83Low48BentSupport.graph_chamber hg'.2.1 hg'.2.2
  · exact Contact83Low48BentSupport.lifted_chamber hg'.1 hg'.2.2 (by decide)

theorem price_multiple89 {g p q:Shape} (hg:Valid g) (hp:Polar.Wide p) (hq:Ok q) :
    B_A g p q % 480 = 0:=by
  have h:=Polar.widePos (p:=p) (q:=(q,0)) hp ⟨hq.1,hq.2,Nat.zero_le _⟩ (Polar.vec (bentGraph77 g))
    (d:=bentLift77 (K1_13.taylorLength-4) g)
    (e:=bentLift77 (K1_13.taylorLength-3) g)
    (Contact83Low48BentSupport.lifted_chamber hg.1 hg.2.2 (by decide))
    (Contact83Low48BentSupport.lifted_chamber hg.1 hg.2.2 (by decide))
  unfold B_A
  rw [ambientMix_eq_toNat,Polar.expand]
  unfold Polar.Good at h
  omega

theorem price_right89 {g p q q':Shape} (hg:Valid g) (hp:Polar.Wide p) (h:InBox q q') :
    B_A g p q ≤ B_A g p q' := by
  unfold B_A
  rw [ambientMix_eq_toNat,ambientMix_eq_toNat]
  refine Int.toNat_le_toNat (Polar.right89 hp h ?_ ?_ ?_)
  · exact Contact83Low48BentSupport.graph_chamber hg.2.1 hg.2.2
  · exact Contact83Low48BentSupport.lifted_chamber hg.1 hg.2.2 (by decide)
  · exact Contact83Low48BentSupport.lifted_chamber hg.1 hg.2.2 (by decide)

end
end Koala6979.Solve12
