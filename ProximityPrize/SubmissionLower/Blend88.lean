import ProximityPrize.SubmissionLower.Pressure88

/-! Two homogeneous comparison rates. On the second bill the index
can consume the excess of total degree only up to the factor three.
The mixed comparison combines four copies of the distinguished factor
with one copy of the remaining large product. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
namespace Koala6979.Proof07
noncomputable section
open Finset
open K1 (K)
open K1_13 (Shape InBox Geom embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2b (GenJets)
open Koala6978.Jet4.Subcase2bCore
open Part41
open Part19 (Messages6979)
open scoped Classical BigOperators
local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

open Pass86
namespace Retained
variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
variable {D:Retained hm} {J:Columns} {W H:GenJets} {n:ℕ} {a:ℕ → GenJets}

open Part41.Slices88
open Solve12 (Budget88 rent88)

def Jcost (v x:Shape):ℕ:=(v.b+v.j)*x.j + v.t*x.t

def coeffA (q c:ℕ) (g:Shape):Shape:=
  ⟨max (c*g.b) (q*floorV.b),max (c*g.j) (q*floorV.j),c*g.t⟩

def coeffB (q c p h:ℕ) (g:Shape):Shape:=
  let m:=max (q*tilted.b) (h*g.b)
  ⟨m,max (q*tilted.j) (max (c*(g.b+g.j) - m/3) (p*g.b+c*g.j)),c*g.t⟩

theorem rawA (q c:ℕ) (g z:Shape) :
    c * dot g z ≤ dot (coeffA q c g) z:=by
  rw [←multV_dot]
  exact dot_mono86 ⟨le_max_left _ _,le_max_left _ _,le_rfl⟩ ⟨le_rfl,le_rfl,le_rfl⟩

theorem fullA (q c:ℕ) (g z:Shape) :
    q * dot floorV z ≤ dot (coeffA q c g) z:=by
  rw [←multV_dot]
  exact dot_mono86 ⟨le_max_right _ _,le_max_right _ _,by simp [floorV,multV88]⟩
    ⟨le_rfl,le_rfl,le_rfl⟩

theorem fullB (q c p h:ℕ) (g z:Shape) :
    q * dot tilted z ≤ dot (coeffB q c p h g) z:=by
  rw [←multV_dot]
  exact dot_mono86 ⟨le_max_left _ _,le_max_left _ _,by simp [tilted,multV88]⟩
    ⟨le_rfl,le_rfl,le_rfl⟩

theorem coverA (q c:ℕ) (g:Shape) : Covered88 q (coeffA q c g):=
  earns88 (l:=floorV) (le_max_right _ _) (le_max_right _ _) (fun _ _=>min_le_left _ _)

theorem coverB (q c p h:ℕ) (g:Shape) : Covered88 q (coeffB q c p h g):=
  earns88 (l:=tilted) (le_max_left _ _) (le_max_left _ _)
    (fun _ _=>(min_le_right _ _).trans (min_le_right _ _))

theorem rawB (q c p h:ℕ) (g z:Shape) (bound:z.j≤3*z.b) :
    c * Jcost g z ≤ dot (coeffB q c p h g) z:=by
  let m:=max (q*tilted.b) (h*g.b)
  let t:=(coeffB q c p h g).j
  have he:c*(g.b+g.j) ≤ t + m/3:=by
    have hh:c*(g.b+g.j) - m/3 ≤ t:=(le_max_left _ _).trans (le_max_right _ _)
    omega
  have hv:m/3*z.j ≤ m*z.b:=by
    calc
      _ ≤ m/3*(3*z.b):=Nat.mul_le_mul_left _ bound
      _ = m/3*3*z.b:=by rw [mul_assoc]
      _ ≤ _:=Nat.mul_le_mul_right _ (Nat.div_mul_le_self m 3)
  change c*((g.b+g.j)*z.j + g.t*z.t) ≤ m*z.b+t*z.j+c*g.t*z.t
  rw [mul_add,←mul_assoc,←mul_assoc c g.t]
  have hh:=Nat.mul_le_mul_right z.j he
  rw [add_mul] at hh
  omega


theorem Jdot {z:Shape} (g:Shape) (h:z.b ≤ z.j) :
    dot g (ch z) = Jcost g z:=by
  simp only [ch,dot,Jcost,max_eq_right h,add_mul]

theorem crossB (q p h:ℕ) (g z:Shape) (bound:z.j≤3*z.b) :
    p * Jcost g z + h * dot g (ch z) ≤ dot (coeffB q (p+h) p h g) z:=by
  by_cases hj:z.b≤z.j
  · rw [Jdot _ hj,←add_mul]
    exact rawB _ _ _ _ _ _ bound
  let w:Shape:=⟨h*g.b,p*g.b+(p+h)*g.j,(p+h)*g.t⟩
  have hw:InBox w (coeffB q (p+h) p h g):=
    ⟨le_max_right _ _,(le_max_right _ _).trans (le_max_right _ _),le_rfl⟩
  refine le_trans ?_ (dot_mono86 (s:=z) hw ⟨le_rfl,le_rfl,le_rfl⟩)
  simp only [Jcost,dot,ch,w,max_eq_left (le_of_not_ge hj)]
  exact le_of_eq (by ring)

def pull88 (u v:ℕ):ℕ:=12*u*v

def agree88 (g:Tag) (y:Shape) (lo:ℕ) (z:Shape):ℕ:=
  if lo=0 ∧ y.t≠0 then dot g.vector z
  else min (dot g.vector z) (Pass86.direct y (decide (lo=0)))

structure Bill88 where
  a:Shape
  b:Shape
  fa:ℕ
  fb:ℕ

def directBill (u v:ℕ) (g:Tag) (y:Shape) (lo:ℕ) (z:Shape):Bill88:=
  let q:=pull88 u v
  let charge:=12*v*agree88 g y lo z
  ⟨coeffA q (12*u) g.vector, coeffA q (12*u) g.vector, charge, charge⟩

def mixBill (u v:ℕ) (g:Tag) (y:Shape):Bill88:=
  let q:=pull88 u v
  let c:=3*v+9*u
  ⟨coeffA q c g.vector,coeffB q c (3*v) (9*u) g.vector,
    12*v*dot g.vector y,12*v*dot g.vector (ch y)⟩

def program88 (u v:ℕ) (g:Tag) (x y z:Shape) (mix:Bool):Bill88:=
  if mix then mixBill u v g z else directBill u v g y x.t z

def receipt88 (r q:ℕ) (t:Bill88):Book:=
  ⟨multV88 r t.a,multV88 r t.b,r*t.fa,r*t.fb,q*1920*435*(gate+1)⟩

theorem bill_covered {u v:ℕ} (g:Tag) (x y z:Shape) (mix:Bool) :
    Covered88 (pull88 u v) (program88 u v g x y z mix).a ∧
    Covered88 (pull88 u v) (program88 u v g x y z mix).b:=by
  cases mix
  · exact ⟨coverA _ _ _,coverA _ _ _⟩
  exact ⟨coverA _ _ _,coverB _ _ _ _ _⟩

end Retained
end
end Koala6979.Proof07

