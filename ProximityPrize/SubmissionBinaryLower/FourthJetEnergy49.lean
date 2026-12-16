import ProximityPrize.SubmissionBinaryLower.FourthJetRoot49
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false

namespace Curve
structure Forest (g:Curve L) (B:ℕ) where
  row : ∀j,Layer g B j
  hp : g.Prim
def plant (g:Curve L) (B:ℕ) (hp:g.Prim) : Forest g B :=
  ⟨fun j=>(Layer.exists_layer g hp B j).choose,hp⟩
namespace Forest
variable {g:Curve L} {m:Measure L} {B:ℕ} (p:Forest g B) (f:Factors g m)

def S (p:Forest g B) (j:ℕ):Finset (g.Sect B):=(p.row j).S
def carry (p:Forest g B) (f:Factors g m) (j:ℕ):ℝ:=
  ∑s∈p.S j,(s.m j:ℝ)*f.gap s j

theorem carry_next [Infinite L] (j:ℕ):
    p.carry f (j+1)≤∑s∈p.S j,(s.m j:ℝ)*f.gap s (j+1):=by
  let a:=p.row j
  let b:=p.row (j+1)
  unfold carry S
  rw [←a.group b.S b.pos]
  apply Finset.sum_le_sum
  intro t _
  have bound:(∑s∈Layer.children j b.S t,(s.m (j+1):ℝ))≤ t.m j:=by
    exact_mod_cast Layer.childBound b.S b.pos b.inj t
  apply le_trans _ (mul_le_mul_of_nonneg_right bound (f.nonneg t _))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s hs
  have e:=(Finset.mem_filter.mp hs).2
  exact le_of_eq (congrArg (fun r:ℝ=>(s.m (j+1):ℝ)*r) (f.same s ((s.keyeq t j).mp e)))

def E (p:Forest g B) (j:ℕ):ℝ:=∑s∈p.S j,(s.m j:ℝ)^2
def price (p:Forest g B) (f:Factors g m) (j:ℕ):ℝ:=
  ∑s∈p.S j,(s.m j:ℝ)*(f.H s (j+1)-f.H s j)

theorem local_eq (s:g.Sect B) (j:ℕ):
    (s.m j:ℝ)^2+(s.m j:ℝ)*f.gap s (j+1)=
    (s.m j:ℝ)*(f.H s (j+1)-f.H s j)+(s.m j:ℝ)*f.gap s j:=by
  rw [Factors.gap,Factors.gap,←s.step,Nat.cast_add];ring

theorem move [Infinite L] (j:ℕ):p.E j+p.carry f (j+1)≤ p.price f j+p.carry f j:=by
  apply le_trans (add_le_add le_rfl (p.carry_next f j))
  rw [E,price,carry,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun s _=>local_eq f s j))

theorem total_le [Infinite L]:
    (∑j∈Finset.range B,p.E j)≤∑j∈Finset.range B,p.price f j:=by
  have z:p.carry f 0=0:=by simp [carry]
  have e (n:ℕ):(∑j∈Finset.range n,p.E j)+p.carry f n≤∑j∈Finset.range n,p.price f j:=by
    induction n with
    | zero=>simp[z]
    | succ j ih=>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      linarith [p.move f j]
  have q:0≤ p.carry f B:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) (f.nonneg s B))
  exact le_trans (le_add_of_nonneg_right q) (e B)

def root (p:Forest g B) (m:Measure L) (θ:Ext L) (j:ℕ):ℝ:=
  ∑s∈p.S j,(s.m j:ℝ)*frac j (m.dist s.P θ)

theorem sum_step (j:ℕ) :
    p.price f j=(if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+
      ∑i,p.root m (f.θ i) j:=by
  have loc (s:g.Sect B): (s.m j:ℝ)*(f.H s (j+1)-f.H s j)=
    (if j=0 then (s.m j:ℝ)*f.V else 0)+∑i,(s.m j:ℝ)*frac j (m.dist s.P (f.θ i)):=by
      simp only [Factors.H,Nat.succ_ne_zero,ite_false,frac,←Finset.mul_sum,Finset.sum_sub_distrib]
      split_ifs <;> ring
  unfold price
  rw [Finset.sum_congr (s₂:=p.S j) rfl (fun s _=>loc s),Finset.sum_add_distrib,Finset.sum_comm
    (s:=p.S j) (t:=Finset.univ)]
  unfold root
  by_cases z:j=0 <;> simp [z]
end Forest
end Curve
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
