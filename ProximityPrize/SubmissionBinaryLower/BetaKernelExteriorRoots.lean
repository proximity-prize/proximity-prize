import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0NodeTotals
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407Table4Common B6407NativePlace B6407TerminalResultant
open scoped Classical BigOperators

set_option maxRecDepth 6200
set_option maxHeartbeats 2500000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "emb" => algebraMap Fld L

def exteriorRootClass (c : Fin 3) (a H rho tau m : ℤ) : Prop :=
  match c.val with
  | 0 => 2*tau≤m+rho
  | 1 => 8*tau+H≤2*m+4*rho+a
  | _ => 8*tau≤4*rho+a

noncomputable def tauOrder {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (x : L) : ℤ :=
  (data.d.map emb).rootMultiplicity x

structure ExteriorRootAssignment {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (sites : Finset L) where
  tag : L → Fin 3
  m : L → ℤ
  positive : ∀ x∈sites, 0<tauOrder data x
  shape : ∀ x∈sites,
    let a := leadingOrder D x
    let H := middleExteriorOrder D x
    let r := ROrder data x
    let t := tauOrder data x
    0≤a ∧ 0≤H ∧ 0≤m x ∧ 0≤a+2*r ∧ m x≤2*(a+2*r) ∧ 5*m x≤a+H+8*t ∧
      exteriorRootClass (tag x) a H r t (m x)

noncomputable def exteriorRootAssignment {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r) (sites : Finset L)
    (outside : ∀ x∈sites, Outside x) (positive : ∀ x∈sites, 0<tauOrder data x) :
    ExteriorRootAssignment data sites := by
  have choose (x : L) (hx : x∈sites) : ∃ c : Fin 3, ∃ m : ℤ,
      let a := leadingOrder D x
      let H := middleExteriorOrder D x
      let r := ROrder data x
      let t := tauOrder data x
      0≤a ∧ 0≤H ∧ 0≤m ∧ 0≤a+2*r ∧ m≤2*(a+2*r) ∧ 5*m≤a+H+8*t ∧
        exteriorRootClass c a H r t m := by
    obtain ⟨liftY,_,order⟩ := native_beta_exterior_orders data G.middle G.qNonzero
      G.pSquare G.qSquare G.rSquare x (outside x hx)
    let m := -ord x (extend emb (planeValue S)+algebraMap L[X] (FractionRing L[X]) liftY)
    have γ := order.determinant_order
    have H := order.wronskian_order
    have y := order.source_unit_at_denominator_root (positive x hx)
    rw [y] at H
    have p := order.plane_pole
    have mc := order.middle_wronskian_contact
    have basic : let a := leadingOrder D x; let h := middleExteriorOrder D x; let ρ := ROrder data x
      0≤a ∧ 0≤h ∧ 0≤m ∧ 0≤a+2*ρ ∧ m≤2*(a+2*ρ) ∧ 5*m≤a+h+8*tauOrder data x := by
      dsimp only
      refine ⟨order.leading_nonnegative,order.middle_nonnegative,order.pole_nonnegative,?_,?_,?_⟩
      · simp only [leadingOrder,ROrder]
        rw [← γ]
        exact order.determinant_regular
      · simp only [leadingOrder,ROrder]
        rw [← γ]
        exact p
      · have lin : 2*(((q.map emb).rootMultiplicity x : ℤ)) =
          leadingOrder D x+middleExteriorOrder D x+8*tauOrder data x := by
          simpa [leadingOrder,middleExteriorOrder,tauOrder] using H
        rw [← lin]
        exact mc
    rcases basic with ⟨a,h,p,g,b,c⟩
    have alternatives := order.minimum_alternative
    rw [y] at alternatives
    rcases alternatives with first | second | third
    · refine ⟨0,m,a,h,p,g,b,c,?_⟩
      change 2*tauOrder data x≤m+ROrder data x
      change 2*tauOrder data x-ROrder data x≤m at first
      omega
    · refine ⟨1,m,a,h,p,g,b,c,?_⟩
      change 8*tauOrder data x+middleExteriorOrder D x≤2*m+4*ROrder data x+leadingOrder D x
      change 8*tauOrder data x+middleExteriorOrder D x-leadingOrder D x-0-4*ROrder data x≤2*m at second
      omega
    · refine ⟨2,m,a,h,p,g,b,c,?_⟩
      change 8*tauOrder data x≤4*ROrder data x+leadingOrder D x
      change 8*tauOrder data x≤leadingOrder D x+0+4*ROrder data x at third
      omega
  let assign (x : L) : Fin 3 × ℤ :=
    if hx : x∈sites then
      ⟨Classical.choose (choose x hx),Classical.choose (Classical.choose_spec (choose x hx))⟩
    else (0,0)
  refine ⟨fun x => (assign x).1,fun x => (assign x).2,positive,?_⟩
  intro x hx
  dsimp only [assign]
  rw [dite_eq_left hx]
  exact Classical.choose_spec (Classical.choose_spec (choose x hx))

structure ExteriorRootTotals where
  tau : ℤ
  count : ℤ
  leading : ℤ
  middle : ℤ
  planePole : ℤ
  ROrder : ℤ

def ExteriorRootAssignment.group {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {sites : Finset L}
    (A : ExteriorRootAssignment data sites) (c : Fin 3) : Finset L := sites.filter fun x => A.tag x=c

noncomputable def ExteriorRootAssignment.totals
    {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {sites : Finset L} (A : ExteriorRootAssignment data sites)
    (c : Fin 3) : ExteriorRootTotals :=
  let g := A.group c
  ⟨∑ x∈g,tauOrder data x,g.card,∑ x∈g,leadingOrder D x,∑ x∈g,middleExteriorOrder D x,
    ∑ x∈g,A.m x,∑ x∈g,ROrder data x⟩

/-- The fifteen j0 exterior root inequalities follow by summing actual local
orders in the three unforced exterior classes. -/
theorem ExteriorRootAssignment.satisfies
    {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {sites : Finset L} (A : ExteriorRootAssignment data sites) (c : Fin 3) :
    let t := A.totals c
    t.count≤t.tau ∧ 0≤t.leading+2*t.ROrder ∧ t.planePole≤2*t.leading+4*t.ROrder ∧
      5*t.planePole≤t.leading+t.middle+8*t.tau ∧
      exteriorRootClass c t.leading t.middle t.ROrder t.tau t.planePole := by
  dsimp only [ExteriorRootAssignment.totals]
  have h (x : L) (hx : x∈A.group c) := A.shape x (Finset.mem_filter.mp hx).1
  have n (x : L) (hx : x∈A.group c) : (1:ℤ)≤tauOrder data x := by
    have g := A.positive x (Finset.mem_filter.mp hx).1
    omega
  have g (x : L) (hx : x∈A.group c) :
      exteriorRootClass c (leadingOrder D x) (middleExteriorOrder D x)
        (ROrder data x) (tauOrder data x) (A.m x) := by
    have e := (Finset.mem_filter.mp hx).2
    simpa only [e] using (h x hx).2.2.2.2.2.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa using Finset.sum_le_sum n
  · have e := Finset.sum_nonneg fun x hx => (h x hx).2.2.2.1
    simpa [Finset.sum_add_distrib,Finset.mul_sum] using e
  · have p (x : L) (hx : x∈A.group c) : A.m x≤2*leadingOrder D x+4*ROrder data x := by
      have e := (h x hx).2.2.2.2.1
      linarith only [e]
    simpa [Finset.sum_add_distrib,Finset.mul_sum] using Finset.sum_le_sum p
  · have e := Finset.sum_le_sum fun x hx => (h x hx).2.2.2.2.2.1
    simpa [Finset.sum_add_distrib,Finset.mul_sum] using e
  · fin_cases c <;> simp only [exteriorRootClass] at g ⊢ <;>
      simpa [Finset.sum_add_distrib,Finset.mul_sum] using Finset.sum_le_sum g


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
