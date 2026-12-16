import ProximityPrize.SubmissionBinaryLower.FourthPoleJet48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Graph
variable {q d : ℕ} (g : Graph K q d)
theorem range_blocks (n q:ℕ) (f:ℕ→ K[X]) :
    ∑i∈Finset.range (q*n),f i =
      ∑k∈Finset.range n,∑u∈Finset.range q,f (q*k+u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,Finset.sum_range_succ,ih]

theorem tile_expand (D k:ℕ) (hk:k≤ D) (z:K) :
    ∑j∈Finset.range (D+1),g.tile D j k * g.r z ^ j = g.B^D*C z^(q*k) := by
  have sub : Finset.range (k+1) ⊆ Finset.range (D+1) := Finset.range_mono (by omega)
  rw [←Finset.sum_subset sub (fun j _ hj => by
    simp only [Finset.mem_range,not_lt] at hj
    simp [tile,Nat.choose_eq_zero_of_lt (by omega : k< j)])]
  have H : g.r z+g.A=C z^q*g.B := by
    unfold r
    rw [add_comm,←add_assoc,CharTwo.add_self_eq_zero,zero_add,map_pow]
  calc
    _ = (g.r z+g.A)^k*g.B^(D-k) := by
      rw [add_pow,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      unfold tile
      ring
    _ = _ := by
      rw [H,mul_pow,←pow_mul,mul_assoc,←pow_add,Nat.add_sub_of_le hk,mul_comm]

def layer (D j:ℕ) (P:K[X][X]) (z:K) :=
  ∑u∈Finset.range q,g.jet D j u P*C z^u

theorem layer_expand (D:ℕ) (P:K[X][X]) (hP:∀i,(P.coeff i).natDegree≤ q*D) (z:K) :
    g.B^D*P.map (evalRingHom z) =
      ∑j∈Finset.range (D+1), g.layer D j P z *g.r z^j := by
  have qp : 0< q := by rcases g.hq with h|h <;> omega
  have hd : (Bivariate.swap P).natDegree< q*(D+1) := by
    rw [Nat.mul_succ]
    exact (swap_bd P _ hP).trans_lt (by omega)
  rw [swap_eval,eval_eq_sum_range' hd,range_blocks]
  simp only [Finset.mul_sum,pow_add,layer,jet,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul]
  conv_rhs =>
    arg 2
    ext j
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  replace hk:=Finset.mem_range.mp hk
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  calc
    _ = (Bivariate.swap P).coeff (q*k+u)*C z^u*
        (∑j∈Finset.range (D+1),g.tile D j k*g.r z^j) := by
      rw [g.tile_expand D k (by omega)]
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
end Graph


end
end ProximityPrize.SubmissionBinaryLower.Pole48
