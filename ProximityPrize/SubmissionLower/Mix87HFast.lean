import ProximityPrize.SubmissionLower.Mix87HPrefix
namespace Research6966.Mix87
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8200
set_option Elab.async false
noncomputable section

def cost (b j k r n o:ℕ) : ℕ :=
  let m:=Nat.sub n 1
  let N:=Nat.add (Nat.mul n k) m
  let u:=endH b j N r m o
  let l:=mn (firstH b j N r m o) u
  Nat.sub (Nat.sub (capH u b j) (capH l b j)) (Nat.sub (taxH u b N r m o) (taxH l b N r m o))

private theorem sum_middle (f:ℕ→ℕ) (l u:ℕ) (le:l≤u) :
    (∑ t∈range u,f t)-(∑ t∈range l,f t)=∑ t∈Ico l u,f t := by
  rw [←sum_range_add_sum_Ico _ le,Nat.add_sub_cancel_left]

theorem cost_eq (b j k r n o:ℕ) (op:2≤o) (gap:o<n-1) :
    cost b j k r n o = ∑ t∈range b,(width 1 n (b-t) j k - (r - t/o)) := by
  let m:=n-1
  let N:=n*k+m
  let u:=endH b j N r m o
  let l:=min (firstH b j N r m o) u
  let cap (t:ℕ):=min j (b-t)
  let tax (t:ℕ):=(N+t-b)/m + (r-t/o)
  have dp:0<m:=by dsimp [m];omega
  have po:0<o:=by omega
  have le:l≤u:=min_le_right .. 
  have ub:u≤b:=by unfold u endH;rw [mn_eq];exact min_le_left ..
  have nice : Ico l u ⊆ range b := by
    intro t ht
    exact mem_range.mpr ((mem_Ico.mp ht).2.trans_le ub)
  have good (t:ℕ) (tb:t<b) :
      t∈Ico l u ↔ admissible (cap t) b N r m o t := by
    rw [mem_Ico,←interval_iff b j N r m o t op gap tb]
    change (min (firstH b j N r m o) u ≤ t ∧ t<u) ↔ (firstH b j N r m o≤t ∧ t<u)
    omega
  have split : (∑ t∈Ico l u,(cap t-tax t)) + (∑ t∈Ico l u,tax t) = (∑ t∈Ico l u,cap t) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    exact Nat.sub_add_cancel (coversH (cap t) b N r m o t po dp
      ((good t (mem_range.mp (nice ht))).mp ht))
  have outside : (∑ t∈Ico l u,(cap t-tax t)) = ∑ t∈range b,(cap t-tax t) := by
    apply sum_subset nice
    intro t ht hn
    exact Nat.sub_eq_zero_of_le (Nat.le_of_not_gt fun h =>
      hn ((good t (mem_range.mp ht)).mpr (neededH (cap t) b N r m o t po dp h)))
  unfold cost
  simp only [mn_eq,Nat.sub_eq,Nat.add_eq,Nat.mul_eq]
  change (capH u b j-capH l b j)-(taxH u b N r m o-taxH l b N r m o)=_
  rw [capH_eq,capH_eq,taxH_eq _ _ _ _ _ _ dp po,taxH_eq _ _ _ _ _ _ dp po,
    sum_middle cap l u le,sum_middle tax l u le,←split,Nat.add_sub_cancel,outside]
  apply sum_congr rfl
  intro t ht
  rw [width_one b j k n t (by omega) (mem_range.mp ht),Nat.sub_sub]

open Polynomial Module
open PadeRank (Plane box)
open scoped Polynomial

theorem fast_bound {K:Type*} [Field K] (G:Pade.Row K) (gp:G.primitive) (V:Submodule K (Plane K))
    (b j k r:ℕ) (s off:Finset K) (v:K→K) (sub:V≤box K b j)
    (onS:∀ Q∈V,∀ y∈s,Q∈TerminalProjection.fibrePoint y (v y)^k)
    (onO:∀ Q∈V,∀ y∈off,Q∈TerminalProjection.fibrePoint y (v y)^r)
    (hits:∀ y∈s,G.err v y=0) (miss:∀ y∈off,G.err v y≠0)
    (one:G.graphDegree=1) (low:2≤off.card) (many:off.card<s.card-1) :
    finrank K V ≤ cost b j k r s.card off.card := by
  have bound:=horizontal_bound G gp V b j k r s off v sub onS onO hits (by omega) miss (by omega)
  rw [one] at bound
  rw [cost_eq b j k r s.card off.card low many]
  exact bound

end
end Research6966.Mix87
