import ProximityPrize.SubmissionLower.Tail99Bound

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace Koala6979.Proof08
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Row4Bank24000 (jetColumns24000)
open Part28 (mass supportSize)
open Proof07.Prefix (simplexFast choose_eq rectFast)
variable {F:Type} [Field F] {U:Rows F} {f:Jets F} {b j n d:ℕ}

def total99 (b j:ℕ) (force:ℕ→ℕ) (n:ℕ) :=
  Nat.rec (motive:=fun _ => ℕ) 0 (fun i s => s+dim99 b j (force (i+1))) n

theorem total99_eq (b j:ℕ) (force:ℕ→ℕ) (n:ℕ) :
    total99 b j force n = ∑ i ∈ range n, dim99 b j (force (i+1)):=by
  induction n with
  | zero=>simp [total99]
  | succ n ih =>
    rw [sum_range_succ,←ih]
    rfl

theorem block99 (hu:Source U) (hf:f ≠ 0)
    (hs:∀ i,∀ W∈U i,W.support⊆jetColumns24000)
    (hb:b ≤ (shape4 f).b) (hj:j ≤ (shape4 f).j) (ht:4 ≤ (shape4 f).t)
    (force:ℕ→ℕ) (hd:∀ i,∀ W∈U i,f^(force i)∣W)
    (n:ℕ) (cut:∀ k,n<k→32160 < force k*b ∨ 13920 < force k*j)
    (cost:total99 b j force n < mass):False:=by
  obtain ⟨m,hm⟩:=hu.supply
  apply cost.not_ge
  rw [total99_eq]
  have eq:(∑ i∈range n,dim99 b j (force (i+1))) = ∑ i∈range (max n m),dim99 b j (force (i+1)):=by
    apply sum_subset (range_mono (le_max_left _ _))
    intro i _ hi
    have hh:=cut (i+1) (by simp only [mem_range] at hi;omega)
    unfold dim99
    rw [if_pos (by omega)]
  rw [eq]
  refine hm.trans ?_
  unfold Part41.prefixMass
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (le_max_right n m)))
  exact sum_le_sum fun i _=>exact99 hu hf (hd (i+1)) (hs _) hb hj ht

def Clear99 (b j d n : ℕ) : Prop :=
  (32160 < (n+1-d)*b ∨ 13920 < (n+1-d)*j) ∧ total99 b j (fun k=>k-d) n < mass

instance (b j d n:ℕ) : Decidable (Clear99 b j d n):=by unfold Clear99; infer_instance

theorem clear99test (hu:Source U) (hf:f ≠ 0) (hd:ByDelay U f d)
    (hs:∀ i,∀ W∈U i,W.support⊆jetColumns24000)
    (hb:b ≤ (shape4 f).b) (hj:j ≤ (shape4 f).j) (ht:4 ≤ (shape4 f).t)
    (n:ℕ) (test:Clear99 b j d n):False:=by
  refine block99 hu hf hs hb hj ht (fun i=>i-d) hd n ?_ test.2
  intro k hk
  have h:n+1-d≤k-d:=by omega
  exact test.1.imp (fun h₁=> h₁.trans_le (Nat.mul_le_mul_right _ h))
    (fun h₁=> h₁.trans_le (Nat.mul_le_mul_right _ h))

set_option maxHeartbeats 32000000 in
theorem clear99 (hu:Source U) (hf:f ≠ 0) (hd:ByDelay U f 15)
    (hs:∀ i,∀ W∈U i,W.support⊆jetColumns24000)
    (hb:20 ≤ (shape4 f).b) (hj:12 ≤ (shape4 f).j) (ht:4 ≤ (shape4 f).t):False:=by
  exact clear99test hu hf hd hs hb hj ht 1176 (by decide +kernel)

end
end Koala6979.Proof08
