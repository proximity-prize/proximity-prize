import ProximityPrize.SubmissionLower.Cut7101
import ProximityPrize.SubmissionLower.Tuned7101

/- Adapted from eylonyogev’s 71.00 proof for the 178460 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
/- GlenBudget71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest7101.Glen
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration Slab7101 Module
open Slices Slices.Orbit Filtration.Third7101 Pivot7101.Tail
open scoped Polynomial Classical
variable {S T : Points} {t w q j k z y M R : ℕ} {h v : Forms}
variable {r : I → K}
def Fits (r : I → K) (S : Points) :=
  realized pins (fun i => pin (r i)) (toGeneric Polynomial.X) 131072 178460 S
attribute [local irreducible] srcCost low rows
theorem charge (hr : Fits r S) (hc : Cut S T t w q h)
    (hh : Block k T v) (hz : z ≤ weightedTotalDegree Fin.val v) (hy : y ≤ v.totalDegree)
    (hm : M≤1800) (hl : rows t w q k z y M ≤ 998265201413916)
    (he : ∀ p : Forms, cap 3300 7649 p → (∀ x ∈ S, p ∈ thick x (M+1)) → p = 0) :
    False := by
  let f : ℕ → ℕ := fun i => if i < M then cost t w q k z y i else 0
  have eq : ∑ i ∈ range M, f i = rows t w q k z y M := by
    rw [rows_eq]
    exact sum_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi))
  unfold Fits at hr
  have hb : srcCost 3 3300 7649 1018649680 131072 ≤
      262144 * 9696529893469012 + 47388 * rows t w q k z y M := by
    apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ Tuned.site_cost) _)
    have hn : Fintype.card I = 262144 := IRSProfile.card_index
    rw [←hn,←eq]
    have cut := Pivot7101.Tail.budget (x:=pins) (a:=toGeneric Polynomial.X) (m:=5708) (W:=3300) (B:=7649) (D:=131072) (E:=1018649680) (M:=M) (g:=47388) (y:=fun i => pin (r i)) pins_away f
    refine cut ?_ ?_
    case refine_2 => left; exact ite_eq_right (lt_irrefl M)
    intro i hi L hL
    have hp (p : Forms) := projected (x:=pins) (a:=toGeneric Polynomial.X) (p:=p) (W:=3300) (B:=7649) (m:=5708) (L:=L) (g:=47388) (t:=i) pins_away hr (by decide : 178460≤131072+47388)
      (by omega : L+1+47388*i≤5708*178460)
    by_cases h : i < M
    · rw [show f i = cost t w q k z y i from ite_eq_left h]
      exact hc.rank (by omega) hh hz hy (fun _ hu => hp _ hu)
    have hbot : (layer pins (fun i => pin (r i)) 3 5708 3300 7649 131072 (L+1)).map
        (face 3 (toGeneric Polynomial.X)).toLinearMap=⊥ := by
      apply eq_bot_iff.mpr
      intro p hp'
      have ht := hp _ hp'
      have heq := he p ht.1 (by rw [show M=i by omega]; exact ht.2)
      rw [heq];exact Submodule.zero_mem _
    rw [hbot,finrank_bot]
    exact Nat.zero_le _
  have hs := Tuned.size
  omega
theorem deepCut (hc : Cut S T t w q h) (hr : Fits r S) (hm : M≤1800)
    (hl : rows t w q 0 0 0 M = R) (hx : R ≤ 998265201413916) :
    ∃ p : Forms, p≠0 ∧ cap (3300-(M+1-t)*w) (7649-(M+1-t)*q) p ∧
      ∀ x ∈ T, p ∈ thick x (M+1) := by
  by_contra! no
  refine charge hr hc (trivial_block T) (Nat.zero_le _) (Nat.zero_le _)
    hm (hl.trans_le hx) ?_
  intro p hp hv
  by_contra hn
  obtain ⟨f,hf,_,hb,hv'⟩ := hc.divide (by omega : M < 2130706433) hn hp hv
  obtain ⟨i,hi,hno⟩ := no f hf hb
  exact hno (hv' i hi)
theorem banCut (hr : Fits r S) (hc : Cut S T t w q h) (hh : Block k T v)
    (hm : M≤1800) (hst : 3300 < width t w k z M ∨ 7649 < width t q k y M)
    (hl : rows t w q k z y M = R) (hx : R ≤ 998265201413916)
    (hz : z ≤ weightedTotalDegree Fin.val v) (hy : y ≤ v.totalDegree) : False := by
  apply charge hr hc hh hz hy hm (hl.trans_le hx)
  intro p hp hv
  by_contra hn
  have hd := hc.both (by omega : M < 2130706433) hh hp hv
  obtain ⟨a,rfl⟩ := hd
  have hw := weight (t:=t) (k:=k) (j:=M) hc.block.1 hh.1 hc.wt hz
  have hq := weight (t:=t) (k:=k) (j:=M) hc.block.1 hh.1
    (hc.degree.trans (degree_le (Loom.highest _ _))) (hy.trans (degree_le (Loom.highest _ _)))
  have ha := right_ne_zero_of_mul hn
  have hb := left_ne_zero_of_mul hn
  obtain ⟨ht,hb'⟩ := hp
  rw [←Loom.cap_equiv,Loom.weight_mul _ hb ha] at ht hb'
  omega
end Koala73.Rest7101.Glen
end
end

/- GlenBlock71 -/
