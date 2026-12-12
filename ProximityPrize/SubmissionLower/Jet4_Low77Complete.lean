import ProximityPrize.SubmissionLower.Jet4_Low77LeafCheck

set_option Elab.async false

namespace Koala6977.Low.Primary
open Finset MvPolynomial Koala6977.Low.Cover
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bSound
open Koala6978.Jet4.Row4Bank24000 (maxOrder24000)

def tagOK {p : Leaf → Prop} (s : Store Leaf p) (i : Nat) : Bool :=
  match s.get i with
  | none => false
  | some l => l.tag==i

theorem claim_of_leaves [Infinite GenericField] (s : Store Ticket Sem)
    (ls : Store Leaf (fun x=>x.ok s=true)) (hls : ∀ i, i<2295 → tagOK ls i=true) : Claim := by
  intro w Γ f hm marks ctx hp hw good card bent ht persist hsmall hmass
  obtain ⟨tag,lt,fit⟩ := all_covered ht (shape4_three_t_le_j ctx.g0) (shape4_j_le_two_b_add_t ctx.g0)
    (show (shape4 ctx.g0).b+5*(shape4 ctx.g0).j+9*(shape4 ctx.g0).t≤534 by
      simpa [Subcase2bCtx.CW,linWeight] using hsmall) persist
  obtain ⟨g⟩ := get_projected hm marks ctx hp hw good card
  have hk := hls tag lt
  unfold tagOK at hk
  split at hk
  · contradiction
  · rename_i l hl
    have he : l.tag=tag := beq_iff_eq.mp hk
    have hsum := leaf_sound ctx bent hmass g (ls.sound _ _ hl) (he ▸ fit)
    have bound (r : Nat) : rank ctx r ≤ 1911342284634230 := by
      let := Kill.jet_finite GenericField
      exact (Submodule.finrank_mono (show Kill.space ctx.T ctx.P ctx.hP r ≤ Kill.jet GenericField from inf_le_left)).trans
        (Kill.jet_dim GenericField).le
    have splitSum : Icc 1 (maxOrder24000-1) = {1,2} ∪ Ico 3 maxOrder24000 := by
      ext i
      simp only [mem_Icc,mem_union,mem_insert,mem_singleton,mem_Ico]
      have hv : maxOrder24000 = 93283 := rfl
      omega
    have dis : Disjoint ({1,2} : Finset Nat) (Ico 3 maxOrder24000) := by
      rw [disjoint_left];intro i hi h;have h' := (mem_Ico.mp h).1;simp at hi;omega
    change (∑ r ∈ Icc 1 (maxOrder24000-1),rank ctx r) < _
    rw [splitSum,sum_union dis]
    simp only [sum_insert (by decide : (1:Nat) ∉ ({2}:Finset Nat)),sum_singleton]
    have := bound 1
    have := bound 2
    omega

end Koala6977.Low.Primary
