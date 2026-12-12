import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option Elab.async false

namespace Koala6978.Jet4.Subcase2b77AncJoint

open scoped BigOperators
open Finset

theorem sum_toFinset_eq_list_map_sum_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (f : α → ℕ) :
    ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, List.map_cons, List.sum_cons,
      Finset.sum_insert (by rw [List.mem_toFinset]; exact hnd.1), ih hnd.2]

/-- Apply one bank's factor-product weight bound to a filtered list and a disjoint list. -/
theorem filtered_append_weight_le {α : Type*} [DecidableEq α]
    (base extra : List α) (keep : α → Prop) [DecidablePred keep]
    (rel : α → α → Prop) (valid : α → Prop) (w : α → ℕ) {cap : ℕ}
    (hne : ∀ {x y}, rel x y → x ≠ y)
    (hb : base.Pairwise rel) (he : extra.Pairwise rel)
    (hcross : ∀ x ∈ base, ∀ y ∈ extra, rel x y)
    (hvb : ∀ x ∈ base, valid x) (hve : ∀ x ∈ extra, valid x)
    (hke : ∀ x ∈ extra, keep x)
    (hcap : ∀ l : List α, (∀ x ∈ l, valid x) → l.Pairwise rel →
      (∀ x ∈ l, keep x) → (l.map w).sum ≤ cap) :
    (∑ x ∈ base.toFinset.filter keep, w x) + (∑ x ∈ extra.toFinset, w x) ≤ cap := by
  let selected := base.filter fun x => decide (keep x)
  have hp : selected.Pairwise rel := hb.filter _
  have hab : (selected ++ extra).Pairwise rel :=
    List.pairwise_append.mpr ⟨hp, he, fun x hx y hy => hcross x (List.mem_of_mem_filter hx) y hy⟩
  have hs := hcap (selected ++ extra)
    (fun x hx => (List.mem_append.mp hx).elim (fun h => hvb x (List.mem_of_mem_filter h)) (hve x))
    hab (fun x hx => (List.mem_append.mp hx).elim (fun h => of_decide_eq_true (List.mem_filter.mp h).2) (hke x))
  rw [List.map_append, List.sum_append] at hs
  have hset : selected.toFinset = base.toFinset.filter keep := by ext x; simp [selected]
  rw [← hset, sum_toFinset_eq_list_map_sum_of_nodup (hp.imp hne),
      sum_toFinset_eq_list_map_sum_of_nodup (he.imp hne)]
  exact hs

/-- Joint tariff for the 230, 8K shift-30 and 8K shift-60 factor weight bounds. -/
theorem factor_tariff {α : Type*} (G O : Finset α) (w : α → ℕ) (pers : α → Bool)
    (keep30 keep60 : α → Prop) [DecidablePred keep30] [DecidablePred keep60]
    (h230 : ∑ f ∈ G, w f ≤ 229)
    (h30 : (∑ f ∈ G.filter keep30, w f) + (∑ f ∈ O, w f) ≤ 97)
    (h60 : (∑ f ∈ G.filter keep60, w f) + (∑ f ∈ O, w f) ≤ 146) :
    26000000000 * (∑ f ∈ G.filter (fun f => pers f = true), w f) +
    158000000000 * (∑ f ∈ G.filter (fun f => pers f = false), w f) +
    121000000000 * (∑ f ∈ G.filter (fun f => keep60 f ∧ ¬ keep30 f), w f) +
    290000000000 * (∑ f ∈ G.filter (fun f => keep30 f ∧ pers f = true), w f) +
    155000000000 * (∑ f ∈ G.filter (fun f => keep30 f ∧ pers f = false), w f) +
    290000000000 * (∑ f ∈ O, w f) ≤ 70241000000000 := by
  have hpt :
      26000000000 * (∑ f ∈ G.filter (fun f => pers f = true), w f) +
      158000000000 * (∑ f ∈ G.filter (fun f => pers f = false), w f) +
      121000000000 * (∑ f ∈ G.filter (fun f => keep60 f ∧ ¬ keep30 f), w f) +
      290000000000 * (∑ f ∈ G.filter (fun f => keep30 f ∧ pers f = true), w f) +
      155000000000 * (∑ f ∈ G.filter (fun f => keep30 f ∧ pers f = false), w f) ≤
      169000000000 * (∑ f ∈ G.filter keep30, w f) +
      121000000000 * (∑ f ∈ G.filter keep60, w f) +
      158000000000 * (∑ f ∈ G, w f) := by
    simp only [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun f _ => ?_
    by_cases hk30 : keep30 f <;> by_cases hk60 : keep60 f <;> cases hp : pers f <;>
      simp [hk30, hk60] <;> omega
  omega

theorem ancillary_ledger
    {lead dim2 pr k p30 p60a p60b a66 r1 r2 r3 one : Nat}
    {wpr wk w30 w60a w60b gp gn gp60 gp30 gn30 out30 : Nat}
    (hl : lead ≤ 20000000000000) (hd : dim2 ≤ 4010000000000)
    (ho : one ≤ 1000000000)
    (hpr : pr ≤ 560000000000*wpr) (hk : k ≤ 1430000000000*wk)
    (h30 : p30 ≤ 459000000000*w30)
    (h60a : p60a ≤ 248000000000*w60a) (h60b : p60b ≤ 248000000000*w60b)
    (h66 : a66 ≤ 79750000000000 + 26000000000*gp + 125000000000*gn)
    (h1 : r1 + 248000000000*(w60b+w60a) ≤ 141732000000000 + 33000000000*gn)
    (h2 : r2 + 438000000000*w30 ≤ 167754000000000 + 121000000000*gp60)
    (h3 : r3 + 1367000000000*wk ≤ 820200000000000 +
      290000000000*gp30 + 155000000000*gn30 + 290000000000*out30)
    (hpnet : 560000000000*wpr + 250000000000*wk ≤ 42000000000000)
    (h30net : 21000000000*w30 ≤ 2037000000000)
    (hjoint : 26000000000*gp + 158000000000*gn + 121000000000*gp60 +
        290000000000*gp30 + 155000000000*gn30 + 290000000000*out30 ≤ 70241000000000) :
    lead + dim2 + pr + k + p30 + p60a + p60b + a66 + r1 + r2 + r3 + one ≤ 1347725000000000 := by omega

end Koala6978.Jet4.Subcase2b77AncJoint
