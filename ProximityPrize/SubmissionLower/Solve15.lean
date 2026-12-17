import ProximityPrize.SubmissionLower.Solve15Table
import ProximityPrize.SubmissionLower.Solve15Primitive
import ProximityPrize.SubmissionLower.Proof05Accounting
import ProximityPrize.SubmissionLower.Proof05Linear

/-! Application to the actual point equation and to all outside incidences.
The local rates and the global numerical bound need no geometric hypotheses. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Solve15
noncomputable section
open Finset
open P1 (K I)
open K1_13 (Row shape extend atJet InBox Shape TrueWeightLE)
open Koala6978.Jet4.Subcase2bCore (shape4 one_le_totalDegree_of_irreducible)
open Join03 (Word Messages Jets Surface Head Point RadicalFactors delay ν mark incident)
open Proof05 (baseCap extraCap deletionCap)
open scoped Classical

variable {w:Word} {s:Messages} {Γ seed:Finset K} {R:Row 4}
  {f:Jets} {S:Finset Jets} {H:Head w}

theorem single_delay (w:Word) (hf:f ≠ 0) :
    delayed (shape4 f).b (shape4 f).j (delay w f):=by
  have hm:=Join03.delay_budget (w:=w) {f} (delay w)
    (by simpa using hf) (by simp) (fun _ _ => Join03.delay_spec w _)
  simpa only [Part28.DelayBudget,sum_singleton,ν,delayed] using hm

theorem index_le (f:Jets): (shape4 f).j ≤ 3*(shape4 f).b:=by
  have h:=Koala6978.Jet4.Subcase2bSound.shape4_j_le_two_b_add_t f
  have ht: (shape4 f).t ≤ (shape4 f).b:=f.degreeOf_le_totalDegree 3
  omega

theorem interval (x:Shape) (h:1 ≤ x.b) (hb:InBox x ⟨386,167,51⟩) (hj:x.j ≤ 3*x.b) :
    (x.b:ℝ)*curve x.b ≤ base x.b x.j ∧
    (x.b:ℝ)*curve x.b + sr x.b x.j * graphSize x.b x.j ≤ base x.b x.j ∧
    ∀ e,11 ≤ e → delayed x.b x.j e → highCost x.b x.j e ≤ fee x.b x.j e:=by
  obtain ⟨a,c,d⟩:=rectangles x.b x.j h (Nat.zero_le _) hb.1 hb.2.1 hj
  have le:x.b ≤ x.b^2:=by rw [pow_two]; exact le_mul_of_one_le_right (Nat.zero_le _) h
  have le' :=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le: (x.b:ℝ) ≤ ↑(x.b^2:ℕ))
    (by unfold curve lam; positivity:0 ≤ curve x.b)
  have bound : (x.b:ℝ)*curve x.b ≤ edge93 x.b:=by
    refine le_min le' ?_
    have hx : (x.b:ℝ)≤386:=by exact_mod_cast hb.1
    unfold curve lam
    calc
      _ ≤ (386:ℝ)*(386^2*(2*(262144*133500/179497)+1)):=by gcongr
      _ ≤ _:=by
        have h1 : (1:ℝ) ≤ x.b:=by exact_mod_cast h
        norm_num [wall96]
        <;> linarith only [h1]
  exact ⟨bound.trans a,(add_le_add bound le_rfl).trans c,d⟩

def outside (Γ seed:Finset K) (s:Messages) (H:Head w) (f:Jets):=
  (incident Γ seed s f).filter fun a => H.product ∉ mark s a

theorem outside_sub:outside Γ seed s H f ⊆ Γ:=by
  intro a ha
  exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp ha).1).1).1

theorem on_factor {a:K} (h:a ∈ outside Γ seed s H f):f ∈ mark s a:=
  (mem_filter.mp (mem_filter.mp h).1).2

theorem lower_le {x:Shape} (h:1 ≤ x.b) (hb:InBox x ⟨386,167,51⟩)
    (hj:x.j ≤ 3*x.b) :
    (↑(max 1 (x.b-1):ℕ):ℝ)*curve x.b ≤ base x.b x.j ∧
    lam*(Part26.q0 x.b x.j:ℝ)/4 * graphSize x.b x.j +
      (↑(max 1 (x.b-1):ℕ):ℝ)*curve x.b ≤ base x.b x.j:=by
  obtain ⟨a,c,_⟩:=interval x h hb hj
  have hdiff: (↑(max 1 (x.b-1):ℕ):ℝ)*curve x.b ≤ (x.b:ℝ)*curve x.b:=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by unfold curve lam; positivity)
  refine ⟨hdiff.trans a,?_⟩
  unfold sr at c
  linarith only [hdiff,a,c]

/-- All prices are at the factor itself. The delay comes from one
application of the mass inequality, before summing over distinct factors. -/
structure Prices (w:Word) (f:Jets):Prop where
  base_rate:121*baseCap f ≤ 286230000000000*((shape4 f).b+36*(shape4 f).j)
  extra_rate:delay w f ≤ 89 → 63*extraCap f ≤ 1500000000000000*ν f
  vertical: ((shape4 f).b:ℝ)*curve (shape4 f).b ≤ baseCap f
  graph: ((shape4 f).b:ℝ)*curve (shape4 f).b +
    sr (shape4 f).b (shape4 f).j * graphSize (shape4 f).b (shape4 f).j ≤ baseCap f
  top:11 ≤ delay w f →
    highCost (shape4 f).b (shape4 f).j (delay w f) ≤ deletionCap w f

theorem prices (w:Word) (hi:Irreducible f) (hb:InBox (shape4 f) ⟨386,167,51⟩) :
    Prices w f:=by
  obtain ⟨a,b,c⟩:=interval (shape4 f) (one_le_totalDegree_of_irreducible hi) hb (index_le f)
  refine ⟨Proof05.base_rate f,fun _ => Proof05.extra_rate f,a,b,
    fun he => ?_⟩
  have aux:=c _ he (single_delay w hi.ne_zero)
  simpa only [deletionCap,Proof05.plus95,Part27.adjust95,if_neg (show ¬delay w f ≤10 by omega),ν,baseCap,fee,base,extra] using aux

set_option maxHeartbeats 12000000 in
private theorem low108 (b j e:ℕ) (which : b=22 ∧ j=11) (lo:5≤e) (hi:e≤10):
    highCost b j e ≤ ((286230000000000*(b+36*j)/121 +
        if e≤89 then 1500000000000000*Part27.adjust95 (b+5*j) e / 63 else 0:ℕ):ℝ):=by
  have h:j≤3*b:=by omega
  have sing:=polar_bound (le_refl b) (le_refl j) (le_refl b) (le_refl j) h
    (le_refl 1) (le_refl (b-1)) (le_refl (j-3)) (le_refl (b-1)) (le_refl (j-3))
  have reg:=polar_bound (le_refl b) (le_refl j) (le_refl b) (le_refl j) h
    (le_refl 1) (le_refl 32160) (le_refl 13920) (le_refl 32160) (le_refl 13920)
  rcases which with ⟨rfl,rfl⟩; interval_cases e
  all_goals
    norm_num [highCost,edge93,wall96,price93,sr,rr,lam,singularSize,companionSize,curve,Part26.q0,
      Part27.adjust95,polBound,headTerm,tailTerm,wall] at sing reg ⊢
    linarith only [sing,reg]

private theorem low95 (b j e:ℕ) (which : (b=32 ∧ j=9) ∨ (b=28 ∧ j=10) ∨ (b=23 ∧ j=11) ∨ (b=24 ∧ j=11) ∨ (b=17 ∧ j=12) ∨ (b=18 ∧ j=12)) (lo:7≤e) (hi:e≤10):
    highCost b j e ≤ ((286230000000000*(b+36*j)/121 +
        if e≤89 then 1500000000000000*Part27.adjust95 (b+5*j) e / 63 else 0:ℕ):ℝ):=by
  have h:j≤3*b:=by omega
  have sing:=polar_bound (le_refl b) (le_refl j) (le_refl b) (le_refl j) h
    (le_refl 1) (le_refl (b-1)) (le_refl (j-3)) (le_refl (b-1)) (le_refl (j-3))
  have reg:=polar_bound (le_refl b) (le_refl j) (le_refl b) (le_refl j) h
    (le_refl 1) (le_refl 32160) (le_refl 13920) (le_refl 32160) (le_refl 13920)
  rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> interval_cases e
  all_goals
    norm_num [highCost,edge93,wall96,price93,sr,rr,lam,singularSize,companionSize,curve,Part26.q0,
      Part27.adjust95,polBound,headTerm,tailTerm,wall] at sing reg ⊢
    linarith only [sing,reg]

theorem top_le (full:H.Full) (hi:Irreducible f)
    (hb:InBox (shape4 f) ⟨386,167,51⟩) (ht:0 < (shape4 f).t)
    (nonempty: (outside Γ seed s H f).Nonempty) :
    5 ≤ delay w f ∧ highCost (shape4 f).b (shape4 f).j (delay w f) ≤ deletionCap w f:=by
  obtain ⟨a,ha⟩:=nonempty
  have he:=full.delay_of_incidence (mem_filter.mp ha).2 hi ht (on_factor ha)
  refine ⟨he,?_⟩
  by_cases big:11≤delay w f
  · exact (prices w hi hb).top big
  have below:Join03.gate91 (shape4 f)<delay w f:=lt_of_not_ge fun h =>
    (mem_filter.mp ha).2 ((mark s a).mem_of_dvd (full f hi ht h) (on_factor ha))
  by_cases special : (shape4 f).b=22 ∧ (shape4 f).j=11
  · unfold deletionCap Proof05.plus95 Proof05.baseCap ν
    exact low108 _ _ _ special he (by omega)
  have which : ((shape4 f).b=32 ∧ (shape4 f).j=9) ∨ ((shape4 f).b=28 ∧ (shape4 f).j=10) ∨ ((shape4 f).b=23 ∧ (shape4 f).j=11) ∨ ((shape4 f).b=24 ∧ (shape4 f).j=11) ∨ ((shape4 f).b=17 ∧ (shape4 f).j=12) ∨ ((shape4 f).b=18 ∧ (shape4 f).j=12):=by
    by_contra h
    simp only [not_or] at h
    obtain ⟨h0,h1,h2,h3,h4,h5⟩:=h
    unfold Join03.gate91 at below
    rw [if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg special,if_neg h5] at below
    split_ifs at below <;> omega
  unfold deletionCap Proof05.plus95 Proof05.baseCap ν
  apply low95 _ _ _ which _ (by omega)
  rcases which with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [Join03.gate91,h₁,h₂] at below <;> omega

theorem linear_le (hm:Part19.Messages6979 w Γ s) (hi:Irreducible f)
    (hb: (shape4 f).b ≤ 1) (ht:0 < (shape4 f).t) :
    (outside Γ seed s H f).card ≤ deletionCap w f:=by
  have n:1 ≤ (shape4 f).b:=one_le_totalDegree_of_irreducible hi
  have hc: (outside Γ seed s H f).card ≤ 8:=
    Proof05.linear_fibre hm outside_sub hi hb ht (fun _ ha => on_factor ha)
  exact hc.trans (le_trans (show 8 ≤ baseCap f by unfold baseCap; omega) (Nat.le_add_right _ _))

/-- This is on the entire incidence set at each f, not a disjoint
assignment to point factors. In particular, a shared incidence is tested
by every list that contains its label. -/
theorem family_inputs {u:P1.Words} {del:Finset I}
    {M:P1.ModelAt 34221 u del} (F:P1.FamilyAt 179497 M Γ)
    (hi:M.overhead ≤ 2400) (seed:Finset K) :
    ∃ R:Row 4,Point Γ F.scalar R ∧ ∃ H:Head M.word,H.Full ∧
    ∃ S,RadicalFactors (Part21.generic R) S ∧
    (∀ a ∈ Γ,∃ f ∈ S,f ∈ mark F.scalar a) ∧
    (∑ f ∈ S,deletionCap M.word f) ≤ 17862973120818575 ∧
    ∀ f ∈ S,Prices M.word f ∧
      (∃ G,Proof05.Represents f G ∧ G ∣ R ∧ TrueWeightLE G (K1.p-1) ∧
        InBox (shape G) ⟨386,167,51⟩ ∧
        ∀ a ∈ outside Γ seed F.scalar H f,atJet G (extend (F.scalar a)) = 0) ∧
      ∃ T,Proof05.ListData M.word F.scalar f (outside Γ seed F.scalar H f) T:=by
  have good:=Part21.good_of_family F hi
  obtain ⟨R,hp⟩:=Join03.point_of_good good
  obtain ⟨H,full⟩:=Join03.full_head M.word
  obtain ⟨S,hs,hcov⟩:=Join03.point_factors hp
  obtain ⟨D⟩:=Proof05.first_partition Γ seed F.scalar H
  refine ⟨R,hp,H,full,S,hs,hcov,Proof05.deletion_budget M.word hp hs,?_⟩
  intro f hf
  have hir:=hs.1 f hf
  have hd:f ∣ Part21.generic R:=
    (dvd_prod_of_mem (fun x:Jets => x) hf).trans hs.2.2.1
  obtain ⟨G,hg⟩:=Proof05.representative hir
  obtain ⟨hdv,hw,_,hb,hon⟩:=primitive_point hp hir hd hg
  refine ⟨prices M.word hir (by rwa [← hg.shape_eq]),
    ⟨G,hg,hdv,hw,hb,fun a ha => (hon a).mp (on_factor ha)⟩,
    Proof05.lists_exist good hp full D hir hd (outside Γ seed F.scalar H f) ?_
      (fun _ ha => on_factor ha)⟩
  intro a ha
  obtain ⟨hm,hn⟩:=mem_filter.mp ha
  exact (D.off a).mpr ⟨(mem_filter.mp hm).1,hn⟩


end
end Koala6979.Solve15
