import ProximityPrize.SubmissionLower.Solve13Growth
import ProximityPrize.SubmissionLower.Critical01
import ProximityPrize.SubmissionLower.Critical02
/-! From the pointwise order to the site tests on the original word.
The order may be shared by any number of curves through the mark. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactSolve13Sites87 : ContactRegime87 := {tier := 0}

namespace Koala6979.Solve13
noncomputable section
open Finset
open P1 (K)
open K1_13 (Row shape extend atJet)
open K1_13_6 (GenericField separant)
open MvPolynomial (pderiv weightedTotalDegree)
open Koala6978.Jet4.Subcase2b (toGen shape4_toGen)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Koala6978.Jet4.AlgGeo (cycleWeight)
open Join03
open Proof06 (point)
open Crit02 (Sections SiteTests Test plane)
open Part19 (Messages6979)
open scoped Classical BigOperators

variable {b j t:ℕ} {Γ L:Finset K} {w:Word} {s:Messages}
  {P D:Surface} {g:Jets} {F:Row 4}

/-- The local order inequality at every actual scalar mark. The last
sections and the collection of labels have not yet been chosen. -/
theorem mark_order (hp:P.IsPrime) (hd:dim P = 2)
    {a:K} (inc:P ≤ point s a) {x:Jets} (hx:x ∉ P)
    {r:ℕ} (hr:0 < r) (ord:x ∈ point s a ^ r ⊔ P) :
    let J:=P ⊔ Ideal.span {x}
    ∃ n:Surface → ℕ,
      r ≤ ∑ D ∈ J.minimalPrimesFinset,cycleWeight J D * n D ∧
      ∀ D ∈ J.minimalPrimesFinset,0 < n D →
        D < mark s a ∧ Crit01.AtLeast D (mark s a) (n D):=by
  letI: (point s a).IsPrime:= (Part26.nativeMark_maximal _).isPrime
  have vol:=point_growth hp inc hd (mark_dim (extend (s a)))
  obtain ⟨n,cost,sites⟩:=allocate hp hd vol hx hr ord
  refine ⟨n,cost,?_⟩
  intro D hD pos
  obtain ⟨lt,test⟩:=sites D hD pos
  rw [Crit01.mark_eq]
  exact ⟨lt,lt.le,test⟩

theorem site_tests (hb:0 < b) (hj:0 < j)
    (hm:Messages6979 w L s) (hc:D.IsPrime) (hd:dim D = 1)
    (ne:L.Nonempty) (inc: ∀ a ∈ L,D ≤ point s a)
    {m:K → ℕ} (bound: ∀ a ∈ L,0 < m a → PointMass D (point s a) (m a))
    (read:Crit01.Reads b j t s L) :
    SiteTests (plane hb hj) (point s) D w s L m t:=by
  have proper (a:K) (ha:a ∈ L):D < mark s a:=by
    rw [Crit01.mark_eq]
    exact lt_of_le_of_ne (inc a ha) fun e => by
      have he:dim (point s a) = 0:=mark_dim (extend (s a))
      rw [← e,hd] at he
      contradiction
  have values:=Crit01.values_of_reads (Crit01.positive hb hj) hm read proper
  have mk {A:Finset K} (sub:A ⊆ L) {k n:ℕ} (le:k ≤ n)
      {y:Jets} (hy:y ∉ D)
      (box:y ∈ Part23.four.box GenericField (k • Crit01.ray b j))
      (hit: ∀ a ∈ A,y ∈ mark s a) :
      Test (plane hb hj) (point s) D A m n:=by
    refine ⟨y,hy,?_,?_⟩
    · intro i z hz
      exact (plane hb hj).mono (Nat.add_le_add_left le i)
        (Part23.four.shift_box (v:=Crit01.ray b j) box k le_rfl i z hz)
    intro a ha
    have h:y ∈ point s a:=by rw [← Crit01.mark_eq]; exact hit a ha
    refine ⟨h,?_⟩
    by_cases pos:0 < m a
    · exact ((bound a (sub ha) pos).2 y hy h).2
    exact (Nat.eq_zero_of_not_pos pos).le.trans (Nat.zero_le _)
  constructor
  · intro small
    obtain ⟨y,hy,box,hit⟩:=values.1 (le_antisymm small (card_pos.mpr ne))
    exact mk (Subset.refl _) (by decide:3 ≤ 4) hy box hit
  intro i miss
  by_cases many:1 < L.card
  · obtain ⟨y,hy,box,hit⟩:=values.2 many i miss
    rw [Nat.mul_comm _ t]
    exact mk (filter_subset _ _) le_rfl hy box hit
  have empty:Crit02.hits w s L i = ∅ :=by
    obtain ⟨a,ha,no⟩:=miss
    apply eq_empty_iff_forall_notMem.mpr
    intro c h
    obtain ⟨hc',hit⟩:=mem_filter.mp h
    exact no (by rw [card_le_one.mp (le_of_not_gt many) a ha c hc']; exact hit)
  rw [empty]
  refine ⟨1,fun h => hc.ne_top (D.eq_top_of_isUnit_mem h isUnit_one),?_,by simp⟩
  intro n z hz
  rw [one_mul]
  exact (plane hb hj).mono (Nat.le_add_right _ _) hz

theorem sections_of_reads (hm:Messages6979 w Γ s) (hb:0 < b) (hj:0 < j)
    (hp:P.IsPrime) (hd:dim P = 2) (inc: ∀ a ∈ Γ,P ≤ point s a)
    (read:Crit01.Reads b j t s Γ):Sections w s Γ P hb hj t:=by
  intro x hx r hr contacts
  letI:=hp
  let J:=P ⊔ Ideal.span {x}
  let T:=J.minimalPrimesFinset
  have hT (D:Surface) (h:D ∈ T):J.IsMinimalPrime D:=
    Ideal.mem_minimalPrimesFinset.mp h
  have per (a:K) (ha:a ∈ Γ): ∃ m:Surface → ℕ,
      r ≤ ∑ D ∈ T,cycleWeight J D * m D ∧
      ∀ D ∈ T,0 < m D → PointMass D (point s a) (m D):=by
    letI: (point s a).IsPrime:= (Part26.nativeMark_maximal _).isPrime
    have vol:=point_growth hp (inc a ha) hd (mark_dim (extend (s a)))
    exact allocate hp hd vol hx hr (contacts a ha)
  choose! n hn using per
  refine ⟨T,fun D a => n a D,hT,fun a ha => (hn a ha).1,?_⟩
  intro D hD
  have mass (a) (ha:a ∈ Γ):= (hn a ha).2 D hD
  have hd' :dim D = 1:=by
    have h:=MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hx (hT D hD)
    unfold dim at hd ⊢
    omega
  have sub: (Γ.filter fun a => D ≤ point s a) ⊆ Γ:=filter_subset _ _
  exact ⟨fun a ha no => Nat.eq_zero_of_not_pos (fun h => no (mass a ha h).1.le),
    fun ne => site_tests hb hj (hm.mono sub) (hT D hD).isPrime hd' ne
      (fun _ h => (mem_filter.mp h).2) (fun a h => mass a (sub h)) (read.restrict sub)⟩

theorem direct_sections (hm:Messages6979 w Γ s) (sl:Proof06.Slope g b j)
    (hi:Irreducible g) (hp:P.IsPrime) (hd:dim P = 2)
    (hg:g ∈ P) (inc: ∀ a ∈ Γ,P ≤ point s a)
    (reg: ∀ a ∈ Γ,pderiv 3 g ∉ point s a) :
    Sections w s Γ P sl.pos (Nat.succ_pos j) 2:=by
  have onP:Crit01.Regular Γ s g P Γ:=by
    refine ⟨Subset.refl _,hg,?_⟩
    intro a ha
    rw [Crit01.mark_eq]
    exact ⟨inc a ha,reg a ha⟩
  exact sections_of_reads hm sl.pos (Nat.succ_pos j) hp hd inc (Crit01.direct_reads hi sl onP)

theorem graph_sections (hm:Messages6979 w Γ s) (hb:0 < b) (hj:2 ≤ j)
    (hp:P.IsPrime) (hd:dim P = 2) (inc: ∀ a ∈ Γ,P ≤ point s a)
    (ne:Γ.Nonempty)
    (box:K1_13.InBox (shape4 (toGen F)) ⟨b,j+1,1⟩)
    (reg: ∀ a ∈ Γ,toGen F ∈ point s a ∧ pderiv 3 (toGen F) ∉ point s a) :
    Sections w s Γ P hb (show 0 < j by omega) 1:=by
  have lin: (shape F).t = 1:=by
    rw [← shape4_toGen]
    refine le_antisymm box.2.2 ?_
    by_contra! h
    obtain ⟨a,ha⟩:=ne
    have e: (toGen F).degreeOf 3 = 0:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    exact (reg a ha).2 (by rw [MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero e]; exact Ideal.zero_mem _)
  have db:weightedTotalDegree 1 F ≤ b:=by
    rw [MvPolynomial.weightedTotalDegree_one]
    rw [shape4_toGen] at box
    exact box.1
  have dj:weightedTotalDegree Fin.val F ≤ j+1:=by
    rw [← K1_13_1.indexDegree_eq]
    rw [shape4_toGen] at box
    exact box.2.1
  refine sections_of_reads hm hb _ hp hd inc
    ((Crit01.graph_recurrence hb hj db dj lin).read (by decide) hb ?_)
  intro a ha
  exact ⟨(Proof06.native_mark_row _ _).mp (reg a ha).1,fun h =>
    (reg a ha).2 (by rw [← Proof06.sep_native]; exact (Proof06.native_mark_row _ _).mpr h)⟩


end
end Koala6979.Solve13
