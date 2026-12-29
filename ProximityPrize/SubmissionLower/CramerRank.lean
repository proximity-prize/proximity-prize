import ProximityPrize.SubmissionLower.Cramer
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2700000
noncomputable section
namespace Koala29.Cramer
open Finset
open scoped Classical
variable {α ι : Type*} {T G : Finset α} {I J : Finset ι}
variable {k j₀ e t : ℕ} {hit : α → ι → Prop}

/-- The integer rank function records the original affine equations and the
constant hit rows indexed by the current node. -/
structure Rule (hit : α → ι → Prop) (I : Finset ι) (e D : ℕ)
    (rank : Finset ι → α → ℕ) (U : Finset α) : Prop where
  grow : ∀ S i z, rank S z ≤ rank (insert i S) z ∧ rank (insert i S) z ≤ rank S z + 1
  flat : ∀ S W i z, S ⊆ W → rank (insert i S) z = rank S z →
    rank (insert i W) z = rank W z
  proper : ∀ S ⊆ I, ∀ z ∈ U, (∀ i ∈ S, hit z i) → rank S z < D
  stable : ∀ S ⊆ I, ∀ z ∈ U, (∀ i ∈ S, hit z i) → ∀ i ∈ I,
    rank (insert i S) z = rank S z → hit z i
  unique : ∀ S ⊆ I, ∀ G ⊆ U, (∀ z ∈ G, ∀ i ∈ S, hit z i) →
    1 < G.card → S.card ≤ 132300
  minor : ∀ S ⊆ I, S.card ≤ 132301 → ∀ z ∈ U, ∀ B ⊆ U,
    (∀ x ∈ B, rank S x < rank S z) → B.card ≤ (132302-S.card)*e

variable {D : ℕ} {rank : Finset ι → α → ℕ} {U S₀ B : Finset α}
variable {S P : Finset ι}


private theorem rank_eq (h : Rule hit I e D rank U) (z : α)
    (hP : S ⊆ P) (hJ : S ⊆ J)
    (hs : ∀ i ∈ J, rank (insert i S) z = rank S z) :
    rank (P ∪ J) z = rank P z := by
  suffices ∀ A : Finset ι, A ⊆ J → rank (P ∪ A) z = rank P z from this J (Subset.refl _)
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    intro hA
    rw [union_insert,h.flat S _ a z (hP.trans subset_union_left) (hs a (hA (mem_insert_self _ _)))]
    exact ih ((subset_insert ..).trans hA)

private theorem rank_enlarge (h : Rule hit I e D rank U)
    (hJ : S ⊆ J) (hG : ∀ z ∈ G, ∀ i ∈ J, rank (insert i S) z = rank S z)
    (a : ι) (z : α) (hz : z ∈ G) :
    rank (insert a J) z = rank (insert a S) z := by
  have e := rank_eq h z (subset_insert a S) hJ (hG z hz)
  rwa [insert_union,union_eq_right.mpr hJ] at e


private theorem drop_bound (h : Rule hit I e D rank U) {r : ℕ}
    (hs : S ⊆ I) (hn : S.card ≤ 132301)
    (hw : ∃ z ∈ U, rank S z = r)
    (hB : B ⊆ U) (hT : T ⊆ U) (hdis : Disjoint B T)
    (hrB : ∀ z ∈ B, rank S z < r) (hrT : ∀ z ∈ T, rank S z < r) :
    B.card + T.card ≤ (132302-S.card)*e := by
  obtain ⟨z,hz,hr⟩ := hw
  rw [← card_union_of_disjoint hdis]
  apply h.minor S hs hn z hz _ (union_subset hB hT)
  rw [hr]
  intro x hx
  exact (mem_union.mp hx).elim (hrB x) (hrT x)

private theorem assemble (h : Rule hit I e D rank U) (k r : ℕ)
    (hd : r+k = D) (hs : S ⊆ I) (hn : S.card ≤ 132301)
    (hw : ∃ z ∈ U, rank S z = r)
    (hB : B ⊆ U) (hT : T ⊆ U) (hdis : Disjoint B T)
    (hrB : ∀ z ∈ B, rank S z < r) (hrT : ∀ z ∈ T, rank S z ≤ r)
    (hh : ∀ z ∈ T, ∀ i ∈ S, hit z i)
    (hp : P ⊆ I)
    (hP : ∀ z ∈ T, ∀ i ∈ P, rank (insert i S) z = rank S z)
    (ht : (132302-S.card)*e ≤ t+B.card) :
    Node hit I e k T t P.card := by
  induction k generalizing r S T B P t with
  | zero =>
    rw [Node]
    have ha := drop_bound h hs hn hw hB hT hdis hrB
      (fun z hz => (h.proper S hs z (hT hz) (hh z hz)).trans_eq (by omega))
    omega
  | succ k ih =>
    let G := T.filter fun z => rank S z = r
    let E := T \ G
    have hGT : G ⊆ T := filter_subset _ _
    have hET : E ⊆ T := sdiff_subset
    have hrG (z : α) (hz : z ∈ G) : rank S z = r := (mem_filter.mp hz).2
    have hrE (z : α) (hz : z ∈ E) : rank S z < r :=
      lt_of_le_of_ne (hrT z (hET hz)) (fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hET hz,h⟩))
    have hBE : Disjoint B E := hdis.mono_right hET
    have hbound := drop_bound h hs hn hw hB (hET.trans hT) hBE hrB hrE
    have hcard : T.card = E.card + G.card := (card_sdiff_add_card_eq_card hGT).symm
    have hcost : E.card ≤ t := by omega
    rw [Node]
    refine ⟨G,hGT,by omega,?_⟩
    by_cases hsmall : G.card ≤ 1
    · exact Or.inl hsmall
    let J := I.filter fun i => ∀ z ∈ G, rank (insert i S) z = rank S z
    have hJI : J ⊆ I := filter_subset _ _
    have hPJ : P ⊆ J := fun i hi =>
      mem_filter.mpr ⟨hp hi,fun z hz => hP z (hGT hz) i hi⟩
    have hSJ : S ⊆ J := fun i hi =>
      mem_filter.mpr ⟨hs hi,fun _ _ => by rw [insert_eq_of_mem hi]⟩
    have hflat (z : α) (hz : z ∈ G) (i : ι) (hi : i ∈ J) :
        rank (insert i S) z = rank S z := (mem_filter.mp hi).2 z hz
    have hall (z : α) (hz : z ∈ G) (i : ι) (hi : i ∈ J) : hit z i :=
      h.stable S hs z (hT (hGT hz)) (hh z (hGT hz)) i (hJI hi) (hflat z hz i hi)
    have hJ := h.unique J hJI G (hGT.trans hT) hall (by omega)
    refine Or.inr ⟨J,hJI,card_le_card hPJ,hJ,?_⟩
    intro i hi
    obtain ⟨hiI,hiJ⟩ := mem_sdiff.mp hi
    have hfail : ¬ ∀ z ∈ G, rank (insert i S) z = rank S z :=
      fun he => hiJ (mem_filter.mpr ⟨hiI,he⟩)
    push Not at hfail
    obtain ⟨w,hwG,hwne⟩ := hfail
    have hwU : w ∈ U := hT (hGT hwG)
    have hwr : rank (insert i S) w = r+1 := by
      have := h.grow S i w
      have := hrG w hwG
      omega
    let V := G.filter fun z => hit z i
    have hVG : V ⊆ G := filter_subset _ _
    have hVU : V ⊆ U := (hVG.trans hGT).trans hT
    have hVI (z : α) (hz : z ∈ V) : hit z i := (mem_filter.mp hz).2
    have hnext (z : α) (hz : z ∈ V) : rank (insert i S) z ≤ r+1 :=
      (h.grow S i z).2.trans_eq (by rw [hrG z (hVG hz)])
    have hits (z : α) (hz : z ∈ V) (a : ι) (ha : a ∈ insert i J) : hit z a := by
      rcases mem_insert.mp ha with rfl|ha
      · exact hVI z hz
      exact hall z (hVG hz) a ha
    by_cases fresh : (132302-J.card)*e ≤ t-E.card
    · refine ⟨(132302-J.card)*e,by omega,le_rfl,?_⟩
      have hjcard := card_insert_le i J
      have hlarge := rank_enlarge h hSJ hflat i
      have hmono : J.card ≤ (insert i J).card := card_le_card (subset_insert ..)
      exact ih (B:=∅) (S:=insert i J) (T:=V) (P:=J) (r+1) (by omega)
        (insert_subset hiI hJI) (by omega)
        ⟨w,hwU,(hlarge w hwG).trans hwr⟩ (empty_subset _) hVU (by simp)
        (by simp) (fun z hz => (hlarge z (hVG hz)).trans_le (hnext z hz))
        hits hJI (fun z hz a ha => by rw [insert_eq_of_mem (mem_insert_of_mem ha)])
        (by rw [card_empty,add_zero]; exact Nat.mul_le_mul_right e (by omega))
    refine ⟨t-E.card,by omega,by omega,?_⟩
    have hscard := card_insert_le i S
    have hsmono : S.card ≤ J.card := card_le_card hSJ
    have hnew : Disjoint (B ∪ E) V := by
      rw [disjoint_union_left]
      exact ⟨hdis.mono_right (hVG.trans hGT),Finset.sdiff_disjoint.mono_right hVG⟩
    have hdrop (z : α) (hz : z ∈ B ∪ E) : rank (insert i S) z < r+1 := by
      have he := (mem_union.mp hz).elim (hrB z) (hrE z)
      exact lt_of_le_of_lt (h.grow _ _ _).2 (Nat.succ_lt_succ he)
    have hbnd : (132302-(insert i S).card)*e ≤ t-E.card+(B∪E).card := by
      rw [card_union_of_disjoint hBE]
      have hmono : S.card ≤ (insert i S).card := card_le_card (subset_insert ..)
      exact (Nat.mul_le_mul_right e (show 132302-(insert i S).card ≤ 132302-S.card by omega)).trans
        (by omega)
    exact ih (B:=B∪E) (S:=insert i S) (T:=V) (P:=J) (r+1) (by omega)
      (insert_subset hiI hs) (by omega)
      ⟨w,hwU,hwr⟩ (union_subset hB (hET.trans hT)) hVU hnew hdrop hnext
      (fun z hz a ha => hits z hz a ((insert_subset_insert i hSJ) ha)) hJI
      (fun z hz a ha => h.flat S _ a z (subset_insert ..) (hflat z (hVG hz) a ha))
      hbnd

theorem Rule.card (h : Rule hit I e D rank U)
    (hn : I.card = 262144) (he : 0 < e)
    (hm : ∀ z ∈ U, 178305 ≤ (I.filter (hit z)).card)
    (hbase : ∀ z ∈ U, D ≤ rank ∅ z + 3) :
    U.card ≤ 432302*e := by
  by_cases hz : U = ∅
  · rw [hz,card_empty]
    exact Nat.zero_le _
  obtain ⟨z,hz,hmax⟩ := exists_max_image U (rank ∅) (nonempty_iff_ne_empty.mpr hz)
  have hp := h.proper ∅ (empty_subset _) z hz (by simp)
  let r := rank ∅ z
  have hk : D-r ≤ 3 := by have := hbase z hz;unfold r;omega
  refine capped hn he hk hm (t:=132302*e) le_rfl ?_
  exact assemble h (S:=∅) (T:=U) (P:=∅) (B:=∅) (D-r) r
    (Nat.add_sub_of_le hp.le) (empty_subset _) (by simp)
    ⟨z,hz,rfl⟩ (empty_subset _) (Subset.refl _) (by simp) (by simp) hmax
    (by simp) (empty_subset _) (by simp) (by simp)


theorem Rule.total (h : Rule hit I e D rank U)
    (hn : I.card = 262144) (he : 0 < e)
    (hm : ∀ z ∈ U, 178305 ≤ (I.filter (hit z)).card)
    (hbase : ∀ z ∈ U, D ≤ rank ∅ z + 3)
    (ha : T.card ≤ U.card + e) :
    T.card ≤ 432303 * e := by
  have hq := h.card hn he hm hbase
  omega

theorem Rule.pay {a b : ℕ} (h : Rule hit I (a+2130706433*b) D rank U)
    (hn : I.card = 262144) (he : 0 < a+2130706433*b)
    (hm : ∀ z ∈ U, 178305 ≤ (I.filter (hit z)).card)
    (hbase : ∀ z ∈ U, D ≤ rank ∅ z + 3)
    (ha : T.card ≤ U.card + (a+2130706433*b)) :
    T.card ≤ 500000*a + 1000000000000000*b := by
  have hq := h.total hn he hm hbase ha
  omega

end Koala29.Cramer
end

