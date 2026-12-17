import ProximityPrize.SubmissionLower.Proof07Single
import ProximityPrize.SubmissionLower.Proof05Routes
import ProximityPrize.SubmissionLower.LowGlue

/-!
Disjoint assignments for the low window of allocation 01. The first
partition uses all short-delay top factors. The second uses a single
nonzero point equation. The deletion sets below are exact complements
of the retained incidences in the candidate lists.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Proof05
noncomputable section

open Finset
open K1_13 (Row Geom shape extend atJet InBox TrueWeightLE OrderAt)
open K1_13_6 (separant partialFlow)
open Part25 (NativeJets nativeRow Assigned)
open Koala6978.Jet4.Subcase2bCore
open Join03 (Word Head Point delay Branch Witness Chart RadicalFactors)
open scoped Classical

variable {w:Word} {Γ seed:Labels} {s:Scalar} {R:Row 4}
    {H:Head w} {S:Finset NativeJets}

def generators (w:Word) (r:ℕ):Set NativeJets:=
  {Q | ∃ W ∈ Part21.bank w (Part21.limit r),Q = Part21.generic W}

theorem extract_head (w:Word) :
    ∃ H:Head w,H.Full ∧ (∑ f ∈ H.factors,Join03.ν f) ≤ 80 ∧ H.factors.card ≤ 5:=by
  obtain ⟨H,full⟩:=Join03.full_head w
  refine ⟨H,full,H.weight_le,?_⟩
  have hw:(∑ _f ∈ H.factors,16) ≤ 80:=by
    refine le_trans (sum_le_sum ?_) H.weight_le
    intro f hf
    have ht:= (H.top f hf).1
    have hi:= (Proof07.index_range f).2
    have hb: (shape4 f).t ≤ (shape4 f).b:=f.degreeOf_le_totalDegree 3
    unfold Join03.ν
    omega
  rw [sum_const,smul_eq_mul] at hw
  omega

/-- The early and subsequent assignments are made on disjoint label sets. -/
structure First (Γ seed:Labels) (s:Scalar) (H:Head w) where
  early:NativeJets → Labels
  rest:Labels
  fibres:Fibres ((Γ \ seed).filter fun a => H.product ∈ point s a)
    H.factors (fun a f => f ∈ point s a) early
  off: ∀ a,a ∈ rest ↔ a ∈ Γ \ seed ∧ H.product ∉ point s a
  cover:Γ \ seed = H.factors.biUnion early ∪ rest
  disjoint:Disjoint (H.factors.biUnion early) rest
  count: (Γ \ seed).card = (∑ f ∈ H.factors,(early f).card) + rest.card

theorem first_partition (Γ seed:Labels) (s:Scalar) (H:Head w) :
    Nonempty (First Γ seed s H):=by
  obtain ⟨A,L,ha,hl,hc,hd,hn⟩:=early_assignment (Γ \ seed) (point s)
    (fun a _ => point_prime s a) H.factors
  exact ⟨⟨A,L,ha,hl,hc,hd,hn⟩⟩

theorem First.physical (D:First Γ seed s H) (f:NativeJets) (hf:f ∈ H.factors) :
    ∃ g:Row 4,Represents f g ∧ (shape g).b ≤ 126 ∧ TrueWeightLE g (K1.p-1) ∧
      (∀ a ∈ D.early f,atJet g (extend (s a)) = 0) ∧
      Pair g (separant g) ∧ (candidates g (separant g)).card ≤ (shape g).b * ((shape g).b-1) ∧
      (∀ P ∈ candidates g (separant g),SmoothBranch P) ∧
      ∃ A:Surface → Labels,
        Fibres ((D.early f).filter fun a => atJet (separant g) (extend (s a)) = 0)
          (candidates g (separant g)) (fun a P => Assigned P (extend (s a))) A:=by
  obtain ⟨g,hg⟩:=representative (H.irr f hf)
  obtain ⟨W,hn,hw,_⟩:=Part21.deep_generator w
  have hd:f^255 ∣ nativeRow W:=
    (pow_dvd_pow_of_dvd (dvd_prod_of_mem (fun x => x) hf) 255).trans (H.early 269 W hw)
  obtain ⟨_,hb,_,hwt⟩:=hg.early_weight (H.top f hf).1 hn hd
    (Part21.generator_weight_deep (r:=269) (by decide) hw) (Part21.generator_shape hw).1
  have hm (a) (ha:a ∈ D.early f):atJet g (extend (s a)) = 0:=
    row_mem.mp (hg.mem (D.fibres.on f hf a ha))
  have ht:0 < (shape g).t ∧ (shape g).t < K1.p:=by rw [hg.shape_eq]; exact H.top f hf
  have hs:=Koala6978.Jet4.Subcase2bSing.shape_separant_le
    (g:=g) (b:= (shape g).b) (j:= (shape g).j) (t:= (shape g).t) ⟨le_rfl,le_rfl,le_rfl⟩
  have hp:Pair g (separant g):=
    ⟨hg.irr,ht.1,proper_sep hg.irr.ne_zero ht.1 ht.2,hb.trans (by decide),
      ((hs.1.trans (Nat.sub_le _ _)).trans hb).trans (by decide)⟩
  exact ⟨g,hg,hb,hwt,hm,hp,hp.count.trans (Nat.mul_le_mul_left _ hs.1),
    fun _ => hp.branch,route_early_singular _ _ _ hm⟩

/-- The stored data are about the assigned labels themselves. In particular
the order e in the companion is the actual delay, common to those labels. -/
structure ListData (w:Word) (s:Scalar) (f:NativeJets) (A:Labels)
    (T:Finset Surface):Prop where
  count:T.card ≤ (shape4 f).b * (32160 + (shape4 f).b + 1)
  sound: ∀ P ∈ T,SmoothBranch P
  details:A = ∅ ∨ ∃ g:Row 4,Represents f g ∧ FitsPoint g ∧
    (∀ a ∈ A,atJet g (extend (s a)) = 0) ∧
    (((shape g).t = 0 ∧ ∀ a ∈ missed A s T,atJet (separant (partialFlow g)) (extend (s a)) = 0) ∨
     (0 < (shape g).t ∧ TrueWeightLE g (K1.p-1) ∧ 5 ≤ delay w f ∧
      ∃ Q:Row 4,Pair g Q ∧ Companion A s (delay w f) g Q ∧ T = both g Q ∧
        ∃ J:Surface → Labels,Fibres A T (Routed s g Q) J))

theorem lists_exist (good:Part21.Good w Γ s) (hp:Point Γ s R)
    (hH:H.Full) (D:First Γ seed s H) {f:NativeJets} (hi:Irreducible f)
    (hd:f ∣ nativeRow R) (A:Labels) (sub:A ⊆ D.rest) (onf: ∀ a ∈ A,f ∈ point s a) :
    ∃ T,ListData w s f A T:=by
  rcases A.eq_empty_or_nonempty with h | ⟨a,ha⟩
  · exact ⟨∅,by simp,by simp,Or.inl h⟩
  obtain ⟨g,hg⟩:=representative hi
  have hbox:InBox (shape4 f) ⟨386,167,51⟩:=
    box_trans (box_dvd (row_nonzero hp.1) hd) hp.2.1
  have hb:FitsPoint g:=by unfold FitsPoint; rw [hg.shape_eq]; exact hbox
  have hm (b) (h:b ∈ A):atJet g (extend (s b)) = 0:=row_mem.mp (hg.mem (onf b h))
  by_cases ht: (shape g).t = 0
  · obtain ⟨T,hc,hs,hr⟩:=lower_candidates ht hb hg.irr.ne_zero
    refine ⟨T,?_,hs,Or.inr ⟨g,hg,hb,hm,Or.inl ⟨ht,?_⟩⟩⟩
    · rw [← hg.shape_eq]
      exact hc.trans (Nat.mul_le_mul_left _ (by omega))
    · intro b hb'
      obtain ⟨h₁,h₂⟩:=mem_filter.mp hb'
      by_contra hne
      exact h₂ (hr _ (hm b h₁) hne)
  have ht' :0 < (shape4 f).t:=by rw [← hg.shape_eq]; omega
  have he:5 ≤ delay w f:=
    hH.delay_of_incidence ((D.off a).mp (sub ha)).2 hi ht' (onf a ha)
  obtain ⟨W,r,k,hW,hwt,hr,hk,hnext⟩:=Join03.attaining (w:=w) (f:=f)
    (e:=delay w f) (by omega) le_rfl
  have ho: ∀ b ∈ A,OrderAt W (extend (s b)) (delay w f+k):=by
    intro b hba m hm'
    have hΓ:= (mem_sdiff.mp ((D.off b).mp (sub hba)).1).1
    exact (show delay w f+k ≤ r by omega).trans (Part21.generator_order good (r:=r) hW b hΓ m hm')
  have hchar: (shape4 f).t < K1.p:=hbox.2.2.trans_lt (by decide)
  have hQ:=physical_companion (e:=delay w f) hi ht' hchar hg hwt (Part21.generator_shape hW)
    ho hk hnext
  let Q:=separant^[k] W
  have hpair:Pair g Q:= ⟨hg.irr,by omega,hQ.proper,hb.1,hQ.box.1⟩
  refine ⟨both g Q,?_,fun _ => hpair.both_branch,Or.inr ⟨g,hg,hb,hm,
    Or.inr ⟨hpair.top,hg.point_weight ht' hp.1 hd hp.2.2.1,he,Q,hpair,hQ,rfl,
      route_pair hQ (by omega) hm⟩⟩⟩
  rw [← hg.shape_eq]
  exact hpair.both_count

structure Allocation (Γ seed:Labels) (s:Scalar) (H:Head w) (S:Finset NativeJets)
    extends First Γ seed s H where
  part:NativeJets → Labels
  split:Fibres rest S (fun a f => f ∈ point s a) part
  lists:NativeJets → Finset Surface
  info: ∀ f ∈ S,ListData w s f (part f) (lists f)

theorem allocate (good:Part21.Good w Γ s) (hp:Point Γ s R)
    (hH:H.Full) (hS:RadicalFactors (Part21.generic R) S) (seed:Labels) :
    Nonempty (Allocation Γ seed s H S):=by
  obtain ⟨D⟩:=first_partition Γ seed s H
  have hex (a) (ha:a ∈ D.rest): ∃ f ∈ S,f ∈ point s a:=by
    have hΓ:= (mem_sdiff.mp ((D.off a).mp ha).1).1
    exact hS.2.2.2 _ (point_prime s a) (row_mem.mpr (hp.2.2.2 a hΓ))
  obtain ⟨A,hA⟩:=choose_fibres D.rest S (fun a f => f ∈ point s a) hex
  have ex (f:NativeJets): ∃ T,f ∈ S → ListData w s f (A f) T:=by
    by_cases hf:f ∈ S
    · obtain ⟨T,hT⟩:=lists_exist good hp hH D (hS.1 f hf)
        ((dvd_prod_of_mem (fun x => x) hf).trans hS.2.2.1) (A f) (hA.inside f hf) (hA.on f hf)
      exact ⟨T,fun _ => hT⟩
    · exact ⟨∅,fun h => (hf h).elim⟩
  exact ⟨⟨D,A,hA,fun f => Classical.choose (ex f),fun f => Classical.choose_spec (ex f)⟩⟩

theorem family_allocation {u:P1.Words} {del:Finset P1.I}
    {M:P1.ModelAt 34221 u del} (F:P1.FamilyAt 179497 M Γ) (hi:M.overhead ≤ 2403)
    (seed:Labels) :
    ∃ R:Row 4,Point Γ F.scalar R ∧
    ∃ H:Head M.word,H.Full ∧ (∑ f ∈ H.factors,Join03.ν f) ≤ 80 ∧ H.factors.card ≤ 5 ∧
    ∃ S,RadicalFactors (Part21.generic R) S ∧ Nonempty (Allocation Γ seed F.scalar H S):=by
  have good:=Part21.good_of_family F hi
  obtain ⟨R,hp⟩:=Join03.point_of_good good
  obtain ⟨H,hH,hb,hn⟩:=extract_head M.word
  obtain ⟨S,hS,_⟩:=Join03.point_factors hp
  exact ⟨R,hp,H,hH,hb,hn,S,hS,allocate good hp hH hS seed⟩


end
end Koala6979.Proof05
