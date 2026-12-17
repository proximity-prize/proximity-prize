import ProximityPrize.SubmissionLower.Solve13Route
import ProximityPrize.SubmissionLower.LowGlue
import ProximityPrize.SubmissionLower.Proof05Surface

/-! Bins for the actual mark ideals and the actual low bank. The same
predicate applies to every point factor, including overlapping factors. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Solve13
noncomputable section

open Finset
open P1 (K)
open K1_13 (Row Shape shape InBox extend atJet TrueWeightLE)
open K1_13_6 (separant)
open MvPolynomial (pderiv)
open Koala6978.Jet4.Row4Bank24000 (jetColumns24000)
open Koala6978.Jet4.Subcase2b (toGen shape4_toGen)
open Koala6978.Jet4.Subcase2bCore (shape4 mem_box4Submodule_iff)
open Koala6978.Jet4.AlgGeo (cycleWeight)
open Join03
open Part19 (Messages6979)
open Part23 (Upper delta)
open Part26 (extendJets)
open Proof06 (components point mult flow Stable Survivor)
open scoped Classical BigOperators

variable {w:Word} {Γ Δ:Finset K} {s:Messages} {P J:Surface}
  {S:Finset Jets} {f g q:Jets} {F G Q R:Row 4} {a b j:ℕ} {B:ℝ}

def allow (w:Word) (s:Messages) (γ:K) (P:Surface):Prop:=
  Survivor (Part21.U w) P ∧ Proof07.Incident (P.map extendJets) (extend (s γ))

def success (w:Word) (s:Messages) (γ:K) (P:Surface):Prop:=
  Witness s γ P ∧ allow w s γ P

def unpaid (w:Word) (s:Messages) (Δ:Finset K) (T:Finset Surface):=
  Δ.filter fun γ => ¬ ∃ P ∈ T,success w s γ P

theorem source (hm:Messages6979 w Γ s) :
    Proof06.Source jetColumns24000 (Part21.U w) Γ s:=by
  have good:Part21.Good w Γ s:=fun γ hγ => ⟨hm.degree γ hγ,hm.hits γ hγ⟩
  refine ⟨columns_down,columns_box,columns_card,?_,?_,Part21.layers,source_mass w⟩
  · intro i x hx
    exact Part21.support_spanAt (w:=w) (t:=Part21.limit i) hx
  · intro i x hx γ hγ
    exact Part21.simultaneous good hx γ hγ

theorem survivor_lift (sur:Survivor (Part21.U w) P) :
    Proof06.Lift P (P.map extendJets):=by
  obtain ⟨«Z»,z,eq,_⟩:=sur
  rwa [eq]

theorem survivor_branch (sur:Survivor (Part21.U w) P):Branch w P:=by
  obtain ⟨«Z»,hz,he,ht,hl,hr⟩:=sur.generator_test
  exact ⟨«Z»,hz,he,ht,hl,fun i W hW => hr i W (Part21.generator_mem hW)⟩

theorem local_assignment {γ:K} {T:Finset Surface}
    (hγ:γ ∈ Δ) (hx:γ ∉ unpaid w s Δ T) :
    ∃ P ∈ T,Branch w P ∧ Witness s γ P ∧ allow w s γ P:=by
  have h: ∃ P ∈ T,success w s γ P:=by
    by_contra no
    exact hx (mem_filter.mpr ⟨hγ,no⟩)
  obtain ⟨P,hP,hw,ok⟩:=h
  exact ⟨P,hP,survivor_branch ok.1,hw,ok⟩

theorem witness_at {γ:K} (sur:Survivor (Part21.U w) P) (inc:P ≤ point s γ)
    (hf:toGen F ∈ P) (box:InBox (shape F) ⟨386,168,51⟩)
    (hr:pderiv 3 (toGen F) ∉ point s γ) :
    Witness s γ P:=by
  have z:=survivor_lift sur
  refine ⟨⟨_,z.prime,z.over,Part26.branch_through_mark (z.over.le.trans inc)⟩,
    toGen F,⟨hf,mem_box4Submodule_iff.mpr ?_⟩,?_⟩
  · rwa [shape4_toGen]
  · change pderiv 3 (toGen F) ∉ (K1_13_6.markIdeal (extend (s γ))).comap extendJets
    rw [Part26.mark_comap]
    exact hr

/-- Give the surface image priority only at marks on that image. -/
def priority (s:Messages) (T:Finset Surface) (P:Surface) (γ:K):Prop:=
  onSurface s P γ ∨ ¬ ∃ D ∈ T,D ≤ point s γ ∧ onSurface s D γ

theorem pay_bins {V:Part23.Slices K1_13_6.GenericField Jets} {c:ℝ}
    (hu:Upper V J 2 B) (hc:0 ≤ c) (inc: ∀ γ ∈ Δ,J ≤ point s γ)
    (pay: ∀ P:Surface,J.IsMinimalPrime P →
      ∀ L ⊆ Δ,L.Nonempty → (∀ γ ∈ L,P ≤ point s γ) →
      (∀ γ ∈ L,priority s J.minimalPrimesFinset P γ) →
      (∀ γ ∈ L,¬ success w s γ P) →
      (L.card:ℝ) ≤ c * ((cycleWeight J P:ℝ) * delta V P 2)) :
    ((unpaid w s Δ J.minimalPrimesFinset).card:ℝ) ≤ c * B:=by
  let T:=J.minimalPrimesFinset
  let A:=unpaid w s Δ T
  have chooseP (γ:K) (ha:γ ∈ A) :
      ∃ P ∈ T,P ≤ point s γ ∧ priority s T P γ:=by
    by_cases h: ∃ P ∈ T,P ≤ point s γ ∧ onSurface s P γ
    · obtain ⟨P,hP,i,t⟩:=h
      exact ⟨P,hP,i,Or.inl t⟩
    letI: (point s γ).IsMaximal:=Part26.nativeMark_maximal _
    obtain ⟨P,hP,i⟩:=Ideal.exists_minimalPrimes_le (inc γ (mem_filter.mp ha).1)
    exact ⟨P,Ideal.mem_minimalPrimesFinset.mpr hP,i,Or.inr h⟩
  obtain ⟨L,hL⟩:=Proof05.choose_fibres A T
    (fun γ P => P ≤ point s γ ∧ priority s T P γ) chooseP
  have ht (P:Surface) (hP:P ∈ T):J.IsMinimalPrime P:=
    Ideal.mem_minimalPrimesFinset.mp hP
  have budget:=mul_le_mul_of_nonneg_left (Part23.prime_budget V J T ht hu) hc
  change (A.card:ℝ) ≤ _
  rw [hL.count,Nat.cast_sum]
  rw [mul_sum] at budget
  refine le_trans (sum_le_sum ?_) budget
  intro P hP
  rcases (L P).eq_empty_or_nonempty with he | ne
  · rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg hc (mul_nonneg (Nat.cast_nonneg _) (hu.of_le (ht P hP).le).delta_nonneg)
  refine pay P (ht P hP) (L P) (fun _ h => (mem_filter.mp (hL.inside P hP h)).1) ne
    (fun γ h => (hL.on P hP γ h).1) (fun γ h => (hL.on P hP γ h).2) ?_
  exact fun _ h bad => (mem_filter.mp (hL.inside P hP h)).2 ⟨P,hP,bad⟩

/-- Stable bin, with no hypothesis about continued marks or about the
existence of coefficient sections. The chart need not be irreducible. -/
theorem stable_bin (hm:Messages6979 w Δ s)
    (hb:0 < b) (hj:3 ≤ j) (hu:Upper (slices hb (by omega:0 < j)) P 2 B)
    (r:Ready G Q) (hp: (Ideal.span {toGen G,toGen Q}).IsMinimalPrime P)
    (light:TrueWeightLE F 2130706432) (hf:toGen F ∈ P)
    (weight:TrueWeightLE Q 2130706432 ∨
      (F = G ∧ 3 ≤ mult (toGen G) (toGen Q) P))
    (box:InBox (shape F) ⟨386,168,51⟩) (hF: (shape F).b ≤ b) (hJ: (shape F).j ≤ j)
    (sur:Survivor (Part21.U w) P) (st:Stable (flow (toGen F)) P)
    (inc: ∀ γ ∈ Δ,P ≤ point s γ)
    (reg: ∀ γ ∈ Δ,pderiv 3 (toGen F) ∉ point s γ)
    (fst: ∀ γ ∈ Δ,priority s (components (toGen G) (toGen Q)) P γ)
    (bad: ∀ γ ∈ Δ,¬ success w s γ P) :
    (Δ.card:ℝ) ≤ 802030 * delta (slices hb (by omega:0 < j)) P 2:=by
  have reg' (γ:K) (h:γ ∈ Δ):atJet (separant F) (extend (s γ)) ≠ 0:=by
    intro e
    apply reg γ h
    rw [← Proof06.sep_native]
    exact (Proof06.native_mark_row _ _).mpr e
  refine continued_cost hm hb hj hu sur hF hJ reg' ?_
  intro γ h
  have z:=survivor_lift sur
  rcases open_or_routed hm h r hp light hf weight z rfl st (inc γ h) (reg' γ h)
    with opened | rt
  · have big:InBox (shape F) ⟨600,400,100⟩:=
      Proof05.box_trans box ⟨by decide,by decide,by decide⟩
    exact (bad γ h ⟨witness_at sur (inc γ h) hf box (reg γ h),sur,F,big,opened⟩).elim
  rcases rt with ha | cut
  · have out:toGen (separant F) ∉ P:=by
      rw [Proof06.sep_native]
      exact fun x => reg γ h (inc γ h x)
    exact Or.inl (surface_chart sur hf out ((fst γ h).resolve_right (fun no => no ha)))
  exact Or.inr cut

/-- The actual positive-top companion comes from the bank witness at
minimal delay. No row over the algebraic closure needs to be chosen. -/
theorem companion (hm:Messages6979 w Γ s) (hp:Point Γ s R)
    (hs:RadicalFactors (Part21.generic R) S) (hg:g ∈ S)
    (top:0 < (shape4 g).t) (he:5 ≤ delay w g) :
    ∃ F Q:Row 4,Proof05.Represents g F ∧ Ready F Q ∧
      Proof06.RegularPair (toGen F) (toGen Q) Γ s (delay w g) ∧
      (components (toGen F) (toGen Q)).card ≤ (shape4 g).b * 32160:=by
  have hi:=hs.1 g hg
  have hd:g ∣ Part21.generic R:= (dvd_prod_of_mem (fun x:Jets => x) hg).trans hs.2.2.1
  obtain ⟨F,rep⟩:=Proof05.representative hi
  have hb:=Proof05.box_trans (Proof05.box_dvd (Proof05.row_nonzero hp.1) hd) hp.2.1
  have eq:shape4 (toGen F) = shape4 g:= (shape4_toGen F).trans rep.shape_eq
  obtain ⟨u,hu,hu'⟩:=rep.eq
  have hi' :Irreducible (toGen F):=by
    change Irreducible (Part25.nativeRow F)
    rw [hu',mul_comm]
    exact (associated_mul_unit_right g _ ((isUnit_iff_ne_zero.mpr hu).map MvPolynomial.C)).irreducible hi
  have hb' : (shape4 (toGen F)).b ≤ 386:=by rw [eq]; exact hb.1
  have ht' :0 < (shape4 (toGen F)).t:=by rwa [eq]
  obtain ⟨W,i,k,hW,hw,hk,_,hn⟩:=attaining (w:=w) (f:=g)
    (by omega:0 < delay w g) le_rfl
  have left:g ∣ toGen F:=by
    change g ∣ Part25.nativeRow F
    rw [hu']
    exact dvd_mul_left _ _
  have miss: ¬ (toGen F)^(i-(delay w g-1)) ∣ toGen W:=by
    intro h
    exact hn ((pow_dvd_pow g (by omega:k+1 ≤ i-(delay w g-1))).trans
      ((pow_dvd_pow_of_dvd left _).trans h))
  obtain ⟨l,_,_,pair⟩:= (source hm).from_generator hi' hb' ht'
    (i:=i) (W:=W) (Part21.generator_mem hW) (fun m h => (hw m h).trans (by decide : 4313947679 ≤ 4314125759)) (by omega:1 ≤ delay w g) miss
  have light:=rep.point_weight top hp.1 hd hp.2.2.1
  have small:=Proof06.partial_weight hw l
  refine ⟨F,(pderiv 3)^[l] W,rep,⟨pair.toPair,rep.irr,light,?_⟩,pair,
    pair.toPair.count.trans (Nat.mul_le_mul (congrArg Shape.b eq).le pair.box.1)⟩
  exact fun m h => (small m h).trans (by decide:4313947679 ≤ 5000000000)


end
end Koala6979.Solve13
