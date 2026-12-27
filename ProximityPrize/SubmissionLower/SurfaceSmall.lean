import ProximityPrize.SubmissionLower.SurfaceLift
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F G : MvPolynomial Coord E} {s v l r : ℕ} {i : Coord} {w : Set Coord}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem on_pair (hp : P.IsPrime) (hd : dim P = 1) {x : Coord → E} (hx : x ∈ zeroLocus E P)
    (hz : affineDegree P ≤ 40000) (hi : i ≠ 0) :
    ∃ G ∈ P, G ∈ supported E {i,0} ∧ G ≠ 0 ∧ G.totalDegree ≤ 80000 := by
  let a : Fin 2 → Coord := ![i,0]
  have hinj : Function.Injective a := by
    intro u v he
    fin_cases u <;> fin_cases v
    · rfl
    · exact (hi he).elim
    · exact (hi he.symm).elim
    · rfl
  let L := rename (R:=E) a
  let f := Ideal.quotientMapₐ P L (bot_le : (⊥ : Ideal (MvPolynomial (Fin 2) E)) ≤ P.comap L)
  let V := quotientDegreeLE (⊥ : Ideal (MvPolynomial (Fin 2) E)) 80000
  let g := f.toLinearMap.domRestrict V
  have hr : LinearMap.range g ≤ quotientDegreeLE P 80000 := by
    rintro _ ⟨⟨q,hq⟩,rfl⟩
    obtain ⟨p,hp',rfl⟩ := mem_quotientDegreeLE.mp hq
    exact mk_mem_quotientDegreeLE ((totalDegree_rename_le a p).trans hp')
  have hn : ¬ Function.Injective g := by
    intro h'
    have hb : affineHilbertFunction (⊥ : Ideal (MvPolynomial (Fin 2) E)) 80000 ≤
        affineHilbertFunction P 80000 :=
      LinearMap.finrank_le_finrank_of_injective
        (f:=g.codRestrict (quotientDegreeLE P 80000) (fun v => hr ⟨v,rfl⟩))
        (fun _ _ hh => h' (congrArg Subtype.val hh))
    have he := curve_section_bound hp hd hx 80000
    rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from hd] at hz
    rw [affineHilbertFunction_bot,Nat.card_fin,Nat.choose_two_right] at hb
    have ht : (3200120001:ℚ) ≤ affineHilbertFunction P 80000 := by exact_mod_cast hb
    norm_num [Nat.factorial] at hz he
    linarith only [ht,he,hz]
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨⟨q,hq⟩,he,hn⟩ := hn
  obtain ⟨p,hp',rfl⟩ := mem_quotientDegreeLE.mp hq
  refine ⟨L p,Ideal.Quotient.eq_zero_iff_mem.mp he,mem_supported.mpr ?_,?_,
    (totalDegree_rename_le a p).trans hp'⟩
  · intro z hz
    obtain ⟨k,_,rfl⟩ := mem_image.mp (vars_rename a p hz)
    fin_cases k <;> simp [a]
  · intro hh
    have h₀ := (map_eq_zero_iff _ (rename_injective a hinj)).mp hh
    exact hn (Subtype.ext (show Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin 2) E)) p = 0 by rw [h₀,map_zero]))

theorem pair_rel [CharP E 2130706433] (hp : P.IsPrime)
    {x y : Coord → E} (hx : x ∈ zeroLocus E P) (hy : y ∈ zeroLocus E P)
    (hne : x 0 ≠ y 0) (h : G ∈ supported E {i,0}) (hg : G ∈ P)
    (h₀ : G ≠ 0) (hd : G.totalDegree ≤ 80000) :
    ∃ F ∈ P, F ∈ supported E {i,0} ∧ F.totalDegree ≤ 80000 ∧ pderiv i F ∉ P := by
  induction G using WellFounded.induction (measure totalDegree).wf with
  | h G ih =>
    by_cases hv : i ∈ G.vars
    · by_cases hl : pderiv i G ∈ P
      · have hne' := active_partial (show G.totalDegree < 2130706433 by omega) hv
        have hl' : pderiv i G ∈ supported E {i,0} :=
          mem_supported.mpr (fun _ hu => mem_supported.mp h (partial_vars hu))
        have ht : 0 < G.totalDegree := (Nat.pos_of_ne_zero
          (mem_vars_iff_degreeOf_ne_zero.mp hv)).trans_le (degreeOf_le_totalDegree ..)
        have he := ordinary_partial G i
        exact ih _ (show (pderiv i G).totalDegree < G.totalDegree by omega)
          hl' hl hne' (by omega)
      exact ⟨G,hg,h,hd,hl⟩
    apply (h₀ (base_vanish hp hx hy hne (mem_supported.mpr ?_) hg)).elim
    intro k hk
    rcases mem_supported.mp h hk with rfl|hh
    · exact (hv hk).elim
    exact hh

theorem tangent_small [CharP E 2130706433] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hz : affineDegree P ≤ 40000)
    (hs : 96 ≤ s) (hv : 96 ≤ v) (hf : 78750 ≤ r) (hl : l ≤ r)
    (hj : Set.InjOn (fun z => j z 0) (T : Set K)) : Tangent D P := by
  have hmany : 1 < T.card := by
    by_contra! h'
    apply h.excess
    have he : 1 ≤ (r:ℚ)/l := by
      rw [le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
      exact_mod_cast hl
    exact load_unit h.dim_eq ((show (T.card:ℚ) ≤ 1 by exact_mod_cast h').trans he)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hmany
  have hm : j x 0 ≠ j y 0 := fun he => hne (hj hx hy he)
  have hu : ∀ w : Finset Coord, ∀ g ∈ supported E (insert 0 (w:Set Coord)), g ∈ P → D g ∈ P := by
    intro w
    induction w using Finset.induction_on with
    | empty =>
      intro g hg hgp
      rw [Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord) = {0} by ext; simp] at hg
      rw [base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
      exact Ideal.zero_mem _
    | @insert i w hi ih =>
      rw [coe_insert,Set.insert_comm]
      by_cases hed : i = 0
      · subst i
        simpa using ih
      let u := insert (0:Coord) (w:Set Coord)
      have hw₀ : (0:Coord) ∈ u := Set.mem_insert _ _
      have hi' : i ∉ u := by simp [u,hi,hed]
      obtain ⟨g,hg,hwg,hg₀,hdg⟩ := on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
      obtain ⟨f,hf',hfw,hfd,hfp⟩ :=
        pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
      have hd := h.impose hc hf' (k:=2500) (n:=2) (by omega) (by omega) (by omega)
      have hh : f ∈ supported E (insert i u) :=
        supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
      exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
  intro g hg
  exact hu univ g (mem_supported.mpr (by simp)) hg

end Aster71.Trace
end
