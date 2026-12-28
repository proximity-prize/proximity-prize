import ProximityPrize.SubmissionLower.SurfaceCancel
import ProximityPrize.SubmissionLower.SurfaceWindow
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option maxRecDepth 13000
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

theorem present (h : G ∈ supported E (insert i w)) :
    ∃ p : Polynomial (supported E w), Polynomial.aeval (MvPolynomial.X i) p = G := by
  rw [supported_eq_adjoin_X,Set.image_insert_eq] at h
  induction h using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl|hy
    · exact ⟨Polynomial.X, Polynomial.aeval_X _⟩
    have hy' : y ∈ supported E w := Algebra.subset_adjoin hy
    exact ⟨Polynomial.C ⟨y,hy'⟩,Polynomial.aeval_C ..⟩
  | algebraMap a =>
    exact ⟨Polynomial.C ⟨_,(supported E w).algebraMap_mem a⟩,Polynomial.aeval_C ..⟩
  | add x y _ _ ha hb =>
    obtain ⟨p,rfl⟩ := ha
    obtain ⟨q,rfl⟩ := hb
    exact ⟨p+q,map_add ..⟩
  | mul x y _ _ ha hb =>
    obtain ⟨p,rfl⟩ := ha
    obtain ⟨q,rfl⟩ := hb
    exact ⟨p*q,map_mul ..⟩

theorem insert_variable (hp : P.IsPrime)
    (hw : ∀ g ∈ supported E w, g ∈ P → D g ∈ P)
    (hi : i ∉ w) (hf : F ∈ supported E (insert i w))
    (hfp : F ∈ P) (hfa : pderiv i F ∉ P) (hfd : D F ∈ P) :
    ∀ g ∈ supported E (insert i w), g ∈ P → D g ∈ P := by
  intro g hg hgp
  let A := Derivation.restrictScalars ℤ (pderiv i : Derivation E (MvPolynomial Coord E) _)
  have ha : ∀ y ∈ supported E w, y ∈ P → A y ∈ P := by
    intro y hy _
    change pderiv i y ∈ P
    rw [pderiv_eq_zero_of_notMem_vars (fun h => hi (mem_supported.mp hy h))]
    exact Ideal.zero_mem _
  obtain ⟨p,rfl⟩ := present hf
  obtain ⟨q,rfl⟩ := present hg
  have hu := two_derivations hp ha hw p q hfp hgp
  have hh := Ideal.add_mem _ hu (Ideal.mul_mem_left _ (A (Polynomial.aeval (MvPolynomial.X i) q)) hfd)
  rw [sub_add_cancel] at hh
  exact (hp.mem_or_mem hh).resolve_left hfa

theorem base_vanish (hp : P.IsPrime) {x y : Coord → E} (hx : x ∈ zeroLocus E P)
    (hy : y ∈ zeroLocus E P) (hne : x 0 ≠ y 0)
    (h : G ∈ supported E {0}) (hg : G ∈ P) : G = 0 := by
  have h₀ : MvPolynomial.X 0 - MvPolynomial.C (x 0) ∉ P := by
    intro hm
    have hh := hy _ hm
    rw [map_sub,aeval_X,aeval_C,sub_eq_zero] at hh
    exact hne hh.symm
  have he : ∀ i ∈ G.vars, i = 0 := fun _ hi => mem_supported.mp h hi
  rw [←diagonal_only he] at hg ⊢
  generalize diagonal G = p at hg ⊢
  induction p using WellFounded.induction (measure Polynomial.natDegree).wf with
  | h p ih =>
    by_cases hzero : p = 0
    · rw [hzero,map_zero]
    have hval := hx _ hg
    have hc : (aeval x).comp (Polynomial.aeval (R:=E) (MvPolynomial.X (σ:=Coord) (R:=E) 0)) =
        Polynomial.aeval (x 0) := by ext; simp
    have he' : Polynomial.eval (x 0) p = 0 := by
      rw [←Polynomial.coe_aeval_eq_eval,←hc];exact hval
    obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr he'
    have hne' : q ≠ 0 := fun h => hzero (by rw [hq,h,mul_zero])
    have hd : q.natDegree < p.natDegree := by
      rw [hq,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hne',Polynomial.natDegree_X_sub_C];omega
    rw [hq,map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C] at hg ⊢
    rw [ih q hd ((hp.mem_or_mem hg).resolve_left h₀),mul_zero]
end Aster71.Trace
end

set_option linter.all false
set_option Elab.async false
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
