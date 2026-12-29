import ProximityPrize.SubmissionLower.Plain107
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable {f : Info} {x : Bevel.Window} {sheet : Aster71.Step14.Sheet}

open Bevel.Tilt Bevel.Tilt.Four
theorem fourth14 (he : Clipped.endWeight H=2) (hi : Raw.index H≤7) : topTag H=4 := by
  have hu : topTag H ≤ 4 := by
    refine Finset.sup_le fun x hx => ?_
    have ht : Contact.ord x ≤ Raw.index H := le_sup (f:=Finsupp.weight Fin.val) hx
    rw [tag4_eq]
    rw [Contact.ord_eq] at ht
    omega
  have hl : Clipped.endWeight H ≤ topTag H / 2 := by
    refine Finset.sup_le fun x hx => ?_
    have ht : Finsupp.weight tag4 x ≤ topTag H := le_sup (f:=Finsupp.weight tag4) hx
    rw [Clipped.tag_eq]
    rw [tag4_eq] at ht
    omega
  omega

theorem quadWidth14 (he : Clipped.endWeight H=2) (hi : Raw.index H≤7)
    (hp : Bevel.topPair H≤3) :
    Banner.width (toE H)=6 ∨ Banner.width (toE H)=7 ∧ Raw.index H=7 ∧ Bevel.topPair H=3 := by
  have hu := (Banner.width_bound (toE H)).trans (base_index H).le
  have hl : Clipped.endWeight (toE H) ≤ Banner.width (toE H)/3 := by
    refine Finset.sup_le fun x hx => ?_
    have ht : Banner.tail x ≤ Banner.width (toE H) := highest Banner.scale _ _ hx
    rw [Clipped.tag_eq]
    rw [Banner.tail_eq] at ht
    omega
  have hx : Banner.width (toE H) ≤ 3*Bevel.topPair (toE H) := by
    refine Finset.sup_le fun x hx => ?_
    have ht : Finsupp.weight DoubleCut.tag x ≤ Bevel.topPair (toE H) := highest DoubleCut.tag _ _ hx
    change Banner.tail x ≤ _
    rw [Banner.tail_eq]
    rw [DoubleCut.tag_eq] at ht
    omega
  rw [SlopeTrim.base_pair] at hx
  rw [Clipped.base_top] at hl
  omega

theorem sample14 {σ : Affine.Scheme} (g : Inlet ρ fam R E) (hh : PrimeCase fam jets R H)
    (hu : Raw.index H=6) (htop : Clipped.endWeight H=2)
    (hl : 8≤H.totalDegree) (hr : H.totalDegree≤17) (hσ : σ.1.1<30)
    (hlarge : Affine.amount σ H.totalDegree (Raw.index H)<(hits fam jets H).card) :
    ∃ A : Finset K,A⊆hits fam jets H ∧ Affine.budget σ H.totalDegree (Raw.index H)<A.card ∧
      ∀ z∈A,eval (jets z) (pderiv 3 (pderiv 3 (toE H)))≠0 := by
  let A := hits fam jets H
  obtain ⟨table⟩ := g.table
  let F := pderiv 3 (pderiv 3 H)
  have hn : F≠0 := second_ne htop
  have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  let bad := fun z : K => eval (jets z) (toE F)=0
  let B := A.filter bad
  have hbad : B.card ≤ 170000000000000 := by
    by_cases hnB : B.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hnB,card_empty]
      exact Nat.zero_le _
    have hv : toE F ∈ flat.frame E 15 0 := by
      rw [flat_mem,base_degree,base_index]
      exact ⟨(degree_step 3 (degree_step 3 hr)).trans (by decide),hw⟩
    have hd : ¬toE H ∣ toE F := by
      intro hd
      have h := (local_dvd hh.prime hh.degree_pos).mp hd
      have hx := Raw.index_factor hn h
      omega
    have hh' := hh.full.restrict (show B ⊆ A from filter_subset ..) hnB
    have hroot := hh'.intersection table.toSetup hv hd (fun z hz => (mem_filter.mp hz).2)
    rw [hu] at hroot
    have Hpay : Below H.totalDegree 6 15 0 170000000000000 := by
      generalize H.totalDegree = b at hl hr ⊢
      interval_cases b <;> decide
    exact Nat.cast_le.mp (hroot.trans (Below.sound Hpay).le)
  refine ⟨A.filter (fun z => ¬bad z),filter_subset ..,?_,fun z hz => ?_⟩
  · have hsum : B.card+(A.filter (fun z => ¬bad z)).card=A.card :=
      card_filter_add_card_filter_not bad
    have hn' : 170000000000000≤ Affine.amount σ H.totalDegree (Raw.index H) := by
      unfold Affine.amount
      split
      · rw [hu]
        generalize H.totalDegree = b at hl hr ⊢
        interval_cases b <;> decide
      · decide
    have hlarge' : Affine.amount σ H.totalDegree (Raw.index H)<A.card := hlarge
    rw [Affine.budget,if_neg (by omega : ¬30≤σ.1.1)]
    clear * - hsum hn' hlarge' hbad
    omega
  rw [pderiv_map,pderiv_map]
  exact (mem_filter.mp hz).2

theorem pick14 {s : Aster71.Step14.Sheet} (h : s.quad f=true)
    (hw : q=6 ∨ q=7 ∧ f.u=7 ∧ f.r=3)
    (fast cut : Bool) :
    ∃ (N : Nodes) (v : ℕ),
      let σ := if f.quick then f.prefix fast cut else Affine.lane f.lane
      Affine.stride σ=radius v ∧ s.quadPrice f N v q=true ∧ s.quadPage f σ N=true := by
  simp only [Aster71.Step14.Sheet.quad,Bool.and_eq_true] at h
  obtain ⟨⟨⟨_,h6⟩,h7⟩,hp⟩ := h
  have hh : s.quadPrice f s.fast 6 q=true := by
    rcases hw with rfl|⟨rfl,hu,hr⟩
    · exact h6
    rw [if_pos ⟨hu,hr⟩] at h7
    exact h7
  by_cases hf : f.quick=true
  · rw [if_pos hf] at hp
    simp only [Bool.and_eq_true] at hp
    have hi := hf
    rw [Info.quick,decide_eq_true_eq] at hi
    cases fast
    · have hq : q=6 := hw.resolve_right (by have := hi.1;omega)
      subst q
      refine ⟨s.slow,5,?_⟩
      rw [if_pos hf]
      exact ⟨by by_cases hg2 : f.gap=2 <;> simp [Info.prefix, Affine.stride, hg2] <;> rfl,hp.2,by simpa [Info.prefix] using hp.1.2⟩
    refine ⟨s.fast,6,?_⟩
    rw [if_pos hf]
    exact ⟨by by_cases hg2 : f.gap=2 <;> simp [Info.prefix, Affine.stride, hg2] <;> rfl,hh,by cases cut; exact hp.1.1.1;exact hp.1.1.2⟩
  rw [if_neg hf] at hp
  refine ⟨s.fast,6,?_⟩
  rw [if_neg hf]
  exact ⟨Affine.laneStride _,hh,hp⟩

end Aster71.Swell
end
