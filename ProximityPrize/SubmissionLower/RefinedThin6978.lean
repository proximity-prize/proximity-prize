import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.NormalizeThin6978
import ProximityPrize.SubmissionLower.Anchor6978
set_option Elab.async false
set_option autoImplicit true
section
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Koala6978Normalize
noncomputable section
open Polynomial Koala6978Front FrobeniusLocator
open Koala6978Direction (Regular excluded excluded_card_le cross_lift)
private theorem other_hits_reserve {u deleted} {M : AnchorModel u deleted} {γ δ : K} {S : (Polynomial K)}
    (m : AnchorMark M γ S) (n : AnchorMark M δ S) (i : I) (hi : i ∈ m.bad.support) :
    n.bad.decoder.eval (node i) = u 0 i + δ * u 1 i := by
  have hd := Finset.disjoint_left.mp m.avoids_deleted hi
  have h0 := M.first_word i hd
  have h1 := M.second_word i hd
  have h := congrArg (eval (node i)) n.identity
  simp only [P1.ModelAt.decoder, P1.ModelAt.amplitude, P1.ModelAt.label, eval_sub,
    eval_mul, eval_C, eval_add, m.scalar_hits i hi] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show M.E.eval (node i) * _ = 0 from ?_)).resolve_left (M.E_nodes i)
  linear_combination h - h0 - (δ - M.shift) * h1
private theorem same_scalar_label_reserve {u deleted} {M : AnchorModel u deleted} {γ δ : K} {S : (Polynomial K)}
    (m : AnchorMark M γ S) (n : AnchorMark M δ S) : γ = δ := by
  by_contra hne
  let V := (δ-γ)⁻¹ • (n.bad.decoder - m.bad.decoder)
  have hd : δ-γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hV : V.degree < k := Principal.degree_smul_lt _
    (Principal.degree_sub_lt n.bad.degree m.bad.degree)
  have hv (i : I) (hi : i ∈ m.bad.support) : V.eval (node i) = u 1 i := by
    simp only [V, eval_smul, eval_sub, smul_eq_mul, other_hits_reserve m n i hi, m.bad.hits i hi]
    field_simp [hd]
    ring
  apply m.bad.nonjoint
  refine ⟨⟨m.bad.decoder - γ • V, Principal.degree_sub_lt m.bad.degree
    (Principal.degree_smul_lt _ hV), ?_⟩, ⟨V, hV, hv⟩⟩
  intro i hi
  simp only [eval_sub, eval_smul, smul_eq_mul, m.bad.hits i hi, hv i hi]
  ring

theorem from_direction {u : Words} {D : Finset I} (F : Koala6978Direction.Direction u D)
    (Γ : Finset K) (bad : ∀ γ ∈ Γ, ∃ m : BadMark u γ, Disjoint m.support D) :
    Γ.card ≤ 72420581281361 ∨
      ∃ book : Finset K, book ⊆ Γ ∧ book.card ≤ 72420581281361 ∧
      ∃ M : AnchorModel u D, Nonempty (AnchoredFamily M (Γ \ book)) ∧
        ∀ w : ℕ, (w : ℤ) ≤ M.overhead →
          book.card ≤ 2130706433 * ((33989 - w) / 2) + 33989 + 262144 + 1 := by
  classical
  by_cases hsmall : Γ.card ≤ 72420581281361
  · exact Or.inl hsmall
  right
  have height := F.height
  change F.U.natDegree + F.s + D.card ≤ 33989 at height
  let book := excluded F Γ
  have hbook : book ⊆ Γ := Finset.filter_subset _ _
  have hc := excluded_card_le F Γ
  change book.card ≤ (2130706433+1)*F.s+F.U.natDegree+262144+1 at hc
  have hs0 : F.s ≤ 33989 := by omega
  have hp := Nat.mul_le_mul_left 2130706433 hs0
  have hbudget : book.card + 1 ≤ 72420581281361 := by omega
  let Δ := Γ \ book
  have hbig : 1 < Δ.card := by
    have hpart := Finset.card_sdiff_add_card_eq_card hbook
    change Δ.card + book.card = Γ.card at hpart
    omega
  have regular (δ : K) (hd : δ ∈ Δ) : Regular F δ := by
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp hd
    by_contra h
    exact hout (Finset.mem_filter.mpr ⟨hin,h⟩)
  have hex (g : Δ) : ∃ m : BadMark u g.val, Disjoint m.support D :=
    bad g.val (Finset.mem_sdiff.mp g.property).1
  choose m avoid using hex
  obtain ⟨η,hη,ζ,hζ,hne⟩ := Finset.one_lt_card.mp hbig
  let a : Δ := ⟨η,hη⟩
  let b : Δ := ⟨ζ,hζ⟩
  obtain ⟨lift⟩ := cross_lift F
  obtain ⟨O⟩ := Koala6978Direction.offset_of_anchor F lift (m a) (avoid a) (regular η hη)
  obtain ⟨M,S,marks,_,hs⟩ := normalize_with_amplitude F height Δ regular m avoid a b hne.symm O
  let scalar (γ : K) : Polynomial K := if hg : γ ∈ Δ then S ⟨γ,hg⟩ else 0
  have marked (γ : K) (hg : γ ∈ Δ) : AnchorMark M γ (scalar γ) := by
    simpa only [scalar,dite_eq_left hg] using marks ⟨γ,hg⟩
  refine ⟨book,hbook,by omega,M,⟨⟨scalar,marked,?_⟩⟩,?_⟩
  · intro γ hγ δ hδ eq
    exact same_scalar_label_reserve (marked γ hγ) (eq ▸ marked δ hδ)
  · intro w hw
    rw [← hs] at hc height
    have hm := M.height_bound
    change (w : ℤ) ≤ (M.E.natDegree : ℤ) - M.factor.natDegree - amplitudeDegree M.A₀ M.A₁ at hw
    change M.E.natDegree + amplitudeDegree M.A₀ M.A₁ ≤ 33989 at hm
    have ha : amplitudeDegree M.A₀ M.A₁ ≤ (33989-w)/2 := by omega
    have hpw := Nat.mul_le_mul_left 2130706433 ha
    omega
end
end Koala6978Normalize
end

#print axioms Koala6978Normalize.from_direction
