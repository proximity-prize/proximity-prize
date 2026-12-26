import ProximityPrize.SubmissionLower.BevelDepth
import ProximityPrize.SubmissionLower.JetVanishing
set_option linter.all false

set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.Entry
open MvPolynomial Finset Module Koala73.Geometry
open Raw JetInfinity
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {d n m : ℕ} {F G : Form k} {x y : Shape}

def endWeight (j : ℕ) (i : Coord) : ℕ := if j ≤ i.val then 1 else 0
theorem endMono (j : ℕ) : Monotone (endWeight j) := by
  intro i l h
  have hi : i.val ≤ l.val := h
  unfold endWeight
  split_ifs <;> omega

theorem twist_tile (hx : x ∈ tiles) (p : Polynomial k)
    (hy : y ∈ (twist d (monomial x p)).support) : y ∈ tiles := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := tile.mp hx
  have hb : y.degree ≤ x.degree := by
    rw [Finsupp.degree_eq_weight_one]
    exact twist_bound _ _ hy (fun _ _ _ => le_rfl)
  have hw : ord y ≤ ord x := twist_bound _ _ hy (fun _ _ h => h)
  have e₁ := twist_bound _ _ hy (endMono 1)
  have e₂ := twist_bound _ _ hy (endMono 2)
  have e₃ := twist_bound _ _ hy (endMono 3)
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_succ,endWeight,smul_eq_mul] at e₁ e₂ e₃
  refine tile.mpr ⟨hb.trans h1,hw.trans h2,by omega,by omega,?_⟩
  rcases h5 with h|h
  · exact Or.inl (hb.trans h)
  exact Or.inr (le_trans (by omega) (h.trans (top_anti hb)))

theorem frame_tiles (hf : F ∈ JetInfinity.frame k tiles d n) : F.support ⊆ tiles := by
  obtain ⟨L,U,hl,hu,rfl⟩ := pieces hf
  intro y hy
  rcases mem_union.mp (MvPolynomial.support_add hy) with h|h
  · exact (series_mem.mp hl _ h).1
  rw [U.as_sum,map_sum] at h
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp (MvPolynomial.support_sum h)
  exact twist_tile (series_mem.mp hu x hx).1 _ hy

theorem frame_height (hf : F ∈ JetInfinity.frame k tiles d n) :
    altitude 0 F ≤ n+186 := by
  apply altitude_iff.mpr
  intro y hy
  have hw : ord y ≤ 93 := (tile.mp (frame_tiles hf hy)).2.1
  obtain ⟨L,U,hl,hu,rfl⟩ := pieces hf
  rw [zero_mul,add_zero,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  apply Polynomial.natDegree_add_le_of_degree_le
  · by_cases he : y ∈ L.support
    · have h := (series_mem.mp hl _ he).2
      omega
    rw [notMem_support_iff.mp he,Polynomial.natDegree_zero]
    omega
  conv_lhs => rw [U.as_sum,map_sum,MvPolynomial.coeff_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x hx
  obtain ⟨ht,he⟩ := series_mem.mp hu x hx
  have h := (tile.mp ht).2.1
  exact (twist_coeff x y (U.coeff x)).trans (by omega)

theorem frame_box (hf : F ∈ JetInfinity.frame k tiles d n) :
    F.totalDegree ≤ 220 ∧ Raw.index F ≤ 93 := by
  apply full_box.mp
  apply mem_box.mpr
  intro x hx
  obtain ⟨hd,hw,hl,_⟩ := tile.mp (frame_tiles hf hx)
  exact entry.mpr ⟨hd,hw,by omega⟩

theorem frame_channel (α β : k) (m d n : ℕ) :
    (JetInfinity.frame k tiles d n).map (channel α β m) ≤ targets α m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (frame_tiles hF hx) _

theorem pick_tile {ι : Type} [Fintype ι] (pin msg : ι → k)
    (hh : Fintype.card ι * bill m < heightSum d n) :
    ∃ F ∈ JetInfinity.frame k tiles d n,F ≠ 0 ∧ accepts pin msg m F := by
  by_contra! he
  have ht : heightSum d n ≤ Fintype.card ι * bill m := by
    refine (frame_dim k tiles d n).trans ?_
    refine (simultaneous (P:=fun i => Image (pin i) m) (V:=JetInfinity.frame k tiles d n)
      (W:=⊥) (fun i => channel (pin i) (msg i) m) ?_).trans ?_
    · intro F hF h
      apply (Submodule.mem_bot _).mpr
      by_contra hn
      exact he F hF hn (fun i => channel_ker.mp (LinearMap.mem_ker.mpr (h i)))
    rw [finrank_bot,add_zero,←card_univ,←smul_eq_mul,←sum_const]
    exact sum_le_sum fun i _ =>
      (Submodule.finrank_mono (frame_channel ..)).trans (targets_bound ..)
  exact hh.not_ge ht

theorem entry_zero {ι : Type} [CharP k 2130706433] {pin msg : ι → k} {J : Finset ι}
    {P : Polynomial k} (hi : Function.Injective pin) (hj : J.card = 178373)
    (hp : P.natDegree ≤ 132034) (hits : ∀ i ∈ J,P.eval (pin i) = msg i)
    (hf : F ∈ JetInfinity.frame k tiles 132034 (163*178373)) (ha : accepts pin msg 163 F) :
    eval (state P) F = 0 := by
  refine JetInfinity.vanish hi hits ?_ ha
  rw [hj]
  refine eval_cap (by decide) hp (by decide) ?_ hf
  intro x hx
  obtain ⟨hd,hw,_⟩ := tile.mp hx
  omega

end Aster71.Contact.JointSeed.Entry
end
