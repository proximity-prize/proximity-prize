import ProximityPrize.SubmissionLower.Tower7044

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7039.Projection
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob
open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff)
open Koala7014.Bezout4Cap
open Koala7034
open scoped Classical BigOperators
noncomputable section


variable {p R : Poly4} {d a u D t w A n B m g : ℕ}

/-- An ordinary factor in the seed propagates through all the available derivatives. -/
lemma WidePole.joint_exit (h : WidePole p d a) (hR : Irreducible R)
    (hr : 1 ≤ (box R).r) (hb : 1 ≤ (box R).a) (hnz : ¬ R ∣ pderiv 0 R)
    (Q : ℕ → ℕ → Poly4)
    (hc : ∀ i j, HasCap4 (Q i j) ((D,t,u,w),A))
    (hz : ∀ i, B < i → Q 0 i = 0) (hn : ∃ i, Q 0 i ≠ 0)
    (hfree : ∀ i ≤ m, ∀ j, (Q i j).degreeOf 2 = 0)
    (hstep : ∀ i j, pderiv 3 (Q i j) = (↑(i+1 : ℕ) : Poly4) * Q (i+1) j)
    (hmg : m+g < p7000) (hw : w ≤ m+g)
    (hfull : ∀ i ≤ m, R^(g+1) ∣ bundle p n B (Q i)) : False := by
  have hQ := hc 0
  have hfree' := hfree 0 (Nat.zero_le _)
  have hcap (i : ℕ) : box (rename turn (Q 0 i)) ≤ ⟨D,w,0,A⟩ := by
    apply turn_bound
    intro m hm
    have h0 : m 2 ≤ (Q 0 i).degreeOf 2 := by
      rw [degreeOf_eq_sup]
      exact Finset.le_sup (f := fun x : Fin 4 →₀ ℕ => x 2) hm
    rw [hfree'] at h0
    have h1 := hQ i m hm
    simp only [Support4Cap,Set.mem_ofPred_eq,planeCap] at h1 ⊢
    refine ⟨?_,?_,?_,?_,?_⟩ <;> omega
  have hz' (i : ℕ) (hi : B < i) : rename turn (Q 0 i) = 0 := by rw [hz i hi,map_zero]
  let S := assemble B fun j => rename turn (Q 0 j)
  have hS : S ≠ 0 := by
    obtain ⟨i,hi⟩ := hn
    have hf (j : ℕ) : IsZFree (rename turn (Q 0 j)) := fun m hm =>
      Nat.eq_zero_of_le_zero ((box_mem hm).2.2.1.trans (hcap j).2.2.1)
    have he : zCoeff i S = rename turn (Q 0 i) := assembled hf hz' i
    intro hs'
    apply hi
    apply rename_injective _ turn.injective
    rw [← he,hs',map_zero]
    simp [zCoeff]
  have hl : ¬ R ∣ rename turn (leadE p ^ n) := by
    intro hd
    have hne : leadE p ≠ 0 := fun h0 => h.free (by rw [h0]; exact dvd_zero _)
    have h' : rename turn (leadE p ^ n) ≠ 0 := fun h0 =>
      pow_ne_zero n hne (rename_injective _ turn.injective (h0.trans (map_zero _).symm))
    have h0 : (rename turn (leadE p ^ n)).degreeOf (turn 2) ≤ 0 := by
      rw [degreeOf_rename_of_injective turn.injective]
      exact e_pow (e_clean p) _
    exact (Nat.not_lt_of_le ((degree_le_div 3 h' hd).trans h0)) hb

  have hdiv : R^(m+g+1) ∣ S := by
    apply accumulate_seed hR hnz hmg
      (fun i => assemble B fun j => rename turn (Q i j)) (lift_step hstep)
    intro i hi
    have hv := hfull i hi
    rw [plain_bundle p n B (hfree i hi)] at hv
    exact hR.prime.pow_dvd_of_dvd_mul_left _ hl hv
  have := Nat.mul_le_mul_left (m+g+1) hr
  have hbox' := (box_dvd hS hdiv).trans (assemble_box hcap hz')
  rw [box_pow hR.ne_zero] at hbox'
  have ht' : (m+g+1)*(box R).r ≤ w := hbox'.2.1
  omega

end
end Koala7039.Projection
