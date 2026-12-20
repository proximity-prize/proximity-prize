import ProximityPrize.SubmissionLower.Through7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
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


variable {p R : Poly4} {d a u D t w A n B s : ℕ}

lemma plain_bundle (p : Poly4) (u B : ℕ) {Q : ℕ → Poly4}
    (h : ∀ i, (Q i).degreeOf 2 = 0) :
    bundle p u B Q = rename turn (leadE p ^ u) * assemble B (fun j => rename turn (Q j)) := by
  unfold bundle assemble
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : ePart 0 (Q i) = Q i := by
    have hs := sum_ePart_eq (Q i)
    rw [h i] at hs
    simpa using hs
  simp only [clearE,h i,Nat.zero_add,Finset.sum_range_one,he,pow_zero,mul_one,Nat.sub_zero,map_mul]
  ring

lemma WidePole.plain_exit (h : WidePole p d a) (hR : Irreducible R)
    (hr : 1 ≤ (box R).r) (hb : 1 ≤ (box R).a)
    {Q : ℕ → Poly4} (hQ : ∀ i, HasCap4 (Q i) ((D,t,u,w),A))
    (hz : ∀ i, B < i → Q i = 0) (hn : ∃ i, Q i ≠ 0)
    (hfree : ∀ i, (Q i).degreeOf 2 = 0) (hs : t ≤ s) :
    ¬ R^(s+1) ∣ bundle p n B Q := by
  have hcap (i : ℕ) : box (rename turn (Q i)) ≤ ⟨D,t,0,A⟩ := by
    apply turn_bound
    intro m hm
    have h0 : m 2 ≤ (Q i).degreeOf 2 := by
      rw [degreeOf_eq_sup]
      exact Finset.le_sup (f := fun x : Fin 4 →₀ ℕ => x 2) hm
    rw [hfree] at h0
    have h1 := hQ i m hm
    simp only [Support4Cap,Set.mem_ofPred_eq,planeCap] at h1 ⊢
    refine ⟨?_,?_,?_,?_,?_⟩ <;> omega
  have hz' (i : ℕ) (hi : B < i) : rename turn (Q i) = 0 := by rw [hz i hi,map_zero]
  let S := assemble B fun j => rename turn (Q j)
  have hS : S ≠ 0 := by
    obtain ⟨i,hi⟩ := hn
    have hf (j : ℕ) : IsZFree (rename turn (Q j)) := fun m hm =>
      Nat.eq_zero_of_le_zero ((box_mem hm).2.2.1.trans (hcap j).2.2.1)
    have he : zCoeff i S = rename turn (Q i) := assembled hf hz' i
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
  rw [plain_bundle _ _ _ hfree]
  intro hd
  have hbox := (box_dvd hS (hR.prime.pow_dvd_of_dvd_mul_left _ hl hd)).trans
    (assemble_box hcap hz')
  rw [box_pow hR.ne_zero] at hbox
  have ht : (s+1)*(box R).r ≤ t := hbox.2.1
  have := Nat.mul_le_mul_left (s+1) hr
  omega


end
end Koala7039.Projection
