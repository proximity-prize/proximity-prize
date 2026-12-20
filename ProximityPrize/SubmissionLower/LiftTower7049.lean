import ProximityPrize.SubmissionLower.LiftWall7049

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049.Lift

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open Koala7000.Bezout3Cap (DimLE4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Five
open Koala7044.Seed
open scoped Classical BigOperators ENat

noncomputable section

local instance ringLiftTower7049 : CommRing Poly5 := inferInstance


variable {p q f : Jets5} {W : Ideal Jets5} {S : Ideal Poly4} {w m g : ℕ}

lemma dsmall (i : Fin 5) (f : Jets5) : (pderiv i f).totalDegree ≤ f.totalDegree := by
  apply le_trans _ (Nat.sub_le f.totalDegree 1)
  simpa only [weightedTotalDegree_one, Pi.one_apply] using
    weightedTotalDegree_pderiv_le_sub (1 : Fin 5 → ℕ) i f

lemma flat {i : Fin 5} {q : Jets5} (hq : q.degreeOf i < p7000) (h : pderiv i q = 0) : q.degreeOf i = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_eq_sup]
  apply Finset.sup_le
  intro m hm
  by_contra! hpos
  let n := m - Finsupp.single i 1
  have hn : n + Finsupp.single (i : Fin 5) 1 = m := by
    ext j
    by_cases hj : j = i
    · subst hj; simp only [n,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same]; omega
    · simp [n,Finsupp.single_apply,Ne.symm hj]
  have hlo : m i ≤ q.degreeOf i := by
    rw [degreeOf_eq_sup]
    exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u i) hm
  have hh : n i + 1 = m i := by simp only [n,Finsupp.tsub_apply,Finsupp.single_eq_same];omega
  have hne : (pderiv i q).coeff n ≠ 0 := by
    rw [coeff_pderiv,hn,← Nat.cast_succ,Nat.succ_eq_add_one,hh]
    exact mul_ne_zero (mem_support_iff.mp hm)
      (Koala7000.StaticDiff.natCast_ne_zero_baseField hpos (hlo.trans_lt hq))
  exact hne (by simp [h])


lemma bare (hf : FreeYZ S) (hn : f ≠ 0) (hs : f.totalDegree < p7000)
    (hz : pderiv 1 f = 0) (he : pderiv 2 f = 0) : f ∉ sheet S := by
  have h1 := flat ((degreeOf_le_totalDegree f _).trans_lt hs) hz
  have h2 := flat ((degreeOf_le_totalDegree f _).trans_lt hs) he
  let back : Fin 5 → Fin 3 := ![0,0,0,1,2]
  have hba : back ∘ arrow = id := by funext i; fin_cases i <;> rfl
  have hai : Function.Injective arrow := Function.LeftInverse.injective (g := back)
    (fun i => congrFun hba i)
  obtain ⟨u,rfl⟩ := exists_rename_eq_of_vars_subset_range f arrow hai (by
    intro i hi
    have ht := mem_vars_iff_degreeOf_ne_zero.mp (show i ∈ f.vars from hi)
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact (ht h1).elim
    · exact (ht h2).elim
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩)
  have hdeg := totalDegree_rename_le back (rename arrow u)
  rw [rename_rename,hba,rename_id,AlgHom.id_apply] at hdeg
  have hu : u ≠ 0 := fun h => hn (by rw [h,map_zero])
  intro hm
  have hm' : u ∈ (sheet S).comap (rename arrow).toRingHom := hm
  rw [sheet,gate_contraction hf,Ideal.mem_span_singleton] at hm'
  exact (not_le_of_gt (hdeg.trans_lt hs))
    ((gate_large (by decide : 1 < p7000)).trans (totalDegree_le_of_dvd_of_isDomain hm' hu))

def mix (i j : ℕ) (f : Jets5) : Jets5 := (pderiv 3)^[i] ((pderiv 4)^[j] f)
def FullRect (W : Ideal Jets5) (f : Jets5) (m g : ℕ) : Prop :=
  ∀ i ≤ m, ∀ j ≤ g, mix i j f ∈ W

lemma commute5 (i k : Fin 5) : Function.Commute (pderiv i : Jets5 → Jets5) (pderiv k) :=
  fun a => pderiv_comm i k a

lemma dmix (k : Fin 5) (i j : ℕ) (f : Jets5) :
    pderiv k (mix i j f) = mix i j (pderiv k f) := by
  unfold mix
  rw [(commute5 k 3).iterate_right i _,(commute5 k 4).iterate_right j _]

lemma z_mix (i j : ℕ) (f : Jets5) : pderiv 3 (mix i j f) = mix (i+1) j f := by
  unfold mix
  rw [Function.iterate_succ_apply']

lemma v_mix (i j : ℕ) (f : Jets5) : pderiv 4 (mix i j f) = mix i (j+1) f := by
  unfold mix
  rw [(commute5 4 3).iterate_right i _,Function.iterate_succ_apply']

lemma emix (he : pderiv 2 f = 0) (i j : ℕ) : pderiv 2 (mix i j f) = 0 := by
  rw [dmix,he,mix]
  rw [Function.iterate_fixed (map_zero (pderiv 4 : Derivation BaseField Jets5 Jets5)) j,
    Function.iterate_fixed (map_zero (pderiv 3 : Derivation BaseField Jets5 Jets5)) i]


lemma Branch.takeE (b : Branch p q W) (h : FullRect W f (m+1) (g+1)) :
    FullRect W (pderiv 2 f) m g := by
  intro i hi j hj
  rw [←dmix]
  exact b.step 2 (h i (by omega) j (by omega))
    (by rw [z_mix];exact h _ (by omega) _ (by omega))
    (by rw [v_mix];exact h _ (by omega) _ (by omega))

lemma Branch.takeZ₁ (b : Branch p q W) (he : pderiv 2 f = 0) (h : FullRect W f (m+1) g) :
    FullRect W (pderiv 1 f) m g := by
  intro i hi j hj
  rw [←dmix]
  have h0 := h i (by omega) j hj
  have h1 : pderiv 3 (mix i j f) ∈ W := by rw [z_mix];exact h _ (by omega) _ hj
  exact b.step 1 h0 h1 (b.extendV h0 (emix he i j) h1)

lemma Branch.takeZ₂ (b : Branch p q W) (he : pderiv 2 f = 0) (h : FullRect W f m (g+1)) :
    FullRect W (pderiv 1 f) m g := by
  intro i hi j hj
  rw [←dmix]
  have h0 := h i hi j (by omega)
  have h1 : pderiv 4 (mix i j f) ∈ W := by rw [v_mix];exact h _ hi _ (by omega)
  exact b.step 1 h0 (b.extend h0 (emix he i j) h1) h1

def Band (f : Jets5) (m g w : ℕ) : Prop :=
  ∀ a ∈ f.support, a 2 ≤ m ∧ a 2 ≤ g ∧ a 1 + 2 * a 2 ≤ w

lemma Band.dE (hc : Band f (m+1) (g+1) w) : Band (pderiv 2 f) m g (w-2) := by
  intro a ha
  rw [mem_support_iff,coeff_pderiv] at ha
  have ht := hc _ (mem_support_iff.mpr (left_ne_zero_of_mul ha))
  simp [Finsupp.single_apply] at ht
  omega

lemma Band.dZ (hc : Band f m g w) (he : pderiv 2 f = 0) (hs : f.totalDegree < p7000)
    (k l : ℕ) : Band (pderiv 1 f) k l (w-1) := by
  intro a ha
  rw [mem_support_iff,coeff_pderiv] at ha
  have hm := mem_support_iff.mpr (left_ne_zero_of_mul ha)
  have ht := hc _ hm
  have h2 := flat ((degreeOf_le_totalDegree f _).trans_lt hs) he
  rw [degreeOf_eq_sup] at h2
  have hu := (Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 2) hm).trans h2.le
  simp [Finsupp.single_apply] at ht hu
  omega

lemma nonempty_d {i : Fin 5} (he : pderiv i f ≠ 0) :
    ∃ a ∈ f.support, 0 < a i := by
  by_contra! hh
  apply he
  refine pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero ?_)
  rw [degreeOf_eq_sup]
  exact Finset.sup_le hh

/-- An auxiliary polynomial cannot vanish together with the full rectangle
    of partials on a free surface. Each E derivative uses one step from
    each side. Once E disappears, either side pays for a Z derivative. -/
lemma Branch.escape (b : Branch p q W) (hf : FreeYZ S) (hle : W ≤ sheet S)
    (hs : f.totalDegree < p7000) (hn : f ≠ 0)
    (hc : Band f m g w) (hw : w ≤ m+g) : ¬ FullRect W f m g := by
  induction w using Nat.strong_induction_on generalizing f m g with
  | ind w ih =>
    intro hh
    by_cases he : pderiv 2 f = 0
    · by_cases hz : pderiv 1 f = 0
      · exact bare hf hn hs hz he (hle (hh 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
      obtain ⟨a,ha,hpos⟩ := nonempty_d hz
      have h1 := (hc a ha).2.2
      have hs' := (dsmall 1 f).trans_lt hs
      cases m with
      | succ m => exact ih (w-1) (by omega) hs' hz (hc.dZ he hs m g) (by omega) (b.takeZ₁ he hh)
      | zero =>
        cases g with
        | zero => omega
        | succ g => exact ih (w-1) (by omega) hs' hz (hc.dZ he hs 0 g) (by omega) (b.takeZ₂ he hh)
    · obtain ⟨a,ha,hpos⟩ := nonempty_d he
      obtain ⟨hm,hg,h1⟩ := hc a ha
      cases m with
      | zero => omega
      | succ m =>
        cases g with
        | zero => omega
        | succ g =>
          exact ih (w-2) (by omega) ((dsmall 2 f).trans_lt hs) he hc.dE (by omega) (b.takeE hh)


end
end Koala7049.Lift
