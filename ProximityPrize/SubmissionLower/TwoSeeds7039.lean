import ProximityPrize.SubmissionLower.Projected7039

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

variable {p : Poly4} {d a D t u w A B m g : ℕ}

lemma Pencil.equation (h : Pencil p d a) (ha : 1 ≤ p.degreeOf 3) {h0 k : ℕ}
    {u del} (M : P1.ModelAt h0 u del) {Γ : Finset K} (F : P1.FamilyAt k M Γ) :
    ∃ P : Poly4, P ≠ 0 ∧ box P ≤ ⟨d+(d-1),2,a,a⟩ ∧
      ∀ γ ∈ Γ, eval (jetPoint M F γ) p = 0 →
        eval (spin (jetPoint M F γ)) P = 0 := by
  obtain ⟨hd,hc⟩ := swapZVConj_hasCap4 h.cap
  obtain ⟨i,hi⟩ := Koala7000.StaticDiff.exists_zCoeff_ne_zero h.irr.ne_zero
  have hn : (swapZVConj p).coeff i ≠ 0 := by
    rw [coeff_swapZVConj]
    exact fun he => hi (MvPolynomial.map_injective _ σB.injective (he.trans (map_zero _).symm))
  have hnd : ¬ p ∣ (swapZVConj p).coeff i := by
    intro hdv
    have hs : p.degreeOf 3 ≤ 0 :=
      (degree_le_div 3 hn hdv).trans (leClass4_exactClass4_of_hasCap4 (hc i)).2
    omega
  obtain ⟨P,hP,hc',hv⟩ := h.project hd hc ⟨i,hnd⟩
  refine ⟨P,hP,by simpa only [one_mul,zero_add] using hc',?_⟩
  intro γ hγ hp
  have h1 := aeval_jetPoint_specFrob_swapZVConj M F hγ p
  change eval (jetPoint M F γ) (specFrob (swapZVConj p)) = σB (eval (jetPoint M F γ) p) at h1
  rw [hp,map_zero] at h1
  have he := hv _ hp 0 (by simpa only [Polynomial.hasseDeriv_zero'] using h1)
  rwa [hasseZ4_zero] at he

lemma escape {R Q : Poly4} (_hn : Q ≠ 0) (hi : Irreducible R)
    (hmin : 1 ≤ R.degreeOf 3) (hmax : R.degreeOf 3 < p7000)
    (hnd : ¬ R^(m+1) ∣ Q) :
    ∃ i ≤ m, ¬ R ∣ hasseZ4 i Q := by
  by_contra! hbad
  exact hnd (pow_dvd_of_forall_hasseZ4_dvd hi hmin hmax _ _ hbad)

structure Supply (D t u w A B m g : ℕ) (pts : (Fin 4 → BaseField) → Prop) : Prop where
  witness : ∃ H : Poly5, H ≠ 0 ∧ H.natDegree ≤ B ∧
    (∀ j, HasCap4 (H.coeff j) ((D,t,u,w),A)) ∧
    ∀ J, pts J → ∀ i ≤ m, ∀ j ≤ g,
      eval J (specFrob (Polynomial.hasseDeriv j (hasseZ5 i H))) = 0

lemma Pencil.partner (h : Pencil p d a) (ha : p.degreeOf 3 = a)
    (hp : 1 ≤ a) (hlt : a < p7000)
    {pts : (Fin 4 → BaseField) → Prop} (src : Supply D t u w A B m g pts)
    (hfirst : u ≤ m ∨ A < (m+1)*a) :
    ∃ Q : Poly4, Q ≠ 0 ∧ box Q ≤ ⟨D+u*(d-1),w,B,A+u*a⟩ ∧
      ∀ J, pts J → eval J p = 0 → ∀ j ≤ g, eval (spin J) (hasseZ4 j Q) = 0 := by
  obtain ⟨H,hH,hB,hc,hv⟩ := src.witness
  obtain ⟨i,hi⟩ : ∃ i, H.coeff i ≠ 0 := by
    by_contra! hb
    exact hH (Polynomial.ext fun i => by rw [hb,Polynomial.coeff_zero])
  have hnd : ¬p^(m+1) ∣ H.coeff i := by
    intro hz
    rcases hfirst with hu|he
    · have hs := (degree_le_div 2 hi hz).trans (deg_cap (hc i))
      rw [degreeOf_pow_eq _ _ _ h.irr.ne_zero, h.deg, mul_one] at hs
      change m+1 ≤ u at hs
      omega
    · have hs := (degree_le_div 3 hi hz).trans
        (leClass4_exactClass4_of_hasCap4 (hc i)).2
      rw [degreeOf_pow_eq _ _ _ h.irr.ne_zero,ha] at hs
      exact he.not_ge hs
  obtain ⟨l,hl,hn⟩ := escape hi h.irr (ha.symm ▸ hp) (ha.symm ▸ hlt) hnd
  have hd : (hasseZ5 l H).natDegree ≤ B := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_hasseZ5, Polynomial.coeff_eq_zero_of_natDegree_lt (hB.trans_lt hj),map_zero]
  have hca (j : ℕ) : HasCap4 ((hasseZ5 l H).coeff j) ((D,t,u,w),A) := by
    rw [coeff_hasseZ5]
    exact hasCap4_mono (c1 := ((D,t,u,w),A-l)) ⟨leCap4_refl _,Nat.sub_le _ _⟩ (hasCap4_hasseZ4 l (hc j))
  obtain ⟨Q,hQ,hcQ,he⟩ := h.project hd hca ⟨i,by rwa [coeff_hasseZ5]⟩
  exact ⟨Q,hQ,hcQ,fun J hJ hp j hj => he J hp j (hv J hJ l hl j hj)⟩

lemma cut {s z : ℕ} {R Q : Poly4} (hR : Irreducible R)
    (hb : 1 ≤ (box R).a) (hsmall : (box R).a < p7000)
    (hQ : Q ≠ 0) (hc : box Q ≤ ⟨s,w,B,z⟩)
    (hforce : w < (g+1)*(box R).r ∨ B < (g+1)*(box R).a) :
    ∃ i ≤ g, ¬ R ∣ hasseZ4 i Q := by
  refine escape hQ hR hb hsmall ?_
  intro hd
  have hle := (box_dvd hQ hd).trans hc
  rw [box_pow hR.ne_zero] at hle
  exact hforce.elim (fun h => h.not_ge hle.2.1) (fun h => h.not_ge hle.2.2.1)

end
end Koala7039.Projection
