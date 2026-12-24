import ProximityPrize.SubmissionLower.BookPersistentGeometry7064

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer.Persistent.Shell
noncomputable section

open Finset Module
open scoped Classical BigOperators
open K1 (K)
open K1_14 (L)
open Koala6971.Order2 (Source2)
open Koala7000.IsolatedJet22J (Poly4 BaseField p7000)
open Koala7000.StaticDiff (b7000 zCoeff hasCap4_zCoeff IsZFree isZFree_of_hasCap4)
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4 hasCap4_exactCap4)
open Koala7000.Cascade26A (exactClass4 exactClass4_mul leClass4_exactClass4_of_hasCap4
  hasCap4_exactClass4)
open Koala7014.Bezout4Cap
open Koala7024.Contact (Factors factors_exist)
open Koala7054.Columns
open Rect Rect.Ladder Rect.Ladder.LocalCount Motion Roof

variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {D w A W d a r R j : ℕ} {g q : Poly4}
  {U : Submodule L Source2} {T G₀ B₀ : ℚ}

lemma finite_plane (c : Cap4) (a : ℕ) : Module.Finite BaseField (plane c a) := by
  have hf : (support4 c a).Finite := Support4Cap_finite _ _ _ _ _
  haveI := hf.to_subtype
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport BaseField (support4 c a))

/-- Rows over the rational function field. No height property is assumed of
    a linear combination in this space. -/
def rows (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (D w A r : ℕ) : Submodule BaseField Poly4 where
  carrier := {q | q = 0 ∨ Hold M F D w A r q}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    rcases hx with rfl | hx
    · simpa using hy
    rcases hy with rfl | hy
    · simpa using (Or.inr hx : x = 0 ∨ Hold M F D w A r x)
    right
    simpa using hx.linear hy 1
  smul_mem' := by
    intro c x hx
    rcases hx with rfl | hx
    · exact Or.inl (smul_zero c)
    right
    have he : x + MvPolynomial.C (c - 1) * x = c • x := by
      rw [MvPolynomial.smul_eq_C_mul,map_sub,map_one,sub_mul,one_mul]
      abel
    exact he ▸ hx.linear hx (c-1)

lemma rows_cap : rows M F D w A r ≤ plane (Slim.box D w) A := by
  intro x hx
  rcases hx with rfl | hx
  · exact Submodule.zero_mem _
  exact hx.cap

lemma finite_rows : Module.Finite BaseField (rows M F D w A r) := by
  haveI := finite_plane (Slim.box D w) A
  exact Submodule.finiteDimensional_of_le rows_cap

lemma rows_interior (hd : d ≤ D) (ha : a ≤ w) :
    rows M F D w A r ⊓ plane (Slim.box d a) A = rows M F d a A r := by
  apply le_antisymm
  · rintro x ⟨h,hc⟩
    rcases h with rfl | h
    · exact Or.inl rfl
    exact Or.inr ⟨hc,h.deep⟩
  intro x hx
  refine ⟨?_,rows_cap hx⟩
  rcases hx with rfl | hx
  · exact Or.inl rfl
  exact Or.inr ⟨hasCap4_mono (c1:=(Slim.box d a,A)) (c2:=(Slim.box D w,A))
    ⟨⟨hd,ha,Nat.div_le_div_right ha,ha⟩,le_rfl⟩ hx.cap,hx.deep⟩

/-- An entire row can be divided by its common factor, preserving the cap on Z. -/
lemma left_row {f : Poly4} (h : HasCap4 (g*f) (Slim.box D w,A)) (hg : g ≠ 0) :
    HasCap4 f (spaceLeft D w (exactCap4 g),A) := by
  by_cases hf : f = 0
  · subst f; exact hasCap4_zero _
  have hh := leClass4_exactClass4_of_hasCap4 h
  rw [exactClass4_mul hg hf] at hh
  apply hasCap4_mono _ (hasCap4_exactClass4 f)
  have hd : (exactCap4 g).1 + (exactCap4 f).1 ≤ D := hh.1.1
  have hw : (exactCap4 g).2.2.2 + (exactCap4 f).2.2.2 ≤ w := hh.1.2.2.2
  exact ⟨pack_under (chamber4_exactCap4 f) (Nat.le_sub_of_add_le' hd)
    (Nat.le_sub_of_add_le' hw),Nat.le_of_add_left_le hh.2⟩

def multiples (g : Poly4) (D w A : ℕ) : Submodule BaseField Poly4 :=
  (plane (spaceLeft D w (exactCap4 g)) A).map (LinearMap.mulLeft BaseField g)

lemma multiples_finite : Module.Finite BaseField (multiples g D w A) := by
  haveI := finite_plane (spaceLeft D w (exactCap4 g)) A
  exact Module.Finite.map _ _

lemma multiples_rank (hg : g ≠ 0) :
    finrank BaseField (multiples g D w A) =
      (A+1) * Slim.count (spaceLeft D w (exactCap4 g)) := by
  have hi : Function.Injective (LinearMap.mulLeft BaseField g) :=
    fun _ _ h => mul_left_cancel₀ hg h
  exact (Submodule.equivMapOfInjective _ hi _).finrank_eq.symm.trans (plane_rank (pack_ch ..) A)

lemma multiples_cap (hz : IsZFree g) (h₁ : (exactCap4 g).1 ≤ d)
    (h₂ : (exactCap4 g).2.2.2 ≤ a) :
    multiples g d a A ≤ plane (Slim.box d a) A := by
  rintro _ ⟨f,hf,rfl⟩
  change HasCap4 f (spaceLeft d a (exactCap4 g),A) at hf
  change HasCap4 (g*f) (Slim.box d a,A)
  apply hasCap4_mono _ (hasCap4_mul (hasCap4_exactCap4 hz) hf)
  have hc := chamber4_exactCap4 g
  simp only [leClass4,leCap4,addClass4,addCap4,spaceLeft,packCap,Slim.box,Chamber4] at hc ⊢
  omega

lemma multiples_mono (hd : d ≤ D) (ha : a ≤ w) :
    multiples g d a A ≤ multiples g D w A := by
  rintro _ ⟨f,hf,rfl⟩
  refine ⟨f,?_,rfl⟩
  change HasCap4 f (spaceLeft d a (exactCap4 g),A) at hf
  change HasCap4 f (spaceLeft D w (exactCap4 g),A)
  apply hasCap4_mono _ hf
  simp only [leClass4,leCap4,spaceLeft,packCap]
  omega

lemma rows_le (hg : g ≠ 0) (h : ∀ q, Hold M F D w A r q → g ∣ q) :
    rows M F D w A r ≤ multiples g D w A := by
  intro x hx
  rcases hx with rfl | hx
  · exact Submodule.zero_mem _
  obtain ⟨f,hf⟩ := h x hx
  have hc := hx.cap
  rw [hf] at hc
  exact ⟨f,left_row hc hg,hf.symm⟩

def inside (d a : ℕ) (c : Cap4) :=
  if c.1 ≤ d ∧ c.2.2.2 ≤ a then Slim.count (spaceLeft d a c) else 0

/-- The rank of a layer outside a smaller support box is at most the
    difference of the two remaining support counts after division. -/
theorem project_rows (hd : d ≤ D) (ha : a ≤ w) (hg : g ≠ 0) (hz : IsZFree g)
    (h : ∀ q, Hold M F D w A r q → g ∣ q) :
    finrank BaseField (rows M F D w A r) + (A+1) * inside d a (exactCap4 g) ≤
      finrank BaseField (rows M F d a A r) +
        (A+1) * Slim.count (spaceLeft D w (exactCap4 g)) := by
  haveI : Module.Finite BaseField (rows M F D w A r) := finite_rows
  haveI : Module.Finite BaseField (rows M F d a A r) := finite_rows
  haveI : Module.Finite BaseField (multiples g D w A) := multiples_finite
  haveI : Module.Finite BaseField (multiples g d a A) := multiples_finite
  have hv := rows_le hg h
  unfold inside
  split
  · next hC =>
      have hu := Submodule.finrank_mono (sup_le hv (multiples_mono hd ha))
      have hl : rows M F D w A r ⊓ multiples g d a A ≤ rows M F d a A r := by
        rw [← rows_interior hd ha]
        exact inf_le_inf_left _ (multiples_cap hz hC.1 hC.2)
      have hi := Submodule.finrank_mono hl
      have he := Submodule.finrank_sup_add_finrank_inf_eq
        (rows M F D w A r) (multiples g d a A)
      rw [multiples_rank hg] at hu he
      omega
  · have hu := Submodule.finrank_mono hv
    rw [multiples_rank hg] at hu
    omega

end
end Koala7054.Layer.Persistent.Shell
