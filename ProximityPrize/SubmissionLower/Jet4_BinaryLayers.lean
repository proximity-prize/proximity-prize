import ProximityPrize.SubmissionLower.Jet4_Subcase2bCore

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

/-! Dimension interpolation for a filtration admitting two commuting derivatives.
Successive quotients are filtered again by the number of applications of D
needed to kill the leading class. Their dimensions decrease along both axes. -/

namespace Koala6977.BinaryLayers
open Module Finset

noncomputable section
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]

private theorem rank_map (A : Submodule k V) {W : Type*} [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) :
    finrank k (A.map f) + finrank k ↥(A ⊓ LinearMap.ker f) = finrank k A := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict A)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have hk := Submodule.finrank_map_subtype_eq A ((LinearMap.ker f).comap A.subtype)
  rw [Submodule.map_comap_subtype] at hk
  rw [← hk] at h
  exact h

private theorem strip_le {A B C G : Submodule k V} (f : Module.End k V)
    (sub : G ≤ C) (map : ∀ x ∈ A, f x ∈ C) (inj : ∀ x ∈ A, f x ∈ G → x ∈ B) :
    finrank k A - finrank k B ≤ finrank k C - finrank k G := by
  have he := rank_map C G.mkQ
  rw [Submodule.ker_mkQ, inf_eq_right.mpr sub] at he
  have hf := rank_map A (G.mkQ.comp f)
  have h1 : A.map (G.mkQ.comp f) ≤ C.map G.mkQ := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨f x, map x hx, rfl⟩
  have h2 : A ⊓ LinearMap.ker (G.mkQ.comp f) ≤ B := by
    rintro x ⟨hx,h⟩
    apply inj x hx
    exact (Submodule.Quotient.mk_eq_zero G).mp h
  have h3 := Submodule.finrank_mono h1
  have h4 := Submodule.finrank_mono h2
  omega

structure Data (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  U : ℕ → Submodule k V
  D : Module.End k V
  E : Module.End k V
  top : U 0 = ⊤
  mono : Antitone U
  comm : Function.Commute D E
  downD : ∀ j x, x ∈ U (j+1) → D x ∈ U j
  downE : ∀ j x, x ∈ U (j+1) → E x ∈ U j
  limit : ℕ
  detect : ∀ j, j < limit → ∀ x, x ∈ U (j+1) →
    D x ∈ U (j+1) → E x ∈ U (j+1) → x ∈ U (j+2)

namespace Data
variable (d : Data k V)

def F (i j : ℕ) : Submodule k V :=
  d.U (i+j-1) ⊓ (d.U j).comap (d.D ^ i)

def a (i j : ℕ) := finrank k (d.F (i+1) j) - finrank k (d.F i (j+1))

theorem memF {i j : ℕ} {x : V} :
    x ∈ d.F i j ↔ x ∈ d.U (i+j-1) ∧ (d.D ^ i) x ∈ d.U j := Iff.rfl

private theorem stepF (i j : ℕ) : d.F i (j+1) ≤ d.F (i+1) j := by
  intro x hx
  rw [memF] at hx ⊢
  rw [show i + 1 + j - 1 = i + (j + 1) - 1 by omega, pow_succ', Module.End.mul_apply]
  exact ⟨hx.1, d.downD j _ hx.2⟩

theorem left (i j : ℕ) : d.a (i+1) j ≤ d.a i j := by
  apply strip_le d.D (d.stepF i j)
  · intro x hx
    rw [memF] at hx ⊢
    rw [pow_succ _ (i+1), Module.End.mul_apply] at hx
    exact ⟨d.downD _ _ (by rw [show i+1+j-1+1=i+1+1+j-1 by omega]; exact hx.1), hx.2⟩
  · intro x hx hh
    rw [memF] at hx hh ⊢
    rw [pow_succ, Module.End.mul_apply, show i+1+(j+1)-1=i+1+1+j-1 by omega]
    exact ⟨hx.1, hh.2⟩

private theorem pow_down (i j : ℕ) (x : V) (hx : x ∈ d.U (i+j)) :
    (d.D ^ i) x ∈ d.U j := by
  induction i generalizing x with
  | zero => simpa using hx
  | succ i ih =>
    rw [pow_succ, Module.End.mul_apply]
    apply ih
    exact d.downD _ _ (by rwa [show i+j+1=i+1+j by omega])

private theorem pow_comm (i : ℕ) (x : V) :
    (d.D ^ i) (d.E x) = d.E ((d.D ^ i) x) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, d.comm _]

theorem right (i j : ℕ) (hj : j < d.limit) : d.a i (j+1) ≤ d.a i j := by
  apply strip_le d.E (d.stepF i j)
  · intro x hx
    rw [memF] at hx ⊢
    rw [pow_comm]
    exact ⟨d.downE _ _ (by rw [show i+1+j-1+1=i+1+(j+1)-1 by omega]; exact hx.1),
      d.downE j _ hx.2⟩
  · intro x hx hh
    rw [memF] at hx hh ⊢
    rw [pow_succ', Module.End.mul_apply] at hx
    rw [pow_comm] at hh
    rw [show i+1+(j+1)-1=i+(j+1) by omega] at hx
    rw [show i+(j+1+1)-1=i+(j+1) by omega]
    exact ⟨hx.1, d.detect j hj _ (d.pow_down i (j+1) x hx.1) hx.2 hh.2⟩

def h (r : ℕ) := finrank k (d.U r) - finrank k (d.U (r+1))

private theorem diag (r m : ℕ) (hm : m ≤ r+1) :
    ∑ i ∈ range m, d.a i (r-i) =
      finrank k (d.F m (r+1-m)) - finrank k (d.F 0 (r+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Submodule.finrank_mono (d.stepF m (r-m))
    have hh : d.F 0 (r+1) ≤ d.F m (r-m+1) := by
      intro x hx
      rw [memF] at hx ⊢
      have he : x ∈ d.U (r+1) := by simpa using hx.2
      exact ⟨d.mono (by omega) he, d.pow_down _ _ _ (by rwa [show m+(r-m+1)=r+1 by omega])⟩
    have hh' := Submodule.finrank_mono hh
    rw [sum_range_succ, ih (by omega), show r+1-m=r-m+1 by omega,
      show r+1-(m+1)=r-m by omega]
    unfold a
    omega

theorem sum_a (r : ℕ) : ∑ i ∈ range (r+1), d.a i (r-i) = d.h r := by
  have h0 : d.F 0 (r+1) = d.U (r+1) := by
    ext x
    rw [memF]
    simp only [pow_zero, Module.End.one_apply]
    exact and_iff_right_of_imp (fun hx => d.mono (by omega) hx)
  have h1 : d.F (r+1) 0 = d.U r := by
    ext x
    rw [memF]
    simp [d.top]
  rw [d.diag r _ le_rfl, Nat.sub_self, h1, h0]
  rfl

theorem growth (r : ℕ) (hr : r < d.limit) :
    (r+1) * d.h (r+1) ≤ (r+2) * d.h r := by
  rw [← d.sum_a, ← d.sum_a, Finset.mul_sum, Finset.mul_sum]
  let l := fun i => i * d.a i (r+1-i)
  let u := fun i => (r+1-i) * d.a i (r+1-i)
  have eq : (∑ i ∈ range (r+1+1), (r+1) * d.a i (r+1-i)) =
      (∑ i ∈ range (r+1+1), l i) + (∑ i ∈ range (r+1+1), u i) := by
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    have : i ≤ r+1 := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [l,u, ← add_mul, Nat.add_sub_of_le this]
  rw [eq, sum_range_succ' l, sum_range_succ u,
      show l 0 = 0 by simp [l], show u (r+1) = 0 by simp [u],
      add_zero, add_zero, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  dsimp only [l,u]
  rw [show r+1-(i+1)=r-i by omega]
  have h1 := d.left i (r-i)
  have h2 := d.right i (r-i) (by omega)
  apply le_trans (add_le_add (Nat.mul_le_mul_left (i+1) h1) (Nat.mul_le_mul_left (r+1-i)
    (show d.a i (r+1-i) ≤ d.a i (r-i) by rw [show r+1-i=r-i+1 by omega]; exact h2)))
  rw [← add_mul, show i+1+(r+1-i)=r+2 by omega]

def codim (r : ℕ) := finrank k V - finrank k (d.U r)

theorem codim_succ (r : ℕ) : d.codim (r+1) = d.codim r + d.h r := by
  unfold codim h
  have h1 := Submodule.finrank_mono (d.mono (show r ≤ r + 1 by omega))
  have h2 := Submodule.finrank_le (d.U r)
  omega

private theorem marginal (r : ℕ) (hr : r ≤ d.limit) :
    r * d.h r ≤ 2 * d.codim r := by
  induction r with
  | zero => simp
  | succ r ih =>
    apply le_trans (d.growth r hr)
    have h := ih (by omega)
    rw [d.codim_succ]
    nlinarith

private theorem ratio_step (r : ℕ) (hr : r ≤ d.limit) :
    r * d.codim (r+1) ≤ (r+2) * d.codim r := by
  rw [d.codim_succ]
  nlinarith [d.marginal r hr]

/-- Interpolate a later codimension bound to every preceding order. -/
theorem ratio {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ d.limit + 1) :
    r * (r+1) * d.codim s ≤ s * (s+1) * d.codim r := by
  by_cases hr : r = 0
  · simp [hr]
  induction s, hrs using Nat.le_induction with
  | base => exact le_rfl
  | succ s hrs ih =>
    have h := d.ratio_step s (by omega)
    have u := Nat.mul_le_mul_left (r*(r+1)) h
    have v := Nat.mul_le_mul_left (s+2) (ih (by omega))
    apply Nat.le_of_mul_le_mul_left _ (show 0 < s by omega)
    calc
      _ = r*(r+1)*(s*d.codim (s+1)) := by ring
      _ ≤ r*(r+1)*((s+2)*d.codim s) := u
      _ = (s+2)*(r*(r+1)*d.codim s) := by ring
      _ ≤ (s+2)*(s*(s+1)*d.codim r) := v
      _ = _ := by ring

end Data
end
end Koala6977.BinaryLayers
