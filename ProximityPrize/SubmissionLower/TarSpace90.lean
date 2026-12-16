import ProximityPrize.SubmissionLower.Fast055

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (FX L seedEmbedding atX liftPoly)
open K1_14_2_4
open MvPolynomial
variable {n : ℕ} {u : Type*} [Fintype u]

def trow (v:u → Fin n → L) : ParameterRing n →ₗ[L] (u → L) where
  toFun p := fun i=> MvPolynomial.eval (v i) p
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' c p := by
    funext j
    simp [MvPolynomial.smul_eq_C_mul]
def tspace (v:u → Fin n → L) (e:ℕ) : Submodule L (u→L) :=
  Submodule.map (trow v) (restrictTotalDegree (Fin n) L e)
theorem tspace_mem {v:u → Fin n → L} {e:ℕ} {w:u→L} :
    w∈tspace v e ↔ ∃ p : ParameterRing n, p.totalDegree≤e ∧ ∀ i, MvPolynomial.eval (v i) p=w i := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,(mem_restrictTotalDegree _ _ _).mp hp,fun _ => rfl⟩
  · rintro ⟨p,hp,he⟩
    exact ⟨p,(mem_restrictTotalDegree _ _ _).mpr hp,funext he⟩
theorem tspace_mul {v:u → Fin n → L} {d e:ℕ} {w z:u→L}
    (hw:w∈tspace v d) (hz:z∈tspace v e) : w*z∈tspace v (d+e) := by
  obtain ⟨p,hp,ap⟩ := tspace_mem.mp hw
  obtain ⟨q,hq,aq⟩ := tspace_mem.mp hz
  exact tspace_mem.mpr ⟨p*q,(totalDegree_mul _ _).trans (Nat.add_le_add hp hq),fun i=>by rw [map_mul,ap,aq];rfl⟩
theorem tspace_growth (v:u → Fin n → L) [Nonempty u] (hu:Fintype.card u < 2^192) :
    ∃ e:ℕ,e<192 ∧ finrank L (tspace v (e+1)) ≤ 2*finrank L (tspace v e) := by
  by_contra! h
  have large (j:ℕ) (hj : j≤192) : 2^j ≤ finrank L (tspace v j) := by
    induction j with
    | zero =>
      have em : (1:u→L) ∈ tspace v 0 := tspace_mem.mpr ⟨1,by simp,fun _ =>map_one _⟩
      letI : Nontrivial (tspace v 0) := ⟨⟨⟨1,em⟩,0,fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
      exact show 0 < finrank L (tspace v 0) from Module.finrank_pos
    | succ j ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans (h j hj).le
  have small := (large 192 le_rfl).trans (tspace v 192).finrank_le
  rw [Module.finrank_pi] at small
  omega
end Band78A1.Chart90
end

