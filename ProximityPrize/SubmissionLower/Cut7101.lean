import ProximityPrize.SubmissionLower.Block7101
import ProximityPrize.SubmissionLower.Scan7101

/- Adapted from eylonyogev’s 71.00 proof for the 178460 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
/- RestSum71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 37000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest7101
open Finset Filtration Geometry Slab7101
def room (w q : ℕ) :=
  if w≤3300 ∧ q≤7649 then srcCost 3 (3300-w) (7649-q) 1 0 else 0
def width (t w k z j : ℕ) := (j+1-t)*w+(j+1-k)*z
def cost (t w q k z y j : ℕ) := room (width t w k z j) (width t q k y j)
def rows (t w q k z y M : ℕ) :=
  sumNat (fun j =>
    let a := width t w k z j
    let b := width t q k y j
    if a≤3300 ∧ b≤7649 then scanWide (7649-b) (3300-a) else 0) M
theorem rows_eq (t w q k z y M : ℕ) :
    rows t w q k z y M = ∑ j ∈ range M, cost t w q k z y j := by
  rw [rows,sumNat_eq]
  apply sum_congr rfl
  intro i _
  dsimp only [cost,room]
  rw [scanWide_eq _ _ (by omega),scan_correct valid passes (by omega)]
end Koala73.Rest7101
end
end

/- RestDivision71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 38000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest7101
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration Slab7101
open Slices Slices.Orbit Filtration.Third7101
open scoped Polynomial Classical
abbrev Points := Set (Fin (3+1) → Generic)
structure Cut (S T : Points) (t w q : ℕ) (h : Forms) : Prop where
  block : Block t S h
  wt : w ≤ weightedTotalDegree Fin.val h
  degree : q ≤ h.totalDegree
  sub : T ⊆ S
  avoids : ∀ x ∈ T, eval x h ≠ 0
variable {S T : Points} {t w q j k z y : ℕ} {h p v : Forms}
theorem remove_nonzero {m : ℕ} {f : Forms} {y : Fin (3+1) → Generic} (hv : eval y v≠0) (hf : v*f ∈ thick y m) :
    f ∈ thick y m := by
  induction m with
  | zero => exact in_thick.mpr (fun _ h => False.elim ((Nat.not_lt_zero _) h))
  | succ m ih =>
    have hg := ih (thick_anti y (Nat.le_succ _) hf)
    have he : C (eval y v) - v ∈ thick y 1 := by
      rw [thick_one,aeval_eq_eval,map_sub,eval_C,sub_self]
    have hh := thick_mul he hg
    rw [Nat.add_comm 1 m,sub_mul] at hh
    have hs : C (eval y v)*f ∈ thick y (m+1) :=
      by simpa only [sub_add_cancel] using Ideal.add_mem _ hh hf
    have hs' := Ideal.mul_mem_left (thick y (m+1)) (C (eval y v)⁻¹) hs
    rwa [← mul_assoc, ← map_mul,inv_mul_cancel₀ hv,map_one,one_mul] at hs'
theorem Cut.divide (hc : Cut S T t w q h) (hj : j < 2130706433)
    (hp : p ≠ 0) (hb : cap 3300 7649 p) (hv : ∀ x ∈ S, p ∈ thick x (j+1)) :
    ∃ f : Forms, f ≠ 0 ∧ p = h^(j+1-t)*f ∧
      cap (3300-(j+1-t)*w) (7649-(j+1-t)*q) f ∧
      ∀ x ∈ T, f ∈ thick x (j+1) := by
  obtain ⟨f,rfl⟩ := hc.block.2 j hj p ⟨hb.1.mono (by decide),hb.2⟩ hv
  have hf := right_ne_zero_of_mul hp
  refine ⟨f,hf,rfl,?_,?_⟩
  · obtain ⟨hd,hw⟩ := hb
    have hd' := Nat.mul_le_mul_left (j+1-t) (hc.degree.trans (degree_le (Loom.highest _ _)))
    have hw' := Nat.mul_le_mul_left (j+1-t) hc.wt
    rw [←Loom.cap_equiv,Loom.weight_mul _ (pow_ne_zero _ hc.block.1) hf,
      weight_pow _ hc.block.1] at hd hw
    exact ⟨Loom.cap_equiv.mp (by omega),Loom.cap_equiv.mp (by omega)⟩
  intro x hx
  exact remove_nonzero (y:=x) (v:=h^(j+1-t)) (by rw [map_pow];exact pow_ne_zero _ (hc.avoids x hx))
    (hv x (hc.sub hx))
theorem Cut.both (hc : Cut S T t w q h) (hj : j < 2130706433)
    (hh : Block k T v)
    (hb : cap 3300 7649 p) (hv : ∀ x ∈ S, p ∈ thick x (j+1)) :
    h^(j+1-t) * v^(j+1-k) ∣ p := by
  by_cases hp : p = 0
  · rw [hp]; exact dvd_zero _
  obtain ⟨f,_,he,hd,ho⟩ := hc.divide hj hp hb hv
  rw [he]
  exact mul_dvd_mul_left _ (hh.2 j hj f
    ⟨hd.1.mono (by omega),hd.2.mono (by omega)⟩ ho)
end Koala73.Rest7101
end
end

/- RestRank71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest7101
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration Slab7101 Module
open Slices Slices.Orbit Filtration.Third7101
open scoped Polynomial Classical
variable {S T : Points} {t w q j k z y : ℕ} {h p v : Forms}
theorem weight {u : Fin (3+1) → ℕ}
    (hh : h ≠ 0) (hv : v ≠ 0) (hw : w ≤ weightedTotalDegree u h)
    (hz : z ≤ weightedTotalDegree u v) :
    width t w k z j ≤ weightedTotalDegree u (h^(j+1-t)*v^(j+1-k)) := by
  rw [Loom.weight_mul _ (pow_ne_zero _ hh) (pow_ne_zero _ hv),weight_pow _ hh,weight_pow _ hv]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hw) (Nat.mul_le_mul_left _ hz)
attribute [local irreducible] srcCost
theorem Cut.rank (hc : Cut S T t w q h) (hj : j < 2130706433)
    (hh : Block k T v) (hz : z ≤ weightedTotalDegree Fin.val v) (hy : y ≤ v.totalDegree)
    {L : Submodule Generic Forms} (hl : ∀ p ∈ L, cap 3300 7649 p ∧ ∀ x ∈ S, p ∈ thick x (j+1)) :
    finrank Generic L ≤ cost t w q k z y j := by
  have hr := power_rank (U:=L) (r:=1)
    (mul_ne_zero (pow_ne_zero (j+1-t) hc.block.1) (pow_ne_zero (j+1-k) hh.1))
    (weight hc.block.1 hh.1 hc.wt hz)
    (weight hc.block.1 hh.1 (hc.degree.trans (degree_le (Loom.highest _ _)))
      (hy.trans (degree_le (Loom.highest _ _))))
    (W:=3300) (B:=7649) (fun p hp => ⟨(hl _ hp).1,by
      rw [pow_one]; exact hc.both hj hh (hl _ hp).1 (hl _ hp).2⟩)
  simpa only [Filtration.volume,one_mul,cost,room] using hr
theorem trivial_block (T : Points) : Block 0 T (1 : Forms) := by
  refine ⟨one_ne_zero,?_⟩
  intros
  rw [one_pow]
  exact one_dvd _
end Koala73.Rest7101
end
end

