import ProximityPrize.SubmissionBinaryLower.LocatorRoots6438
import ProximityPrize.SubmissionBinaryLower.LocatorSpectrum6422
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.LocatorData6438
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary B6401Params B6407ExteriorNative B6422Locator
open scoped BigOperators
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "φ" => algebraMap BF64 K
attribute [local irreducible] Ndom

def entry (a : List BF64) (i : ℕ) : BF64 := a[i]?.getD 0

theorem dot_range (a : List BF64) (f : ℕ → BF64) (n : ℕ) (ha : a.length=n) :
    dot a ((List.range n).map f) = ∑ i ∈ Finset.range n, entry a i * f i := by
  rw [show Finset.range n = (List.range n).toFinset by ext; simp,
    List.sum_toFinset _ List.nodup_range]
  unfold dot
  congr 1
  apply List.ext_getElem
  · simp [ha]
  · intro i hi hj
    have h : i < a.length := by simp [ha] at hi; omega
    simp [List.getElem_zipWith,entry,List.getElem?_eq_getElem h]

theorem sqn_eq (n : ℕ) (x : BF64) : sqn n x = x^(2^n) := by
  induction n generalizing x with
  | zero => simp [sqn]
  | succ n ih => rw [sqn, ih, pow_succ', pow_mul, sq]

theorem roots (i : ℕ) (hi : i ≤ 20) : dot coeffs (rootRow i) = 0 := by
  interval_cases i
  · exact root0
  · exact root1
  · exact root2
  · exact root3
  · exact root4
  · exact root5
  · exact root6
  · exact root7
  · exact root8
  · exact root9
  · exact root10
  · exact root11
  · exact root12
  · exact root13
  · exact root14
  · exact root15
  · exact root16
  · exact root17
  · exact root18
  · exact root19
  · exact root20

theorem basis (i : ℕ) (hi : i ≤ 20) :
    ∑ j ∈ Finset.range 22, φ (entry coeffs j) * (alpha^(2^j))^i = 0 := by
  have e := roots i hi
  unfold rootRow at e
  rw [dot_range _ _ _ (by rfl)] at e
  have eq : φ (wd (2^i)) = alpha^i := by
    unfold alpha
    rw [← map_pow,word_power i (by omega)]
    rfl
  have m := congrArg (fun x => φ x) e
  simp only [map_sum,map_mul,map_zero,sqn_eq,map_pow,eq] at m
  rw [← m]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_right_comm]

theorem locator_monic : Ndom.Monic := by
  unfold Ndom
  apply monic_prod_of_monic
  intro i _
  exact monic_X_sub_C _

private theorem unique31 (u v : ℕ → K) (top : u 21 = v 21)
    (hu : ∀ p : K[X], p.natDegree ≤ 20 → ∑ k ∈ Finset.range 22, u k * p.eval (alpha^(2^k)) = 0)
    (hv : ∀ p : K[X], p.natDegree ≤ 20 → ∑ k ∈ Finset.range 22, v k * p.eval (alpha^(2^k)) = 0)
    (j : ℕ) (hj : j ≤ 21) : u j = v j := by
  classical
  by_cases jt : j = 21
  · exact jt.symm ▸ top
  let s := (Finset.range 21).erase j
  let p := ∏ k ∈ s, (Polynomial.X - C (alpha^(2^k)))
  have mem : j ∈ Finset.range 21 := Finset.mem_range.mpr (by omega)
  have hp : p.natDegree ≤ 20 := by
    refine (natDegree_prod_le s _).trans ?_
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, s,
      Finset.card_erase_of_mem mem, Finset.card_range]
    decide
  have wt := hu p hp
  have alt := hv p hp
  have sub : ∑ k ∈ Finset.range 22, (u k - v k) * p.eval (alpha^(2^k)) = 0 := by
    simp only [sub_mul,Finset.sum_sub_distrib,wt,alt,sub_zero]
  have jm : j ∈ Finset.range 22 := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem j jm] at sub
  · apply sub_eq_zero.mp
    refine (mul_eq_zero.mp sub).resolve_right ?_
    unfold p
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    obtain ⟨ne,hk'⟩ := Finset.mem_erase.mp hk
    have nk := Finset.mem_range.mp hk'
    simp only [eval_sub,eval_X,eval_C]
    apply sub_ne_zero.mpr
    intro e
    rcases lt_or_gt_of_ne ne with h|h
    · apply alpha_top (k+(21-j)) (by omega)
      have a := congrArg (fun x : K => x^(2^(21-j))) e
      simpa only [← pow_mul,← pow_add,Nat.add_sub_of_le hj] using a
    · apply alpha_top (j+(21-k)) (by omega)
      have a := congrArg (fun x : K => x^(2^(21-k))) e.symm
      simpa only [← pow_mul,← pow_add,Nat.add_sub_of_le nk.le] using a
  · intro k hk ne
    by_cases h : k=21
    · rw [h,top,sub_self,zero_mul]
    have hm : k ∈ s := Finset.mem_erase.mpr ⟨ne,Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hk; omega)⟩
    unfold p
    rw [eval_prod,Finset.prod_eq_zero hm (by simp),mul_zero]
theorem weighted31 (p : K[X]) (hp : p.natDegree ≤ 20) :
    ∑ k ∈ Finset.range 22, φ (entry coeffs k) * p.eval (alpha^(2^k)) = 0 := by
    simp only [eval_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    have e := congrArg (fun z => p.coeff i * z) (basis i (by have := Finset.mem_range.mp hi; omega))
    simp only [Finset.mul_sum,mul_zero] at e
    rw [← e]
    apply Finset.sum_congr rfl
    intro k _
    ring

def Agreement (f : K[X]) : Prop := ∀ j : ℕ, j ≤ 21 →
    f.coeff (2^j) = φ (entry coeffs j)

private theorem generic_bridge (f : K[X]) (lin : IsLinearized f)
    (deg : f.natDegree = 2^21) (mon : f.Monic)
    (rootsF : ∀ i : ℕ, i ≤ 20 → f.eval (alpha^i) = 0) : Agreement f := by
  intro j hj
  have top : f.coeff (2^21) = φ (entry coeffs 21) := by
    rw [show entry coeffs 21 = 1 by decide +kernel, map_one, ← deg, mon.coeff_natDegree]
  exact unique31 (fun k => f.coeff (2^k)) (fun k => φ (entry coeffs k)) top
    (locator_weighted f alpha lin deg rootsF) weighted31 j hj

theorem coeff_bridge : Agreement Ndom :=
  generic_bridge Ndom (Eq.mp (congrArg IsLinearized subDomPoly_21)
    (subDomPoly_linearized_and_coeff1 21 le_rfl).1) locator_degree locator_monic alpha_root
end ProximityPrize.SubmissionBinaryLower.LocatorData6438
