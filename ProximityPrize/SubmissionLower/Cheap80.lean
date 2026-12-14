import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Band78A1_RootCut
import ProximityPrize.SubmissionLower.Band78A1_ClassIntro
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Cheap80
noncomputable section
open Polynomial Finset
open K1_14 (Jet Shape seedHasse)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (Active dual orderOn RowCaps sectionDegree)
open K1_14_2_2_3 (shiftedWord)
open K1_14_2_6_2 (seedIndex seed_iter coordDeriv)
open K1_14_2_4_2 (factorial_ne_zero)
open K1_14_2_2_4 (pairCap)
open Lower6960 DifferentialContact
open P1_7_4_1
open scoped Classical

theorem lowered {J : Ideal Ambient} (act : Active J) {P : Jet} {r : ℕ}
    (small : r < K1.p) (nat : Native J (r+1) P) (i : Fin 2) (a : ℕ) (ha : a ≤ r) :
    Native J (r-a+1) (seedHasse i a P) := by
  have step (Q : Jet) (w : List (Fin 2)) :
      toJet (shiftedWord Q (i :: w)) = coordDeriv (seedIndex i) (toJet (shiftedWord Q w)) := by
    simpa [shiftedWord] using (seed_iter i 1 (shiftedWord Q w)).symm
  have rep (n : ℕ) : toJet (shiftedWord P (List.replicate n i)) =
      (coordDeriv (seedIndex i))^[n] (toJet P) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,step,Function.iterate_succ_apply',ih]
  have iter (w : List (Fin 2)) :
      toJet (shiftedWord P (w ++ List.replicate a i)) =
      a.factorial • toJet (shiftedWord (seedHasse i a P) w) := by
    induction w with
    | nil => exact (rep a).trans (seed_iter i a P)
    | cons j w ih =>
      have eq (Q : Jet) (u : List (Fin 2)) :
          toJet (shiftedWord Q (j :: u)) = coordDeriv (seedIndex j) (toJet (shiftedWord Q u)) := by
        simpa [shiftedWord] using (seed_iter j 1 (shiftedWord Q u)).symm
      rw [List.cons_append, eq, eq, ih, coordDeriv, map_nsmul]
  intro w hw
  have van := nat (w ++ List.replicate a i) (by simp only [List.length_append,List.length_replicate];omega)
  rw [iter,nsmul_eq_mul] at van
  have nv := factorial_ne_zero (ha.trans_lt small)
  have unit : IsUnit (a.factorial : Ambient) := by
    simpa using (isUnit_iff_ne_zero.mpr nv).map (algebraMap K1_14.FX Ambient)
  exact (act.prime.mem_or_mem van).resolve_left (fun h => act.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ h unit))

theorem cheaper {J : Ideal Ambient} (act : Active J) (du : dual J)
    {f R : Jet} {s t : Shape} (irr : Irreducible f) (seed : UsesSeed f)
    (mem : toJet f ∈ J) (cs : RowCaps f s) (hs : s.J ≤ s.B)
    (nr : R ≠ 0) (ct : RowCaps R t) (ht : t.J ≤ t.B) (us : t.U < K1.p)
    {e r : ℕ} (er : e ≤ r) (small : r < K1.p) (nat : Native J (r+1) R) :
    (∀ j, (e+1) * factorDegree f j ≤ P1_7_4.degreeVector t j) ∨
    (∀ k, (r-e+1) * sectionDegree J k ≤ pairCap s t k) := by
  by_cases hall : ∀ i a, a ≤ e → f ∣ seedHasse i a R
  · left
    intro j
    have le := factorDegree_dvd nr (hasse_power irr seed nr ct us hall) j
    rw [factorDegree_pow irr.ne_zero] at le
    exact le.trans ((caps_iff R t).mp ct j)
  right
  push Not at hall
  obtain ⟨i, a, ha, nd⟩ := hall
  have pp := irreducible_cut irr nd
  have ord := HelperPrefix.dual_order_of_tests act du (seedHasse i a R) (r-e)
    (by omega) (fun w hw => lowered act small nat i a (by omega) w (by omega))
  intro k
  have bound := HelperPrefix.exceptional_history f (seedHasse i a R) s t {J}
    (r-e+1) (Nat.succ_pos _) k irr.ne_zero pp.right_ne
    (K1_14_2_2R.toJet_relPrime_of_properPair pp) hs ht
    (PrefixRows.power_caps irr.ne_zero cs _) (P1_7_4_1_2.proof t R ct i a)
    (by intro I h; obtain rfl := Finset.mem_singleton.mp h; exact ⟨act,du,mem,ord⟩)
  simpa [K1_14_2_2.mass] using bound
end
end Cheap80
