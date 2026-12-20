import ProximityPrize.SubmissionLower.SeedLength7044

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Seed

open Polynomial Finset
noncomputable section


open scoped ENat
variable {R : Type*} [CommRing R] {I D : Ideal R} {f : R}

theorem length_of_power (hd : D.IsPrime) (hi : I.IsPrime) (hle : I ≤ D)
    (hf : f ∉ I) (hm : f ∈ D) (n : ℕ) :
    (n : ℕ∞) ≤ localLength (I ⊔ Ideal.span {f ^ n}) D hd := by
  classical
  have := hd
  let J (i : ℕ) := I ⊔ Ideal.span {f ^ i}
  let A := Localization.AtPrime D
  let ι : R →+* A := algebraMap R A
  have strict (i : ℕ) : (J (i+1)).map ι < (J i).map ι := by
    refine lt_of_le_not_ge (Ideal.map_mono (sup_le_sup le_rfl ?_)) ?_
    · rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
      exact pow_dvd_pow f (Nat.le_succ i)
    intro h
    have hm' : ι (f ^ i) ∈ (J (i+1)).map ι :=
      h (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.subset_span rfl)))
    obtain ⟨u,hu,huf⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      D.primeCompl A (J (i+1)) (f ^ i)).mp hm'
    obtain ⟨v,hv,w,hw,e⟩ := Submodule.mem_sup.mp huf
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hw
    have hv' : (u-f*a)*f^i ∈ I := by
      rw [sub_mul,show f*a*f^i=f^(i+1)*a by ring,← e,add_sub_cancel_right]
      exact hv
    have hx := (hi.mem_or_mem hv').resolve_right (fun h' => hf (hi.mem_of_pow_mem i h'))
    exact hu ((D.sub_mem_iff_left (D.mul_mem_right a hm)).mp (hle hx))
  have chain : ∀ i : ℕ, (i : ℕ∞) ≤ Order.coheight ((J i).map ι) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      exact (add_le_add_left ih 1).trans (Order.coheight_add_one_le (strict i))
  exact (chain n).trans_eq (Module.length_quotient (R := A) (M := A) (N := (J n).map ι)).symm


end

end Koala7044.Seed
