import ProximityPrize.SubmissionLower.Jet91Atoms
import ProximityPrize.SubmissionLower.Jet91Valid

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
namespace Jet91
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise

open Polynomial MvPolynomial
open K1_13 (Geom Row InBox shape indexDegree)
open K1_13_1 (indexDegree_eq)
open K1_13_6 K1_13_6_2 K1_13_6_2_2
open K1_13_6_2_2_1 (topWeight fifthWeight)
noncomputable section


variable {p : Shape} {g : Row 4} {P Q : Row 5} {b j t h k : ℤ}

private theorem remove_sep {m z : Exponent} {r s : ℕ} (hm : Fee p m (r+1) s b j t h k)
    (hz : z ∈ (generic5 (sep g)).support) (hs : Spec p g) (ht : m 4=0) (hk : 0 ≤ k) :
    Fee p (m+z) r s b j t h k := by
  have hh := hs.bounds.1.terms hz
  simp only [Fee,Finsupp.add_apply,Nat.cast_succ,Nat.cast_add,add_mul,one_mul] at hm ⊢
  omega

private theorem remove_graph {m z : Exponent} {r s : ℕ}
    (hm : Fee p (m+Finsupp.single 4 1) (r+1) s b j t h k)
    (hz : z ∈ (generic5 (lower g)).support) (hs : Spec p g) :
    Fee p (m+z) r s b j t h k := by
  have hh := hs.bounds.2.terms hz
  simp only [Fee,Finsupp.add_apply,Nat.cast_succ,Nat.cast_add,add_mul,one_mul] at hm ⊢
  simp [Finsupp.single_apply] at hm
  omega

theorem Spec.base (hs : Spec p g) : Base (delta p) (generic5 (second g)) := by
  intro m hm
  have hh := hs.fits_second.terms hm
  simp only [delta]
  omega

private theorem prod_aux (D : Submodule GeoField GeoJets5) (g : Row 4)
    (m : Exponent) (r s : ℕ) (Q : GeoJets5) (hq : ∀ z ∈ Q.support, atom g (m+z) r s ∈ D) :
    atom g m r s * Q ∈ D := by
  have e : atom g m r s * Q =
      ∑ z ∈ Q.support, Q.coeff z • atom g (m+z) r s := by
    conv_lhs => rhs; rw [MvPolynomial.as_sum Q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro z _
    rw [atom,atom]
    have em : (MvPolynomial.monomial (m+z) 1 : GeoJets5) =
        MvPolynomial.monomial m 1 * MvPolynomial.monomial z 1 := by
      rw [MvPolynomial.monomial_mul_monomial,one_mul]
    rw [em,←smul_mul_assoc,←smul_mul_assoc,←mul_smul_comm]
    simp only [MvPolynomial.smul_monomial,smul_eq_mul,mul_one]
    ring
  rw [e]
  exact Submodule.sum_mem _ (fun z hz => Submodule.smul_mem _ _ (hq z hz))

private theorem shadow_base (hs : Spec p g) {a : GeoJets5} (ha : Base (delta p) a)
    (C : Ideal GeoJets5) (he : a=generic5 (second g) ∨ generic5 (second g) ∈ C)
    (n : ℕ) {m : Exponent} {s : ℕ}
    (hm : Fee p m 0 s (lam p n).L.b (lam p n).L.j (lam p n).L.t (lam p n).H (2*(lam p n).u)) :
    atom g m 0 s ∈ shadow g p a C n := by
  by_cases hz : generic5 (second g)^s ∈ C
  · apply Submodule.mem_sup_right
    apply Ideal.mem_sup_left
    exact C.mul_mem_left _ hz
  have he' : generic5 (second g)^s = a^s := by
    rcases he with e|h
    · rw [e]
    · cases s with
      | zero => simp
      | succ s =>
        exact (hz (by rw [pow_succ];exact C.mul_mem_left _ h)).elim
  rw [atom,pow_zero,mul_one,he']
  apply Submodule.mem_sup_left
  apply twist_mem ha
  · unfold Fee at hm;omega
  · have hb := hs.hb
    have hj := hs.hj
    have ht := hs.ht
    unfold Fee at hm
    exact_mod_cast (show (m 0:ℤ)+m 1+m 2+m 3+m 4+s*((delta p).b:ℤ) ≤ ((lam p n).L.b:ℤ)
      from by simp only [delta,Nat.cast_sub (show 2≤p.b by omega),Nat.cast_ofNat];simp at hm;omega)
  · have hj := hs.hj
    have ht := hs.ht
    unfold Fee at hm
    exact_mod_cast (show (m 1:ℤ)+2*m 2+3*m 3+4*m 4+s*((delta p).j:ℤ) ≤ ((lam p n).L.j:ℤ)
      from by simp only [delta,Nat.cast_sub (show 6≤p.j by omega),Nat.cast_ofNat];simp at hm;omega)
  · unfold Fee at hm
    exact_mod_cast (show (m 3:ℤ)+2*m 4+s*((delta p).t:ℤ) ≤ ((lam p n).L.t:ℤ)
      from by simp only [delta,Nat.cast_sub hs.ht,Nat.cast_ofNat];simp at hm;omega)
  · unfold Fee at hm;omega

private theorem graph_rel (g : Row 4) (m : Exponent) (r s : ℕ) :
    (4:GeoField) • atom g (m+Finsupp.single 4 1) (r+1) s =
    atom g m r s * generic5 (rawGraph g) - atom g m r s * generic5 (lower g) := by
  have ec : MvPolynomial.C (4:GeoField) = (4:GeoJets5) := by
    simpa only [Nat.cast_ofNat] using map_natCast (MvPolynomial.C : GeoField →+* GeoJets5) 4
  have en : genericCoeffs (4:Polynomial Geom) = (4:GeoField) := by
    simpa only [Nat.cast_ofNat] using map_natCast genericCoeffs 4
  have eg : generic5 (rawGraph g) = generic5 (lower g) +
      (4:GeoJets5) * generic5 (sep g) * MvPolynomial.X 4 := by
    unfold rawGraph lower sep
    simp only [map_add,map_mul,generic5,MvPolynomial.map_X,MvPolynomial.map_C]
    rw [en,ec]; rfl
  rw [eg,Algebra.smul_def]
  change MvPolynomial.C (4:GeoField) * _ = _
  rw [ec]
  simp only [atom, MvPolynomial.monomial_add_single,pow_succ]
  ring

private theorem shadow_step (hs : Spec p g) {a : GeoJets5} (ha : Base (delta p) a)
    (C : Ideal GeoJets5) (he : a=generic5 (second g) ∨ generic5 (second g) ∈ C)
    (n : ℕ) {m : Exponent} {r s : ℕ}
    (hm : Fee p m r s (lam p n).L.b (lam p n).L.j (lam p n).L.t (lam p n).H (2*(lam p n).u)) :
    atom g m r s ∈ shadow g p a C n := by
  induction r generalizing m with
  | zero => exact shadow_base hs ha C he n hm
  | succ r ih =>
    by_cases hz : m 4=0
    · have hq := prod_aux (shadow g p a C n) g m r s (generic5 (sep g))
        (fun z hz' => ih (remove_sep hm hz' hs hz (by positivity)))
      convert hq using 1
      simp only [atom,pow_succ];ring
    · have hh : Finsupp.single 4 1 ≤ m := Finsupp.single_le_iff.mpr (by omega)
      obtain ⟨v,hv⟩ : ∃ v, m=v+Finsupp.single 4 1 :=
        ⟨m-Finsupp.single 4 1,(tsub_add_cancel_of_le hh).symm⟩
      subst m
      have hq := prod_aux (shadow g p a C n) g v r s (generic5 (lower g))
        (fun z hz' => ih (remove_graph hm hz' hs))
      have hx : atom g v r s * generic5 (rawGraph g) ∈ shadow g p a C n := by
        apply Submodule.mem_sup_right
        apply Ideal.mem_sup_right
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      have hf := Submodule.sub_mem _ hx hq
      rw [← graph_rel] at hf
      simpa only [smul_smul,inv_mul_cancel₀ K1_13_6_2_4_5.four_ne_zero,one_smul] using
        Submodule.smul_mem _ (4:GeoField)⁻¹ hf

theorem Build.in_shadow (hs : Spec p g) {a : GeoJets5} (ha : Base (delta p) a)
    (C : Ideal GeoJets5) (he : a=generic5 (second g) ∨ generic5 (second g) ∈ C)
    (n : ℕ) {P : Row 5}
    (hp : Build p g P (1+n*((p.b:ℤ)-1)) (4+n*((p.j:ℤ)-2))
      (2+n*(p.t:ℤ)) (1+n) (2+n)) :
    generic5 P ∈ shadow g p a C n := by
  have hb := hs.hb
  have hj := hs.hj
  have ht := hs.ht
  have hv : Build p g P (lam p n).L.b (lam p n).L.j (lam p n).L.t (lam p n).H (2*(lam p n).u) := by
    rw [lam_H]
    simp only [lam,Contact83Low48BentSupport.lifted,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      Nat.cast_mul,Nat.cast_sub (show 1≤p.b by omega),Nat.cast_sub (show 2≤p.j by omega)]
    exact hp.weaken le_rfl le_rfl le_rfl le_rfl (by omega)
  have he' := hv.expand
  refine Submodule.span_le.mpr ?_ he'
  rintro _ ⟨m,r,s,hm,rfl⟩
  exact shadow_step hs ha C he n hm

end

end Jet91
