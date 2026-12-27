-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky038
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCongruenceInsert -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
variable {P Q F G B R : Panel} {d : Exp} {i : Fin 4} {k n a u w b S l : ℕ} {f : ℕ → ℕ}
variable {J : Switch} {h : ℕ} {M : Panel}
variable {p : Scheme} {q : I → ℕ} {A : I → Frame}
variable {f g : Polynomial L} {z : L}
theorem insert_change (f g : Polynomial L) (z : L) (P U : Panel) :
    insert f g z (changeU U P) = insert (insert f g z U) g z P := by
  rw [P.as_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [change_mono,insert_monomial]
  simp only [map_mul,map_pow,insert_C,insert_X,insert_Z,insert_V]
theorem insert_fixed (hp : jdeg P = 0) (f g : Polynomial L) (z : L) :
    insert f g z P = sample f z P := by
  rw [P.as_sum,map_sum,map_sum]
  refine sum_congr rfl fun d hd => ?_
  have h := (jdeg_index hd).trans hp.le
  rw [sample,insert_monomial,insert_monomial,show d 1 = 0 by omega]
  simp
theorem insert_pad (hb : jdeg B = 0) (hp : degreeOf 0 P ≤ b)
    (f g : Polynomial L) (z : L) :
    insert (sample f z B*f) g z (pad B b P) = sample f z B^b * insert f g z P := by
  have he := insert_change f g z (pad B b P) (B*uVar)
  rw [map_mul,insert_fixed hb,insert_U] at he
  rw [← he,← show inflate B (pad B b P) = changeU (B*uVar) (pad B b P) from rfl]
  rw [inflate_pad (Nat.eq_zero_of_le_zero ((degree0 B).trans hb.le)) hp,
    map_mul,map_pow,insert_fixed hb]
theorem insert_transform (hJ : J.Base) (hf : J.Fit g f z) (hp : degreeOf 0 P ≤ b) :
    insert g f.derivative z (inflate J.F (transform J.B J.G b P)) =
      sample g z J.B^b * sample f z P := by
  change insert g f.derivative z (changeU (J.F*uVar)
    (changeU (uVar+J.G) (pad J.B b P))) = _
  rw [insert_change,insert_change,map_mul,insert_fixed hJ.f,insert_U,
    map_add,insert_U,insert_fixed hJ.g,sample_fixed hJ.g _ g,← hf,
    sample_fixed hJ.b g f,insert_pad hJ.b hp]
  rfl
theorem residue_dvd (hr : residue J P Q b u) (hJ : J.Base)
    (hf : J.Fit g f z) (hc : IsCoprime (sample g z J.F) (sample g z J.B))
    (hp : jdeg P = 4) (hq : jdeg Q ≤ b) (he : sample f z P = 0) :
    (sample g z J.F)^u ∣ sample f z Q := by
  obtain ⟨M,hM⟩ := hr
  have hd := map_dvd (insert g f.derivative z) hM
  rw [map_pow,insert_fixed hJ.f,map_sub,map_mul,map_sub,map_mul,
    insert_transform hJ hf ((degree0 _).trans hq),
    insert_transform hJ hf ((degree0 _).trans hp.le),he,
    mul_zero,zero_mul,sub_zero] at hd
  exact (hc.pow).dvd_of_dvd_mul_left hd
end Congruence
end Pressure
end Quartz71
end
end

/- QuartzCongruenceBase -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
variable {P Q F G B R : Panel} {d : Exp} {i : Fin 4} {k n a u w b S l : ℕ} {f : ℕ → ℕ}
variable {J : Switch} {h : ℕ} {M : Panel}
variable {p : Scheme} {q : I → ℕ} {A : I → Frame}
variable {f g : Polynomial L} {z : L}
theorem xp_bound (b : Polynomial L) : degreeOf 2 (xp b) ≤ b.natDegree := by
  conv_lhs => rw [b.as_sum_range_C_mul_X_pow,map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd => ?_)
  rw [map_mul,xp_C,map_pow,xp_X]
  refine (degreeOf_mul_le ..).trans ?_
  rw [degreeOf_C,zero_add]
  refine (degreeOf_pow_le ..).trans ?_
  rw [xVar,degreeOf_X_self,mul_one]
  exact Nat.le_of_lt_succ (mem_range.mp hd)
theorem base_bound (h : jdeg P = 0) (z : L) :
    (sample 0 z P).natDegree ≤ degreeOf 2 P := by
  refine (sample_degree (by rw [Polynomial.natDegree_zero]; exact Nat.zero_le _) _ _).trans ?_
  apply ht_le.mpr
  intro d hd
  have h₀ := Nat.eq_zero_of_le_zero ((jdeg_index hd).trans h.le)
  rw [grade,h₀,mul_zero,zero_add]
  exact le_degreeOf_of_mem_support _ hd
theorem xp_sample (h₀ : degreeOf 0 P = 0) (h₁ : degreeOf 1 P = 0)
    (h₃ : degreeOf 3 P = 0) (z : L) : xp (sample 0 z P) = P := by
  rw [P.as_sum,map_sum,map_sum]
  refine sum_congr rfl fun d hd => ?_
  have hu := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hd).trans h₀.le)
  have hv := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans h₁.le)
  have hz := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hd).trans h₃.le)
  rw [sample,insert_monomial,monomial4,hu,hv,hz]
  simp
theorem base_coprime (hJ : J.Base) (hz : degreeOf 3 J.B = 0)
    (hc : IsCoprime (sample 0 z J.F) (sample 0 z J.B)) :
    IsRelPrime J.F J.B := by
  intro D hf hb
  have h₀ := Nat.eq_zero_of_le_zero ((deg_dvd 0 hb hJ.bn).trans ((degree0 _).trans hJ.b.le))
  have h₁ := Nat.eq_zero_of_le_zero ((deg_dvd 1 hb hJ.bn).trans ((degree1 _).trans hJ.b.le))
  have h₃ := Nat.eq_zero_of_le_zero ((deg_dvd 3 hb hJ.bn).trans hz.le)
  have hu := hc.isRelPrime (map_dvd (sample 0 z) hf) (map_dvd (sample 0 z) hb)
  rw [← xp_sample h₀ h₁ h₃ z]
  exact hu.map xp
end Congruence
end Pressure
end Quartz71
end
end

/- QuartzCongruenceBank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {P Q : Panel} {p : Scheme} {q : I → ℕ} {u S h E : ℕ}
theorem affine_height (hh : Input r g t B V F a w) :
    (F 0).natDegree ≤ a ∧ (F 1-F 0).natDegree ≤ a := by
  obtain ⟨z,hz,hne⟩ := exists_mem_ne (lt_of_lt_of_le (by decide) hh.large) w
  have he : F z - F w = Polynomial.C (z-w)*(F 1 - F 0) := by
    rw [hh.affine z,hh.affine w,map_sub]
    ring
  have he' : F 1 - F 0 = Polynomial.C (z-w)⁻¹*(F z - F w) := by
    rw [he,← mul_assoc,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hne),map_one,one_mul]
  have hm : (F 1-F 0).natDegree ≤ a := by
    rw [he']
    exact (Polynomial.natDegree_C_mul_le ..).trans
      ((Polynomial.natDegree_sub_le ..).trans
        (max_le (hh.height z hz).le (hh.height w hh.anchor).le))
  refine ⟨?_,hm⟩
  have hw : F 0 = F w - Polynomial.C w*(F 1 - F 0) :=
    (eq_sub_iff_add_eq.mpr (hh.affine w).symm)
  conv_lhs => rw [hw]
  exact (Polynomial.natDegree_sub_le ..).trans
    (max_le (hh.height w hh.anchor).le ((Polynomial.natDegree_C_mul_le ..).trans hm))
theorem bank_degree (hh : Input r g t B V F a w) (ho : Output B V F g f w t) :
    degreeOf 2 (bank B V F w).F = a := by
  apply le_antisymm
  · obtain ⟨h₀,h₁⟩ := affine_height hh
    dsimp only [bank]
    refine (degreeOf_add_le ..).trans (max_le ((xp_bound _).trans ?_)
      ((degreeOf_mul_le ..).trans ?_))
    · rwa [lift_degree]
    · rw [zVar,degreeOf_X_of_ne (by decide),zero_add]
      exact (xp_bound _).trans (by rwa [lift_degree])
  · have hl := base_bound (bank_transfer hh ho).f (label w)
    rw [bank_value hh,lift_degree,hh.height w hh.anchor] at hl
    exact hl
theorem bank_coprime (hh : Input r g t B V F a w) (hz : z ∈ t) (u : Polynomial L) :
    IsCoprime (sample u (label z) (bank B V F w).F) (sample u (label z) (bank B V F w).B) := by
  rw [bank_value hh]
  dsimp only [bank]
  rw [sample_xp]
  exact (hh.clean z hz).symm.map Sheet.lift
theorem layout (hh : Input r g t B V F a w) (ho : Output B V F g f w t) :
    Layout (bank B V F w) a := by
  have ht := bank_transfer hh ho
  have hl := hh.lower
  have hb := hh.cap
  refine ⟨ht.toBase,by omega,bank_degree hh ho,?_,?_,ht.degreeB,ht.degreeF,ht.degreeG,
    base_coprime ht.toBase ht.degreeB (bank_coprime hh hh.anchor 0)⟩
  · exact (xp_bound _).trans (by rw [lift_degree]; exact hb)
  · dsimp only [bank]
    have hz : degreeOf 2 (zVar - MvPolynomial.C (label w)) = 0 := by
      refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans ?_)
      rw [degreeOf_C,zVar,degreeOf_X_of_ne (by decide),max_self]
    refine (degreeOf_mul_le ..).trans ?_
    rw [hz,zero_add]
    have hm := Polynomial.natDegree_mod_lt V (show B.natDegree ≠ 0 by omega)
    exact (xp_bound _).trans (by rw [lift_degree]; omega)
end Congruence
end Pressure
end Quartz71
end
end

/- QuartzCongruenceFloor -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {P Q : Panel} {p : Scheme} {q : I → ℕ} {u S h E : ℕ}
theorem floor_degree {d : Polynomial L} {A : I → Frame} {p₀ : Polynomial L} {y : L}
    (ha : Function.Injective fun i => (A i).α) (hf : p₀.natDegree ≤ d₀)
    (hn : sample p₀ y Q ≠ 0) (hd : d^u ∣ sample p₀ y Q)
    (hs : ∀ i, d.eval (A i).α ≠ 0) (m : I → ℕ)
    (hm : ∀ i, (Polynomial.X - Polynomial.C (A i).α)^(m i) ∣ sample p₀ y Q) :
    (∑ i, m i) + u*d.natDegree ≤ ht Q := by
  let b (i : I) := (Polynomial.X - Polynomial.C (A i).α)^m i
  have hg : (∏ i, b i) ∣ sample p₀ y Q :=
    Fintype.prod_dvd_of_coprime (fun i j hij =>
      (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) hm
  have hp : IsCoprime (∏ i, b i) (d^u) := by
    refine IsCoprime.prod_left fun i _ => ?_
    exact ((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
      fun h => hs i (Polynomial.dvd_iff_isRoot.mp h)).pow
  have hk := hp.mul_dvd hg hd
  have hh := (Polynomial.natDegree_le_of_dvd hk hn).trans (sample_degree hf _ _)
  rw [Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn hg) (ne_zero_of_dvd_ne_zero hn hd),
    Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)] at hh
  simpa only [b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using hh
theorem fixed_credit (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (ha : Function.Injective fun i => (frame r B V F w i).α)
    (hz : z ∈ t) (hp : jdeg P = 4) (hq : jdeg Q ≤ p.B)
    (he : sample (raw f z) (label z) P = 0)
    (ht : trained₄ (frame r B V F w) q p P Q)
    (hr : residue (bank B V F w) P Q p.B u)
    (hx : Pressure.ht Q < p.credit (frame r B V F w) (raw f z) (label z) + u*a) :
    sample (raw f z) (label z) Q = 0 := by
  by_contra hn
  have hd := residue_dvd hr (bank_transfer hh ho).toBase (bank_fit hh ho hz)
    (bank_coprime hh hz _) hp hq he
  rw [bank_value hh] at hd
  apply hx.not_ge
  conv_lhs => rhs; rhs; rw [← hh.height z hz,← lift_degree]
  apply floor_degree ha (ho.degree hh hz) hn hd (lift_clean (hh.safe z hz))
  intro i
  split
  · rename_i hhit
    obtain ⟨M,hM⟩ := ht i
    have he' := (frame r B V F w i).contact_at hhit hM
    rwa [map_sub,map_mul,he,zero_mul,sub_zero] at he'
  · rw [pow_zero]; exact one_dvd _
end Congruence
end Pressure
end Quartz71
end
end

/- QuartzMissPlant -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable {P Q : Panel} {D J f : Polynomial L} {b w m u n k S h E : ℕ}
  {A : Frame} {z : L}
def zp : Polynomial L →+* Panel := Polynomial.eval₂RingHom MvPolynomial.C zVar
@[simp] theorem zp_C (a : L) : zp (Polynomial.C a) = MvPolynomial.C a :=
  Polynomial.eval₂_C _ _
@[simp] theorem zp_X : zp Polynomial.X = zVar := Polynomial.eval₂_X ..
theorem zp_wt (v : Fin 4 → ℕ) (hv : v 3 = 0) (d : Polynomial L) :
    weightedTotalDegree v (zp d) = 0 := by
  induction d using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((wt_add ..).trans (by rw [hP,hQ,max_self]))
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,zp_C,zp_X]
    exact Nat.eq_zero_of_le_zero ((weightedTotalDegree_mul_le ..).trans
      ((Nat.add_le_add_left (weightedTotalDegree_pow_le ..) _).trans
        (by rw [weightedTotalDegree_C,wt_var,hv,mul_zero,zero_add])))
theorem zp_jdeg (d : Polynomial L) : jdeg (zp d) = 0 := zp_wt _ (by decide) _
theorem zp_degree (d : Polynomial L) : degreeOf 3 (zp d) ≤ d.natDegree := by
  conv_lhs => rw [d.as_sum_range_C_mul_X_pow,map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi => ?_)
  rw [map_mul,zp_C,map_pow,zp_X]
  refine (degreeOf_mul_le ..).trans ?_
  rw [degreeOf_C,zero_add]
  refine (degreeOf_pow_le ..).trans ?_
  rw [zVar,degreeOf_X_self,mul_one]
  exact Nat.le_of_lt_succ (mem_range.mp hi)
theorem insert_zp (f g : Polynomial L) (z : L) (d : Polynomial L) :
    insert f g z (zp d) = Polynomial.C (d.eval z) := by
  induction d using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ,Polynomial.eval_add,map_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,zp_C,zp_X,
      map_mul,map_pow,insert_C,insert_Z,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,map_mul,map_pow]
def liftAt (D J : Polynomial L) (b : ℕ) : Panel →ₗ[L] Panel :=
  (changeU (zp D*uVar+zp J)).toLinearMap.comp (pad (zp D) b)
theorem insert_liftAt (hu : degreeOf 0 Q ≤ b) (f : Polynomial L) (z : L)
    (d j : Polynomial L) :
    sample f z (liftAt d j b Q) =
    Polynomial.C (d.eval z)^b * insert (f + Polynomial.C (j.eval z / d.eval z))
      f.derivative z Q ∨ d.eval z = 0 := by
  by_cases hn : d.eval z = 0
  · exact Or.inr hn
  left
  change insert f f.derivative z (changeU _ (pad (zp d) b Q)) = _
  rw [insert_change,map_add,map_mul,insert_zp,insert_U,insert_zp]
  have he : Polynomial.C (d.eval z) * f + Polynomial.C (j.eval z) =
      sample (f + Polynomial.C (j.eval z / d.eval z)) z (zp d) *
        (f + Polynomial.C (j.eval z / d.eval z)) := by
    rw [sample,insert_zp,mul_add,← map_mul,mul_div_cancel₀ _ hn]
  rw [he,insert_pad (zp_jdeg _) hu,sample,insert_zp]
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissRoom -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable {P Q : Panel} {D J f : Polynomial L} {b w m u n k S h E : ℕ}
  {A : Frame} {z : L}
theorem mono_change (v : Fin 4 → ℕ) (hu : weightedTotalDegree v Q ≤ n + v 0)
    (d : Exp) (a : L) :
    weightedTotalDegree v (changeU Q (monomial d a)) ≤ d 0*n + Finsupp.weight v d := by
  apply wt_subst
  intro e he
  rw [support_monomial] at he
  split at he
  · exact (notMem_empty _ he).elim
  rw [mem_singleton.mp he]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ hu)
    (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 1))))
    (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 2))))
    (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 3)))).trans ?_
  rw [exp_weight,mul_add]
  omega
theorem lift_wt (v : Fin 4 → ℕ) (hd : weightedTotalDegree v (zp D) ≤ n)
    (hj : weightedTotalDegree v (zp J) ≤ n) (hu : degreeOf 0 Q ≤ b) :
    weightedTotalDegree v (liftAt D J b Q) ≤ b*n + weightedTotalDegree v Q := by
  have h₀ := Nat.eq_zero_of_le_zero ((degree0 _).trans (zp_jdeg D).le)
  have hl : weightedTotalDegree v (zp D*uVar+zp J) ≤ n + v 0 := by
    refine (wt_add ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_)
      (hj.trans (Nat.le_add_right ..)))
    exact Nat.add_le_add hd (le_of_eq (wt_var _ _))
  conv_lhs => rw [Q.as_sum,map_sum]
  apply wt_sum
  intro d h
  have hh := degreeOf_le_iff.mp hu d h
  change weightedTotalDegree v (changeU _ (pad _ b _)) ≤ _
  rw [pad_mono,map_mul,change_fixed _ (degree_free h₀ _)]
  refine (weightedTotalDegree_mul_le ..).trans ((Nat.add_le_add
    ((weightedTotalDegree_pow_le ..).trans (Nat.mul_le_mul_left _ hd))
    (mono_change v hl d (Q.coeff d))).trans ?_)
  rw [← add_assoc,← add_mul,Nat.sub_add_cancel hh]
  exact Nat.add_le_add_left (Finset.le_sup h) _
theorem lift_strip (hd : D.natDegree ≤ E) (hj : J.natDegree ≤ E)
    (hq : Q ∈ strip b w S) : liftAt D J b Q ∈ strip b w (S+b*E) := by
  by_cases hn : Q = 0
  · rw [hn,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨hu,hv,hz⟩ := strip_caps hq hn
  have h₀ := (degree0 Q).trans hu
  refine strip_of ?_ ?_ ?_
  · refine (lift_wt _ (zp_jdeg D).le (zp_jdeg J).le h₀).trans ?_
    rwa [mul_zero,zero_add]
  · rw [← weightedTotalDegree_piSingle]
    refine (lift_wt _ (zp_wt _ (by simp [Pi.single_apply]) D).le
      (zp_wt _ (by simp [Pi.single_apply]) J).le h₀).trans ?_
    rwa [mul_zero,zero_add,weightedTotalDegree_piSingle]
  · rw [← weightedTotalDegree_piSingle]
    refine (lift_wt _ (D := D) (J := J) (n := E) ?_ ?_ h₀).trans_lt ?_
    · rw [weightedTotalDegree_piSingle]
      exact (zp_degree D).trans hd
    · rw [weightedTotalDegree_piSingle]
      exact (zp_degree J).trans hj
    · rw [weightedTotalDegree_piSingle,add_comm]
      exact Nat.add_lt_add_right hz _
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissContact -/
section
set_option profiler true
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable {P Q : Panel} {D J f : Polynomial L} {b w m u n k S h E : ℕ}
  {A : Frame} {z : L}
def origin : Frame := ⟨0,0,0⟩
theorem shift_origin (P : Panel) : origin.shift P = scale P := by
  have he : origin.shift = scale := by
    ext i : 1
    fin_cases i <;> simp [origin,Frame.center,Frame.fromHere,uVar,xVar,vVar,zVar]
  rw [he]
theorem origin_contact (hf : f.eval 0 = 0) (hp : xVar^m ∣ scale Q) (z : L) :
    Polynomial.X^m ∣ sample f z Q := by
  have hh : origin.hit f z := by simp [origin,Frame.hit,Frame.c,hf]
  simpa [origin] using origin.contact_at hh (show xVar^m ∣ origin.shift Q by rwa [shift_origin])
theorem lift_contact (hu : degreeOf 0 Q ≤ b) (hd : D.eval z ≠ 0)
    (hf : D.eval z * f.eval 0 = J.eval z)
    (hp : xVar^m ∣ scale (liftAt D J b Q)) :
    Polynomial.X^m ∣ sample f z Q := by
  let g := f - Polynomial.C (f.eval 0)
  have hg : g.eval 0 = 0 := by rw [show g = f - Polynomial.C (f.eval 0) from rfl,Polynomial.eval_sub,Polynomial.eval_C,sub_self]
  have he := (insert_liftAt hu g z D J).resolve_right hd
  have hz : J.eval z / D.eval z = f.eval 0 := (div_eq_iff hd).mpr
    (hf.symm.trans (mul_comm ..))
  have hv : g.derivative = f.derivative := by rw [show g = f - Polynomial.C (f.eval 0) from rfl,map_sub,Polynomial.derivative_C,sub_zero]
  rw [hz,show g + Polynomial.C (f.eval 0) = f from sub_add_cancel ..,hv] at he
  have hh := origin_contact hg hp z
  rw [he] at hh
  have hs : IsUnit (Polynomial.C (D.eval z)^b) :=
    ((isUnit_iff_ne_zero.mpr hd).map Polynomial.C).pow _
  exact (hs.dvd_mul_left).mp hh
def targetPoly (A : Frame) (P : Panel) (b : ℕ) : Panel →ₗ[L] Panel :=
  (liftAt (top (A.move P)) (line (A.move P)) b).comp A.move.toLinearMap
theorem miss_contact (hu : jdeg Q ≤ b) (h : Ready (A.move P)) (hs : sample f z P = 0)
    (hm : ¬A.hit f z) (hd : (top (A.move P)).eval z ≠ 0)
    (hp : xVar^m ∣ scale (targetPoly A P b Q)) :
    (Polynomial.X - Polynomial.C A.α)^m ∣ sample f z Q := by
  apply remove_taylor
  rw [← moved]
  exact lift_contact (J := line (A.move P)) (Q := A.move Q) (f := delta A f z)
    ((degree0 _).trans ((A.move_jdeg _).trans hu)) hd
    (by rw [delta_zero]; exact residual_root h hs hm) hp
theorem target_room (he : degreeOf 3 P + 4 ≤ E) (hu : jdeg P ≤ 4)
    (hq : Q ∈ strip b w S) (A : Frame) :
    targetPoly A P b Q ∈ strip b w (S+b+b*E) := by
  have hz := (A.move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
  exact lift_strip (D := top (A.move P)) (J := line (A.move P))
    ((Apex.face_degree _ 4 0 0).trans hz) ((Apex.face_degree _ 2 1 1).trans hz)
    (A.move_strip hq)
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissGate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable {P Q : Panel} {b w m u n k S h E r μ ν : ℕ}
    {A : I → Frame} {z : L} {q : I → ℕ}
def alt (n t : ℕ) := if n = 4 then t else 0
def quartic (q : I → ℕ) := (univ.filter fun i => q i = 4).card
theorem count_four (q : I → ℕ) : quartic q + cnt q 5 = cnt q 4 := by
  unfold quartic cnt
  rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> omega
abbrev Report (q : I → ℕ) (b w S m : ℕ) := (i : I) → hub b w S (alt (q i) m)
instance (q : I → ℕ) (b w S m : ℕ) : Module.Finite L (Report q b w S m) := by
  unfold Report
  infer_instance
theorem area_zero (b w : ℕ) : area b w 0 = 0 :=
  Nat.eq_zero_of_le_zero ((area_bound ..).trans (by rw [mul_zero,mul_zero]))
theorem report_cap (q : I → ℕ) (b w S m : ℕ) :
    finrank L (Report q b w S m) ≤ S*(quartic q * area b w m) := by
  let _ : ∀ i : I, Module.Free L (hub b w S (alt (q i) m)) := fun i => inferInstance
  rw [finrank_pi_fintype]
  refine (sum_le_sum (s := univ) fun i _ => hub_rank b w S (alt (q i) m)).trans ?_
  rw [← mul_sum]
  apply Nat.mul_le_mul_left
  have ht (i : I) : area b w (alt (q i) m) = if q i = 4 then area b w m else 0 := by
    unfold alt
    split
    · rfl
    · exact area_zero ..
  simp only [ht,← sum_filter,sum_const,smul_eq_mul,quartic,le_refl]
def gate (A : I → Frame) (q : I → ℕ) (he : degreeOf 3 P + 4 ≤ E)
    (hu : jdeg P ≤ 4) (b w S h m : ℕ) :
    box b w S h →ₗ[L] Report q b w (S+b+b*E) m :=
  LinearMap.pi fun i =>
    ((trim (alt (q i) m)).comp (scale.toLinearMap.comp
      ((targetPoly (A i) P b).comp (box b w S h).subtype))).codRestrict _
      fun Q => scale_room (target_room he hu (box_strip Q.property) (A i)) _
theorem gate_zero {he : degreeOf 3 P + 4 ≤ E} {hu : jdeg P ≤ 4}
    {Q : box b w S h} (hz : gate A q he hu b w S h m Q = 0) (i : I) :
    xVar^(alt (q i) m) ∣ scale (targetPoly (A i) P b Q.val) :=
  trim_zero.mp (congrArg Subtype.val (congrFun hz i))
end Miss
end Pressure
end Quartz71
end
end
end Twice
