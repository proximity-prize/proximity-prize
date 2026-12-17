import ProximityPrize.SubmissionLower.HigherCurve
import ProximityPrize.SubmissionLower.Jet4_SymbolicPower

/-! A two-direction test below the usual 2p local threshold. Restricted
Taylor coefficients suffice for membership in the Frobenius ideal.
The lifting argument follows HigherCurve.local_mem_pow_of_hasse_gen,
and descent follows Jet4_SymbolicPower. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace Fro95
open Koala6977.HigherDetect
open Koala6978.Jet4.AlgGeo
open MvPolynomial
noncomputable section
private theorem local_mem_frob {k A:Type*} [Field k] [CommRing A]
    [Algebra k A] [IsLocalRing A] [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)]
    {n:ℕ} (loc:MvPolynomial (Fin n) k →ₐ[k] A) (F:MvPolynomial (Fin n) k) (p d:ℕ) (hp:0<p)
    (bnd:IsLocalRing.maximalIdeal A ^ d ≤ frobeniusIdeal (IsLocalRing.maximalIdeal A) p)
    (h: ∀ α:Fin n →₀ ℕ,(∀i,α i<p) → loc (H α F) ∈ IsLocalRing.maximalIdeal A) :
    loc F ∈ frobeniusIdeal (IsLocalRing.maximalIdeal A) p:=by
  classical
  let m:=IsLocalRing.maximalIdeal A
  have hm:frobeniusIdeal m p ≤ m:=by
    apply Ideal.span_le.mpr
    rintro y ⟨x,hx,rfl⟩
    exact Ideal.pow_mem_of_mem m hx p hp
  let ρ: (A ⧸ frobeniusIdeal m p) →ₐ[k] IsLocalRing.ResidueField A:=Ideal.Quotient.factorₐ k hm
  have hρ:Function.Surjective ρ:=Ideal.Quotient.factor_surjective hm
  have hJ:RingHom.ker ρ.toRingHom ^ d = ⊥ :=by
    change (RingHom.ker (Ideal.Quotient.factor hm)) ^ d = ⊥
    rw [Ideal.Quotient.factor_ker,← Ideal.map_pow]
    refine le_bot_iff.mp ?_
    exact (Ideal.map_mono bnd).trans_eq (Ideal.map_quotient_self _)
  let φ:= (Ideal.Quotient.mkₐ k (frobeniusIdeal m p)).comp loc
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  let J:=RingHom.ker ρ.toRingHom
  have hnil:IsNilpotent J:= ⟨d,hJ⟩
  let s:=Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k (IsLocalRing.ResidueField A)) ρ hρ hnil
  have hs (x:IsLocalRing.ResidueField A):ρ (s x) = x:=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k _) ρ hρ hnil x
  let r:=ρ.comp φ
  let t (i:Fin n):A ⧸ frobeniusIdeal m p:=φ (MvPolynomial.X i) - s (r (MvPolynomial.X i))
  have ht (i:Fin n):t i ∈ J:=by
    change ρ (φ (MvPolynomial.X i) - s (r (MvPolynomial.X i))) = 0
    rw [map_sub,hs]
    exact sub_self (r (MvPolynomial.X i))
  have htp (i:Fin n):t i ^ p=0:=by
    obtain ⟨y,hy⟩:=Ideal.Quotient.mk_surjective (t i)
    have hmy:y∈m:=by
      have hy':ρ (Ideal.Quotient.mk _ y) = 0:=by rw [hy];exact ht i
      exact Ideal.Quotient.eq_zero_iff_mem.mp hy'
    rw [←hy,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (pow_mem_frobeniusIdeal hmy _)
  let ev:MvPolynomial (Fin n) (MvPolynomial (Fin n) k) →+* A ⧸ frobeniusIdeal m p:=
    MvPolynomial.eval₂Hom (s.toRingHom.comp r.toRingHom) t
  have heval:ev.comp (shift (n:=n) (K:=k)).toRingHom = φ.toRingHom:=by
    apply MvPolynomial.ringHom_ext
    · intro c
      change ev (shift (n:=n) (K:=k) (MvPolynomial.C c)) = φ (MvPolynomial.C c)
      have htc:shift (n:=n) (K:=k) (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c):=by
        simp [shift]
      rw [htc]
      simp only [ev,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
      rw [← MvPolynomial.algebraMap_eq,r.commutes,s.commutes,φ.commutes]
    · intro i; simp [ev,shift,t]
  have hzero:ev (shift (n:=n) (K:=k) F) = 0:=by
    conv_lhs => rw [MvPolynomial.as_sum (shift (n:=n) (K:=k) F),map_sum]
    apply Finset.sum_eq_zero
    intro α _
    have he:ev (MvPolynomial.monomial α ((shift (n:=n) (K:=k) F).coeff α)) =
        s (r ((shift (n:=n) (K:=k) F).coeff α)) * (α.prod fun i c => t i ^ c):=
      MvPolynomial.eval₂Hom_monomial _ _ _ _
    rw [he]
    by_cases hα: (∀i,α i<p)
    · have hr:r (H α F) = 0:=Ideal.Quotient.eq_zero_iff_mem.mpr (h α hα)
      change s (r (H α F)) * _ = 0
      rw [hr,map_zero,zero_mul]
    · have hprod0: (α.prod fun i c => t i ^ c) = 0:=by
        push Not at hα
        obtain ⟨i,hi⟩:=hα
        apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (show α i≠0 by omega))
        change t i ^ (α i) = 0
        rw [←Nat.sub_add_cancel hi,pow_add,htp,mul_zero]
      rw [hprod0,mul_zero]
  exact (RingHom.congr_fun heval F).symm.trans hzero

theorem frob_of_hasse {n : ℕ} {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ)
    {P : Ideal (MvPolynomial (Fin n) k)} [P.IsPrime] {h : ℕ} (hh : 1 ≤ h) (hht : P.height ≤ h)
    {f : MvPolynomial (Fin n) k}
    (hs : Algebra.FormallySmooth k (IsLocalRing.ResidueField (Localization.AtPrime P)))
    (hf : ∀ α:Fin n →₀ ℕ, (∀i,α i<p^e) → H α f ∈ P) :
    f ∈ frobeniusIdeal P (p ^ e) := by
  have hq : 1 ≤ p ^ e := Nat.one_le_pow e p (Fact.out : p.Prime).pos
  obtain ⟨d, hd, x, hx⟩ := exists_generators_maximalIdeal_of_height_le P hht
  have hle := pow_le_frobeniusIdeal_of_span_fin hd hh hq hx
  have hf_frob : algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P) f ∈
      frobeniusIdeal (IsLocalRing.maximalIdeal (Localization.AtPrime P)) (p ^ e) :=
    local_mem_frob (IsScalarTower.toAlgHom k _ (Localization.AtPrime P)) f _ _ hq hle
      (fun i hi => (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P _).mpr (hf i hi))
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P)] at hf_frob
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P)) :=
    IsLocalization.injective (Localization.AtPrime P)
      (le_nonZeroDivisors_of_noZeroDivisors fun h0 =>
        (Ideal.mem_primeCompl_iff.mp h0) P.zero_mem)
  have _ : CharP (MvPolynomial (Fin n) k) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective (R := k) (σ := Fin n)) p
  have _ : CharP (Localization.AtPrime P) p :=
    charP_of_injective_algebraMap hinj p
  rw [frobeniusIdeal_map_eq_of_charP p (algebraMap _ (Localization.AtPrime P)) P e] at hf_frob
  rw [IsLocalization.mem_map_algebraMap_iff P.primeCompl] at hf_frob
  obtain ⟨⟨⟨g, hg⟩, s⟩, hsg⟩ := hf_frob
  have heq : (s : MvPolynomial (Fin n) k) * f = g := by
    apply hinj
    rw [map_mul]
    simpa [mul_comm] using hsg
  exact frobeniusIdeal_isPrimary p e s.2 (heq.symm ▸ hg)

end
end Fro95
