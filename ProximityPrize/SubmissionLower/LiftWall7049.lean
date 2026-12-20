import ProximityPrize.SubmissionLower.LiftLength7049

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049.Lift

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open Koala7000.Bezout3Cap (DimLE4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Five
open Koala7044.Seed
open scoped Classical BigOperators ENat

noncomputable section

local instance ringLiftWall7049 : CommRing Poly5 := inferInstance

abbrev sheet (S : Ideal Poly4) := (locus (powZ p7000) S).map (pack BaseField)

variable {p q : Jets5} {W : Ideal Jets5} {S : Ideal Poly4}

lemma sheet_prime (hs : S.IsPrime) : (sheet S).IsPrime := by
  have := locus_prime hs (powZ p7000)
  exact Ideal.map_isPrime_of_equiv (pack BaseField)

lemma sheet_mem {H : Poly5} : (pack BaseField H ∈ sheet S) ↔
    Polynomial.eval (powZ p7000) H ∈ S := by rw [sheet,mem_pack,mem_locus]

structure Branch (p q : Jets5) (W : Ideal Jets5) : Prop where
  hp : Irreducible p
  hq : ¬ p ∣ q
  hw : (wall p q).IsMinimalPrime W
  small : p.totalDegree * q.totalDegree < p7000
  pa : pderiv 4 p = 0
  qa : pderiv 3 q = 0
  pz : pderiv 3 p ∉ W
  qv : pderiv 4 q ∉ W
  pe : pderiv 2 p ∉ W
  qe : pderiv 2 q ∉ W

lemma choose_branch (hs : S.IsPrime)
    (hp : Irreducible p) (hq : ¬ p ∣ q)
    (hps : p ∈ sheet S) (hqs : q ∈ sheet S)
    (hn : p.totalDegree * q.totalDegree < p7000)
    (hpa : pderiv 4 p = 0) (hqa : pderiv 3 q = 0)
    (hpz : pderiv 3 p ∉ sheet S) (hqv : pderiv 4 q ∉ sheet S)
    (hpe : pderiv 2 p ∉ sheet S) (hqe : pderiv 2 q ∉ sheet S) :
    ∃ W ≤ sheet S, Branch p q W := by
  have := sheet_prime hs
  have hle : wall p q ≤ sheet S := sup_le
    ((Ideal.span_singleton_le_iff_mem _).mpr hps) ((Ideal.span_singleton_le_iff_mem _).mpr hqs)
  obtain ⟨W,hw,hle⟩ := Ideal.exists_minimalPrimes_le hle
  exact ⟨W,hle,hp,hq,hw,hn,hpa,hqa,fun h => hpz (hle h),fun h => hqv (hle h),fun h => hpe (hle h),fun h => hqe (hle h)⟩

lemma Branch.rise (b : Branch p q W) (hs : S.IsPrime) (hd : d4 S = 2) (hf : FreeYZ S)
    (hle : W ≤ sheet S) {H : Jets5}
    (hn : p.totalDegree * q.totalDegree * H.totalDegree < p7000) (hh : H ∈ sheet S) :
    H ∈ W := by
  by_contra he
  have hps := sheet_prime hs
  have hsub : W ⊔ Ideal.span {H} ≤ sheet S := sup_le hle ((Ideal.span_singleton_le_iff_mem _).mpr hh)
  have hdim : (affineHilbertPolynomial (sheet S)).natDegree = 2 :=
    (locus_dim _ _).trans hd
  have hm : (W ⊔ Ideal.span {H}).IsMinimalPrime (sheet S) := by
    refine ⟨⟨hps,hsub⟩,fun U hu hu' => ?_⟩
    intro r hr
    by_contra hr'
    have heU : (affineHilbertPolynomial U).natDegree ≤ 2 := by
      apply le_trans (natDegree_affineHilbertPolynomial_le_of_le hu.2)
      have h := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
        b.hw.isPrime he le_rfl).1
      rw [wall_dim b.hp b.hq b.hw] at h
      exact h
    have hsub' : U ⊔ Ideal.span {r} ≤ sheet S := sup_le hu' ((Ideal.span_singleton_le_iff_mem _).mpr hr)
    have hdrop := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hu.1 hr' le_rfl).1
    have h := natDegree_affineHilbertPolynomial_le_of_le hsub'
    omega
  have h0 : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime b.hp.ne_zero).mpr b.hp.prime
  have hh' := degree_cut h0 (show q ∉ Ideal.span {p} by simpa only [Ideal.mem_span_singleton] using b.hq) b.hw
  rw [affineDegree_span_singleton b.hp.ne_zero] at hh'
  have h := (graph_floor (by decide : 1 < p7000) hs hd hf).trans
    ((degree_cut b.hw.isPrime he hm).trans (mul_le_mul_of_nonneg_right hh' (by positivity)))
  exact (not_le_of_gt hn) (by exact_mod_cast h)

def follow (p q : Jets5) (i : Fin 5) : Derivation BaseField Jets5 Jets5 :=
  (pderiv 3 p * pderiv 4 q) • (pderiv i : Derivation BaseField Jets5 Jets5) -
  (pderiv i p * pderiv 4 q) • (pderiv 3 : Derivation BaseField Jets5 Jets5) -
  (pderiv i q * pderiv 3 p) • (pderiv 4 : Derivation BaseField Jets5 Jets5)

lemma follow_eq (p q : Jets5) (i : Fin 5) (f : Jets5) :
    follow p q i f = pderiv 3 p * pderiv 4 q * pderiv i f -
      pderiv i p * pderiv 4 q * pderiv 3 f -
      pderiv i q * pderiv 3 p * pderiv 4 f := by simp [follow]

lemma Branch.stable (b : Branch p q W) (i : Fin 5) {f : Jets5} (h : f ∈ W) : follow p q i f ∈ W := by
  refine stable_wall b.hp b.hq b.hw b.small _ ?_ ?_ h
  · rw [follow_eq,b.pa];ring
  · rw [follow_eq,b.qa];ring

lemma Branch.step (b : Branch p q W) (i : Fin 5) {f : Jets5} (h : f ∈ W)
    (hz : pderiv 3 f ∈ W) (hv : pderiv 4 f ∈ W) : pderiv i f ∈ W := by
  have hx := b.stable i h
  rw [follow_eq] at hx
  have h1 := (W.sub_mem_iff_left (W.mul_mem_left _ hv)).mp hx
  have h2 := (W.sub_mem_iff_left (W.mul_mem_left _ hz)).mp h1
  exact (b.hw.isPrime.mem_or_mem h2).resolve_left
    (fun h0 => b.qv ((b.hw.isPrime.mem_or_mem h0).resolve_left b.pz))

lemma Branch.extend (b : Branch p q W) {f : Jets5} (h : f ∈ W)
    (he : pderiv 2 f = 0) (hv : pderiv 4 f ∈ W) : pderiv 3 f ∈ W := by
  have hx := b.stable 2 h
  rw [follow_eq,he,mul_zero,zero_sub] at hx
  have h1 := W.neg_mem ((W.sub_mem_iff_left (W.mul_mem_left _ hv)).mp hx)
  rw [neg_neg] at h1
  exact (b.hw.isPrime.mem_or_mem h1).resolve_left
    (fun h0 => b.qv ((b.hw.isPrime.mem_or_mem h0).resolve_left b.pe))


lemma Branch.extendV (b : Branch p q W) {f : Jets5} (h : f ∈ W)
    (he : pderiv 2 f = 0) (hz : pderiv 3 f ∈ W) : pderiv 4 f ∈ W := by
  have hx := b.stable 2 h
  rw [follow_eq,he,mul_zero,zero_sub] at hx
  have h1 := (W.sub_mem_iff_right (W.neg_mem (W.mul_mem_left _ hz))).mp hx
  exact (b.hw.isPrime.mem_or_mem h1).resolve_left
    (fun h0 => b.pz ((b.hw.isPrime.mem_or_mem h0).resolve_left b.qe))


end
end Koala7049.Lift
