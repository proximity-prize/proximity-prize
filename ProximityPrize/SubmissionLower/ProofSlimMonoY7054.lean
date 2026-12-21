import ProximityPrize.SubmissionLower.ProofSlimCut7054
import ProximityPrize.SubmissionLower.ProofRectRankAt7054

set_option autoImplicit false
set_option Elab.async false

section SlimMonoY7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)

variable {c e : Cap4} {P I : Ideal Poly3Z} {f g r : Poly3Z} {n : ℕ}

variable {a t : ℕ}

lemma only_Y (hf : f ∈ room (box a 0)) (m : Fin 3 →₀ ℕ) (hm : m ∈ f.support) :
    m 0 ≤ a ∧ m 1 = 0 ∧ m 2 = 0 := by
  have h := room_iff.mp hf m hm
  simp only [exps, box, Support4Cap3, Set.mem_setOf_eq] at h
  omega

lemma rem_Y (hf : f ∈ room (box a 0)) (hf0 : f ≠ 0)
    (U : Submodule RatZ Poly3Z) (hU : room (box (a+t) t) ≤ U)
    (hu : ∀ x, x * f ∈ U) (m : Fin 3 →₀ ℕ) (hm : m 1 + 2 * m 2 ≤ t) (b : RatZ) :
    monomial m b ∈ U := by
  classical
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image _ (fun q : Fin 3 →₀ ℕ => q 0)
    (support_nonempty.mpr hf0)
  obtain ⟨hpa,hp1,hp2⟩ := only_Y hf p hp
  induction m using WellFounded.induction (measure (fun q : Fin 3 →₀ ℕ => q 0)).wf generalizing b with
  | h m ih =>
    by_cases ha : m 0 < a
    · apply hU
      apply room_iff.mpr
      intro q hq
      have he := Finset.mem_singleton.mp (support_monomial_subset hq)
      subst q
      simp only [exps,box,Support4Cap3,Set.mem_setOf_eq]
      omega
    have hpm : p ≤ m := by
      intro i
      fin_cases i <;> simp <;> omega
    let u := monomial (m - p) (b / f.coeff p)
    have hsum : ∑ q ∈ f.support, u * monomial q (f.coeff q) ∈ U := by
      rw [← Finset.mul_sum, ← as_sum f]
      exact hu u
    rw [← Finset.add_sum_erase _ _ hp] at hsum
    have hlead : u * monomial p (f.coeff p) = monomial m b := by
      unfold u
      rw [monomial_mul,tsub_add_cancel_of_le hpm,div_mul_cancel₀ _ (mem_support_iff.mp hp)]
    rw [hlead] at hsum
    have htail : ∑ q ∈ f.support.erase p, u * monomial q (f.coeff q) ∈ U := by
      apply U.sum_mem
      intro q hq
      obtain ⟨hne,hq'⟩ := Finset.mem_erase.mp hq
      obtain ⟨_,hq1,hq2⟩ := only_Y hf q hq'
      have hlt : q 0 < p 0 := lt_of_le_of_ne (hmax q hq') (by
        intro he
        apply hne
        ext i
        fin_cases i <;> simp <;> omega)
      unfold u
      rw [monomial_mul]
      apply ih
      · change (m - p + q) 0 < m 0
        rw [Finsupp.add_apply,Finsupp.tsub_apply]
        omega
      · simp only [Finsupp.add_apply,Finsupp.tsub_apply]
        omega
    simpa using U.sub_mem hsum htail

end Slim

end
end Koala7054

end SlimMonoY7054

section SlimShrinkY7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)

variable {c e : Cap4} {P I : Ideal Poly3Z} {f g r : Poly3Z} {n : ℕ}

variable {a t : ℕ}

theorem Cover.small_Y (h : Cover c P) (ht : c.2.2.2 ≤ t)
    (hf : f ∈ rows (box a 0) P) (hf0 : f ≠ 0) : Cover (box (a+t) t) P := by
  classical
  intro Q hq hlt
  by_cases hqf : f ∈ Q
  · obtain ⟨g,hg,hgq⟩ := h Q hq hlt
    let U : Submodule RatZ Poly3Z :=
      room (box (a+t) t) ⊔ (Ideal.span {f} : Ideal Poly3Z).restrictScalars RatZ
    have hgU : g ∈ U := by
      rw [as_sum g]
      apply U.sum_mem
      intro m hm
      apply rem_Y hf.1 hf0 U le_sup_left
      · intro b
        refine Submodule.mem_sup_right ?_
        exact (Ideal.span {f} : Ideal Poly3Z).mul_mem_left b (Ideal.subset_span rfl)
      · exact (room_iff.mp hg.1 m hm).2.2.1.trans ht
    obtain ⟨g',hg',v,hv,he⟩ := Submodule.mem_sup.mp hgU
    have hqv : v ∈ Q := (Ideal.span_singleton_le_iff_mem Q).mpr hqf hv
    have hpg : g' ∈ P := by
      have hs : g' + v ∈ P := he.symm ▸ (show g ∈ P from hg.2)
      simpa using P.sub_mem hs (hlt.le hqv)
    exact ⟨g',⟨hg',hpg⟩,fun hh => hgq (he ▸ Q.add_mem hh hqv)⟩
  · refine ⟨f,⟨room_le ?_ hf.1,hf.2⟩,hqf⟩
    simp [leCap4,box]

end Slim

end
end Koala7054

end SlimShrinkY7054

section SlimShorten7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)

variable {c e : Cap4} {P I : Ideal Poly3Z} {f g r : Poly3Z} {n : ℕ}


structure Shorten (c L : Cap4) (n : ℕ) where
  i : ℕ
  j : ℕ
  d : ℕ
  w : ℕ
  a : ℕ
  t : ℕ
  hc : Chamber4 c
  ht : c.2.2.2 ≤ t
  hij : j ≤ i
  hd : w + a + 1 ≤ d
  h₁ : n < count (box i j)
  h₂ : n + max (count (box (d-a-1) w)) (count (box d (w-1))) < count (box d w)
  hsum : leCap4 (addCap4 (addCap4 (box i j) (box d w)) c) (addCap4 L (3,2,1,3))
  hsum' : leCap4 (addCap4 (addCap4 (box a 0) (box (a+t) t)) (box (a+t) t))
    (addCap4 L (3,2,1,3))

theorem Shorten.fit {L : Cap4} (ρ : Shorten c L n) : Rect.Ladder.Fit c L n := by
  apply Rect.Ladder.Fit.of
  intro P hp hfin hn h
  obtain ⟨v,hv,hv0⟩ := first_row (chamber_box ρ.hij) (lt_of_le_of_lt hn ρ.h₁)
  obtain ⟨f,hf,hfp,hfv⟩ := prime_part hp hv.2 hv0
  by_cases hs : f ∈ room (box ρ.a 0)
  · have hc' := h.small_Y ρ.ht (f := f) (a := ρ.a) ⟨hs,hfp⟩ hf.ne_zero
    obtain ⟨b,hb,h₂⟩ := (bound.start hf.ne_zero).step hc'
    obtain ⟨q,hq,h₃⟩ := h₂.step hc'
    exact combine (chamber_box (Nat.zero_le _)) (chamber_box (by omega)) (chamber_box (by omega))
      ρ.hsum' ⟨f,hs,b,hb.1,q,hq.1,finish hfp hb.2 hq.2 hp h₃⟩
  · obtain ⟨b,hb,hnb⟩ := another (P := P) hf hs ρ.hd
      (lt_of_le_of_lt (Nat.add_le_add_right hn _) ρ.h₂)
    obtain ⟨q,hq,hend⟩ := (pair_bound hf hnb).step h
    exact combine (chamber_box ρ.hij) (chamber_box (by have := ρ.hd; omega)) ρ.hc ρ.hsum
      ⟨f,box_dvd hv.1 hv0 hfv,b,hb.1,q,hq.1,finish hfp hb.2 hq.2 hp hend⟩

end Slim

end
end Koala7054

end SlimShorten7054
