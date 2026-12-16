import ProximityPrize.SubmissionLower.Proof04
import ProximityPrize.SubmissionLower.LocalRingGlue
import ProximityPrize.SubmissionLower.Port79_24
import Mathlib.Tactic.LinearCombination

/-! A linear graph on the separant open. Clearing the last variable
works before passing to the coefficient field. The localization formula
also applies after adding further equations to the original pair. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Graph87 : ContactRegime87 := {tier := 0}

namespace Koala6979.Link24
noncomputable section

open Part23 MvPolynomial
open Proof04 (up graphEq sat sat_le le_sat mem_sat)
open Koala6978.Jet4.AlgGeo (cycleLength cycleLength_self cycleWeight)
open scoped Classical ENat

section Clearing
variable {R:Type*} [CommRing R] {n:ℕ}

abbrev inc:MvPolynomial (Fin n) R →+* MvPolynomial (Fin (n+1)) R:=
  (rename Fin.castSucc).toRingHom

/-- Polynomial division with no inversion. In particular, if the
input is physical then the three outputs are physical too. -/
theorem clear_last (a c:MvPolynomial (Fin n) R)
    (x:MvPolynomial (Fin (n+1)) R) :
    ∃ (m:ℕ) (u:MvPolynomial (Fin n) R) (z:MvPolynomial (Fin (n+1)) R),
      inc c ^ m * x = inc u + (inc a + inc c * MvPolynomial.X (Fin.last n)) * z:=by
  induction x using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0,C r,0,?_⟩
    simp [inc]
  | add x y hx hy =>
    obtain ⟨i,u,z,hu⟩:=hx
    obtain ⟨j,v,w,hv⟩:=hy
    refine ⟨i+j,c^j*u+c^i*v,inc c^j*z+inc c^i*w,?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,pow_add]
    linear_combination inc c ^ j * hu + inc c ^ i * hv
  | mul_X x i hx =>
    obtain ⟨m,u,z,he⟩:=hx
    induction i using Fin.lastCases
    · refine ⟨m+1,-(a*u),inc c*z*MvPolynomial.X (Fin.last n)+inc u,?_⟩
      rw [map_neg,map_mul,pow_succ]
      linear_combination inc c * MvPolynomial.X (Fin.last n) * he
    · rename_i j
      refine ⟨m,u*MvPolynomial.X j,z*MvPolynomial.X j.castSucc,?_⟩
      rw [map_mul,show inc (MvPolynomial.X j:MvPolynomial (Fin n) R) = MvPolynomial.X j.castSucc from
        rename_X _ _,← mul_assoc,he]
      ring

end Clearing

section Graph
variable {k:Type*} [Field k] {n:ℕ} {f a c:Jets k n}

def graph (f a c:Jets k n):=sat (up c) (pairIdeal (up f) (graphEq a c))

/-- The substituted quotient determines the entire saturated ideal.
The reverse inclusion uses only polynomial division and contraction. -/
theorem graph_spec (a:Jets k n) (hf:Prime f) (hc:c ∉ Ideal.span {f}) :
    (graph f a c).IsPrime ∧ ∀ u:Jets k n,up u ∈ graph f a c ↔ u ∈ Ideal.span {f}:=by
  let L:=Localization.Away c
  let j:=algebraMap (Jets k n) L
  let z:L:= -(j a) * IsLocalization.Away.invSelf c
  let e:Jets k (n+1) →+* L:=
    eval₂Hom (j.comp C) (Fin.lastCases z (fun i => j (MvPolynomial.X i)))
  have eu (u:Jets k n):e (up u) = j u:=by
    have he:e.comp up = j:=by
      apply MvPolynomial.ringHom_ext
      · intro t
        simp [e,up]
      · intro i
        simp [e,up]
    exact RingHom.congr_fun he u
  have ex:e (MvPolynomial.X (Fin.last n)) = z:=by
    dsimp only [e]
    rw [eval₂Hom_X',Fin.lastCases_last]
  have eg:e (graphEq a c) = 0:=by
    have hj:j c * IsLocalization.Away.invSelf c = 1:=
      IsLocalization.Away.mul_invSelf c
    rw [graphEq,map_add,map_mul,eu,eu,ex]
    dsimp only [z]
    rw [mul_left_comm (j c),hj,mul_one,add_neg_cancel]
  have hp:= (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  let T:= (Ideal.span {f}).map j
  let P:=T.comap e
  have prime:P.IsPrime:= (Proof04.prime_away hp hc).comap e
  have base (u:Jets k n):up u ∈ P ↔ u ∈ Ideal.span {f}:=by
    change e (up u) ∈ T ↔ _
    rw [eu]
    exact ⟨fun h => sat_le hp hc (le_refl (Ideal.span {f})) h,Ideal.mem_map_of_mem j⟩
  let I:=pairIdeal (up f) (graphEq a c)
  have eq:graph f a c = P:=by
    have hg:graphEq a c ∈ P:=show e (graphEq a c) ∈ T from eg.symm ▸ T.zero_mem
    refine le_antisymm (sat_le prime (mt (base c).mp hc) (sup_le
      ((Ideal.span_singleton_le_iff_mem _).mpr ((base f).mpr (Ideal.mem_span_singleton_self _)))
      ((Ideal.span_singleton_le_iff_mem _).mpr hg))) ?_
    intro x hx
    obtain ⟨m,u,w,hw⟩:=clear_last a c x
    change up c ^ m * x = up u + graphEq a c * w at hw
    have hu:up u ∈ P:= (P.add_mem_iff_left (P.mul_mem_right w hg)).mp
      (by rw [← hw]; exact P.mul_mem_left _ hx)
    have hd:=Ideal.mem_span_singleton.mp ((base u).mp hu)
    have h₁:up u ∈ I:=Ideal.mem_sup_left
      (Ideal.mem_span_singleton.mpr (map_dvd up hd))
    refine mem_sat.mpr ⟨m,?_⟩
    rw [hw]
    exact I.add_mem h₁ (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
  rw [eq]
  exact ⟨prime,base⟩

theorem graph_min (a:Jets k n) (hf:Prime f) (hc:c ∉ Ideal.span {f}) :
    (pairIdeal (up f) (graphEq a c)).IsMinimalPrime (graph f a c) ∧
      up c ∉ graph f a c:=by
  obtain ⟨hp,base⟩:=graph_spec a hf hc
  have hd:=mt (base c).mp hc
  exact ⟨(Proof04.minimal_sat hd).mp ⟨⟨hp,le_rfl⟩,fun _ h _ => h.2⟩,hd⟩

theorem graph_unique {P:Ideal (Jets k (n+1))}
    (hf:Prime f) (hc:c ∉ Ideal.span {f})
    (h: (pairIdeal (up f) (graphEq a c)).IsMinimalPrime P) (hd:up c ∉ P) :
    P = graph f a c:=by
  have sub:graph f a c ≤ P:=sat_le h.isPrime hd h.le
  exact le_antisymm (h.2 ⟨(graph_spec a hf hc).1,le_sat _ _⟩ sub) sub

/-- No relation in the first n jets survives on a graph of a row
depending on jet n. This statement is over the full coefficient field. -/
theorem free_coordinates {F A D:Jets k (n+1)} (hf:Prime F)
    (hd:D ∉ Ideal.span {F}) (ht:0 < F.degreeOf (Fin.last n))
    (u:Jets k n) (hu:up (up u) ∈ graph F A D):u = 0:=by
  by_contra ne
  have h:=weightedTotalDegree_le_of_dvd (Pi.single (Fin.last n) 1:Fin (n+1) → ℕ)
    (Ideal.mem_span_singleton.mp (((graph_spec A hf hd).2 _).mp hu)) (Proof04.up_ne ne)
  rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle,Proof04.deg_up] at h
  exact ht.not_ge h

end Graph

section Length
variable {R:Type*} [CommRing R] {I P B:Ideal R} {d:R}

/-- On this open one may replace the parent by its saturation even
when the new cut has embedded or extraneous components. -/
theorem local_sup (hb:B.IsPrime) (hd:d ∉ B) (I J:Ideal R) :
    Part24.lengthAt (I ⊔ J) ⟨B,hb⟩ = Part24.lengthAt (sat d I ⊔ J) ⟨B,hb⟩:=by
  letI:=hb
  let L:=Localization.AtPrime B
  let j:=algebraMap R L
  have eq:I.map j = (sat d I).map j:=by
    refine le_antisymm (Ideal.map_mono (le_sat _ _)) (Ideal.map_le_iff_le_comap.mpr ?_)
    intro x hx
    obtain ⟨m,hm⟩:=mem_sat.mp hx
    have h:=Ideal.mem_map_of_mem j hm
    rw [map_mul,map_pow] at h
    exact ((I.map j).unit_mul_mem_iff_mem
      (((IsLocalization.AtPrime.isUnit_to_map_iff L B d).mpr hd).pow m)).mp h
  change Module.length L (L ⧸ (I ⊔ J).map j) =
    Module.length L (L ⧸ (sat d I ⊔ J).map j)
  rw [Ideal.map_sup,Ideal.map_sup,eq]

theorem local_one (hp:P.IsPrime) (hd:d ∉ P) (he:sat d I = P) :
    Part24.lengthAt I ⟨P,hp⟩ = 1:=by
  have h:=local_sup hp hd I ⊥
  rw [sup_bot_eq,sup_bot_eq,he] at h
  exact h.trans (@cycleLength_self _ _ P hp)

theorem weight_at (hp:P.IsPrime) {m:ℕ}
    (h:Part24.lengthAt I ⟨P,hp⟩ = (m:ℕ∞)):cycleWeight I P = m:=by
  rw [cycleWeight,dif_pos hp]
  change (Part24.lengthAt I ⟨P,hp⟩).toNat = m
  rw [h,ENat.toNat_natCast]

theorem local_power {g:R} (hp:P.IsPrime) (hb:B.IsPrime) (hd:d ∉ B)
    (he:sat d I = P) (hg:g ∉ P) (h:Part24.lengthAt (Part24.cut P g) ⟨B,hb⟩ = 1)
    (m:ℕ) :
    Part24.lengthAt (Part24.cut I (g^m)) ⟨B,hb⟩ = (m:ℕ∞) ∧
    cycleWeight (Part24.cut I (g^m)) B = m:=by
  have e:=local_sup hb hd I (Ideal.span {g^m})
  rw [he] at e
  have ord:Part24.lengthAt (Part24.cut I (g^m)) ⟨B,hb⟩ = (m:ℕ∞):=by
    refine e.trans ?_
    change Part24.lengthAt (Part24.cut P (g^m)) ⟨B,hb⟩ = _
    rw [Part24.length_cut_pow (Part24.regular_of_proper hp hg),h,mul_one]
  exact ⟨ord,weight_at hb ord⟩

end Length


end
end Koala6979.Link24
