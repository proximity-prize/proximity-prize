import ProximityPrize.SubmissionBinaryLower.PrefixForestResultant6407
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Inverse
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false

variable {R S k : Type*} [CommRing R] [IsDomain R]
  [CommRing S] [IsDomain S] [Field k]

def JetTree.map (φ : R→+*S) : {h : ℕ}→JetTree R h→JetTree S h
  | 0,t => (φ t.1,t.2)
  | _+1,t => (φ t.1,t.2.1,t.2.2.map (JetTree.map φ))

@[simp] theorem JetTree.map_center (φ : R→+*S) {h : ℕ} (t : JetTree R h) :
    (t.map φ).center=φ t.center := by cases h <;> rfl

@[simp] theorem JetTree.map_mass (φ : R→+*S) {h : ℕ} (t : JetTree R h) :
    (t.map φ).mass=t.mass := by cases h <;> rfl

@[simp] theorem JetTree.map_squareMass (φ : R→+*S) {h : ℕ} (t : JetTree R h) :
    (t.map φ).squareMass=t.squareMass := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change t.2.1^2+((t.2.2.map (JetTree.map φ)).map JetTree.squareMass).sum=_
    rw [List.map_map]
    have e : (JetTree.squareMass ∘ JetTree.map φ : JetTree R h→ℕ)=JetTree.squareMass := by
      funext c
      exact ih c
    rw [e]
    rfl

theorem JetTree.map_admissible (φ : R→+*S) (r : S→+*k) {h : ℕ} (t : JetTree R h)
    (good : t.admissible (r.comp φ)) : (t.map φ).admissible r := by
  induction h with
  | zero => exact good
  | succ h ih =>
    change 0<t.2.1 ∧ ((t.2.2.map (JetTree.map φ)).map JetTree.mass).sum≤t.2.1 ∧
      (t.2.2.map (JetTree.map φ)).Pairwise (fun a b => r a.center≠r b.center) ∧
      ∀ c∈t.2.2.map (JetTree.map φ),c.admissible r
    refine ⟨good.1,?_,?_,?_⟩
    · rw [List.map_map]
      have e : (JetTree.mass ∘ JetTree.map φ : JetTree R h→ℕ)=JetTree.mass := by
        funext c
        exact JetTree.map_mass φ c
      rw [e]
      exact good.2.1
    · rw [List.pairwise_map]
      simpa only [JetTree.map_center,RingHom.comp_apply] using good.2.2.1
    · intro c hc
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      exact ih d (good.2.2.2 _ hd)

theorem JetTree.map_satisfies (φ : R→+*S) (π : R) {h : ℕ} (t : JetTree R h)
    (p : R[X]) (hp : t.satisfies π p) : (t.map φ).satisfies (φ π) (p.map φ) := by
  induction h generalizing p with
  | zero =>
    change ClusterCondition (φ π) (φ t.1) 1 t.2 (p.map φ)
    change ClusterCondition π t.1 1 t.2 p at hp
    unfold ClusterCondition at *
    obtain ⟨q,e⟩ := hp
    refine ⟨q.map φ,?_⟩
    have v := congrArg (Polynomial.map φ) e
    rw [map_comp,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,Polynomial.map_X,map_pow,map_pow] at v
    simpa only [map_pow,pow_one] using v
  | succ h ih =>
    obtain ⟨q,e,all⟩ := hp
    refine ⟨q.map φ,?_,?_⟩
    · have v := congrArg (Polynomial.map φ) e
      rw [map_comp,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
        Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,Polynomial.map_X,map_pow] at v
      exact v
    · intro c hc
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      exact ih d q (all d hd)

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
