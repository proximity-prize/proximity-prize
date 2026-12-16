import ProximityPrize.SubmissionBinaryLower.PDCSimple47
import ProximityPrize.SubmissionBinaryLower.PDCExt47
import ProximityPrize.SubmissionBinaryLower.PDCGlobal47
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
open Polynomial B6407NativePlace
noncomputable section
def Trial.TableC47 (m z b ν T : ℤ) : Prop :=
  (m=0 → z=0 → (if b≤0 then 11*b else -9*b) ≤ T) ∧
  (m=0 → 0< z → 2*min 0 b ≤ T) ∧
  (m=1 → Trial.SimpleC47 b ν T) ∧
  (2≤ m → 5*ν-6 ≤ T)

namespace Native
open Trial
variable {F : Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d : Hasse (FractionRing F[X])}
variable (N : Native (F:=F) d)
include N

theorem global_jetC47 (p : Place E)
    (src : ∀ v : E, ∃ a b : E, v=a^2+φ X*b^2)
    (infty : ∀ a : F[X], p.ord (φ a) = -(a.natDegree:ℤ))
    (s : Coeff E) (J e : F[X]) (hJ : φ J ≠ 0) (he : φ e ≠ 0)
    (hg : g s (φ J / φ e) ≠ 0)
    (ns : ∀ z : E, z^2≠φ J / φ e) (zero : tri45 s (φ J / φ e)=0)
    (ha : φ ((J*e).derivative) ≠ 0) (P : ℤ)
    (hz : 2*(e.natDegree:ℤ) ≤ P) (deg : e.natDegree ≤ J.natDegree)
    (cap : ∀ i : ℕ, ((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ P) :
    let A := φ ((J*e).derivative)
    let u := φ J / φ e
    p.lb (jetC47 s u A) (-24*P+2*min 0 (p.ord (u/g s u)-4*p.ord u)) := by
  have xn : φ (X : F[X]) ≠ 0 :=
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr X_ne_zero
  have xt : p.ord (φ X) = -1 := by rw [infty,natDegree_X]; norm_num
  have q (i : ℕ) : p.lb (φ e*φ (hasseDeriv i J)+φ J*φ (hasseDeriv i e)) (-P) := by
    right
    rw [← map_mul,← map_mul,← map_add,infty]
    exact neg_le_neg (cap i)
  dsimp only
  rw [← N.Wronskian J e] at ha ⊢
  have uo : p.ord (φ J / φ e) ≤0 := by rw [p.div hJ he,infty,infty]; omega
  apply globalC47 s (φ J / φ e) d (φ J) (φ e) p (N.x_coordinate src) xn xt
    (mul_div_cancel₀ _ he) (div_ne_zero hJ he) hg ns zero ha uo hz (by omega)
  · exact Or.inr (infty e).ge
  · rw [N.map1,N.map1]
    exact q 1
  · rw [N.map2,N.map2]
    exact q 2
  · rw [N.map3,N.map3]
    exact q 3
  · rw [N.map4,N.map4]
    exact q 4


theorem finite_jetC47 (p : Place E)
    (src : ∀ v : E, ∃ a b : E, v=a^2+φ X*b^2)
    (x : F) (place : ∀ a : F[X], p.ord (φ a) = (a.rootMultiplicity x : ℤ))
    (s : Coeff E) (J e : F[X]) (hJ : φ J ≠ 0) (he : φ e ≠ 0)
    (ha : φ ((J*e).derivative) ≠ 0)
    (du : d.d1 (φ J / φ e)≠0) (ns : ∀ z : E, z^2≠φ J / φ e)
    (hg : g s (φ J / φ e) ≠ 0) (cop : p.ord (φ J)=1 → p.ord (φ e)=0)
    (f : E) (fn : f≠0) (fp : f+1≠0) (hf : g s (φ J / φ e)=φ J / φ e/f)
    (zero : tri45 s (φ J / φ e)=0) :
    let A := φ ((J*e).derivative)
    let u := φ J / φ e
    let m := p.ord (φ J)
    jetC47 s u A ≠ 0 → TableC47 m (p.ord (φ e)) (p.ord f) (p.ord (f+1)) (p.ord (jetC47 s u A)) := by
  dsimp only
  intro hn
  by_cases hm : p.ord (φ J)=1
  · obtain ⟨av,us,_⟩ := (N.finite_jet_cap p src x place s J e hJ he ha hg).2.2.2.2.2.2 hm (cop hm)
    exact ⟨fun h => by omega,fun h => by omega,fun _ =>
      simpleC47 s (φ J / φ e) _ p (div_ne_zero hJ he) us hg ha av hn ns zero fn fp hf,fun h => by omega⟩
  classical
  have xn : φ (X-C x) ≠ 0 :=
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
  have xt : p.ord (φ (X-C x)) = 1 := by
    rw [place,rootMultiplicity_X_sub_C]; simp
  have regular (a : F[X]) : 0 ≤ p.ord (φ a) := by rw [place]; exact Int.natCast_nonneg _
  have den : p.lb (φ e) 0 := Or.inr (regular _)
  have jd := p.regular_jets d (N.translated_coordinate src x) xn xt (φ J) (Or.inr (regular _))
  have ed := p.regular_jets d (N.translated_coordinate src x) xn xt (φ e) den
  have base : p.lb (φ J) 0 := Or.inr (regular _)
  have q {x y : E} (hx : p.lb x 0) (hy : p.lb y 0) :
      p.lb (φ e*x+φ J*y) 0 := ((den.mul hx).weaken (by decide)).add ((base.mul hy).weaken (by decide))
  obtain ⟨b,c,r⟩ := p.coeff_lb d den ed.1 ed.2.1 ed.2.2.1 (q jd.1 ed.1)
    (q jd.2.1 ed.2.1) (q jd.2.2.1 ed.2.2.1) (q jd.2.2.2 ed.2.2.2)
  have az : p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))) := by
    rw [N.Wronskian]
    exact Or.inr (le_refl _)
  have mt := p.mul hJ he
  rw [← map_mul] at mt
  have hd := (p.jet_bounds d (N.translated_coordinate src x) xn (Or.inl xt)
      (φ (J*e)) (p.ord (φ (J*e))) (Or.inr (le_refl _))).1
  rw [N.map1,hasseDeriv_one] at hd
  have low := hd.resolve_left ha
  have z0 := regular e
  have am : p.ord (φ J)-1 ≤ p.ord (φ ((J*e).derivative)) := by omega
  have fh : φ J / φ e / g s (φ J / φ e)=f := by
    rw [hf]
    exact div_div_cancel₀ (div_ne_zero hJ he)
  rw [←N.Wronskian] at ha am
  have a0 := regular ((J*e).derivative)
  rw [←N.Wronskian] at a0
  rw [←N.Wronskian] at hn ⊢
  let u := φ J / φ e
  let A := φ e*d.d1 (φ J)+φ J*d.d1 (φ e)
  have hc := N.translated_coordinate src x
  have heq : φ e*u=φ J := mul_div_cancel₀ _ he
  have un := div_ne_zero hJ he
  have av : p.lb A 0 := Or.inr a0
  have B := b.weaken (m:=0) (by decide)
  have C' := c.weaken (m:=0) (by decide)
  have D := r.weaken (m:=0) (by decide)
  have uo := p.div hJ he
  have go := p.div un hg
  rw [fh] at go
  refine ⟨?_,?_,fun h => False.elim (hm h),?_⟩
  · intro j0 e0
    have us : p.ord u=0 := by unfold u; omega
    have os : p.ord (g s u)= -p.ord f := by unfold u; omega
    exact (ordinaryC47 s u d (φ J) (φ e) p hc xn xt heq un du hg ns us zero ha av B C' D den os).resolve_left hn
  · intro j0 ep
    have q := (poleC47 s u d (φ J) (φ e) p hc xn xt heq un hg ns zero ha ep rfl
      (by unfold u; omega) av B C' D).resolve_left hn
    rw [fh] at q
    exact q
  · intro hm2
    exact (multipleC47 s u d (φ J) (φ e) p hc xn xt heq un hg ns zero ha fh fp hm2 z0 rfl uo am B C' D).resolve_left hn
end Native
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
