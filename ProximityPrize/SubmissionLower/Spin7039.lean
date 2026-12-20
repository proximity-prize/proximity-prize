import ProximityPrize.SubmissionLower.TwoSeeds7039
import ProximityPrize.SubmissionLower.WideBox7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7039.Projection
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob
open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff)
open Koala7014.Bezout4Cap
open Koala7034
open scoped Classical BigOperators

noncomputable section

def reflectSeed : Poly4 ≃ₐ[BaseField] Poly4 where
  toFun := rename swapSeed
  invFun := rename swapSeed
  left_inv := by
    intro f
    rw [rename_rename]
    have h : swapSeed ∘ swapSeed = id := by funext i;fin_cases i <;> rfl
    rw [h]; simp
  right_inv := by
    intro f
    rw [rename_rename]
    have h : swapSeed ∘ swapSeed = id := by funext i;fin_cases i <;> rfl
    rw [h]; simp
  map_mul' := map_mul _
  map_add' := map_add _
  commutes' := (rename swapSeed).commutes

def rev (x : Box) : Box := ⟨x.d,x.r,x.b,x.a⟩

lemma reflect_bound (f : Poly4) : box (reflectSeed f) ≤ rev (box f) := by
  apply box_le
  intro m hm
  change m ∈ (rename swapSeed f).support at hm
  rw [support_rename_of_injective swapSeed.injective] at hm
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
  change (Finsupp.mapDomain swapSeed q) (swapSeed 1) + (Finsupp.mapDomain swapSeed q) (swapSeed 2)
    ≤ (box f).d ∧ (Finsupp.mapDomain swapSeed q) (swapSeed 2) ≤ (box f).r ∧
    (Finsupp.mapDomain swapSeed q) (swapSeed 0) ≤ (box f).b ∧
    (Finsupp.mapDomain swapSeed q) (swapSeed 3) ≤ (box f).a
  simp only [Finsupp.mapDomain_apply_of_injective swapSeed.injective]
  exact ⟨(box_mem hq).1,(box_mem hq).2.1,(box_mem hq).2.2.2,(box_mem hq).2.2.1⟩

lemma reflect_twice (f : Poly4) : reflectSeed (reflectSeed f) = f :=
  reflectSeed.symm_apply_apply f

lemma box_reflect (f : Poly4) : box (reflectSeed f) = rev (box f) := by
  refine le_antisymm (reflect_bound f) ?_
  have h := reflect_bound (reflectSeed f)
  rw [reflect_twice] at h
  exact ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩

lemma reflect_irr {f : Poly4} (hf : Irreducible f) : Irreducible (reflectSeed f) :=
  (MulEquiv.irreducible_iff reflectSeed.toRingEquiv.toMulEquiv).2 hf

lemma reflect_nd {f g : Poly4} (h : ¬ f ∣ g) : ¬ reflectSeed f ∣ reflectSeed g := by
  intro hh
  have hd := map_dvd reflectSeed hh
  rw [reflect_twice,reflect_twice] at hd
  exact h hd

lemma reflect_eval {h k : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt k M Γ) (γ : K) (f : Poly4) :
    eval (labelJet M F γ) (reflectSeed f) = eval (spin (jetPoint M F γ)) f := by
  have h1 (v : Fin 4 → BaseField) : eval v (rename swapSeed f) = eval (v ∘ swapSeed) f := by
    induction f using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp => simp only [map_mul,hp,rename_X,eval_X]; rfl
  have hl (J : Fin 4 → BaseField) (c : BaseField) :
      (![c,J 0,J 1,J 3] : Fin 4 → BaseField) ∘ swapSeed = ![J 3,J 0,J 1,c] := by
    funext i;fin_cases i <;> rfl
  have he : labelJet M F γ ∘ swapSeed = spin (jetPoint M F γ) :=
    hl (jetPoint M F γ) ((jetPoint M F γ) 3 ^ p7000)
  exact (h1 _).trans (congrArg (fun v => eval v f) he)

def shifted (f : Poly4) : Poly4 := MvPolynomial.map σB.toRingHom f

lemma shifted_box (f : Poly4) : box (shifted f) ≤ box f :=
  box_le fun m hm => box_mem (support_map_subset σB.toRingHom f hm)

lemma shifted_ne {f : Poly4} (hf : f ≠ 0) : shifted f ≠ 0 :=
  fun he => hf (MvPolynomial.map_injective _ σB.injective (he.trans (map_zero _).symm))

private lemma transport_aux (n : ℕ) (J : Fin 4 → BaseField)
    (hz : σB (J 3) = J 3 ^ n) (h0 : σB (J 0) = J 0) (h1 : σB (J 1) = J 1)
    {f : Poly4} (ha : (box f).a = 0) :
    eval ![J 3 ^ n,J 0,J 1,J 3] (shifted f) =
    σB (eval ![J 3,J 0,J 1,J 3 ^ n] f) := by
  let v : Fin 4 → BaseField := ![J 3 ^ n,J 0,J 1,J 3]
  let V : Fin 4 → BaseField := ![J 3,J 0,J 1,J 3 ^ n]
  have he : eval v (shifted f) = σB (eval (fun i => σB.symm (v i)) f) := by
    clear ha
    unfold shifted
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp => simp only [map_mul,hp,map_X,eval_X,RingEquiv.apply_symm_apply]
  refine he.trans (congrArg σB ?_)
  have h0' : σB.symm (v 0) = V 0 := σB.symm_apply_eq.mpr hz.symm
  have h1' : σB.symm (v 1) = V 1 := σB.symm_apply_eq.mpr h0.symm
  have h2' : σB.symm (v 2) = V 2 := σB.symm_apply_eq.mpr h1.symm
  change eval _ f = eval V f
  rw [eval_eq',eval_eq']
  refine sum_congr rfl fun m hm => ?_
  have h3 : m 3 = 0 := Nat.eq_zero_of_le_zero ((box_mem hm).2.2.1.trans ha.le)
  rw [Fin.prod_univ_four,Fin.prod_univ_four,h0',h1',h2',h3,pow_zero,pow_zero]

lemma shifted_vanish {h k : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt k M Γ) {γ : K} (hγ : γ ∈ Γ) {f : Poly4} (ha : (box f).a = 0)
    (hv : eval (spin (jetPoint M F γ)) f = 0) :
    eval (labelJet M F γ) (shifted f) = 0 := by
  obtain ⟨h0,h1,_,hz⟩ := σB_jetPoint_fixed M F hγ
  exact (transport_aux p7000 _ hz h0 h1 ha).trans ((congrArg σB hv).trans (map_zero _))

end
end Koala7039.Projection
