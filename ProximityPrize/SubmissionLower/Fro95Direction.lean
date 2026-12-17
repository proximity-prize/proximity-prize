import ProximityPrize.SubmissionLower.Transverse
import ProximityPrize.SubmissionLower.HigherCurve

/-! Add a coordinate pair to the simultaneous transversality test.
In addition to detecting every prime, the directions must remain
independent after projection onto the first two variables. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace Fro95
open Koala6977.HigherDetect Koala6977.Shadow
open MvPolynomial
noncomputable section
variable {k:Type*} [Field k]
local notation "S" => MvPolynomial (Fin 4) k
theorem choosePair [Infinite k] {ι:Type*} (t:Finset ι)
    (P:ι → Ideal S) (hP: ∀ i ∈ t,(P i).IsPrime)
    (hheight: ∀ i ∈ t,(P i).height = 2)
    (h: ∀ i ∈ t,∃ F G:S,F ∈ P i ∧ G ∈ P i ∧ ∃ j l:Fin 4,
      pderiv j F * pderiv l G - pderiv l F * pderiv j G ∉ P i) :
    ∃ a b:Fin 4 → k, a 0*b 1-a 1*b 0≠0 ∧ ∀ i∈t, DetectFirst (P i) a b:=by
  classical
  let Q : Option t → Ideal S:=fun i => i.elim ⊥ (fun j=>P j.val)
  have hp (i:Option t): (Q i).IsPrime:=by
    cases i with
    | none => change (⊥ : Ideal S).IsPrime; infer_instance
    | some j => exact hP j j.property
  let L (i:Option t):=IsLocalRing.ResidueField (Localization.AtPrime (Q i))
  let ev (i:Option t):S →+* L i:=evalAtPrime (Q i)
  let alg (i:Option t):Algebra k (L i):= ((ev i).comp (algebraMap k S)).toAlgebra
  have hev (i:Option t) (c:k) (f:S):ev i (c • f) = algebraMap k (L i) c * ev i f:=by
    rw [Algebra.smul_def,map_mul]
    rfl
  choose f g hfg using fun i:t => h i i.property
  let u (i:Option t) (j:Fin 4):=ev i (pderiv j (i.elim (X 0) f))
  let v (i:Option t) (j:Fin 4):=ev i (pderiv j (i.elim (X 1) g))
  have minors (i:Option t) (_:i ∈ Finset.univ) :
      ∃ j l,u i j * v i l - u i l * v i j ≠ 0:=by
    cases i with
    | none =>
      refine ⟨0,1,?_⟩
      simp [u,v,pderiv_X,Pi.single_apply]
    | some j =>
      obtain ⟨a,b,hne⟩:= (hfg j).2.2
      refine ⟨a,b,?_⟩
      unfold u v
      rw [← map_mul,← map_mul,← map_sub]
      exact fun he => hne ((evalAtPrime_zero (Q (some j)) _).mp he)
  obtain ⟨x,hx⟩:=exists_directions k L Finset.univ u v minors
  let a:=fun j:Fin 4 => x ^ j.val
  let b:=fun j:Fin 4 => x ^ (4 * j.val)
  refine ⟨a,b,?_,?_⟩
  · intro hn
    apply hx none (Finset.mem_univ _)
    rw [←det_eq_sum]
    have hm:=congrArg (algebraMap k (L none)) hn
    simpa [u,v,pderiv_X,Pi.single_apply,Fin.sum_univ_four,a,b] using hm
  intro j hj
  let i:t:= ⟨j,hj⟩
  have hdet:dir a (f i)*dir b (g i)-dir a (g i)*dir b (f i) ∉ P j:=by
    intro hbad
    apply hx (some i) (Finset.mem_univ _)
    rw [←det_eq_sum]
    have he:= (evalAtPrime_zero (Q (some i)) _).mpr hbad
    change ev (some i) _ = 0 at he
    simp only [dir,a,b,map_sub,map_mul,map_sum,hev,map_pow] at he
    exact he
  intro y hy ha hb l
  have _: (P j).IsPrime:=hP j hj
  exact derivative_of_square (P j) (pderiv l) hy
    (mem_square_of_directions (P j) (hheight j hj) a b (hfg i).1 (hfg i).2.1 hdet y hy ha hb)
end
end Fro95
