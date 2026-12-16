import ProximityPrize.SubmissionBinaryLower.PrefixCRT6407
import ProximityPrize.SubmissionBinaryLower.PrefixRootTransfer6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false

variable {R : Type*} [CommRing R] [IsDomain R]

noncomputable def vecPolyLinear (d : ℕ) : (Fin d→R) →ₗ[R] R[X] where
  toFun := vecPoly
  map_add' u v := by
    unfold vecPoly
    simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' a u := by
    unfold vecPoly
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,smul_eq_mul,smul_monomial,RingHom.id_apply]

/-- Full-rank CRT coordinate change, with individual polynomial
remainders in the output blocks. -/
noncomputable def crtCoordinates {n : ℕ} (T : Fin n→R[X]) :
    (Fin (∑ i,(T i).natDegree)→R) →ₗ[R] (Fin (∑ i,(T i).natDegree)→R) :=
  LinearMap.pi fun j =>
    let k := (finSigmaFinEquiv (n := fun i => (T i).natDegree)).symm j
    (lcoeff R k.2.val).comp ((modByMonicHom (T k.1)).comp (vecPolyLinear _))

theorem crtCoordinates_apply {n : ℕ} (T : Fin n→R[X])
    (v : Fin (∑ i,(T i).natDegree)→R) (i : Fin n) (j : Fin (T i).natDegree) :
    crtCoordinates T v (finSigmaFinEquiv ⟨i,j⟩) = ((vecPoly v) %ₘ T i).coeff j.val := by
  change ((vecPoly v) %ₘ T ((finSigmaFinEquiv (n := fun i => (T i).natDegree)).symm
    (finSigmaFinEquiv ⟨i,j⟩)).1).coeff _ = _
  rw [Equiv.symm_apply_apply]

theorem crtCoordinates_bijective {n : ℕ} (T : Fin n→R[X])
    (mon : ∀ i,(T i).Monic) (cop : Pairwise fun i j => IsCoprime (T i) (T j))
    (pos : ∀ i,0<(T i).natDegree) (np : 0<n) :
    Function.Bijective (crtCoordinates T) := by
  classical
  let d := ∑ i,(T i).natDegree
  have deg : (∏ i,T i).natDegree=d := by
    rw [natDegree_prod Finset.univ T (fun i _ => (mon i).ne_zero)]
  have dp : 0<d := (pos ⟨0,np⟩).trans_le
    (Finset.single_le_sum (fun i _ => Nat.zero_le ((T i).natDegree)) (Finset.mem_univ (⟨0,np⟩ : Fin n)))
  have small (v : Fin d→R) (i : Fin n) :
      ((vecPoly v) %ₘ T i).natDegree<(T i).natDegree :=
    natDegree_modByMonic_lt _ (mon i) (fun e => by have p := pos i; simp [e] at p)
  have small₀ (v : Fin d→R) : (vecPoly v).natDegree<(∏ i,T i).natDegree := by
    rw [deg]
    exact vecPoly_lt v dp
  constructor
  · intro u v eq
    have re (i : Fin n) : (vecPoly u) %ₘ T i=(vecPoly v) %ₘ T i := by
      rw [←vecPoly_recover _ (small u i),←vecPoly_recover _ (small v i)]
      congr 1
      funext j
      exact (crtCoordinates_apply T u i j).symm.trans
        ((congrFun eq (finSigmaFinEquiv ⟨i,j⟩)).trans (crtCoordinates_apply T v i j))
    obtain ⟨p,_,unique⟩ := monic_crt T (fun i => (vecPoly u) %ₘ T i) mon cop (small u)
      (by rw [deg]; exact dp)
    have pe := (unique _ ⟨small₀ u,fun _ => rfl⟩).trans
      (unique _ ⟨small₀ v,fun i => (re i).symm⟩).symm
    funext i
    exact (vecPoly_coeff u i).symm.trans
      ((congrArg (fun p : R[X] => p.coeff i.val) pe).trans (vecPoly_coeff v i))
  · intro v
    let r (i : Fin n) : R[X] := vecPoly (fun j : Fin (T i).natDegree => v (finSigmaFinEquiv ⟨i,j⟩))
    obtain ⟨p,prop,_⟩ := monic_crt T r mon cop (fun i => vecPoly_lt _ (pos i))
      (by rw [deg]; exact dp)
    have lt : p.natDegree<d := by rw [←deg]; exact prop.1
    refine ⟨fun j : Fin d => p.coeff j.val,?_⟩
    funext j
    obtain ⟨⟨i,k⟩,rfl⟩ := (finSigmaFinEquiv (n := fun i => (T i).natDegree)).surjective j
    rw [crtCoordinates_apply,vecPoly_recover _ lt,prop.2]
    exact vecPoly_coeff _ k


end ProximityPrize.SubmissionBinaryLower.B6407Prefix
