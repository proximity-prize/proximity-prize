import ProximityPrize.SubmissionLower.Jet88Adaptive

noncomputable section
namespace Research6969.Jet88
open MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

open Research6966 _root_.Research6966.NonlinearMarkRows _root_.Research6966.NonlinearMarkDegrees
open K1_14 (Equation Jet FX atX)
open K1 (K I p node)
open scoped Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 7000

open Finset
theorem count {r u d agreement g v:ℕ} (rp:1≤r) (up:0<u) (dp:0<d) (gap:d<agreement)
    (possible:agreement≤Fintype.card I) (tame:d<p)
    (A B H:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:cap (fun _=>1) u A) (bz:cap (fun _=>1) u B)
    (prime:Prime (cylinder A B)) (an:A≠0) (nonzero:H≠0) (hy:H.natDegree≤g) (hz:cap (fun _=>1) v H)
    (W:Finset (Coordinates r u)) (words:Coordinates r u→Polynomial K)
    (params:Coordinates r u→Fin 2→FX) (received:I→K)
    (original:∀ x∈W,x=monomialPoint (pts 1 r u)
      (node88 (params x) (atX (words x))))
    (distinct:Set.InjOn words (W:Set _)) (degree:∀ x∈W,(words x).natDegree≤d)
    (fixed:∀ x∈W,∀ j,Differential.deriv (params x j)=0)
    (law:∀ x∈W,evaluate (params x) (atX (words x)) A * atX (words x).derivative =
      evaluate (params x) (atX (words x)) B)
    (regular:∀ x∈W,evaluate (params x) (atX (words x)) A≠0)
    (surface:∀ x∈W,evaluate (params x) (atX (words x)) H=0)
    (enough:∀ x∈W,agreement≤(univ.filter (fun i=> (words x).eval (K1.node i)=received i)).card) :
    (W.card:ℚ) ≤ ((rate r u g v:ℕ):ℚ) * price (Fintype.card I) d agreement ^ 2 := by
  classical
  let R:=price (Fintype.card I) d agreement
  have apos : (0:ℚ)<agreement:=by exact_mod_cast dp.trans gap
  have one : 1≤R := by
    change 1≤(Fintype.card I:ℚ)*(d+1)/agreement
    rw [le_div_iff₀ apos,one_mul]
    exact_mod_cast (show agreement≤Fintype.card I*(d+1) from
      possible.trans (Nat.le_mul_of_pos_right _ (by omega)))
  rcases W.eq_empty_or_nonempty with empty|⟨x₀,h₀⟩
  · rw [empty,card_empty,Nat.cast_zero]
    positivity
  let J := cut (cylinder A B) (plane H)
  let M := pack FX r u
  let D := J.comap M
  have actual (x) (hx:x∈W) : node88 (params x) (atX (words x))∈zeroLocus FX J := by
    apply mem_zeroLocus_iff_le_ker_aeval.mpr
    apply sup_le
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      apply RingHom.mem_ker.mpr
      change MvPolynomial.eval (node88 (params x) (atX (words x))) (cylinder A B) = 0
      have dx:Differential.deriv (atX (words x))=atX (words x).derivative := by
        rw [atX,GenericPhysicalCentre.physical_poly]
        simp [atX,K1_14.liftPoly]
      rw [cylinder,map_sub,map_mul,plane_eval,plane_eval,zz,eval_X]
      exact sub_eq_zero.mpr (by change evaluate _ _ A * Differential.deriv (atX (words x)) = _; rw [dx];exact law x hx)
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      exact RingHom.mem_ker.mpr ((plane_eval (params x) (atX (words x)) H).trans (surface x hx))
  have ndvd := cylinder_ndvd (B:=B) an nonzero
  have sumBound : (∑ Q∈D.minimalPrimesFinset,affineDegree Q)≤((rate r u g v:ℕ):ℚ) :=
    charges prime ndvd rp up (cylinder_cap ay byDeg az bz) (plane_cap hy hz)
  have tests:=supplies_tests rp dp gap tame A B ay byDeg az bz W words params received
    original distinct degree fixed law regular enough
  apply card_le_mul_pow_of_forall_mem_zeroLocus D.minimalPrimesFinset
    (fun Q hQ=>(clean prime ndvd rp up Q hQ).1.le)
    sumBound one W
  · intro x hx
    have on : x∈zeroLocus FX D := by
      intro f hf
      rw [original x hx,aeval_monomialPoint]
      exact actual x hx (M f) hf
    obtain ⟨Q,hQ,yes⟩:=exists_retainedMinimalPrime_of_mem_zeroLocus D 1 x on (by simp)
    exact ⟨Q,Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hQ).1,yes⟩
  · intro Q hQ
    have : Q.IsPrime := (Ideal.mem_minimalPrimesFinset.mp hQ).isPrime
    rw [K1_11.ncard_inter_filter]
    exact AdaptiveIncidence.prime_count W one tests Q _ (filter_subset _ _)
      (fun x hx=>(mem_filter.mp hx).2)

end Research6969.Jet88

